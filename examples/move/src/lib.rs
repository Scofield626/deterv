//! Move entry functions executed through DeterV's tracked resource view.
//! This example supplies trusted arguments, immutable modules, and no native functions or gas fees.
use std::cell::RefCell;
use std::sync::Arc;

use bytes::Bytes;
use deterv::unverified_rt::block_stm::{
    AttemptError, AttemptResult, BlockStmExecutor, BlockStmReadView, ReadError,
};
use move_binary_format::errors::{Location, PartialVMError, PartialVMResult, VMResult};
use move_core_types::{
    account_address::AccountAddress,
    effects::ChangeSet,
    identifier::Identifier,
    language_storage::{ModuleId, StructTag, TypeTag},
    metadata::Metadata,
    value::MoveTypeLayout,
    vm_status::{StatusCode, StatusType, VMStatus},
};
use move_vm_runtime::{
    data_cache::{MoveVmDataCacheAdapter, TransactionDataCache},
    dispatch_loader,
    module_traversal::{TraversalContext, TraversalStorage},
    move_vm::MoveVM,
    native_extensions::NativeContextExtensions,
    AsUnsyncModuleStorage, InstantiatedFunctionLoader, LegacyLoaderConfig, UnsyncModuleStorage,
};
use move_vm_types::{gas::UnmeteredGasMeter, resolver::ResourceResolver};

mod storage;
use storage::ResourceIds;
pub use storage::{Modules, MoveStore, ResourceKey, Resources};

#[derive(Clone, Debug)]
pub struct MoveTransaction {
    pub module: ModuleId,
    pub function: Identifier,
    pub type_args: Vec<TypeTag>,
    /// BCS arguments, including signer values supplied by the trusted benchmark caller.
    pub args: Vec<Vec<u8>>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct MoveOutput {
    pub status: VMStatus,
    pub effects: ChangeSet,
}

pub struct MoveExecutor {
    ids: Arc<ResourceIds>,
    // Cache only immutable code. Resource caches are created for each attempt.
    modules: UnsyncModuleStorage<'static, Modules>,
}

impl MoveExecutor {
    /// Use this executor with the same store (or a shared clone) in both runners.
    pub fn new(store: &MoveStore, modules: Modules) -> Self {
        Self {
            ids: store.ids.clone(),
            modules: modules.into_unsync_module_storage(),
        }
    }

    fn execute_move(
        &self,
        txn: &MoveTransaction,
        resolver: &impl ResourceResolver,
    ) -> VMResult<ChangeSet> {
        let mut data = TransactionDataCache::empty();
        let mut gas = UnmeteredGasMeter;
        let traversal_storage = TraversalStorage::new();
        let mut traversal = TraversalContext::new(&traversal_storage);

        dispatch_loader!(&self.modules, loader, {
            let function = loader.load_instantiated_function(
                &LegacyLoaderConfig::unmetered(),
                &mut gas,
                &mut traversal,
                &txn.module,
                &txn.function,
                &txn.type_args,
            )?;
            function.is_entry_or_err()?;
            MoveVM::execute_loaded_function(
                function,
                txn.args.iter().map(Vec::as_slice).collect(),
                &mut MoveVmDataCacheAdapter::new(&mut data, resolver, &loader),
                &mut gas,
                &mut traversal,
                &mut NativeContextExtensions::default(),
                &loader,
            )
        })?;
        data.into_effects(&self.modules)
            .map_err(|error| error.finish(Location::Undefined))
    }
}

impl BlockStmExecutor<MoveStore> for MoveExecutor {
    type Transaction = MoveTransaction;
    type Output = MoveOutput;
    type Error = VMStatus;

    fn execute(
        &mut self,
        txn: &MoveTransaction,
        view: &mut BlockStmReadView<'_, MoveStore>,
    ) -> AttemptResult<Option<Bytes>, MoveOutput, VMStatus> {
        let resolver = TrackedResources {
            ids: &self.ids,
            view: RefCell::new(view),
            interrupted: RefCell::new(None),
        };
        let result = self.execute_move(txn, &resolver);
        // Move wraps resolver errors. Preserve DeterV's interruption instead of reporting a Move abort.
        if let Some(error) = resolver.interrupted.into_inner() {
            return Err(AttemptError::Dependency(error));
        }
        let (status, effects) = match result {
            Ok(effects) => (VMStatus::Executed, effects),
            Err(error) => {
                let status = error.into_vm_status();
                if matches!(
                    status.status_type(),
                    StatusType::InvariantViolation | StatusType::Unknown
                ) {
                    return Err(AttemptError::Failed(status));
                }
                // A rejected transaction is validated like a success, but its local writes are discarded.
                (status, ChangeSet::new())
            }
        };
        let writes = effects
            .resources()
            .map(|(address, tag, op)| (self.ids.intern((address, tag.clone())), op.ok().cloned()))
            .collect();
        Ok((MoveOutput { status, effects }, writes))
    }
}

struct TrackedResources<'a, 'b, 'c> {
    ids: &'a ResourceIds,
    view: RefCell<&'b mut BlockStmReadView<'c, MoveStore>>,
    interrupted: RefCell<Option<ReadError>>,
}

impl ResourceResolver for TrackedResources<'_, '_, '_> {
    fn get_resource_bytes_with_metadata_and_layout(
        &self,
        address: &AccountAddress,
        tag: &StructTag,
        _: &[Metadata],
        _: Option<&MoveTypeLayout>,
    ) -> PartialVMResult<(Option<Bytes>, usize)> {
        let id = self.ids.intern((*address, tag.clone()));
        match self.view.borrow_mut().get(id) {
            Ok(value) => {
                let value = value.flatten();
                let size = value.as_ref().map_or(0, Bytes::len);
                Ok((value, size))
            }
            Err(error) => {
                *self.interrupted.borrow_mut() = Some(error);
                Err(PartialVMError::new(StatusCode::STORAGE_ERROR))
            }
        }
    }
}
