(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper_projection.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;

(* A functional caller can use a traced leaf when its import premises
   are already available. A libc call itself must use its functional
   import theorem. Choose the event argument from the selected leaf. *)
let rv32_keypair_block_stmt functional stmt =
  if not functional then stmt else
  let outer,b = strip_forall stmt in let calls,ex = dest_imp b in
  list_mk_forall(outer,mk_imp(subst[`memcpy_contract`,`memcpy_full_contract`;
    `memset_contract`,`memset_full_contract`] calls,rv32_wrapper_observation false ex));;

let RV32_KEYPAIR_BIND_BLOCK name th =
  if is_exists(concl th) then
    X_CHOOSE_THEN(mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th
  else LABEL_TAC name th;;

let RV32_KEYPAIR_BLOCK_WITNESS_TAC functional =
  if functional then ALL_TAC else W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w)));;

let rv32_keypair_block_args th state args =
  if type_of(fst(dest_forall(concl th))) = `:(32 address_uarch_event)list`
  then mk_comb(`read events`,state)::args else args;;

let RV32_KEYPAIR_BLOCK_SPEC state args th =
  SPECL (rv32_keypair_block_args th state args) th;;
