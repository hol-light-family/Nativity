(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_native_public_44_spec.ml";;

(* The external-mu wrapper skips the signer on RNG failure. Specify the
   complete signature buffer across that path and the eight cleared
   randomness words on both paths. *)
let mldsa_extmu_rng_stmt size original =
  let params,imp = strip_forall original in
  let req,body = dest_imp imp in
  let trace,body = dest_exists body in
  let args,body = strip_forall body in
  let layout,triple = dest_imp body in
  let step,pre,post,frame = match snd(strip_comb triple) with
    | [step;pre;post;frame] -> step,pre,post,frame
    | _ -> failwith "expected external-mu wrapper" in
  let state,pre = dest_abs pre and _,post = dest_abs post in
  let old = `previous:num` in
  let same = vsubst[mk_small_numeral size,`siglen:num`;state,`s:riscvstate`]
    `read(memory :> bytes(sig,siglen)) s = previous` in
  let cleared = vsubst[state,`s:riscvstate`]
    `ALL (\i. read(memory :> bytes32(word_add buf (word i))) s = word 0) [0;4;8;12;16;20;24;28]` in
  let result = mk_imp(vsubst[state,`s:riscvstate`] `C_RETURN s = word 0xfffffffd`,same) in
  let run = list_mk_comb(fst(strip_comb triple),[step;mk_abs(state,mk_conj(same,pre));
       mk_abs(state,mk_conj(cleared,mk_conj(result,post)));frame]) in
  list_mk_forall(params,mk_imp(req,mk_exists(trace,list_mk_forall(args @ [old],mk_imp(layout,run)))));;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL_STMT =
  mldsa_extmu_rng_stmt 2420 MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/signing_public_65_87.ml";;

let MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  = assuming_proofs (fun () ->
  mldsa_sign44_native_public MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL_STMT
    (prove(mldsa_extmu_rng_stmt 2420 (mldsa_sign44_native_wrapper_template
        MLDSA_NATIVE_SIGNATURE_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT),
      MLDSA_EXTMU_FULL_TAC MLDSA_SIGNING_EXTMU_EXEC (layout "mldsa44_signature_extmu")
        (layout "mldsa44_signature_internal") rv32_mldsa44_native_extmu_core)));;

(* The level-65 and level-87 deterministic core stages remain pending. *)
let mldsa_extmu_rng_result exec entry callee size core specialization stages original =
  let stmt=mldsa_extmu_rng_stmt size original in
  let th = prove(stmt,MLDSA_EXTMU_FULL_TAC exec entry callee core) in
  mldsa_signing_from_stages stages (mldsa_extmu_full_from_core th specialization);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  = assuming_proofs (fun () ->
  mldsa_extmu_rng_result MLDSA_SIGN65_EXTMU_EXEC (layout "mldsa65_signature_extmu")
    (layout "mldsa65_signature_internal") 3309
    rv32_mldsa65_sign_extmu_core MLDSA_SIGN65_EXTMU_CORE
    MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CORE_FROM_STAGES
    MLDSA_NATIVE_SIGNATURE_EXTMU_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;

let MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_RNG_FULL  = assuming_proofs (fun () ->
  mldsa_extmu_rng_result MLDSA_SIGN87_EXTMU_EXEC (layout "mldsa87_signature_extmu")
    (layout "mldsa87_signature_internal") 4627
    rv32_mldsa87_sign_extmu_core MLDSA_SIGN87_EXTMU_CORE
    MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CORE_FROM_STAGES
    MLDSA_NATIVE_SIGNATURE_EXTMU_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR_STMT);;
