(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_internal_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_model_44_spec.ml";;

(* The caller's frame relates the entry and return states. Internally,
   the code changes SP and saved registers, so keep the entry state
   available to the invariant until the epilogue restores that frame. *)
let rv32_mldsa44_sign_stages = new_definition
 `rv32_mldsa44_sign_stages pc sk mu rnd P Q frame <=>
    let D = mld_sign_declass_44 sk mu rnd in
    let last = rv32_mldsa44_last D in
    !si:riscvstate. P si ==> ?J delta e.
     let h = rv32_mldsa44_loop_history pc delta D e in
     (!i s s'. J (SUC i) s /\ rv32_mldsa44_retry_frame s s' ==> J (SUC i) s') /\
     ensures riscv (\s. s = si) (\s. rv32_mldsa44_loop_head pc 0 e s /\ J 0 s) (\s s'. T) /\
     (!i. i <= last ==> ensures riscv
       (\s. rv32_mldsa44_loop_head pc i (h i) s /\ J i s)
       (\s. rv32_mldsa44_loop_test pc i (~(FST(SND(D i)) = 13))
                (APPEND (delta i (D i)) (h i)) s /\ J (SUC i) s) (\s s'. T)) /\
     ensures riscv
       (\s. rv32_mldsa44_loop_exit pc (~mld_sign_ok_44 sk mu rnd) (h(SUC last)) s /\ J (SUC last) s)
       (\s. Q s /\ frame si s) (\s s'. T)`;;

let MLDSA_SIGN44_COMPOSE_STAGES_STMT =
 `!pc sk mu rnd P Q frame.
    rv32_mldsa44_sign_stages pc sk mu rnd P Q frame ==> ensures riscv P Q frame`;;

let MLDSA_SIGN44_COMPOSE_STAGES = assume_spec MLDSA_SIGN44_COMPOSE_STAGES_STMT;;

(* Preserve the quantified trace witness and every input, postcondition
   and frame of the public core contract. Replace just its ensures
   triple by the three pending machine segments: entry through a238,
   each reached attempt through aa1c, and aa40/aa58 through return. *)
let rv32_mldsa44_core_stages =
  let args,eq = strip_forall(concl rv32_mldsa44_core_full) in
  let trace,run = dest_exists(rhs eq) in
  let inputs,imp = strip_forall run in
  let static,goal = dest_imp imp in
  let pre,post,frame = match strip_comb goal with
    | op,[_;pre;post;frame] when name_of op = "ensures" -> pre,post,frame
    | _ -> failwith "expected deterministic signing triple" in
  let stages = list_mk_icomb "rv32_mldsa44_sign_stages"
    [`pc:num`;`\j. EL j (skl:byte list)`;`num_of_bytelist(rv32_mldsa_mu ext skl ml prel)`;
     `num_of_bytelist(rndl:byte list)`;pre;post;frame] in
  let symbol = try mk_mconst("rv32_mldsa44_core_stages",mldsa_sign_core_ty)
               with Failure _ -> mk_var("rv32_mldsa44_core_stages",mldsa_sign_core_ty) in
  new_definition(list_mk_forall(args,mk_eq(list_mk_comb(symbol,snd(strip_comb(lhs eq))),
    mk_exists(trace,list_mk_forall(inputs,mk_imp(static,stages))))));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR  = assuming_proofs (fun () ->
  let args,eq = strip_forall(concl rv32_mldsa44_core_full) in
  let premise = lhs(snd(strip_forall(concl rv32_mldsa44_core_stages))) in
  prove(list_mk_forall(args,mk_imp(premise,rhs eq)),
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa44_core_stages] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MLDSA_SIGN44_COMPOSE_STAGES THEN
    MAP_EVERY EXISTS_TAC [`pc:num`;`\j. EL j (skl:byte list)`;`num_of_bytelist(rv32_mldsa_mu ext skl ml prel)`;
                          `num_of_bytelist(rndl:byte list)`] THEN ASM_SIMP_TAC[]));;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_CORE_FROM_STAGES =
  REWRITE_RULE[GSYM rv32_mldsa44_core_full]
    MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_MODULAR;;
