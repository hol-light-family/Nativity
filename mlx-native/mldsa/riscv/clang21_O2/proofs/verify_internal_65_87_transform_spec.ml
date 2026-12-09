(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)
(***
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_row_dot_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_65_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/polyvec_transform_87_spec.ml";;

let mldsa_verify_internal_z_ntt level cols entry finish target off ntt =
  let at = vsubst (List.map (fun (n,t) -> mk_small_numeral n,t)
    [entry,`entry:num`; finish,`finish:num`;
     target,`target:num`; off,`off:num`; cols*256,`count:num`]) in
  let zbytes = rhs (concl (NUM_REDUCE_CONV (at `count*4`))) in
  let stmt tm = vsubst [zbytes,`zbytes:num`] (at tm) in
  let exec = MLDSA_SIGNING_EXEC ("verify_z_ntt_" ^ string_of_int level)
    (entry,finish) in
  prove
   (stmt `!sp pc. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
       nonoverlapping (word_add sp (word off),zbytes) (word pc,libmldsa_size) /\
       nonoverlapping (word_sub sp (word 64),64) (word pc,libmldsa_size)
       ==> ?delta. !e x cp ms rb. ensures riscv
         (\s. ALL (\(p,b). bytes_loaded s p b)
                  (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
              read PC s = word(pc+entry) /\ read SP s = sp /\
              (!i. i<count ==> read(memory :> bytes32
                (word_add (word_add sp (word off)) (word(4*i)))) s = x i) /\
              read events s = e)
         (\s. read PC s = word(pc+finish) /\
              (!i. i<count ==> read(memory :> bytes32
                (word_add (word_add sp (word off)) (word(4*i)))) s =
                    mld_polyvec_map mld_poly_ntt x i) /\
              read events s = APPEND delta e /\
              memaccess_inbounds delta
                [word_add sp (word off),zbytes;word_sub sp (word 64),64;
                 word(pc + rodata_mld_zetas),1024]
                [word_add sp (word off),zbytes;word_sub sp (word 64),64])
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE
           [memory :> bytes(word_add sp (word off),zbytes);
            memory :> bytes(word_sub sp (word 64),64)])`,
    let th = ntt in
    X_CHOOSE_THEN (mk_var("ntt",type_of(fst(dest_exists(concl th)))))
      (LABEL_TAC "ntt") th THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
    META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    MLDSA_SPONGE_INIT_TAC [] THEN
    RV32_IMAGE_STEPS_TAC exec (1--4) THEN
    RV32_JALR_STEP_TAC exec (at `word(pc+target):int32`) 5 THEN
    MLDSA_SPONGE_CALL_TAC exec "ntt"
      [`read events s`;at `word_add sp (word off):int32`;`x:num->int32`;
       `pc:num`;`cp:num`;`ms:num`;`rb:num`;`sp:int32`;`read RA s`] 6 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
      [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_VERIFY_INTERNAL_65_Z_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_z_ntt 65 5 0xf6b0 0xf6c4 (layout "mldsa65_polyvecl_ntt") 0x8420
    MLDSA_NATIVE_POLYVECL_NTT_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let MLDSA_VERIFY_INTERNAL_87_Z_NTT  = assuming_proofs (fun () ->
  mldsa_verify_internal_z_ntt 87 7 0x13fbc 0x13fd0 (layout "mldsa87_polyvecl_ntt") 0xec20
    MLDSA_NATIVE_POLYVECL_NTT_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL);;

let mldsa_verify_internal_row_init level entry finish rows vec =
  let at = vsubst (List.map (fun (n,t) -> mk_small_numeral n,t)
    [entry,`entry:num`; finish,`finish:num`; rows,`rows:num`;
     vec,`vec:num`]) in
  let exec = MLDSA_SIGNING_EXEC ("verify_row_init_" ^ string_of_int level)
    (entry,finish) in
  prove
   (at `!pc sp e. ensures riscv
      (\s. aligned_bytes_loaded s (word(pc + load1))
            rv32im_mldsa_multilevel_O2_load1 /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read events s = e)
      (\s. read PC s = word(pc+finish) /\ read S4 s = word 0 /\
           read S5 s = word_add sp (word vec) /\ read S6 s = word rows /\
           read events s = e)
      (MAYCHANGE [PC;A0;S4;S5;S6])`,
    REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

let MLDSA_VERIFY_INTERNAL_65_ROW_INIT  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_init 65 0xf70c 0xf720 6 0x98e0);;

let MLDSA_VERIFY_INTERNAL_87_ROW_INIT  = assuming_proofs (fun () ->
  mldsa_verify_internal_row_init 87 0x14018 0x1402c 8 0x108e0);;
