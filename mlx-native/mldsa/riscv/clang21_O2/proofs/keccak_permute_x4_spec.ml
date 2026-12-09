(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keccak_permute_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

(* Four contiguous 200-byte states. The fourth permutation is a tail
   call, after the wrapper has already restored S0, RA and SP. *)
let mldsa_rv32_permute_x4_events = new_definition
 `mldsa_rv32_permute_x4_events perm (a:int32) pc stackpointer ra =
   let ip = \n. word(pc+n):int32 in
   let sp = word_sub stackpointer (word 16) in
   let scratch = word_sub stackpointer (word 304) in
   let first = APPEND (perm a pc scratch (ip 0x4fc4))
      [EventJump(ip 0x4fc0,ip mldsa_keccakf1600_permute,T); EventStore(word_add sp (word 8),4);
       EventStore(word_add sp (word 12),4)] in
   let second = APPEND (perm (word_add a (word 200)) pc scratch (ip 0x4fd0))
      (CONS (EventJump(ip 0x4fcc,ip mldsa_keccakf1600_permute,T)) first) in
   let third = APPEND (perm (word_add a (word 400)) pc scratch (ip 0x4fdc))
      (CONS (EventJump(ip 0x4fd8,ip mldsa_keccakf1600_permute,T)) second) in
   APPEND (perm (word_add a (word 600)) pc (word_sub stackpointer (word 288)) ra)
     (APPEND [EventJump(ip 0x4ff0,ip mldsa_keccakf1600_permute,T); EventLoad(word_add sp (word 8),4);
              EventLoad(word_add sp (word 12),4)] third)`;;

let MLDSA_NATIVE_KECCAKF1600X4_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL  = assuming_proofs (fun () ->
  let exec = MLDSA_SIGNING_EXEC "mldsa_keccakf1600x4_permute"
    (layout_range "mldsa_keccakf1600x4_permute") in
  let route n = RV32_JALR_STEP_TAC exec `word(pc + mldsa_keccakf1600_permute):int32` n in
  let call i n = MLDSA_SPONGE_CALL_TAC ~simps:[KECCAK_READ_STATE] exec "perm"
    [`read events s`;`read A0 s`;mk_comb(`S:num->1600 word`,mk_small_numeral i);
     `pc:num`;`cp:num`;`ms:num`;`rb:num`;`read SP s`;`read RA s`] n in
  prove
   (`?trace. !e a S pc cp ms rb stackpointer ra.
      aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\
      aligned 16 stackpointer /\ aligned 4 a /\ aligned 4 ra /\
      PAIRWISE nonoverlapping [a,800;word_sub stackpointer (word 304),304;word pc,libmldsa_size]
      ==> ensures riscv
        (\s. ALL (\(p,bs). bytes_loaded s p bs) (rv32im_mldsa_multilevel_O2_image pc cp ms rb) /\
             read PC s = word(pc + mldsa_keccakf1600x4_permute) /\ read RA s = ra /\ read SP s = stackpointer /\ C_ARGUMENTS [a] s /\
             (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s = (S:num->1600 word) i) /\
             read events s = e)
        (\s. read PC s = ra /\
             (!i. i<4 ==> read(memory :> wbytes(word_add a (word(200*i)))) s = keccak_f1600(S i)) /\
             (?e2. read events s = APPEND e2 e /\ e2 = trace a pc stackpointer ra /\
                   memaccess_inbounds e2 [a,800;word_sub stackpointer (word 304),304;word(pc + rodata_mld_KeccakF_RoundConstants),192]
                                         [a,800;word_sub stackpointer (word 304),304]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,800); memory :> bytes(word_sub stackpointer (word 304),304)])`,
    X_CHOOSE_THEN (mk_var("perm",type_of(fst(dest_exists(concl MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL)))))
      (LABEL_TAC "perm") MLDSA_NATIVE_KECCAKF1600_PERMUTE_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
    W(fun (asl,_) -> let f = find (fun v -> name_of v = "perm") (frees(concl(assoc "perm" asl))) in
      EXISTS_TAC(list_mk_icomb "mldsa_rv32_permute_x4_events" [f])) THEN
    MAP_EVERY X_GEN_TAC [`e:(32 address_uarch_event)list`;`a:int32`;`S:num->1600 word`;`pc:num`;`cp:num`;`ms:num`;`rb:num`] THEN
    WORD_FORALL_OFFSET_TAC 304 THEN MAP_EVERY X_GEN_TAC [`sp:int32`;`ra:int32`] THEN
    CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
    REWRITE_TAC[C_ARGUMENTS; KECCAK_READ_STATE; MAYCHANGE_REGS_PERMITTED_BY_ABI;PAIRWISE;ALL;
      NONOVERLAPPING_CLAUSES;WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32 = sp`] THEN
    CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
    STRIP_TAC THEN MLDSA_SPONGE_INIT_TAC [`S0`] THEN
    RV32_IMAGE_STEPS_TAC exec (1--5) THEN route 6 THEN call 0 7 THEN
    RV32_IMAGE_STEPS_TAC exec (8--9) THEN route 10 THEN call 1 11 THEN
    RV32_IMAGE_STEPS_TAC exec (12--13) THEN route 14 THEN call 2 15 THEN
    RV32_IMAGE_STEPS_TAC exec (16--20) THEN route 21 THEN call 3 22 THEN
    RULE_ASSUM_TAC (REWRITE_RULE
      [WORD_RULE `word_sub (word_add sp (word 288)) (word 288):int32 = sp`;
       WORD_RULE `word_sub (word_add sp (word 304)) (word 288):int32 = word_add sp (word 16)`]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[mldsa_rv32_permute_x4_events;LET_DEF;LET_END_DEF;
      MESON[] `(?x. P x /\ x = a /\ Q x) <=> P a /\ Q a`;
      WORD_RULE `word_sub (word_add sp (word 304)) (word 304):int32 = sp`;
      WORD_RULE `word_sub (word_add sp (word 304)) (word 16):int32 = word_add sp (word 288)`;
      WORD_RULE `word_sub (word_add sp (word 304)) (word 288):int32 = word_add sp (word 16)`;
      GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC (DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[APPEND;GSYM APPEND_ASSOC] THEN
    DISCHARGE_MEMACCESS_INBOUNDS_TAC));;
