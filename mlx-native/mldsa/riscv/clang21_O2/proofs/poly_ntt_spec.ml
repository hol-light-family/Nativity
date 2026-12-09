(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/relative.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_image.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_poly.ml";;

let mldsa_rv32_transform at lanes scratch transform =
  vsubst [mk_small_numeral (256*lanes),`nwords:num`;mk_small_numeral (1024*lanes),`nbytes:num`;
          mk_small_numeral scratch,`frame:num`;mk_small_numeral at,`entry:num`;transform,`transform:(num->int32)->num->int32`];;

let mldsa_rv32_transform_correct ?(lanes=1) ?(scratch=48) at transform = mldsa_rv32_transform at lanes scratch transform
 `!a (x:num->int32) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 a /\
    PAIRWISE nonoverlapping [(a,nbytes); (word_sub stackpointer (word frame),frame); (word pc,libmldsa_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < nwords ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i))
        (\s. read PC s = returnaddress /\
             (!i. i < nwords ==> read(memory :> bytes32(word_add a (word(4*i)))) s = transform x i))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,nbytes); memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let mldsa_rv32_transform_full ?(lanes=1) ?(scratch=48) at transform = mldsa_rv32_transform at lanes scratch transform
 `?f_events. !e a (x:num->int32) pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 a /\
    PAIRWISE nonoverlapping [(a,nbytes); (word_sub stackpointer (word frame),frame); (word pc,libmldsa_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\
             (!i. i < nwords ==> read(memory :> bytes32(word_add a (word(4*i)))) s = x i) /\ read events s = e)
        (\s. read PC s = returnaddress /\
             (!i. i < nwords ==> read(memory :> bytes32(word_add a (word(4*i)))) s = transform x i) /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word frame)) returnaddress /\
                   memaccess_inbounds e2 [a,nbytes; word(pc + rodata_mld_zetas),1024; word_sub stackpointer (word frame),frame]
                                         [a,nbytes; word_sub stackpointer (word frame),frame]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,nbytes); memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let mldsa_rv32_transform_safe ?(lanes=1) ?(scratch=48) at transform = mldsa_rv32_transform at lanes scratch transform
 `?f_events. !e a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 4 a /\
    PAIRWISE nonoverlapping [(a,nbytes); (word_sub stackpointer (word frame),frame); (word pc,libmldsa_size)]
    ==> ensures riscv
        (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
               (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
             read PC s = word(pc+entry) /\ read SP s = stackpointer /\ read RA s = returnaddress /\
             C_ARGUMENTS [a] s /\ read events s = e)
        (\s. read PC s = returnaddress /\
             (?e2. read events s = APPEND e2 e /\ e2 = f_events a pc (word_sub stackpointer (word frame)) returnaddress /\
                   memaccess_inbounds e2 [a,nbytes; word(pc + rodata_mld_zetas),1024; word_sub stackpointer (word frame),frame]
                                         [a,nbytes; word_sub stackpointer (word frame),frame]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(a,nbytes); memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  mldsa_rv32_transform_correct (layout "mldsa_poly_ntt") `mld_poly_ntt`;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT = mldsa_rv32_transform_full
  (layout "mldsa_poly_ntt") `mld_poly_ntt`;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT = mldsa_rv32_transform_safe
  (layout "mldsa_poly_ntt") `mld_poly_ntt`;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

needs "mldsa/riscv/clang21_O2/proofs/ntt_layer_spec.ml";;

needs "lib/riscv/full.ml";;

needs "lib/riscv/event_bounds.ml";;

let RV32_MLD_NTT_BLOCK_BOUNDS_STMT =
 `!a zt pc start len k.
      start + 2*len <= 256 /\ k < 256 ==>
      memaccess_inbounds (rv32_mld_ntt_block_events a zt pc start len k) [a,1024; zt,1024] [a,1024]`;;

let RV32_MLD_NTT_BLOCK_BOUNDS = assume_spec RV32_MLD_NTT_BLOCK_BOUNDS_STMT;;

let RV32_MLD_NTT_LAYER_BOUNDS  = assuming_proofs (fun () ->
  map (fun stage ->
  let at = mld_ntt_layer_terms stage in
  prove (at `!a zt pc. memaccess_inbounds (rv32_mld_ntt_layer_events a zt pc width count)
                          [a,1024; zt,1024] [a,1024]`,
    REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mld_ntt_layer_events] THEN
    MATCH_MP_TAC RV32_ENUMERATEL_INBOUNDS THEN X_GEN_TAC `b:num` THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RV32_MLD_NTT_BLOCK_BOUNDS THEN ASM_ARITH_TAC)) (0--7));;

let rv32_mld_ntt_trace =
  let pass stage =
    let at = mld_ntt_layer_terms stage in
    let jump = if stage=7 then `EventJump(word(pc+0x6fa0),word(pc+0x6fa4):int32,F)`
               else `EventJump(word(pc+0x6fa0),word(pc+0x6f10):int32,T)` in
    list_mk_icomb "CONS" [jump; at `rv32_mld_ntt_layer_events a (word(pc + rodata_mld_zetas)) pc width count`] in
  let exit = `[EventJump(word(pc+0x6fcc),ra:int32,T);
               EventLoad(word_add sp (word 12):int32,4); EventLoad(word_add sp (word 16),4);
               EventLoad(word_add sp (word 20),4); EventLoad(word_add sp (word 24),4);
               EventLoad(word_add sp (word 28),4); EventLoad(word_add sp (word 32),4);
               EventLoad(word_add sp (word 36),4); EventLoad(word_add sp (word 40),4); EventLoad(word_add sp (word 44),4)]` in
  let enter = `[EventStore(word_add sp (word 12):int32,4); EventStore(word_add sp (word 16),4);
               EventStore(word_add sp (word 20),4); EventStore(word_add sp (word 24),4);
               EventStore(word_add sp (word 28),4); EventStore(word_add sp (word 32),4);
               EventStore(word_add sp (word 36),4); EventStore(word_add sp (word 40),4); EventStore(word_add sp (word 44),4)]` in
  let parts = mk_list(exit::rev(map pass (0--7))@[enter],type_of exit) in
  list_mk_abs([`a:int32`;`pc:num`;`sp:int32`;`ra:int32`],
    vsubst [parts,`parts:((32 address_uarch_event)list)list`]
           `ITLIST APPEND parts []:(32 address_uarch_event)list`);;

let RV32_MLD_NTT_PASS_TAC stage =
  let at = mld_ntt_layer_terms stage and n = 20 + 11 * stage in
  let state = mk_var("s" ^ string_of_int(n+8),`:riscvstate`) in
  let current = vsubst [state,`s:riscvstate`] `read events s` in
  let transform = REWRITE_RULE[NUM_REDUCE_CONV (at `2 EXP stage`)]
     (SPEC (mk_small_numeral stage) (GEN `l:num` (CONJUNCT2 mld_ntt_layers))) in
  let next = REWRITE_RULE[CONJUNCT1 mld_ntt_layers] (CONV_RULE (ONCE_DEPTH_CONV NUM_SUC_CONV) transform) in
  RV32_IMAGE_STEPS_TAC RV32_MLDSA_NTT_EXEC ((n+1)--(n+8)) THEN
  MP_TAC(SPECL [current; `a:int32`; `word(pc + rodata_mld_zetas):int32`; `pc:num`;
                at `mld_ntt_layers stage (x:num->int32)`] (el stage RV32_MLD_NTT_LAYERS)) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC[WORD_ADD] THEN REPEAT CONJ_TAC THEN
   ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); ALL_TAC] THEN
  ASM_REWRITE_TAC[CONJUNCT1 mld_ntt_layers] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  RISCV_BIGSTEP_TAC RV32_MLDSA_NTT_EXEC ("s" ^ string_of_int(n+9)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM next]) THEN
  RV32_IMAGE_STEPS_TAC RV32_MLDSA_NTT_EXEC ((n+10)--(n+11));;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE = assume_spec MLDSA_NATIVE_POLY_NTT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
