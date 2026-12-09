(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87_api.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_api.ml";;

needs "mldsa/lib/mldsa_native_fips204_terminates.ml";;

needs "spec/fips204/fips204.ml";;

(* The wrapper reserves 352 bytes before aligning SP down to 32 bytes.
   The public frame includes up to 16 more bytes and the core's entire frame. *)
let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig ph ctx pk h key sg (cl:byte list) (pl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH cl<2 EXP 32 /\ LENGTH pl<2 EXP 32 /\ h<2 EXP 32 /\
    (~(h=0) /\ ~(mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0)
      ==> mld_matrix_terminates 6 5 (num_of_bytelist(list_of_seq key 32)) /\
          mld_poly_challenge_terminates 49 48 (num_of_bytelist(list_of_seq sg 48))) /\
    ALL (nonoverlapping (word_sub sp (word 45616),45616))
        [word pc,libmldsa_size;pk,1952;sig,3309;ph,LENGTH pl;ctx,LENGTH cl;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_pre_hash_internal) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word(LENGTH pl);ctx;word(LENGTH cl);pk;word h] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ph,LENGTH pl)) s = num_of_bytelist pl /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if h=0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0
              then word 0xfffffff7
              else if mldsa_verify65_ok sg key
                (mldsa_verify65_mu (word 0) key [] (mld_domain_separation_prefix h cl pl) 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 45616),45616;pk,1952;sig,3309;ph,LENGTH pl;ctx,LENGTH cl;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;
              word(pc + mldsa65_prepare_domain_separation_prefix_jump_table),52;word(pc + data_rel_ro__Lswitch_table_mldsa65_prepare_domain_separation_prefix),48;word(pc + rodata_mld_get_hash_oid65_oid_map),192]
             [word_sub sp (word 45616),45616])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 45616),45616)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig ph ctx pk h key sg (cl:byte list) (pl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH cl<2 EXP 32 /\ LENGTH pl<2 EXP 32 /\ h<2 EXP 32 /\
    (~(h=0) /\ ~(mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0)
      ==> mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
          mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64))) /\
    ALL (nonoverlapping (word_sub sp (word 74544),74544))
        [word pc,libmldsa_size;pk,2592;sig,4627;ph,LENGTH pl;ctx,LENGTH cl;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_pre_hash_internal) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word(LENGTH pl);ctx;word(LENGTH cl);pk;word h] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ph,LENGTH pl)) s = num_of_bytelist pl /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if h=0 \/ mld_domain_separation_prefix_length h (LENGTH cl) (LENGTH pl)=0
              then word 0xfffffff7
              else if mldsa_verify87_ok sg key
                (mldsa_verify87_mu (word 0) key [] (mld_domain_separation_prefix h cl pl) 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 74544),74544;pk,2592;sig,4627;ph,LENGTH pl;ctx,LENGTH cl;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4;
              word(pc + mldsa87_prepare_domain_separation_prefix_jump_table),52;word(pc + data_rel_ro__Lswitch_table_mldsa87_prepare_domain_separation_prefix),48;word(pc + rodata_mld_get_hash_oid87_oid_map),192]
             [word_sub sp (word 74544),74544])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 74544),74544)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig ph ctx pk h key sg (cl:byte list) (pl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH cl<2 EXP 32 /\ LENGTH pl<2 EXP 32 /\ h<2 EXP 32 /\
    ALL (nonoverlapping (word_sub sp (word 45616),45616))
        [word pc,libmldsa_size;pk,1952;sig,3309;ph,LENGTH pl;ctx,LENGTH cl;ea,el]
    ==>
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_pre_hash_internal) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word(LENGTH pl);ctx;word(LENGTH cl);pk;word h] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ph,LENGTH pl)) s = num_of_bytelist pl /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if ~mld_prehash_valid h (LENGTH pl)
              then word_zx MLD_ERR_INVALID_ARG
              else word_zx (mld_verify_status
                (hash_mldsa_verify mldsa65 (list_of_seq key 1952)
                  (mld_prehash_oid h) pl (list_of_seq sg 3309) cl))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 45616),45616)])`;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_PRE_HASH_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc (sp:int32) ra sig ph ctx pk h key sg (cl:byte list) (pl:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    aligned 4 ra /\ aligned 4 mc /\ aligned 4 mf /\
    LENGTH cl<2 EXP 32 /\ LENGTH pl<2 EXP 32 /\ h<2 EXP 32 /\
    ALL (nonoverlapping (word_sub sp (word 74544),74544))
        [word pc,libmldsa_size;pk,2592;sig,4627;ph,LENGTH pl;ctx,LENGTH cl;ea,el]
    ==>
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b)
               (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_pre_hash_internal) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [sig;ph;word(LENGTH pl);ctx;word(LENGTH cl);pk;word h] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(ctx,LENGTH cl)) s = num_of_bytelist cl /\
           read(memory :> bytes(ph,LENGTH pl)) s = num_of_bytelist pl /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = sp /\
           C_RETURN s =
             (if ~mld_prehash_valid h (LENGTH pl)
              then word_zx MLD_ERR_INVALID_ARG
              else word_zx (mld_verify_status
                (hash_mldsa_verify mldsa87 (list_of_seq key 2592)
                  (mld_prehash_oid h) pl (list_of_seq sg 4627) cl))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub sp (word 74544),74544)])`;;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_65_dispatch_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_pre_hash_internal_87_dispatch_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_65_87.ml";;

let mldsa_verify_prehash_wide_tac exec dispatch_full core_full return_full
    core_frame resume termination =
  let norm = [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0; GSYM APPEND_ASSOC; APPEND] in
  let offset p q =
    BITBLAST_RULE(vsubst [mk_small_numeral p,`p:num`;mk_small_numeral q,`q:num`;
      mk_small_numeral(p-q),`d:num`]
      `word_sub (word_add bottom (word p)) (word q):int32 = word_add bottom (word d)`) in
  let frame = core_frame + 368 in
  let base_offset = frame - 352 in
  let stack_addr n =
    vsubst [mk_small_numeral n,`n:num`] `word_add bottom (word n):int32` in
  let stack = stack_addr frame in
  let base = stack_addr base_offset in
  let low = stack_addr core_frame in
  let resume = mldsa_verify_prehash_pc resume in
  let stack_cases = prove
   (mk_forall(`bottom:int32`,vsubst [base,`base:int32`;low,`low:int32`]
       `aligned 16 (bottom:int32) ==>
         word_and (base:int32) (word 4294967264) = low \/
         word_and (base:int32) (word 4294967264) = base`),
    GEN_TAC THEN REWRITE_TAC[aligned; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[DIVIDES_MOD] THEN
    MP_TAC(ISPECL [`bottom:int32`;`4`] (CONJUNCT1 WORD_AND_MASK_WORD)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(BITBLAST_RULE(vsubst [base,`base:int32`;low,`low:int32`]
      `word_and bottom (word 15):int32=word 0 ==>
       word_and (base:int32) (word 4294967264) = low \/
       word_and (base:int32) (word 4294967264) = base`)) THEN MESON_TAC[]) in
  let imports = [`ea:int32`;`el:num`;`ev:num`] in
  let contracts = ASSUME `memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev` in
  let pre = `mld_domain_separation_prefix h cl pl` in
  let n = `mld_domain_separation_prefix_length h (LENGTH(cl:byte list)) (LENGTH(pl:byte list))` in
  let invalid = vsubst[n,`n:num`] `h=0 \/ n=0` in
  let pick name extra th =
    MP_TAC th THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC([PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;LENGTH] @ extra) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC) ORELSE
       (ASM_ARITH_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      DISCH_THEN(X_CHOOSE_THEN (mk_var(name,`:(32 address_uarch_event)list`)) (LABEL_TAC name))] in
  let run off valid =
    let buf = stack_addr off in
    let offsets = [offset frame 352; offset frame frame; offset off core_frame;
                   offset off 32] @ map (offset frame) [4;8;12;16;20] in
    let extra = offsets @ norm in
    let normalize = CONV_RULE NUM_REDUCE_CONV o REWRITE_RULE extra in
    pick "dispatch" extra (normalize(SPECL
      [`sig:int32`;`ph:int32`;`LENGTH(pl:byte list)`;`ctx:int32`;`LENGTH(cl:byte list)`;
       `pk:int32`;`h:num`;`pc:num`;stack;`ra:int32`;buf]
      (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ imports)
        dispatch_full) contracts))) THEN
    (if valid then
       SUBGOAL_THEN (mk_eq(mk_comb(`LENGTH:byte list->num`,pre),n)) ASSUME_TAC THENL
       [MATCH_MP_TAC LENGTH_MLD_DOMAIN_SEPARATION_PREFIX THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
       SUBGOAL_THEN (vsubst[n,`n:num`] `n<=332`) ASSUME_TAC THENL
       [MATCH_ACCEPT_TAC (SPECL [`h:num`;`LENGTH(cl:byte list)`;`LENGTH(pl:byte list)`]
          MLDSA_VERIFY_PREFIX_LENGTH_BOUND);ALL_TAC] THEN
       pick "core" extra (normalize(SPECL
         [`pc:num`;buf;resume;`pk:int32`;`sig:int32`;buf;`word 0:int32`;
          `word 0:int32`;`key:num->byte`;`sg:num->byte`;`[]:byte list`;pre;`0`;`mr:int32`]
         (MATCH_MP (SPECL ([`mc:int32`;`mf:int32`] @ imports)
           core_full) contracts))) THEN
       pick "return" extra (normalize(SPECL [`pc:num`;base;buf;`ra:int32`]
         (MATCH_MP (SPECL (`mf:int32`::imports)
           return_full)
           (CONJUNCT2 contracts))))
     else ALL_TAC) THEN
    (if valid then EXISTS_TAC `APPEND (return:(32 address_uarch_event)list) (APPEND core dispatch)` else EXISTS_TAC `dispatch:(32 address_uarch_event)list`) THEN
    GEN_TAC THEN
    ASM_REWRITE_TAC[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    let regs = [`S0`;`S1`;`S2`;`S3`] in
    let saved = map (fun r -> mk_var(name_of r ^ "_init",`:int32`)) regs in
    MAP_EVERY (fun r -> ENSURES_PRESERVED_TAC (name_of r ^ "_init") r) regs THEN
    let tidy = C_ARGUMENTS::C_RETURN::MAYCHANGE_REGS_PERMITTED_BY_ABI::
      LET_DEF::LET_END_DEF::GSYM MLDSA_VERIFY_PREHASH_INVALID::extra in
    let use_dispatch =
      REMOVE_THEN "dispatch" (MP_TAC o SPECL
        ([`e:(32 address_uarch_event)list`;`cl:byte list`;`pl:byte list`;`val(mr:int32)`] @ saved)) THEN
      ASM_REWRITE_TAC tidy in
    if not valid then
      use_dispatch THEN MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN BETA_TAC THEN
      CONJ_TAC THENL
       [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        CONJ_TAC THENL
         [SUBSUMED_MAYCHANGE_TAC;
          REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
            (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
          ASM_REWRITE_TAC[] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC]]
    else
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
      `aligned_bytes_loaded s0 (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1`
      ASSUME_TAC THENL
      [MATCH_MP_TAC (SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;
         `val(mf:int32)`;`val(mr:int32)`] MLDSA_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN
       ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS THEN
    use_dispatch THEN RISCV_BIGSTEP_TAC exec "s1" THEN
    let image i =
      SUBGOAL_THEN (vsubst[mk_var("s" ^ string_of_int i,`:riscvstate`),`s:riscvstate`]
        `ALL (\(a,b). bytes_loaded s a b)
            (rv32im_mldsa_multilevel_O2_image pc (val(mc:int32)) (val(mf:int32)) (val(mr:int32)))`)
       ASSUME_TAC THENL
        [GEN_REWRITE_TAC I [MLDSA_NATIVE_CLANG21_O2_IMAGE_READS] THEN ASM_REWRITE_TAC[];ALL_TAC] in
    image 1 THEN
    REMOVE_THEN "core" (MP_TAC o SPEC `read events (s1:riscvstate)`) THEN
    ASM_REWRITE_TAC(READ_MEMORY_BYTES_TRIVIAL::LENGTH::CONJUNCT1 num_of_bytelist::tidy) THEN
    RISCV_BIGSTEP_TAC exec "s2" THEN image 2 THEN
    REMOVE_THEN "return" (MP_TAC o SPECL
      ([`read events (s2:riscvstate)`;`C_RETURN(s2:riscvstate)`] @ saved @
        [`val(mc:int32)`;`val(mr:int32)`])) THEN
    ASM_REWRITE_TAC tidy THEN RISCV_BIGSTEP_TAC exec "s3" THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC tidy THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MLDSA_SIGNING_TRACE_TAC THEN NO_TAC) THEN
    REWRITE_TAC[MEMACCESS_INBOUNDS_APPEND] THEN REPEAT CONJ_TAC THEN
    (DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC ORELSE
     (FIRST_ASSUM(ASSUME_TAC o MLDSA_SIGNING_TRIM_EMPTY_READS) THEN
      DISCHARGE_MEMACCESS_INBOUNDS_USING_ASM_TAC)) in
  let split off = ASM_CASES_TAC invalid THENL
    [run off false;
     SUBGOAL_THEN termination
       STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];run off true]] in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `pc:num` THEN
  WORD_FORALL_OFFSET_TAC frame THEN X_GEN_TAC `bottom:int32` THEN REPEAT GEN_TAC THEN
  REWRITE_TAC([ALL;NONOVERLAPPING_CLAUSES;offset frame frame] @ norm) THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned 16 (bottom:int32)` ASSUME_TAC THENL
   [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `bottom:int32` stack_cases) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL map split [core_frame;base_offset];;

