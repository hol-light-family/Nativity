(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_seed_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_512_spec.ml";;

let RV32_KEYPAIR_SEED_VALUE_STMT =
 `!a s:riscvstate. val(read(memory :> bytes256 a) s) = read(memory :> bytes(a,32)) s`;;

let RV32_KEYPAIR_SEED_VALUE = assume_spec RV32_KEYPAIR_SEED_VALUE_STMT;;

let RV32_KEYPAIR_HASH_INPUT_STMT =
 `!a (d:byte list) k s:riscvstate. LENGTH d = 32 /\
    val(read(memory :> bytes256 a) s) = num_of_bytelist d /\
    read(memory :> bytes8(word_add a (word 32))) s = word k
    ==> read(memory :> bytes(a,33)) s = num_of_bytelist(APPEND d [word k])`;;

let RV32_KEYPAIR_HASH_INPUT = assume_spec RV32_KEYPAIR_HASH_INPUT_STMT;;

let RV32_KEYPAIR_G_BYTES_STMT =
 `!a c s:riscvstate.
        read (memory :> bytes(a,64)) s = num_of_bytelist(sha3_512 c)
        ==> read (memory :> bytes(a,32)) s =
            num_of_bytelist(FST(mlkem_g c)) /\
            read (memory :> bytes(word_add a (word 32),32)) s =
            num_of_bytelist(SND(mlkem_g c))`;;

let RV32_KEYPAIR_G_BYTES = assume_spec RV32_KEYPAIR_G_BYTES_STMT;;

(* Compose the byte-copy block with the SHA3-512 FULL interface. Both
   seed halves are returned as bytes, and only public addresses index the
   combined trace. The scratch regions come from the two machine contracts. *)

needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

let RV32_INDCPA_HASH_RULE ?(functional=false) k setup =
  let st,p = dest_abs(rand(rator(snd(dest_imp(snd(strip_forall(concl setup))))))) in
  let post = conjuncts(rhs(concl(BETA_RULE(REFL p)))) in
  let reg c = is_eq c && exists (fun r -> lhs c = list_mk_icomb "read" [r;st])
                         [`S3`;`S4`;`S5`;`S6`;`S7`;`S8`] in
  let live = mk_abs(st,list_mk_conj(filter reg post)) in
  let es = lhand(rhs(find (fun c -> is_eq c &&
                   lhs c = list_mk_icomb "read" [`events`;st]) post)) in
  let ret = rhs(el 1 post) in
  let args = dest_list(lhand(el 2 post)) in
  let out = hd args and dst = el 1 args in
  let first = rhs(el 1 (conjuncts(body(rand(rator(rator
               (snd(dest_imp(snd(strip_forall(concl setup))))))))))) in
  let at = vsubst[out,`out:int32`;dst,`dst:int32`;first,`first:int32`;ret,`ret:int32`;
                  live,`LIVE:riscvstate->bool`;es,`prefix:(32 address_uarch_event)list`;
                  mk_small_numeral k,`k:num`] in
  let template =
   `!mf ea el ev. memset_full_contract mf ea el ev ==>
     ?trace. !e sp coins (d:byte list) pc mc mr.
       aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
       aligned 16 sp /\ aligned 4 mf /\ LENGTH d = 32 /\
       PAIRWISE nonoverlapping [out,64; dst,33; word_sub sp (word 544),544] /\
       ALLPAIRS nonoverlapping [out,64; dst,33; word_sub sp (word 544),544] [word pc,libmlkem_size; ea,el]
       ==> ensures riscv
         (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
              read PC s = first /\ read SP s = sp /\ read A2 s = coins /\
              read (memory :> bytes(coins,32)) s = num_of_bytelist d /\
              read (memory :> bytes(ea,el)) s = ev /\ read events s = e)
         (\s. read PC s = ret /\ LIVE s /\
              read (memory :> bytes(out,32)) s = num_of_bytelist(FST(mlkem_g(APPEND d [word k]))) /\
              read (memory :> bytes(word_add out (word 32),32)) s =
                    num_of_bytelist(SND(mlkem_g(APPEND d [word k]))) /\
              (?e2. read events s = APPEND e2 e /\ e2 = trace sp coins pc /\
                    memaccess_inbounds e2
                      [coins,32; dst,33; out,64; word_sub sp (word 544),544; ea,el;
                       word(pc+got_memset),4; word(pc+rodata_mlk_KeccakF_RoundConstants),192]
                      [dst,33; out,64; word_sub sp (word 544),544]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3; S4; S5; S6; S7; S8] ,,
          MAYCHANGE [memory :> bytes(dst,33); memory :> bytes(out,64);
                     memory :> bytes(word_sub sp (word 544),544)])` in
  let outer,b = strip_forall template in
  let ext,body = dest_imp b in
  let f,inner = dest_exists body in
  let inner_vars,contract = strip_forall inner in
  let claim = list_mk_forall(outer,mk_imp(ext,mk_exists(f,list_mk_forall(inner_vars,at contract)))) in
  let trace = list_mk_abs([`sp:int32`;`coins:int32`;`pc:num`],at
    `APPEND (he (dst:int32) (out:int32) 33 (pc:num) (word_sub sp (word 544):int32) (ret:int32))
            (prefix:(32 address_uarch_event)list)`) in
  let exec = MLKEM_RANDOM_WRAPPER_EXEC ("mlkem"^string_of_int(k*256)^"_indcpa_keypair_derand") in
  prove(rv32_keypair_block_stmt functional claim,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let spec = if functional then MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT else MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL in
      let hash = MATCH_MP (SPEC_ALL spec) th in
      if functional then LABEL_TAC "hash" hash else X_CHOOSE_THEN(mk_var("he",type_of(fst(dest_exists(concl hash))))) (LABEL_TAC "hash") hash) THEN
    (if functional then ALL_TAC else EXISTS_TAC trace) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`s0:riscvstate`;`pc:num`;`mc:num`;`val(mf:int32)`;`mr:num`]
                        MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_SIMP_TAC[RISCV_PAGE_ALIGNED_PC]; ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    ABBREV_TAC `m = read(memory :> bytes256 coins) s0` THEN
    SUBGOAL_THEN `val(m:int256) = num_of_bytelist d` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[RV32_KEYPAIR_SEED_VALUE]; ALL_TAC] THEN
    LABEL_TAC "setup" setup THEN RV32_RANDOM_CALL_TAC exec "setup"
      [`read events s`; `sp:int32`; `coins:int32`; `m:int256`; `pc:num`] 1 THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS `s1:riscvstate` THEN
    SUBGOAL_THEN (at `read(memory :> bytes(dst,33)) s1 = num_of_bytelist(APPEND d [word k])`)
      ASSUME_TAC THENL
     [MATCH_MP_TAC RV32_KEYPAIR_HASH_INPUT THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (at `LENGTH(APPEND d [word k:byte]) = 33`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    RV32_RANDOM_CALL_TAC exec "hash" ((if functional then [] else [`read events s`]) @ [out;dst;at `APPEND d [word k]:byte list`;
       `pc:num`;`mc:num`;`mr:num`;`sp:int32`;`read RA s`]) 2 THEN
    FIRST_ASSUM (MAP_EVERY ASSUME_TAC o CONJUNCTS o MATCH_MP RV32_KEYPAIR_G_BYTES) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let v,b = dest_exists w in EXISTS_TAC(rhs(el 1 (conjuncts b)))) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC);;

let MLKEM512_INDCPA_KEYPAIR_HASH_FULL = assuming_proofs (fun () -> RV32_INDCPA_HASH_RULE 2 MLKEM512_INDCPA_KEYPAIR_SHA3_512_CALL);;
let MLKEM768_INDCPA_KEYPAIR_HASH_FULL = assuming_proofs (fun () -> RV32_INDCPA_HASH_RULE 3 MLKEM768_INDCPA_KEYPAIR_SHA3_512_CALL);;
let MLKEM1024_INDCPA_KEYPAIR_HASH_FULL = assuming_proofs (fun () -> RV32_INDCPA_HASH_RULE 4 MLKEM1024_INDCPA_KEYPAIR_SHA3_512_CALL);;
