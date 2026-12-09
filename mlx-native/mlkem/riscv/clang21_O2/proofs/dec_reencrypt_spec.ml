(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "lib/riscv/relative.ml";;
needs "mlkem/lib/mlkem_native_kem.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_hash_gate_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/dec_slices.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_stmt.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_safe_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/sha3_512_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_dec_k4_spec.ml";;

let dec_reencrypt_terms k =
  let gate = dec_gate_terms k in
  let first = el(k-2) [0x9c18;0xcf64;0x495c] and loop = el(k-2) [0x9d10;0xd05c;0x4a54] in
  let depth = el(k-2) [11648;16832;22400] and ctbytes = el(k-2) [768;1088;1568] in
  let key = ctbytes+(if k=2 then 32 else 64) and family = "mlkem" ^ string_of_int (256*k) in
  let bounds = ["depth",depth;"k",k;"ctlen",ctbytes;"pkelen",k*384;"ddepth",1280*k+1152;
     "keyoff",key;"coinsoff",key+32;"msgoff",key+64;"hashoff",key+96;
     "dcall",first;"dret",first+4;"dpass",first+8;"ccall",first+24;"cret",first+28;
     "gcall",first+44;"gret",first+48;"ecall",first+76;"eret",first+80;
     "ctstart",loop-12;"ctloop",loop;"ctback",loop+28;"cttail",loop+32;"finish",loop+48;
     "dec",layout(family ^ "_indcpa_dec");"enc",layout(family ^ "_indcpa_enc")] in
  fun t -> gate(vsubst((parse_term family,`params:num#num#num#num#num`)::
               map(fun (s,n) -> mk_small_numeral n,mk_var(s,`:num`)) bounds) t);;

let dec_reencrypt_stmt at = at
 `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
   ?f. !e ct sk dk ek h c pc mr sp.
    let buf = word_add sp (word boff) and key = word_add sp (word keyoff)
    and msg = word_add sp (word msgoff) and tmp = word_sub sp (word depth) in
    aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
    aligned 32 sp /\ aligned 4 mf /\ aligned 4 mc /\
    LENGTH dk = pkelen /\ LENGTH ek = eklen /\ LENGTH h = 32 /\ LENGTH c = ctlen /\
    ((k=3 \/ k=4) ==> nonoverlapping (word 0,1) (tmp,depth)) /\
    (!i j. i<k /\ j<k ==> mlkem_samplentt_terminates (APPEND (mlkem_slice pkelen 32 ek) [word j;word i])) /\
    nonoverlapping (sk,sklen) (word pc,libmlkem_size) /\ nonoverlapping (ct,ctlen) (word pc,libmlkem_size) /\
    ALLPAIRS nonoverlapping [tmp,depth;buf,ctlen;key,64;msg,64] [sk,sklen;ct,ctlen;word pc,libmlkem_size;ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+valid) /\ read SP s = sp /\ read S2 s = ct /\ read skreg s = sk /\
           read hreg s = word_add sk (word hoff) /\ read ekreg s = word_add sk (word ekoff) /\
           read(memory :> bytes(sk,pkelen)) s = num_of_bytelist dk /\
           read(memory :> bytes(word_add sk (word ekoff),eklen)) s = num_of_bytelist ek /\
           read(memory :> bytes(word_add sk (word hoff),32)) s = num_of_bytelist h /\
           read(memory :> bytes(ct,ctlen)) s = num_of_bytelist c /\ read(memory :> bytes(ea,el)) s = ev /\
           read events s = e)
      (\s. let m = kpke_decrypt params dk c in let g = sha3_512(APPEND m h) in
           let c' = kpke_encrypt params ek m (mlkem_slice 32 32 g) in
           read PC s = word(pc+finish) /\ read hreg s = word_add sp (word coinsoff) /\
           word_xor (read A1 s) (read A0 s) = (if c'=c then word 0 else word 65535) /\
           read(memory :> bytes(key,32)) s = num_of_bytelist(mlkem_slice 0 32 g) /\
           (?e2. read events s = APPEND e2 e /\ e2 = f ct sk (mlkem_slice pkelen 32 ek) pc sp /\
             memaccess_inbounds e2 [sk,sklen;ct,ctlen;tmp,depth;buf,ctlen;key,64;msg,64;
               word(pc+got_memcpy),4;word(pc+got_memset),4;word(pc+rodata_mlk_zetas),256;
               word(pc+rodata_mlk_KeccakF_RoundConstants),192;ea,el] [tmp,depth;buf,ctlen;key,64;msg,64]))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [hreg;S7] ,,
       MAYCHANGE [memory :> bytes(tmp,depth);memory :> bytes(buf,ctlen);memory :> bytes(key,64);memory :> bytes(msg,64)])`;;

let dec_reencrypt_trace at = at
 `\(ct:int32) (sk:int32) (rho:byte list) pc (sp:int32).
    let buf = word_add sp (word boff) and key = word_add sp (word keyoff)
    and msg = word_add sp (word msgoff) and pk = word_add sk (word ekoff) in
    ITLIST APPEND
      [ENUMERATEL ctlen (checkpk_compare_events ct buf (pc+ctloop) (pc+ctback) (pc+cttail) ctlen);
       [EventJump(word(pc+eret),word(pc+ctstart),T)];
       encrypt buf msg pk (word_add sp (word coinsoff)) rho pc sp (word(pc+eret):int32);
       [EventJump(word(pc+ecall),word(pc+enc),T)];
       hash msg key 64 pc (word_sub sp (word 544)) (word(pc+gret):int32);
       [EventJump(word(pc+gcall),word(pc+mlkem_sha3_512),T)];
       copy pc (word_add sp (word hashoff)) (word_add sk (word hoff)) (word 32:int32) (word(pc+cret):int32);
       [EventJump(word(pc+ccall),word(pc+plt_memcpy),T);
        EventJump(word(pc+dret),word(pc+dpass),F)];
       decrypt msg ct sk pc sp (word(pc+dret):int32);
       [EventJump(word(pc+dcall),word(pc+dec),T)]] []`;;

let dec_reencrypt_safe_stmt k =
  dec_safe_stmt (dec_reencrypt_stmt(dec_reencrypt_terms k)) [] (fun post ->
    let mask = lhs(el 2 post) in
    [hd post;el 1 post;mk_exists(`keep:bool`,mk_eq(mask,`if keep then word 65535 else word 0:int32`));last post]);;

let RV32_DEC_MASK_EXISTS_STMT =
 `!b. ?keep. (if b then word 0 else word 65535):int32 = if keep then word 65535 else word 0`;;

let RV32_DEC_MASK_EXISTS = assume_spec RV32_DEC_MASK_EXISTS_STMT;;

let DEC_REENCRYPT_RULE ?seed_copies mode k =
  let trace = mode <> Dec_functional and functional = mode <> Dec_safety in
  let at = dec_reencrypt_terms k and exec = rv32_dec_exec k in
  let param = el(k-2) [mlkem512;mlkem768;mlkem1024] in
  let rank ts = el(k-2) ts in
  let state i = mk_var("s" ^ string_of_int i,`:riscvstate`) in
  let depth = dest_small_numeral(at `depth:num`) in
  let base = at `word_add base (word depth):int32` in
  let local t = vsubst[base,`sp:int32`] (at t) in
  let libs = [`mf:int32`;`mc:int32`;`ea:int32`;`el:num`;`ev:num`] in
  let m = at `kpke_decrypt params dk c` in
  let gh = vsubst[m,`m:byte list`] `sha3_512(APPEND m h)` in
  let coeff off = vsubst[gh,`g:byte list`;mk_small_numeral off,`n:num`] `mlkem_slice n 32 g` in
  let candidate = at(vsubst[m,`m:byte list`;coeff 32,`r:byte list`] `kpke_encrypt params ek m r`) in
  let len_m = prove(at `!dk c. LENGTH(kpke_decrypt params dk c)=32`,REWRITE_TAC[param;KPKE_DECRYPT_LENGTH]) in
  let len_c = prove(at `!ek m r. LENGTH(kpke_encrypt params ek m r)=ctlen`,
                    REWRITE_TAC[param;KPKE_ENCRYPT_LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  let dec = rank [MLKEM_NATIVE_INDCPA_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    MLKEM_NATIVE_INDCPA_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL; MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL]
  and enc = rank [MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL;
    MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL; MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL] in
  let choose name args full correct safe lib = match mode with
    | Dec_functional -> LABEL_TAC name (MATCH_MP(SPECL args correct) lib)
    | Dec_safety -> CHECKPK_CHOOSE_TAC name (MATCH_MP(SPECL args safe) lib)
    | Dec_joint -> CHECKPK_CHOOSE_TAC name (MATCH_MP(SPECL args full) lib) in
  let dec_correct = rank [MLKEM_NATIVE_INDCPA_DEC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;
    MLKEM_NATIVE_INDCPA_DEC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;
    MLKEM_NATIVE_INDCPA_DEC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT] in
  let enc_correct = rank [MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;
    MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT;
    MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT] in
  let enc_safe = rank [MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
    MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_AT_SEED_COPIES;
    MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE] in
  let nums = [WORD_REDUCE_CONV `val(word 32:int32)`;LENGTH_MLKEM_SLICE;LENGTH_APPEND;len_m;WORD_ADD_0;ARITH_RULE `32+32=64`] in
  let deeper d = WORD_RULE(vsubst [mk_small_numeral depth,`depth:num`;mk_small_numeral d,`d:num`;
           mk_small_numeral(depth-d),`n:num`] `word_sub (word_add base (word depth)) (word d):int32 = word_add base (word n)`) in
  let stack = [deeper depth;deeper 544;deeper (1280*k+1152);WORD_ADD_0] in
  let call label i target previous data =
    let target = at target and subst = vsubst[state i,`s:riscvstate`] in
    RV32_IMAGE_STEPS_TAC exec (previous--(i-1)) THEN RV32_JALR_STEP_TAC exec target i THEN
    RISCV_RESTORE_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS (state i) THEN
    USE_THEN label (MP_TAC o REWRITE_RULE[LET_DEF;LET_END_DEF] o SPECL (map subst (if trace then `read events s`::data else data))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC(nums @ stack @ [ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES]) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);
      ALL_TAC] THEN
    ASM_REWRITE_TAC(nums @ stack @ [C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(i+1)) in
  let i = if k=2 then 5 else 4 in
  let j = i+7 and h = i+13 and n = i+22 in
  let addr = local `word_add sp (word keyoff):int32` in
  let slice off =
    MP_TAC(SPECL [addr;gh;mk_small_numeral off;`32`;state(h+1)] RV32_DEC_CT_SLICE) THEN
    CHECKPK_NORMALIZE_TAC THEN
    ASM_REWRITE_TAC[LENGTH_SHA3_512;WORD_ADD_0] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[ARITH_RULE `32<=64 /\ 64<=64`] THEN DISCH_TAC in
  let joint = dec_reencrypt_stmt at in
  let stmt = match mode with Dec_joint -> joint | Dec_functional -> dec_correct_stmt joint | Dec_safety -> dec_reencrypt_safe_stmt k in
  let stmt,enc_safe,base_imports = match seed_copies with
    | None -> stmt,enc_safe,I
    | Some (at_sites,tagged) -> at_sites stmt,tagged,CONJUNCT1 in
  prove(stmt,
    MAP_EVERY X_GEN_TAC libs THEN DISCH_THEN(fun imports -> let set,copy = CONJ_PAIR(base_imports imports) in
      choose "decrypt" (hd libs :: tl(tl libs)) dec dec_correct dec (if trace then CONJUNCT2(MATCH_MP(SPECL (hd libs :: tl(tl libs)) MEMSET_FULL_CONTRACT) set) else set) THEN
      choose "copy" (tl libs) MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_FULL
                  MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_CORRECT MLKEM_NATIVE_MEMCPY_PLT_CLANG21_O2_SUBROUTINE_SAFE copy THEN
      choose "hash" (hd libs :: tl(tl libs)) MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_FULL
                  MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT MLKEM_NATIVE_SHA3_512_CLANG21_O2_IMAGE_SUBROUTINE_SAFE
                  (if mode=Dec_safety then CONJUNCT2(MATCH_MP(SPECL (hd libs :: tl(tl libs)) MEMSET_FULL_CONTRACT) set) else set) THEN
      choose "encrypt" libs enc enc_correct enc_safe imports) THEN
    (if trace then EXISTS_TAC(dec_reencrypt_trace at) THEN X_GEN_TAC `e:(32 address_uarch_event)list` else ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`ct:int32`;
      `sk:int32`;`dk:byte list`;`ek:byte list`;`h:byte list`;`c:byte list`;`pc:num`;`mr:num`] THEN
    WORD_FORALL_OFFSET_TAC depth THEN X_GEN_TAC `base:int32` THEN
    REWRITE_TAC[LET_DEF;LET_END_DEF;ALL;ALLPAIRS;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI;WORD_ADD_0] THEN
    CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[WORD_VAL] o MATCH_MP MLKEM_NATIVE_CLANG21_O2_GOT_MEMCPY) THEN
    SUBGOAL_THEN `aligned_bytes_loaded s0 (word(pc+load1)) rv32im_mlkem_multilevel_O2_load1` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`s0:riscvstate`;`pc:num`;`val(mc:int32)`;`val(mf:int32)`;`mr:num`]
                         MLKEM_NATIVE_CLANG21_O2_EXECUTABLE_LOADED) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `aligned 4096 (word pc:int32)` THEN REWRITE_TAC[ALIGNED_WORD] THEN
      MESON_TAC[DIVIDES_TRANS;EQT_ELIM(DIVIDES_CONV `4 divides 4096`)];ALL_TAC] THEN
    RISCV_TRACK_IMAGE_TAC MLKEM_NATIVE_CLANG21_O2_IMAGE_READS THEN
    SUBGOAL_THEN (local `aligned 16 (sp:int32)`) ASSUME_TAC THENL [ALIGNED_WORD_EXTENDED_TAC;ALL_TAC] THEN
    call "decrypt" i `word(pc+dec):int32` 1 [`read A0 s`;`ct:int32`;`sk:int32`;`dk:byte list`;`c:byte list`;`pc:num`;
                                            `val(mc:int32)`;`mr:num`;`read SP s`;`read RA s`] THEN
    call "copy" j `word(pc+plt_memcpy):int32` (i+2) ([`pc:num`;`read A0 s`;`read A1 s`;`read A2 s`] @
         (if functional then [`num_of_bytelist h`] else []) @ [`read RA s`]) THEN
    (if functional then SUBGOAL_THEN (local(vsubst[m,`m:byte list`;state(j+1),`s:riscvstate`]
      `read(memory :> bytes(word_add sp (word msgoff),64)) s = num_of_bytelist(APPEND m h)`)) ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `64=32+32`;READ_COMPONENT_COMPOSE;READ_BYTES_COMBINE] THEN
      REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;FIPS203_NUM_OF_BYTELIST_APPEND;len_m] THEN
      ASM_REWRITE_TAC[] THEN CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] else ALL_TAC) THEN
    CHECKPK_NORMALIZE_TAC THEN
    call "hash" h `word(pc+mlkem_sha3_512):int32` (j+2) [`read A0 s`;`read A1 s`;(if functional then vsubst[m,`m:byte list`] `APPEND (m:byte list) h` else `64`);
                                                       `pc:num`;`val(mc:int32)`;`mr:num`;`read SP s`;`read RA s`] THEN
    (if functional then slice 0 THEN slice 32 else ALL_TAC) THEN CHECKPK_NORMALIZE_TAC THEN
    call "encrypt" n `word(pc+enc):int32` (h+2) ([`read A0 s`;`read A1 s`;`read A2 s`;`read A3 s`;`ek:byte list`] @
           (if functional then [m;coeff 32] else []) @ [`pc:num`;`mr:num`;`read SP s`;`read RA s`]) THEN
    RV32_IMAGE_STEPS_TAC exec ((n+2)--(n+5)) THEN
    MP_TAC(SPECL [mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,state(n+5));`ct:int32`;
      local `word_add sp (word boff):int32`;at `ctlen:num`;`num_of_bytelist c`;
      (if functional then mk_comb(`num_of_bytelist`,candidate) else
         local(vsubst[state(n+5),`s:riscvstate`] `read(memory :> bytes(word_add sp (word boff),ctlen)) s`));`pc:num`]
      (rank [MLKEM512_DEC_CIPHERTEXT_COMPARE;MLKEM768_DEC_CIPHERTEXT_COMPARE;MLKEM1024_DEC_CIPHERTEXT_COMPARE])) THEN
    ASM_REWRITE_TAC[WORD_ADD_0;ARITH_RULE(at `0<ctlen /\ ctlen<2 EXP 32`)] THEN
    RISCV_BIGSTEP_TAC exec ("s" ^ string_of_int(n+6)) THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY(CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[NUM_OF_BYTELIST_INJ;len_c;RV32_DEC_MASK_EXISTS] THEN
    (if trace then (
    (if functional then CONJ_TAC THENL [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [EQ_SYM_EQ] THEN REFL_TAC; ALL_TAC] else ALL_TAC) THEN
    CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun (_,w) -> let _,b=dest_exists w in EXISTS_TAC(rhs(el 1(conjuncts b)))) THEN
    ASM_REWRITE_TAC(nums @ stack @ [ITLIST;GSYM APPEND_ASSOC;APPEND;APPEND_NIL]) THEN
    CHECKPK_NORMALIZE_TAC THEN DISCHARGE_MEMACCESS_INBOUNDS_TAC) else
      CHECKPK_NORMALIZE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV) [EQ_SYM_EQ] THEN REFL_TAC)));;

let MLKEM512_DEC_REENCRYPT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_joint 2);;
let MLKEM768_DEC_REENCRYPT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_joint 3);;
let MLKEM1024_DEC_REENCRYPT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_joint 4);;

let MLKEM512_DEC_REENCRYPT_CORRECT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_functional 2);;
let MLKEM768_DEC_REENCRYPT_CORRECT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_functional 3);;
let MLKEM1024_DEC_REENCRYPT_CORRECT = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_functional 4);;

let MLKEM512_DEC_REENCRYPT_SAFE = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_safety 2);;
let MLKEM1024_DEC_REENCRYPT_SAFE = assuming_proofs (fun () -> DEC_REENCRYPT_RULE Dec_safety 4);;
