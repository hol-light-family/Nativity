(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;
needs "mldsa/model/mldsa_native_polyvec.ml";;

(* These four calls consume arbitrary packed s1 and s2. They compute both
   norm flags before transforming s1. None of their traces uses either
   the coefficients or the flags. *)
let mldsa_pk_from_sk_decode k l stride eta unpack entry sites targets dec n1 n2 ntt =
  let n=mk_small_numeral and tmp=32+416*k and last=last sites in
  let sh=tmp+1024 and src=128+l*stride in
  let at=vsubst[n k,`k:num`;n l,`l:num`;n stride,`stride:num`;n(eta+1),`bound:num`;unpack,`unpack:(num->byte)->num->int32`;
    n(k*stride),`s2len:num`;n(l*stride),`s1len:num`;n(256*l),`coeffs:num`;n(1024*l),`vec:num`;n tmp,`tmp:num`;n sh,`sh:num`;
    n src,`src:num`;n(src+k*stride),`inputlen:num`;n entry,`entry:num`;n(last+4),`stop:num`] in
  let body=at `!pc sp sk. aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\
    PAIRWISE nonoverlapping [word_sub sp (word 64),64;word_add sp (word tmp),1024;word_add sp (word sh),vec] /\
    ALLPAIRS nonoverlapping [word_sub sp (word 64),64;word_add sp (word tmp),1024;word_add sp (word sh),vec] [sk,inputlen;word pc,libmldsa_size] ==>
    ?delta. !e x y mc mf rb. ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc mc mf rb) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S2 s=sk /\
          (!i. i<s1len ==> read(memory :> bytes8(word_add (word_add sk (word 128)) (word i))) s=x i) /\
          (!i. i<s2len ==> read(memory :> bytes8(word_add (word_add sk (word src)) (word i))) s=y i) /\ read events s=e)
     (\s. read PC s=word(pc+stop) /\ read S5 s=word_add sk (word src) /\
          read S3 s=mld_polyvec_chknorm l (mld_polyvec_unpack stride unpack x) (word bound) /\
          read S4 s=mld_polyvec_chknorm k (mld_polyvec_unpack stride unpack y) (word bound) /\
          (!i. i<coeffs ==> read(memory :> bytes32(word_add (word_add sp (word sh)) (word(4*i)))) s=
                 mld_polyvec_map mld_poly_ntt (mld_polyvec_unpack stride unpack x) i) /\
          read events s=APPEND delta e /\ memaccess_inbounds delta [word_sub sp (word 64),64;word_add sp (word tmp),1024;
              word_add sp (word sh),vec;sk,inputlen;word(pc + rodata_mld_zetas),1024] [word_sub sp (word 64),64;word_add sp (word tmp),1024;word_add sp (word sh),vec])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S3;S4;S5] ,, MAYCHANGE [memory :> bytes(word_sub sp (word 64),64);
        memory :> bytes(word_add sp (word tmp),1024);memory :> bytes(word_add sp (word sh),vec)])` in
  let ip off=vsubst[n off,`off:num`] `word(pc+off):int32` and addr base off=list_mk_icomb "word_add"[base;mk_comb(`word:num->int32`,n off)] in
  let pc=`pc:num` and sk=`sk:int32` and base=`base:int32` in
  let sp=addr base 64 and tmpaddr=addr base (64+tmp) and shaddr=addr base (64+sh) in
  let sub bytes=WORD_RULE(vsubst[sp,`sp:int32`;n bytes,`n:num`;(if bytes=64 then base else addr base (64-bytes)),`a:int32`]
      `word_sub sp (word n):int32=a`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;sub 16;sub 32;sub 48;sub 64] in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[C_ARGUMENTS;C_RETURN;MAYCHANGE_REGS_PERMITTED_BY_ABI]) in
  let witness lab th=X_CHOOSE_THEN(mk_var(lab,type_of(fst(dest_exists(concl th))))) (LABEL_TAC lab) th in
  let prep lab th=MP_TAC(norm th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
      ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC); DISCH_THEN(witness lab)] in
  let imports=[`mc:num`;`mf:num`;`rb:num`] and exec=MLDSA_SIGNING_EXEC ("pk_from_sk_decode_"^string_of_int k) (entry,last+4) in
  let x=`x:num->byte` and y=`y:num->byte` and m=at `mld_polyvec_unpack stride unpack x` and bound=at `word bound:int32` in
  let call j start lab args =
    let site=el j sites and target=el j targets in
    let pos=(site-entry)/4+1+j in
    RV32_IMAGE_STEPS_TAC exec (start--(pos-1)) THEN RV32_JALR_STEP_TAC exec (ip target) pos THEN
    let st=mk_var("s"^string_of_int pos,`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    if j=0 || j=2 then
      REMOVE_THEN lab (MP_TAC o norm o SPECL(list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st]::args)) THEN
      ASM_REWRITE_TAC[] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int(pos+1))
    else MLDSA_SIGNING_CALL_TAC ~simps:ar exec lab (`read events s`::args) (pos+1) in
  let next j=(el j sites-entry)/4+3+j in
  prove(body,witness "norm" n1 THEN witness "ntt" ntt THEN X_GEN_TAC pc THEN WORD_FORALL_OFFSET_TAC 64 THEN
    MAP_EVERY X_GEN_TAC [base;sk] THEN REWRITE_TAC(ar@[PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    prep "decode" (SPECL[pc;shaddr;addr sk 128;sp;ip(hd sites+4)] dec) THEN
    prep "s2" (SPECL[pc;tmpaddr;addr sk src;sp;ip(el 2 sites+4)] n2) THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN call 0 1 "decode" (x::imports) THEN
    call 1 (next 0) "norm" ([shaddr;bound;m;pc]@imports@[sp;ip(el 1 sites+4)]) THEN
    call 2 (next 1) "s2" ([y;bound]@imports) THEN
    call 3 (next 2) "ntt" ([shaddr;m;pc]@imports@[sp;ip(last+4)]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
