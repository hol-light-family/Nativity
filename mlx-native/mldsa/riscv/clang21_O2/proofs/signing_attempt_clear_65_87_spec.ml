(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_clear_44_spec.ml";;

(* All seven buffers are contiguous. ML-DSA-65 reloads the size of its
   six-polynomial vector from sp+28. The 87 image uses an immediate. *)
let mldsa_signing_larger_clear_attempt ?(after_reset=false) name entry start ~lanes:(l,k)
    ~index ~status ~lanereg ~mureg ~bufreg ~lenreg =
  let sizes=[1024;1024;1024*k;128*k;1024*l;1024*l;32+8*(k-4)] in
  let rec ranges p = function []->[] | len::tail -> (p,len)::ranges (p+len) tail in
  let chunks=ranges start sizes in
  let n=mk_small_numeral and finish=entry+0x128 in
  let region (ofs,len) = vsubst[mk_small_numeral ofs,`ofs:num`;mk_small_numeral len,`len:num`]
    `word_add work (word ofs):int32,len:num` in
  let bytes=itlist (+) sizes 0 in
  let access=region(start,bytes)::[`ea:int32,el:num`;`word(pc + got_memset):int32,4`] in
  let access=if k=6 then region(28,4)::access else access in
  let before=if k=6 then `\work s. read(memory :> bytes32(word_add work (word 28))) s = word 6144`
             else `\(work:int32) (s:riscvstate). T` in
  let at tm=rhs(concl(DEPTH_CONV BETA_CONV(vsubst
    [n entry,`entry:num`;n finish,`finish:num`;n start,`start:num`;n bytes,`total:num`;
     n(start-128),`muoff:num`;n(start+1024),`bufoff:num`;n(1024*l),`lbytes:num`;n l,`lanesl:num`;
     index,`idx:(riscvstate,int32)component`;status,`st:(riscvstate,int32)component`;
     lanereg,`lanereg:(riscvstate,int32)component`;mureg,`mureg:(riscvstate,int32)component`;
     bufreg,`bufreg:(riscvstate,int32)component`;lenreg,`lenreg:(riscvstate,int32)component`;
     before,`before:int32->riscvstate->bool`;mk_abs(`work:int32`,mk_list(map region chunks,`:int32#num`)),`chunks:int32->(int32#num)list`;
     list_mk_abs([`pc:num`;`work:int32`;`ea:int32`;`el:num`],mk_list(access,`:int32#num`)),`access:num->int32->int32->num->(int32#num)list`] tm))) in
  let skipped=if after_reset then 3 else 0 in
  let startpc=entry+4*skipped in
  let previous_mu=if after_reset then
    vsubst[mureg,`mureg:(riscvstate,int32)component`;n(start-128),`off:num`]
      `\(work:int32) (s:riscvstate). read mureg s=word_add work (word off)` else `\(work:int32) (s:riscvstate). T` in
  let exec=MLDSA_SIGNING_EXEC name (startpc,finish) in
  let calls=[0x24;0x4c;0x74;0x9c;0xc8;0xf0;0x118] in
  let call j=
    let ofs,len=el j chunks and step i=1+i+el i calls/4-skipped in
    MLDSA_SIGN44_ZERO_CALL_TAC exec (if j=0 then 1 else step(j-1)+2) (step j) ofs len in
  prove (at(vsubst[n startpc,`startpc:num`;previous_mu,`previous_mu:int32->riscvstate->bool`] `!mf ea el ev. memset_full_contract mf ea el ev ==>
    !pc work. aligned 4 (word pc:int32) /\ aligned 4 mf /\ aligned 16 work /\
      ALL (nonoverlapping (word_add work (word start),total)) [word pc,libmldsa_size;ea,el]
      ==> ?delta. !e index status.
      ensures riscv
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+startpc) /\ read SP s = work /\ previous_mu work s /\ before work s /\
            read lanereg s = (word lanesl:int32) /\ read idx s = (index:int32) /\ read st s = (status:int32) /\
            read (memory :> bytes(ea,el)) s = ev /\ read (memory :> bytes32(word(pc + got_memset))) s = mf /\
            read events s = e)
       (\s. aligned_bytes_loaded s (word(pc + load1)) rv32im_mldsa_multilevel_O2_load1 /\
            read PC s = word(pc+finish) /\ read SP s = work /\ read idx s = index /\ read st s = status /\
            read mureg s = word_add work (word muoff) /\ read bufreg s = word_add work (word bufoff) /\
            read lenreg s = (word lbytes:int32) /\
            ALL (\(p,n). read(memory :> bytes(p,n)) s = 0) (chunks work) /\
            read events s = APPEND delta e /\
            memaccess_inbounds delta (access pc work ea el) [word_add work (word start),total])
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [mureg;bufreg;lenreg] ,,
        MAYCHANGE [memory :> bytes(word_add work (word start),total)])`),
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ext=MATCH_MP (SPEC_ALL MLDSA_NATIVE_MEMSET_PLT_CLANG21_O2_SUBROUTINE_FULL) th in
      X_CHOOSE_THEN (fst(dest_exists(concl ext))) (LABEL_TAC "fill") ext) THEN
    MAP_EVERY X_GEN_TAC [`pc:num`;`work:int32`] THEN REWRITE_TAC[ALL;NONOVERLAPPING_CLAUSES] THEN
    STRIP_TAC THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY call (0--6) THEN RV32_IMAGE_STEPS_TAC exec ((79-skipped)--(81-skipped)) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CLEAR_ATTEMPT  = assuming_proofs (fun () ->
  mldsa_signing_larger_clear_attempt "signature_65_clear_attempt" 0xee24 0xbd20 ~lanes:(5,6)
    ~index:`S3` ~status:`S7` ~lanereg:`S11` ~mureg:`S6` ~bufreg:`S9` ~lenreg:`S8`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CLEAR_ATTEMPT  = assuming_proofs (fun () ->
  mldsa_signing_larger_clear_attempt "signature_87_clear_attempt" 0x13748 0x13d20 ~lanes:(7,8)
    ~index:`S11` ~status:`S6` ~lanereg:`S3` ~mureg:`S10` ~bufreg:`S8` ~lenreg:`S7`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_65_CLANG21_O2_CLEAR_WITH_MU  = assuming_proofs (fun () ->
  mldsa_signing_larger_clear_attempt ~after_reset:true "signature_65_clear_with_mu" 0xee24 0xbd20 ~lanes:(5,6)
    ~index:`S3` ~status:`S7` ~lanereg:`S11` ~mureg:`S6` ~bufreg:`S9` ~lenreg:`S8`);;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_87_CLANG21_O2_CLEAR_WITH_MU  = assuming_proofs (fun () ->
  mldsa_signing_larger_clear_attempt ~after_reset:true "signature_87_clear_with_mu" 0x13748 0x13d20 ~lanes:(7,8)
    ~index:`S11` ~status:`S6` ~lanereg:`S3` ~mureg:`S10` ~bufreg:`S8` ~lenreg:`S7`);;
