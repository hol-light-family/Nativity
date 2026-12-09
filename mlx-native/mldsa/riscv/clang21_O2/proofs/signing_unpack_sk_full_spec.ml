(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_unpack_poly_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/shake_calls.ml";;

needs "lib/mlkem_native_image.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/lib/mldsa_native_fips204_pack.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

let MLDSA_SIGNING_SK_REGION_STMT =
 `!sk k n off x s:riscvstate.
     off+n <= k /\ (!j. j<k ==> read(memory :> bytes8(word_add sk (word j))) s = x j)
     ==> read(memory :> bytes(word_add sk (word off),n)) s = num_of_bytelist(list_of_seq (\i. x(off+i)) n)`;;

let MLDSA_SIGNING_SK_REGION = assume_spec MLDSA_SIGNING_SK_REGION_STMT;;

(* The two eta vectors are transformed in place. t0 is assembled in
   consecutive 416-byte pieces and the last NTT runs at the incoming SP. The
   deepest call uses 64 bytes below the unpacker's 32-byte frame. *)
let mldsa_signing_unpack_sk name entry ~lanes:(l,k) ~stride model
    ~targets:(ntt_l,eta_k,ntt_k) ~t0_calls ~tail
    header eta_l_full eta_k_full ntt_l_full ntt_k_full =
  let n = mk_small_numeral and s2off = 128+l*stride and t0off = 128+(k+l)*stride in
  let skbytes = t0off+416*k in
  let decoder = fst(strip_comb(lhs(concl(SPEC_ALL model)))) in
  let at=vsubst[n entry,`entry:num`;n skbytes,`sklen:num`;n (k*1024),`kbytes:num`;n (l*1024),`lbytes:num`;
    n(k*256),`kcoeffs:num`;n(l*256),`lcoeffs:num`;n k,`kk:num`;n l,`ll:num`;n stride,`stride:num`;
    decoder,`decoder:(num->byte)->num->int32`] in
  prove (at `!mc ea el ev. memcpy_full_contract mc ea el ev ==>
   !pc sp rho tr key t0 v1 v2 sk ms rb ra.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 mc /\ aligned 4 ra /\ aligned 4 t0 /\ aligned 4 v1 /\ aligned 4 v2 /\
    PAIRWISE nonoverlapping [word_sub sp (word 96),96;rho,32;tr,64;key,32;t0,kbytes;v1,lbytes;v2,kbytes] /\
    ALLPAIRS nonoverlapping [word_sub sp (word 96),96;rho,32;tr,64;key,32;t0,kbytes;v1,lbytes;v2,kbytes]
                            [sk,sklen;ea,el;word pc,libmldsa_size]
    ==> ?delta. !e x.
      ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) ms rb) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [rho;tr;key;t0;v1;v2;sk] s /\
             (!j. j<sklen ==> read(memory :> bytes8(word_add sk (word j))) s = x j) /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\ read(memory :> bytes(rho,32)) s = mld_sk_rho x /\
             read(memory :> bytes(key,32)) s = num_of_bytelist(list_of_seq (\j. x(32+j)) 32) /\
             read(memory :> bytes(tr,64)) s = num_of_bytelist(list_of_seq (\j. x(64+j)) 64) /\
             (!j. j<lcoeffs ==> read(memory :> bytes32(word_add v1 (word(4*j)))) s =
                              mld_polyvec_map mld_poly_ntt (mld_sk_s1 decoder stride x) j) /\
             (!j. j<kcoeffs ==> read(memory :> bytes32(word_add v2 (word(4*j)))) s =
                              mld_polyvec_map mld_poly_ntt (mld_sk_s2 ll decoder stride x) j) /\
             (!j. j<kcoeffs ==> read(memory :> bytes32(word_add t0 (word(4*j)))) s =
                              mld_polyvec_map mld_poly_ntt (mld_sk_t0 kk ll stride x) j) /\
             read events s = APPEND delta e /\
             memaccess_inbounds delta [word_sub sp (word 96),96;rho,32;tr,64;key,32;t0,kbytes;v1,lbytes;v2,kbytes;
                                       sk,sklen;word(pc + rodata_mld_zetas),1024;word(pc + got_memcpy),4;ea,el]
                                      [word_sub sp (word 96),96;rho,32;tr,64;key,32;t0,kbytes;v1,lbytes;v2,kbytes])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(word_sub sp (word 96),96);memory :> bytes(rho,32);memory :> bytes(tr,64);
                    memory :> bytes(key,32);memory :> bytes(t0,kbytes);memory :> bytes(v1,lbytes);memory :> bytes(v2,kbytes)])`,
  let exec = MLDSA_SIGNING_EXEC name (entry+128,tail+4) in
  let imports = [`val(mc:int32)`;`ms:num`;`rb:num`] in
  let add ptr off = if off=0 then ptr else vsubst[ptr,`p:int32`;n off,`off:num`] `word_add p (word off):int32` in
  let local = add `base:int32` 64 and incoming = add `base:int32` 96 in
  let ret k = vsubst[n k,`k:num`] `word(pc+k):int32` in
  let bytes off = if off=0 then `x:num->byte` else vsubst[n off,`off:num`] `\j. (x:num->byte)(off+j)` in
  let packed off len = list_mk_icomb "num_of_bytelist" [list_mk_icomb "list_of_seq" [bytes off;n len]] in
  let saved = `\i:num. if i=0 then S0_init:int32 else if i=1 then S1_init else if i=2 then S2_init
                       else if i=3 then S3_init else if i=4 then S4_init else S5_init` in
  let stack = [WORD_RULE `word_sub (word_add base (word 96)) (word 96):int32 = base`;
    WORD_RULE `word_add (word_add base (word 64)) (word 32):int32 = word_add base (word 96)`;
    WORD_RULE `word_sub (word_add base (word 64)) (word 64):int32 = base`;
    WORD_RULE `word_sub (word_add base (word 64)) (word 16):int32 = word_add base (word 48)`;
    WORD_RULE `word_sub (word_add base (word 96)) (word 64):int32 = word_add base (word 32)`] in
  let jump va = RV32_JALR_STEP_TAC exec (ret va) in
  let witness name th = X_CHOOSE_THEN (mk_var(name,type_of(fst(dest_exists(concl th))))) (LABEL_TAC name) th in
  let layout_tac = ASM_REWRITE_TAC(stack @ [ALLPAIRS;ALL;PAIRWISE;NONOVERLAPPING_CLAUSES]) THEN REPEAT CONJ_TAC THEN
    ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC) in
  let choose name th args = MP_TAC(SPECL args th) THEN ANTS_TAC THENL [layout_tac;DISCH_THEN(witness name)] in
  let get_view state off len =
    let view = vsubst[state,`s:riscvstate`;add `sk:int32` off,`src:int32`;bytes off,`xx:num->byte`;n len,`len:num`]
        `!j. j<len ==> read(memory :> bytes8(word_add src (word j))) s = xx j` in
    SUBGOAL_THEN (rhs(concl(DEPTH_CONV BETA_CONV view))) ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD] THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) && rand(lhand(snd(dest_forall(concl th)))) = n skbytes
        then MATCH_MP_TAC th else failwith "secret key") THEN ASM_ARITH_TAC; ALL_TAC] in
  let state k = mk_var("s" ^ string_of_int k,`:riscvstate`) in
  let vcall name ix off = let s = state ix in
    get_view s off ((if off=128 then l else k)*stride) THEN RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS s THEN
    REMOVE_THEN name (MP_TAC o SPECL ([mk_comb(`read events:riscvstate->(32 address_uarch_event)list`,s);bytes off] @ imports)) THEN
    ASM_REWRITE_TAC(stack @ [C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN RISCV_BIGSTEP_TAC exec (name_of(state(ix+1))) in
  let sc j k =
    let off = t0off+416*j in
    get_view (state(k-1)) off 416 THEN MLDSA_SPONGE_CALL_TAC exec "t0-unpack"
      ([`read events s`;add `t0:int32` (1024*j);add `sk:int32` off;bytes off;`pc:num`] @ imports @ [`read RA s`]) k in
  let ntt name vec data sp k = MLDSA_SPONGE_CALL_TAC ~simps:stack exec name
    ([`read events s`;vec;data;`pc:num`] @ imports @ [sp;`read RA s`]) k in
  let step j va=6+j+(va-(entry+128))/4 in
  let rec decode j start = function
    | [] -> ALL_TAC
    | va::rest -> let stop=step j va in
      RV32_IMAGE_STEPS_TAC exec (start--(stop-1)) THEN jump (layout "mldsa_polyt0_unpack") stop THEN
      sc j (stop+1) THEN decode (j+1) (stop+2) rest in
  let decoded=step (k-1) (last t0_calls)+1 and tail_step=step k tail in
  let t0model=list_mk_icomb "mld_sk_t0" [n k;n l;n stride;`x:num->byte`] in
  REPEAT GEN_TAC THEN DISCH_THEN(fun h -> LABEL_TAC "header"
    (MATCH_MP (SPEC_ALL header) h)) THEN
  X_GEN_TAC `pc:num` THEN WORD_FORALL_OFFSET_TAC 96 THEN
  MAP_EVERY X_GEN_TAC [`base:int32`;`rho:int32`;`tr:int32`;`key:int32`;`t0:int32`;`v1:int32`;`v2:int32`;
                        `sk:int32`;`ms:num`;`rb:num`;`ra:int32`] THEN
  REWRITE_TAC(stack @ [PAIRWISE;ALL;ALLPAIRS;NONOVERLAPPING_CLAUSES]) THEN STRIP_TAC THEN
  REMOVE_THEN "header" (fun th -> choose "seeds" th [`pc:num`;local;`rho:int32`;`tr:int32`;`key:int32`;
     `t0:int32`;`v1:int32`;`v2:int32`;`sk:int32`;`ms:num`;`rb:num`]) THEN
  choose "eta-l" eta_l_full
    [`pc:num`;`v1:int32`;add `sk:int32` 128;local;ret (entry+128)] THEN
  choose "eta-k" eta_k_full
    [`pc:num`;`v2:int32`;add `sk:int32` s2off;local;ret (entry+156)] THEN
  witness "ntt-l" ntt_l_full THEN
  witness "ntt-k" ntt_k_full THEN
  witness "t0-unpack" MLDSA_NATIVE_POLYT0_UNPACK_CLANG21_O2_IMAGE_SUBROUTINE_FULL THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
  MLDSA_SPONGE_INIT_TAC ~imports [`S0`;`S1`;`S2`;`S3`;`S4`;`S5`] THEN
  MAP_EVERY (fun (off,len) ->
    MP_TAC(SPECL [`sk:int32`;n skbytes;n len;n off;`x:num->byte`;`s0:riscvstate`] MLDSA_SIGNING_SK_REGION) THEN
    ASM_REWRITE_TAC[ARITH;ADD_CLAUSES;WORD_ADD_0;ETA_AX] THEN DISCH_TAC) [0,32;32,32;64,64] THEN
  REMOVE_THEN "seeds" (MP_TAC o SPECL [`e:(32 address_uarch_event)list`;packed 0 32;packed 32 32;packed 64 64;`ra:int32`;saved]) THEN
  ASM_REWRITE_TAC(stack @ [C_ARGUMENTS;ARITH;MAYCHANGE_REGS_PERMITTED_BY_ABI]) THEN RISCV_BIGSTEP_TAC exec "s1" THEN
  RULE_ASSUM_TAC(REWRITE_RULE (map (fun off -> WORD_RULE(mk_eq(add local off,add `base:int32` (64+off)))) [4;8;12;16;20;24;28])) THEN
  vcall "eta-l" 1 128 THEN
  RV32_IMAGE_STEPS_TAC exec [3;4] THEN jump ntt_l 5 THEN
  ntt "ntt-l" `v1:int32` (list_mk_icomb "mld_polyvec_unpack" [n stride;decoder;bytes 128]) local 6 THEN
  RV32_IMAGE_STEPS_TAC exec (7--9) THEN jump eta_k 10 THEN vcall "eta-k" 10 s2off THEN
  RV32_IMAGE_STEPS_TAC exec [12;13] THEN jump ntt_k 14 THEN
  ntt "ntt-k" `v2:int32` (list_mk_icomb "mld_polyvec_unpack" [n stride;decoder;bytes s2off]) local 15 THEN
  decode 0 16 t0_calls THEN
  SUBGOAL_THEN (vsubst[n(k*256),`kcoeffs:num`;state decoded,`state:riscvstate`;t0model,`p:num->int32`]
    `!j. j<kcoeffs ==> read(memory :> bytes32(word_add t0 (word(4*j)))) state = p j`) ASSUME_TAC THENL
   [MATCH_MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) (SPEC (n k) POLYVEC_JOIN)) THEN
    REWRITE_TAC[mld_sk_t0;mld_polyvec_unpack;mld_polyvec] THEN
    SIMP_TAC[DIV_MULT_ADD;MOD_MULT_ADD;ARITH;ARITH_RULE `i<256 ==> i DIV 256=0`;MOD_LT;ADD_CLAUSES] THEN
    POLYVEC_CASES_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD]) THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  RV32_IMAGE_STEPS_TAC exec ((decoded+1)--(tail_step-1)) THEN jump ntt_k tail_step THEN
  ntt "ntt-k" `t0:int32` t0model incoming (tail_step+1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[mld_sk_s1;mld_sk_s2;mld_sk_rho;ARITH;
    ARITH_RULE(vsubst[n(l*stride),`p:num`;n s2off,`q:num`] `128+p+j=q+j`)] THEN
  CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
