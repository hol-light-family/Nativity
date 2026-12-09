(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/keypair_pack_s.ml";;

(* The groups with three live outputs still sample a fourth polynomial
   with nonce 255. Its acceptance history is part of the trace. *)
let mldsa_keypair_sample_pack k l eta p packfn depth sampler target groups =
  let n=mk_small_numeral and count=k+l in
  let first,_,_,_,_,_=hd groups and _,_,last,_,_,_=last groups in
  let live=if k=6 then `read S11 s=word 5` else `T` in
  let regs=(if k=8 then [`S2`] else [])@[ `S3`;`S4`;`S5`;`S6`;`S7`;`S8`;`S9`;`S10`;`S11`] in
  let bind=vsubst[n l,`l:num`;n eta,`eta:num`;n p,`p:num`;n count,`count:num`;n depth,`depth:num`;
    n first,`entry:num`;n last,`exit:num`;n(depth+256+1024*l),`extent:num`;n(192+1024*l),`seedoff:num`;
    n(128+p*l),`s2off:num`;n(128+p*count),`skend:num`;n(p*count),`encoded:num`;
    n(depth+28),`stackargs:num`;n(1024*l),`vec:num`;packfn,`packfn:(num->int32)->num->byte`;
    mk_abs(`s:riscvstate`,live),`live:riscvstate->bool`;
    mk_list(regs,`:(riscvstate,int32)component`),`saved:((riscvstate,int32)component)list`] in
  let stmt=bind `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !sk pc sp (D:num->bool list).
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
     nonoverlapping (word_sub sp (word depth),extent) (sk,skend) /\
     ALLPAIRS nonoverlapping [word_sub sp (word depth),extent;sk,skend] [word pc,libmldsa_size;ea,el] ==>
    ?delta. !e rhoPrime rb.
     (!j. (j<count \/ j=255) ==> mld_rej_eta_terminates eta (mld_shake256_stream 66 (rhoPrime+2 EXP 512*val(word j:byte))) /\
       mld_poly_uniform_eta_declass eta (mld_shake256_stream 66 (rhoPrime+2 EXP 512*val(word j:byte)))=D j) ==>
    ensures riscv
     (\s. ALL (\(p,b). bytes_loaded s p b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
          read PC s=word(pc+entry) /\ read SP s=sp /\ read S1 s=sk /\
          read(memory :> bytes(word_add sp (word seedoff),64)) s=rhoPrime /\ read(memory :> bytes(ea,el)) s=ev /\ read events s=e)
     (\s. read PC s=word(pc+exit) /\ read S3 s=word_add sk (word s2off) /\ read S8 s=word_add sp (word seedoff) /\
          live s /\
          (!j. j<l ==> read(memory :> bytes(word_add sp (word(32+1024*j)),1024)) s=
              num_of_wordlist(list_of_seq(mld_poly_uniform_eta eta rhoPrime (word j)) 256)) /\
          (!j. j<count ==> !i. i<p ==> read(memory :> bytes8(word_add sk (word((128+p*j)+i)))) s=
              packfn (mld_poly_uniform_eta eta rhoPrime (word j)) i) /\
          read events s=APPEND delta e /\
          memaccess_inbounds delta [word_sub sp (word depth),extent;word_add sk (word 128),encoded;
                                      word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                                   [word_sub sp (word depth),stackargs;word_add sp (word 32),vec;word_add sk (word 128),encoded])
     (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE (saved:((riscvstate,int32)component)list) ,,
      MAYCHANGE [memory :> bytes(word_sub sp (word depth),stackargs);memory :> bytes(word_add sp (word 32),vec);memory :> bytes(word_add sk (word 128),encoded)])` in
  let exec=MLDSA_SIGNING_EXEC ("keypair_sample_and_pack_"^string_of_int first) (first,last) in
  let pc=`pc:num` and addr k=vsubst[n k,`k:num`] `word_add base (word k):int32` and ip k=vsubst[n k,`k:num`] `word(pc+k):int32` in
  let top=addr depth and seed=addr(depth+192+1024*l) in
  let sub d=WORD_RULE(vsubst[top,`p:int32`;n d,`d:num`;addr(depth-d),`q:int32`] `word_sub p (word d):int32=q`) in
  let ar=[GSYM WORD_ADD_ASSOC;GSYM WORD_ADD;WORD_ADD_0;ADD_CLAUSES;MULT_CLAUSES;LET_DEF;LET_END_DEF;
          sub depth;sub(if eta=4 then 16 else 32)] in
  let lanes=DEPTH_CONV(fun t->if is_forall t && mem (rand(lhand(snd(dest_forall t)))) [`4`;n l;n count] then EXPAND_CASES_CONV t else failwith "not a lane") in
  let flat=lanes THENC DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_RED_CONV in
  let norm=CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV) o REWRITE_RULE(ar@[C_ARGUMENTS;MAYCHANGE_REGS_PERMITTED_BY_ABI]) o CONV_RULE flat in
  let trace label th=X_CHOOSE_THEN(mk_var(label,type_of(fst(dest_exists(concl th))))) (LABEL_TAC label) th in
  let prep label th=MP_TAC(norm th) THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[PAIRWISE;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
     ((ALIGNED_WORD_EXTENDED_TAC THEN NO_TAC) ORELSE NONOVERLAPPING_TAC);DISCH_THEN(trace label)] in
  let index values f =
    let j=`j:num` in
    mk_abs(j,itlist (fun i t->mk_cond(mk_eq(j,n i),f(el i values),t)) (0--2) (f(el 3 values))) in
  let nonce xs=index xs (fun i->mk_icomb(`word:num->byte`,n i))
  and acceptance xs=index xs (fun i->mk_comb(`D:num->bool list`,n i)) in
  let imports=[`val(mc:int32)`;`val(mf:int32)`;`val(rb:int32)`] in
  let big label args j=let st=mk_var("s"^string_of_int(j-1),`:riscvstate`) in
    RISCV_RESTORE_IMAGE_TAC MLDSA_NATIVE_CLANG21_O2_IMAGE_READS st THEN
    REMOVE_THEN label (MP_TAC o norm o SPECL((list_mk_icomb "read" [`events:(riscvstate,(32 address_uarch_event)list)component`;st])::args)) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN RISCV_BIGSTEP_TAC exec ("s"^string_of_int j) in
  let name prefix start=prefix ^ string_of_int start in
  let prepare (start,branch,_,nonces,bufs,pack)=
    USE_THEN "sampler" (prep(name "sampler" start) o SPECL[index bufs (fun i->addr(depth+i));seed;
       acceptance nonces;pc;top;ip(branch+4)]) THEN
    prep(name "pack" start) (SPECL[top;pc;`sk:int32`] pack) in
  let rec run j = function
    | [] -> ALL_TAC
    | (start,branch,_,nonces,_,_)::tail ->
        let q=j+(branch-start)/4 and off=hd nonces in
        RV32_IMAGE_STEPS_TAC exec (j--(q-1)) THEN RV32_JALR_STEP_TAC exec (ip target) q THEN RULE_ASSUM_TAC norm THEN
        big(name "sampler" start) [`rhoPrime:num`;nonce nonces;`rb:int32`] (q+1) THEN
        big(name "pack" start) (imports@[vsubst[n off,`off:num`;n eta,`eta:num`]
          `\j:num. mld_poly_uniform_eta eta rhoPrime (word(off+j))`]) (q+2) THEN run(q+3) tail in
  prove(stmt,REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "sampler" o MATCH_MP(SPEC_ALL sampler)) THEN
    MAP_EVERY X_GEN_TAC [`sk:int32`;pc] THEN WORD_FORALL_OFFSET_TAC depth THEN MAP_EVERY X_GEN_TAC [`base:int32`;`D:num->bool list`] THEN
    REWRITE_TAC(ar@[MAYCHANGE_REGS_PERMITTED_BY_ABI;ALLPAIRS;ALL;NONOVERLAPPING_CLAUSES]) THEN CONV_TAC flat THEN
    REWRITE_TAC ar THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN STRIP_TAC THEN
    MAP_EVERY prepare groups THEN META_EXISTS_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN(fun h->
      MAP_EVERY(fun i->MAP_EVERY ASSUME_TAC(CONJUNCTS(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)(SPEC(n i) h)))) ((0--(count-1))@[255])) THEN
    MLDSA_SPONGE_INIT_TAC ~imports [] THEN run 1 groups THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC ar THEN
    CONJ_TAC THENL [MLDSA_SIGNING_TRACE_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC]);;
