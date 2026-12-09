needs "mlkem/riscv/clang21_O2/proofs/indcpa_enc_core_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_modes.ml";;

(* The arithmetic calls use only public addresses for their observations.
   Start each call with the arguments that the preceding instructions set. *)
let rv32_indcpa_enc_core_safe_rule k =
  let nth xs=el(k-2)xs and num=mk_small_numeral in
  let joint=nth RV32_INDCPA_ENC_CORE in
  let f,all=dest_exists(concl joint) in let args,b=strip_forall all in let dom,ens=dest_imp b in
  let h,step,pre,post,frame=match strip_comb ens with | h,[a;b;c;d]->h,a,b,c,d | _->fail() in
  let data=fst(chop_list 8 (snd(chop_list 3 args))) in
  let keep tm=not(exists(fun v->free_in v tm)data) in
  let project p=let s,t=dest_abs p in mk_abs(s,list_mk_conj(filter keep(conjuncts t))) in
  let stmt=mk_exists(f,list_mk_forall(subtract args data,mk_imp(list_mk_conj(filter keep(conjuncts dom)),
           list_mk_comb(h,[step;project pre;project post;frame])))) in
  let level="mlkem"^string_of_int(256*k)^"_" and scalar="mlkem_" in
  let start=nth[0x8fac;0xc2ac;0x3c0c] and sites=nth[
    [0x8fbc;0x8fd8;0x900c;0x9030;0x905c;0x906c;0x9078;0x9090;0x90a0;0x90b0;0x90c0;0x90cc;0x90e0;0x90f0];
    [0xc2bc;0xc2d8;0xc30c;0xc338;0xc360;0xc38c;0xc39c;0xc3a8;0xc3c0;0xc3d0;0xc3e0;0xc3f0;0xc3fc;0xc410;0xc420];
    [0x3c1c;0x3c38;0x3c6c;0x3c90;0x3cb4;0x3cdc;0x3d10;0x3d20;0x3d30;0x3d4c;0x3d60;0x3d74;0x3d84;0x3d94;0x3da8;0x3dbc]] in
  let exec=MLKEM_RANDOM_WRAPPER_EXEC(level^"indcpa_enc") in
  let ra=`read RA s` and sp=`sp:int32` in
  let imports=[`pc:num`;`mc:num`;`mf:num`;`mr:num`] in
  let stacked=imports@[sp;ra] and leaf=imports@[ra] in
  let schedule=[
    level^"polyvec_ntt",1,stacked,(nth[MLKEM_NATIVE_POLYVEC_NTT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_NTT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_NTT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    level^"polyvec_mulcache_compute",2,stacked,(nth[MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_MULCACHE_COMPUTE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    level^"polyvec_basemul_acc_montgomery_cached",4,stacked,(nth[MLKEM_NATIVE_BASEMUL_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_BASEMUL_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_BASEMUL_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    level^"polyvec_invntt_tomont",1,stacked,(nth[MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_INVNTT_TOMONT_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    scalar^"poly_invntt_tomont",1,stacked,MLKEM_NATIVE_POLY_INVNTT_TOMONT_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
    level^"polyvec_add",2,stacked,(nth[MLKEM_NATIVE_POLYVEC_ADD_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_ADD_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_ADD_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    scalar^"poly_add",2,leaf,MLKEM_NATIVE_POLY_ADD_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
    level^"polyvec_reduce",1,stacked,(nth[MLKEM_NATIVE_POLYVEC_REDUCE_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_REDUCE_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_REDUCE_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    scalar^"poly_reduce",1,[`pc:num`;ra;`mc:num`;`mf:num`;`mr:num`],MLKEM_NATIVE_POLY_REDUCE_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
    level^"polyvec_compress_du",2,stacked,(nth[MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE;
          MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE]);
    scalar^"poly_compress_d"^(if k=4 then "5" else "4"),2,leaf,
      (if k=4 then MLKEM_NATIVE_POLY_COMPRESS_D5_CLANG21_O2_IMAGE_SUBROUTINE_SAFE else MLKEM_NATIVE_POLY_COMPRESS_D4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE)] in
  let calls=[0;1] @ replicate 2 (k+1) @ [3;4;5;6;6;7;8;9;10] in
  let regs=map(fun r->list_mk_icomb "read" [r;`s:riscvstate`]) [`A0`;`A1`;`A2`;`A3`] in
  let rec run first n=function
   | []->ALL_TAC
   | (site,idx)::rest->let name,argc,suffix,_=el idx schedule and jump=(site-start)/4+1+n in
      RV32_KEYPAIR_LOCAL_CALL_TAC exec first jump name name ((fst(chop_list argc regs))@suffix) THEN
      run (jump+2) (n+1) rest in
  let offsets=map(fun i->WORD_RULE(vsubst[num i,`d:num`;num(64-i),`off:num`]
          `word_sub sp (word d):int32=word_add (word_sub sp (word 64)) (word off)`)) [16;32;48] in
  prove(stmt,MAP_EVERY(fun(name,_,_,th)->RV32_KEYPAIR_BIND_BLOCK name th) schedule THEN
    W(fun (_,w)->X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[ALL;PAIRWISE;NONOVERLAPPING_CLAUSES;MAYCHANGE_REGS_PERMITTED_BY_ABI] THEN
    STRIP_TAC THEN RV32_KEYPAIR_LOCAL_INIT_TAC THEN run 1 0 (zip sites calls) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE offsets) THEN REWRITE_TAC offsets THEN REPEAT CONJ_TAC THEN
    FIRST[RV32_KEYPAIR_LOCAL_TRACE_TAC;MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_ENC_CORE_SAFE = assuming_proofs (fun () ->map rv32_indcpa_enc_core_safe_rule [2;3;4]);;
