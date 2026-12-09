(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/indcpa_keypair_pack_calls.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k2_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k3_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/polyvec_tobytes_k4_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/memcpy_plt_32_at_spec.ml";;

let RV32_INDCPA_KEYPAIR_PACK_RHO_RULE k pack =
  let start,last = match k with 2 -> 0x8abc,0x8af4 | 3 -> 0xbeac,0xbee8 | 4 -> 0x359c,0x35d8 | _ -> fail() in
  let rho = 96+1792*k+512*k*k in
  let at = vsubst(map(fun (v,n) -> mk_small_numeral n,mk_var(v,`:num`))
    ["size",512*k;"n",256*k;"pre",384*k;"pksize",384*k+32;"sec",32+256*k;"pub",32+768*k;
     "rho",rho;"total",rho+48;"start",start;"endpc",last+4]) in
  let claim = at `!ret mc ea el ev. memcpy32_at_contract ret mc ea el ev ==>
     ?f. !e sp pk sk h pc mf mr.
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\
      ret = word(pc+endpc) /\
      PAIRWISE nonoverlapping [word_sub sp (word 16),total;pk,pksize;sk,pre] /\
      ALLPAIRS nonoverlapping [word_sub sp (word 16),total;pk,pksize;sk,pre] [word pc,libmlkem_size;ea,el] ==>
      ensures riscv
       (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) mf mr) /\
            read PC s = word(pc+start) /\ read SP s = sp /\ read S1 s = pk /\ read S2 s = sk /\
            read(memory :> bytes(word_add sp (word rho),32)) s = h /\
            read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
       (\s. read PC s = word(pc+endpc) /\
            read(memory :> bytes(word_add pk (word pre),32)) s = h /\
            (?es. read events s = APPEND es e /\ es = f sp pk sk pc /\
              memaccess_inbounds es [word_sub sp (word 16),16;word_add sp (word sec),size;word_add sp (word pub),size;
               pk,pksize;sk,pre;word_add sp (word rho),32;word(pc+got_memcpy),4;ea,el]
               [word_sub sp (word 16),16;pk,pksize;sk,pre]))
       (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [memory :> bytes(word_sub sp (word 16),16);memory :> bytes(pk,pksize);memory :> bytes(sk,pre)])` in
  prove(claim, REPEAT GEN_TAC THEN DISCH_THEN(fun lib ->
      RV32_KEYPAIR_BIND_BLOCK "copy" (MATCH_MP(SPEC_ALL RV32_MEMCPY32_AT_PLT) lib)) THEN
    RV32_KEYPAIR_BIND_BLOCK "pack" pack THEN W(fun (_,w) -> X_META_EXISTS_TAC(fst(dest_exists w))) THEN REPEAT GEN_TAC THEN
    RV32_KEYPAIR_PACK_CALLS_TAC k [] [] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST
     [W(fun (_,w) -> let _,b = dest_exists w in
         EXISTS_TAC(subst[`[]:(32 address_uarch_event)list`,`e:(32 address_uarch_event)list`] (lhs(hd(conjuncts b))))) THEN
      REWRITE_TAC[APPEND;GSYM APPEND_ASSOC;APPEND_NIL] THEN CONJ_TAC THENL
       [UNIFY_REFL_TAC;DISCHARGE_MEMACCESS_INBOUNDS_TAC];
      MONOTONE_MAYCHANGE_TAC]);;

let RV32_INDCPA_KEYPAIR_PACK_RHO_K2 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RHO_RULE 2 MLKEM_NATIVE_POLYVEC_TOBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;
let RV32_INDCPA_KEYPAIR_PACK_RHO_K3 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RHO_RULE 3 MLKEM_NATIVE_POLYVEC_TOBYTES_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;
let RV32_INDCPA_KEYPAIR_PACK_RHO_K4 = assuming_proofs (fun () -> RV32_INDCPA_KEYPAIR_PACK_RHO_RULE 4 MLKEM_NATIVE_POLYVEC_TOBYTES_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE);;
