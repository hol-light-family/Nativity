(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_extmu_common.ml";;

(* The lemmas of mldsa/lib bind S1, S2 and T0, which also name RV32
   registers, as variables: hide the registers while they are read. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/lib/mldsa_native_fips204_sign.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

(* ------------------------------------------------------------------------- *)
(* The message representative mu of mld_sign_signature_internal, as a list   *)
(* of 64 bytes, for all three parameter sets: H(tr || pre || m, 64) for the  *)
(* key skl, whose bytes 64 to 127 are tr, and the message ml with the        *)
(* prefix prel if ext = 0, and the first 64 bytes of the message (an         *)
(* external mu) otherwise. RV32_MLDSA_MU_SIGN_MU states that for ext = 0 it  *)
(* is the mu of the AArch64 and x86 statements, mld_sign_mu of               *)
(* mldsa/model/mldsa_native_sign.ml.                                         *)
(* ------------------------------------------------------------------------- *)

let rv32_mldsa_mu = new_definition
 `rv32_mldsa_mu (ext:int32) skl ml prel =
    if ext = word 0 then mldsa_h (APPEND (mldsa_slice 64 64 skl) (APPEND prel ml)) 64
    else mldsa_slice 0 64 ml`;;

let RV32_MLDSA_MU_SIGN_MU = prove
 (`!skl ml prel:byte list.
        rv32_mldsa_mu (word 0) skl ml prel =
        bytelist_of_num 64
         (mld_sign_mu (\j. EL (64 + j) skl)
                      (LENGTH prel) (num_of_bytelist prel)
                      (LENGTH ml) (num_of_bytelist ml))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rv32_mldsa_mu; mldsa_slice] THEN
  MP_TAC(SPECL [`\j. EL (64 + j) (skl:byte list)`;
                `LENGTH(prel:byte list)`; `num_of_bytelist(prel:byte list)`;
                `LENGTH(ml:byte list)`; `num_of_bytelist(ml:byte list)`]
               MLD_FIPS204_SIGN_MU) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM EXP_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[NUM_OF_BYTELIST_BOUND];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST]]);;

let mldsa_sign_core_ty = `:num->int32->int32->int32->int32->num->num->bool`;;

let mldsa_signing_core level callee name =
  let symbol = try mk_mconst(name,mldsa_sign_core_ty) with Failure _ -> mk_var(name,mldsa_sign_core_ty) in
  let inst = (symbol,mk_var("core",mldsa_sign_core_ty)) ::
             (mk_small_numeral callee,`callee:num`) :: mldsa_signing_model level in
  new_definition (rhs(concl(DEPTH_CONV BETA_CONV (vsubst inst
  `(core:num->int32->int32->int32->int32->num->num->bool) depth (mf:int32) (mc:int32) (mr:int32) ea el ev <=>
  ?de. !e sig m mlen pre prelen coins sk ext skl ml prel rndl pc sp ra.
   aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\
   aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
   mlen < 2 EXP 32 /\ prelen < 2 EXP 32 /\ (~(ext = word 0) ==> 64 <= mlen) /\
   LENGTH skl = skbytes /\ LENGTH ml = mlen /\ LENGTH prel = prelen /\ LENGTH rndl = 32 /\
   s2_ok (skl:byte list) /\
   nonoverlapping (sig,sigbytes) (word_sub sp (word depth),depth) /\
   ALLPAIRS nonoverlapping [sig,sigbytes; word_sub sp (word depth),depth]
     [m,mlen; pre,prelen; sk,skbytes; coins,32; word pc,libmldsa_size; ea,el]
   ==> ensures riscv
    (\s. ALL (\(a,bs). bytes_loaded s a bs)
           (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
         read PC s = word(pc + callee) /\ read SP s = sp /\ read RA s = ra /\
         C_ARGUMENTS [sig;m;word mlen;pre;word prelen;coins;sk;ext] s /\
         read (memory :> bytes(ea,el)) s = ev /\
         read (memory :> bytes(m,mlen)) s = num_of_bytelist ml /\
         read (memory :> bytes(pre,prelen)) s = num_of_bytelist prel /\
         read (memory :> bytes(sk,skbytes)) s = num_of_bytelist skl /\
         read (memory :> bytes(coins,32)) s = num_of_bytelist rndl /\ read events s = e)
    (\s. read PC s = ra /\
         (C_RETURN s = word 0 \/ C_RETURN s = word 0xfffffffc) /\
         (~(C_RETURN s = word 0) ==> read (memory :> bytes(sig,sigbytes)) s = 0) /\
         (word_zx (C_RETURN s), read (memory :> bytes(sig,sigbytes)) s) =
           mld_sign_status (mldsa_sign_mu params (SOME (mld_max_signing_attempts l))
                             skl (rv32_mldsa_mu ext skl ml prel) rndl) /\
         (?e2. read events s = APPEND e2 e /\
               e2 = de sig m mlen pre prelen sk coins ext (mld_sk_rho (\j. EL j skl))
                 ((declass:(num->byte)->num->num->num->num#num#(num->int32)#(num->byte)) (\j. EL j skl)
                       (num_of_bytelist(rv32_mldsa_mu ext skl ml prel))
                       (num_of_bytelist rndl)) pc sp ra /\
               memaccess_inbounds e2 [sig,sigbytes; m,mlen; pre,prelen; sk,skbytes; coins,32;
                 word_sub sp (word depth),depth;
                 word(pc + rodata_mld_KeccakF_RoundConstants),192; word(pc + rodata_mld_zetas),1024;
                 word(pc + got_memset),4; word(pc + got_memcpy),4; ea,el]
                 [sig,sigbytes; word_sub sp (word depth),depth]))
    (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
     MAYCHANGE [memory :> bytes(sig,sigbytes); memory :> bytes(word_sub sp (word depth),depth)])`))));;

let mldsa_signing_wrapper_statement level entry core template =
  let symbol = fst(strip_comb(lhs(concl(SPEC_ALL core)))) in
  let inst = (symbol,mk_var("core",mldsa_sign_core_ty)) ::
             (mk_small_numeral entry,`entry:num`) :: mldsa_signing_model level in
  rhs(concl(DEPTH_CONV BETA_CONV (vsubst inst template)));;
