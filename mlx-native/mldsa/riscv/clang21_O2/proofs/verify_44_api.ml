(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_libc_spec.ml";;

needs "mldsa/riscv/lib/mldsa_native.ml";;

needs "mldsa/model/mldsa_native_sign.ml";;

needs "mldsa/model/mldsa_native_rounding.ml";;

needs "mldsa/model/mldsa_native_packing.ml";;

needs "mldsa/model/mldsa_native_errors.ml";;

needs "mldsa/model/mldsa_native_prefix.ml";;

(* The lemmas of mldsa/lib bind S1, S2 and T0, which also name RV32
   registers, as variables: hide the registers while they are read. *)
let mldsa_rv32_hidden_registers =
  filter (fun n -> not(is_hidden n)) ["S1";"S2";"T0"];;

do_list hide_constant mldsa_rv32_hidden_registers;;

needs "mldsa/lib/mldsa_native_fips204_verify.ml";;

do_list unhide_constant mldsa_rv32_hidden_registers;;

let mldsa_verify44_mu = new_definition
 `mldsa_verify44_mu (ext:int32) key prefix msg mu =
    if ext=word 0 then
       num_of_bytelist(mldsa_h (APPEND (mldsa_h (list_of_seq key 1312) 64) (APPEND prefix msg)) 64)
    else mu`;;

let mldsa_verify44_ok = new_definition
 `mldsa_verify44_ok (sg:num->byte) key mu <=>
     mld_verify_internal_ok 4 4 32 mld_polyz_unpack_17 576 130994 mld_poly_use_hint_88
       mld_polyw1_pack_88 192 80 39 sg key mu`;;

let mldsa_verify44_pure_prefix = new_definition
 `mldsa_verify44_pure_prefix (ctx:byte list) =
    CONS (word 0) (CONS (word(LENGTH ctx)) ctx)`;;

(* ------------------------------------------------------------------------- *)
(* For ext = 0, mldsa_verify44_mu is the mu of the AArch64 and x86           *)
(* statements, mld_verify_mu of mldsa/model/mldsa_native_sign.ml, and        *)
(* mldsa_verify44_pure_prefix is their prefix of the pure verify,            *)
(* mld_domain_separation_prefix 0 of mldsa/model/mldsa_native_prefix.ml.     *)
(* ------------------------------------------------------------------------- *)

let MLDSA_VERIFY44_MU_VERIFY_MU = prove
 (`!key prefix msg mu.
        mldsa_verify44_mu (word 0) key prefix msg mu =
        mld_verify_mu 1312 key (LENGTH prefix) (num_of_bytelist prefix)
                      (LENGTH msg) (num_of_bytelist msg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_verify44_mu] THEN
  MP_TAC(SPECL [`1312`; `key:num->byte`;
                `LENGTH(prefix:byte list)`; `num_of_bytelist(prefix:byte list)`;
                `LENGTH(msg:byte list)`; `num_of_bytelist(msg:byte list)`]
               MLD_FIPS204_VERIFY_MU) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM EXP_EXP] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[NUM_OF_BYTELIST_BOUND];
    REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN MATCH_MP_TAC MOD_LT THEN
    SUBGOAL_THEN `256 EXP 64 = 2 EXP 512` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[MLD_FIPS204_VERIFY_MU_BOUND]]]);;

let MLDSA_VERIFY44_PURE_PREFIX_DOMAIN_SEPARATION = prove
 (`!ctx. mldsa_verify44_pure_prefix ctx = mld_domain_separation_prefix 0 ctx []`,
  REWRITE_TAC[mldsa_verify44_pure_prefix; mld_domain_separation_prefix]);;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x74a0),0x74a0))
       [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify44_ok sg key (mldsa_verify44_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x74a0),0x74a0;
              pk,1312;sig,2420;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x74a0),0x74a0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x74a0),0x74a0)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig muaddr key sg mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x74a0),0x74a0))
       [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;muaddr,64]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_extmu) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;muaddr;pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(muaddr,64)) s = mu /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify44_ok sg key mu then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x74a0),0x74a0;pk,1312;sig,2420;muaddr,64;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x74a0),0x74a0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x74a0),0x74a0)])`;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg ctx key sg (m:byte list) (context:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH m<2 EXP 32 /\ LENGTH context<2 EXP 32 /\
    mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32)) /\
    ALL (nonoverlapping (word_sub incoming (word 30256),30256))
        [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;msg,LENGTH m;ctx,LENGTH context]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH context);pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH context)) s = num_of_bytelist context /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s =
             (if 255<LENGTH context then word 0xfffffff7
              else if mldsa_verify44_ok sg key
                (mldsa_verify44_mu (word 0) key (mldsa_verify44_pure_prefix context) m 0)
              then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 30256),30256;pk,1312;sig,2420;msg,LENGTH m;ctx,LENGTH context;
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 30256),30256])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 30256),30256)])`;;

let mldsa44_verify_projection keep_trace full =
  let imports,body = strip_forall full in
  let contracts,invocation = dest_imp body in
  let args,body = strip_forall invocation in
  let layout,trace = dest_imp body in
  let delta,body = dest_exists trace in
  let e,statement = dest_forall body in
  let arch = fst(strip_comb statement) in
  let step,pre,post,frame =
    match snd(strip_comb statement) with
    | [step;pre;post;frame] -> step,pre,post,frame
    | _ -> failwith "verifier contract" in
  let remove labels predicate =
    let state,body = dest_abs predicate in
    let unwanted clause =
      can (find_term(fun t -> is_const t && mem (name_of t) labels)) clause in
    mk_abs(state,list_mk_conj(filter (fun clause -> not(unwanted clause)) (conjuncts body))) in
  let projected =
    if keep_trace then
      mk_exists(delta,mk_forall(e,list_mk_comb(arch,[step;pre;remove ["C_RETURN"] post;frame])))
    else list_mk_comb(arch,[step;remove ["events"] pre;remove ["events";"memaccess_inbounds"] post;frame]) in
  list_mk_forall(imports,mk_imp(contracts,list_mk_forall(args,mk_imp(layout,projected))));;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_IMPORT_STMT =
  mldsa44_verify_projection false MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_IMPORT_STMT =
  mldsa44_verify_projection true MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT;;

let MLDSA_NATIVE_VERIFY_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg ctx key sg (m:byte list) (context:byte list) (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH m<2 EXP 32 /\ LENGTH context<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 30256),30256))
        [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;msg,LENGTH m;ctx,LENGTH context]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);ctx;word(LENGTH context);pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m /\
           read(memory :> bytes(ctx,LENGTH context)) s = num_of_bytelist context /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = word_zx (mld_verify_status
             (mldsa_verify mldsa44 (list_of_seq key 1312) m (list_of_seq sg 2420) context)))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 30256),30256)])`;;

let MLDSA_NATIVE_VERIFY_EXTMU_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig muaddr key sg mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\
    ALL (nonoverlapping (word_sub incoming (word 0x74a0),0x74a0))
       [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;muaddr,64]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_extmu) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;muaddr;pk] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           read(memory :> bytes(muaddr,64)) s = mu /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = word_zx (mld_verify_status
             (mldsa_verify_mu mldsa44 (list_of_seq key 1312)
                (bytelist_of_num 64 mu) (list_of_seq sg 2420))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x74a0),0x74a0)])`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_44_CLANG21_O2_IMAGE_SUBROUTINE_FIPS204_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    ALL (nonoverlapping (word_sub incoming (word 0x74a0),0x74a0))
       [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa44_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = word_zx (mld_verify_status
             (if ext=word 0 then
                mldsa_verify_internal mldsa44 (list_of_seq key 1312)
                  (APPEND p m) (list_of_seq sg 2420)
              else mldsa_verify_mu mldsa44 (list_of_seq key 1312)
                  (bytelist_of_num 64 external_mu) (list_of_seq sg 2420))))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x74a0),0x74a0)])`;;
