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

let mldsa_verify65_mu = new_definition
 `mldsa_verify65_mu (ext:int32) key prefix msg mu =
    if ext=word 0 then
       num_of_bytelist(mldsa_h (APPEND (mldsa_h (list_of_seq key 1952) 64) (APPEND prefix msg)) 64)
    else mu`;;

(* ------------------------------------------------------------------------- *)
(* For ext = 0, mldsa_verify65_mu is the mu of the AArch64 and x86           *)
(* statements, mld_verify_mu of mldsa/model/mldsa_native_sign.ml.            *)
(* ------------------------------------------------------------------------- *)

let MLDSA_VERIFY65_MU_VERIFY_MU = prove
 (`!key prefix msg mu.
        mldsa_verify65_mu (word 0) key prefix msg mu =
        mld_verify_mu 1952 key (LENGTH prefix) (num_of_bytelist prefix)
                      (LENGTH msg) (num_of_bytelist msg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_verify65_mu] THEN
  MP_TAC(SPECL [`1952`; `key:num->byte`;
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

let mldsa_verify65_ok = new_definition
 `mldsa_verify65_ok (sg:num->byte) key mu <=>
     mld_verify_internal_ok 6 5 48 mld_polyz_unpack_19 640 524092 mld_poly_use_hint_32
       mld_polyw1_pack_32 128 55 49 sg key mu`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 6 5 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 49 48 (num_of_bytelist(list_of_seq sg 48)) /\
    ALL (nonoverlapping (word_sub incoming (word 0xb0c0),0xb0c0))
       [word pc,libmldsa_size;pk,1952;sig,3309;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa65_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<1952 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<3309 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify65_ok sg key (mldsa_verify65_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0xb0c0),0xb0c0;
              pk,1952;sig,3309;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0xb0c0),0xb0c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0xb0c0),0xb0c0)])`;;

let mldsa_verify87_mu = new_definition
 `mldsa_verify87_mu (ext:int32) key prefix msg mu =
    if ext=word 0 then
       num_of_bytelist(mldsa_h (APPEND (mldsa_h (list_of_seq key 2592) 64) (APPEND prefix msg)) 64)
    else mu`;;

(* ------------------------------------------------------------------------- *)
(* For ext = 0, mldsa_verify87_mu is the mu of the AArch64 and x86           *)
(* statements, mld_verify_mu of mldsa/model/mldsa_native_sign.ml.            *)
(* ------------------------------------------------------------------------- *)

let MLDSA_VERIFY87_MU_VERIFY_MU = prove
 (`!key prefix msg mu.
        mldsa_verify87_mu (word 0) key prefix msg mu =
        mld_verify_mu 2592 key (LENGTH prefix) (num_of_bytelist prefix)
                      (LENGTH msg) (num_of_bytelist msg)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mldsa_verify87_mu] THEN
  MP_TAC(SPECL [`2592`; `key:num->byte`;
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

let mldsa_verify87_ok = new_definition
 `mldsa_verify87_ok (sg:num->byte) key mu <=>
     mld_verify_internal_ok 8 7 64 mld_polyz_unpack_19 640 524168 mld_poly_use_hint_32
       mld_polyw1_pack_32 128 75 60 sg key mu`;;

let MLDSA_NATIVE_VERIFY_INTERNAL_87_CLANG21_O2_IMAGE_SUBROUTINE_FULL_IMPORT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc incoming ra pk sig msg pre ext key sg (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 incoming /\ aligned 4 ra /\
    aligned 4 mc /\ aligned 4 mf /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 8 7 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 60 64 (num_of_bytelist(list_of_seq sg 64)) /\
    ALL (nonoverlapping (word_sub incoming (word 0x121c0),0x121c0))
       [word pc,libmldsa_size;pk,2592;sig,4627;ea,el;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc + mldsa87_verify_internal) /\ read SP s = incoming /\ read RA s = ra /\
           C_ARGUMENTS [sig;msg;word(LENGTH m);pre;word(LENGTH p);pk;ext] s /\
           (!i. i<2592 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<4627 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = incoming /\
           C_RETURN s = (if mldsa_verify87_ok sg key (mldsa_verify87_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub incoming (word 0x121c0),0x121c0;
              pk,2592;sig,4627;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub incoming (word 0x121c0),0x121c0])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(word_sub incoming (word 0x121c0),0x121c0)])`;;
