(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_middle_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_decode_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_mu_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_extmu_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_hash_abi_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/keypair_layout_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_44_api.ml";;

let MLDSA_VERIFY44_RESULT_STMT =
 `!sg key mu.
    let z = mld_polyvec_unpack 576 mld_polyz_unpack_17 (\j. sg(32+j)) in
    let hb = \j. sg(2336+j) in
    let rho = num_of_bytelist(list_of_seq key 32) in
    let c = num_of_bytelist(list_of_seq sg 32) in
    let rows = mld_polyvec_pack 192 mld_polyw1_pack_88
         (mld_polyvec (mld_verify_w1 4 mld_poly_use_hint_88 rho
             (mld_polyvec_map mld_poly_ntt z) (mld_poly_ntt (mld_poly_challenge 39 32 c)) key 80 hb)) in
    mldsa_verify44_ok sg key mu <=>
      mld_polyvec_chknorm 4 z (word 130994)=word 0 /\
      (!i. i<4 ==> mld_unpack_hints_ret 80 4 hb i=word 0) /\
      (!i. i<32 ==> sg i = mld_shake256_byte 832
                            (mu+2 EXP 512 * num_of_bytelist(list_of_seq rows 768)) i)`;;

let MLDSA_VERIFY44_RESULT = assume_spec MLDSA_VERIFY44_RESULT_STMT;;

let MLDSA_VERIFY_INTERNAL_44_BODY_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp base ra pk sig msg pre ext (key:num->byte) (sg:num->byte)
      (p:byte list) (m:byte list) external_mu (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 16 base /\
    aligned 4 mc /\ aligned 4 mf /\ aligned 4 ra /\ LENGTH p<2 EXP 32 /\ LENGTH m<2 EXP 32 /\
    mld_matrix_terminates 4 4 (num_of_bytelist(list_of_seq key 32)) /\
    mld_poly_challenge_terminates 39 32 (num_of_bytelist(list_of_seq sg 32)) /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 32),0x6060]
       [word pc,libmldsa_size;pk,1312;sig,2420;ea,el;word_add base (word 0x7bc),52;
        pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64)]
    ==> ?delta. !e r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+0xb17c) /\ read SP s = sp /\ read S0 s = word_add base (word 0x7f0) /\
           read S1 s = pk /\ read S2 s = sig /\ read S4 s = msg /\ read S5 s = word(LENGTH m) /\
           read S6 s = word(LENGTH p) /\ read S7 s = pre /\ read S8 s = ext /\
           read S9 s = word_add sp (word 0x5c3c) /\
           read(memory :> bytes32(word_add base (word 0x7ec))) s = ra /\
           read(memory :> bytes32(word_add base (word 0x7e8))) s = r0 /\
           read(memory :> bytes32(word_add base (word 0x7e4))) s = r1 /\
           read(memory :> bytes32(word_add base (word 0x7e0))) s = r2 /\
           read(memory :> bytes32(word_add base (word 0x7dc))) s = r3 /\
           read(memory :> bytes32(word_add base (word 0x7d8))) s = r4 /\
           read(memory :> bytes32(word_add base (word 0x7d4))) s = r5 /\
           read(memory :> bytes32(word_add base (word 0x7d0))) s = r6 /\
           read(memory :> bytes32(word_add base (word 0x7cc))) s = r7 /\
           read(memory :> bytes32(word_add base (word 0x7c8))) s = r8 /\
           read(memory :> bytes32(word_add base (word 0x7c4))) s = r9 /\
           read(memory :> bytes32(word_add base (word 0x7c0))) s = r10 /\
           read(memory :> bytes32(word_add base (word 0x7bc))) s = r11 /\
           (!i. i<1312 ==> read(memory :> bytes8(word_add pk (word i))) s = key i) /\
           (!i. i<2420 ==> read(memory :> bytes8(word_add sig (word i))) s = sg i) /\
           (!i. i<32 ==> read(memory :> bytes8(word_add sp (word(0x5c40+i)))) s = sg i) /\
           (if ext=word 0 then
             read(memory :> bytes(pre,LENGTH p)) s = num_of_bytelist p /\
             read(memory :> bytes(msg,LENGTH m)) s = num_of_bytelist m
            else read(memory :> bytes(msg,64)) s = external_mu) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\ read SP s = word_add base (word 0x7f0) /\
           read S0 s = r0 /\ read S1 s = r1 /\ read S2 s = r2 /\ read S3 s = r3 /\
           read S4 s = r4 /\ read S5 s = r5 /\ read S6 s = r6 /\ read S7 s = r7 /\
           read S8 s = r8 /\ read S9 s = r9 /\ read S10 s = r10 /\ read S11 s = r11 /\
           C_RETURN s = (if mldsa_verify44_ok sg key (mldsa_verify44_mu ext key p m external_mu)
                         then word 0 else word 0xfffffffa) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
             [word_sub sp (word 5072),5072;word_add sp (word 32),0x6060;word_add base (word 0x7bc),52;
              pk,1312;sig,2420;pre,LENGTH p;msg,(if ext=word 0 then LENGTH m else 64);
              ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
             [word_sub sp (word 5072),5072;word_add sp (word 32),0x6060])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);
                  memory :> bytes(word_add sp (word 32),0x6060)])`;;

let MLDSA_VERIFY_INTERNAL_44_BODY = assume_spec MLDSA_VERIFY_INTERNAL_44_BODY_STMT;;
