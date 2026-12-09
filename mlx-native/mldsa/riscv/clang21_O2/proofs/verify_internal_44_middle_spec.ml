(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_rows_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_transform_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_matrix_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_challenge_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/verify_internal_44_ntt_spec.ml";;

let MLDSA_VERIFY_INTERNAL_44_MIDDLE_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
    !pc sp pk sig rho key z challenge hb (mr:int32).
    aligned 4096 (word pc:int32) /\ pc+libmldsa_size<=2 EXP 32 /\ aligned 16 sp /\ aligned 4 mc /\ aligned 4 mf /\
    mld_matrix_terminates 4 4 rho /\ mld_poly_challenge_terminates 39 32 challenge /\
    ALLPAIRS nonoverlapping [word_sub sp (word 5072),5072;word_add sp (word 32),0x5f80]
        [word pc,libmldsa_size;pk,1312;word_add sig (word 2336),84;ea,el]
    ==> ?delta. !e.
    ensures riscv
      (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val mr)) /\
           read PC s = word(pc+0xb2c4) /\ read SP s = sp /\ read S1 s = pk /\ read S2 s = sig /\
           (!i. i<1024 ==> read(memory :> bytes32(word_add (word_add sp (word 0x4c20)) (word(4*i)))) s = z i) /\
           read(memory :> bytes(pk,32)) s = rho /\
           read(memory :> bytes(word_add sp (word 0x5c40),32)) s = challenge /\
           (!j. j<1312 ==> read(memory :> bytes8(word_add pk (word j))) s = key j) /\
           (!j. j<84 ==> read(memory :> bytes8(word_add sig (word(2336+j)))) s = hb j) /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. let good = !i. i<4 ==> mld_unpack_hints_ret 80 4 hb i = word 0 in
           let rows = mld_polyvec_pack 192 mld_polyw1_pack_88
              (mld_polyvec (mld_verify_w1 4 mld_poly_use_hint_88 rho
                (mld_polyvec_map mld_poly_ntt z) (mld_poly_ntt (mld_poly_challenge 39 32 challenge)) key 80 hb)) in
           read PC s = word(pc+(if good then 0xb414 else 0xb55c)) /\
           (good ==> !j. j<768 ==> read(memory :> bytes8(word_add sp (word(0x5ca0+j)))) s = rows j) /\
           read events s = APPEND delta e /\
           memaccess_inbounds delta
            [word_sub sp (word 5072),5072;word_add sp (word 32),0x5f80;pk,1312;word_add sig (word 2336),84;
             ea,el;word(pc + rodata_mld_KeccakF_RoundConstants),192;word(pc + rodata_mld_zetas),1024;word(pc + got_memset),4;word(pc + got_memcpy),4]
            [word_sub sp (word 5072),5072;word_add sp (word 32),0x5c00;word_add sp (word 0x5ca0),768])
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [S4;S5;S6] ,,
       MAYCHANGE [memory :> bytes(word_sub sp (word 5072),5072);
                  memory :> bytes(word_add sp (word 32),0x5c00);
                  memory :> bytes(word_add sp (word 0x5ca0),768)])`;;

let MLDSA_VERIFY_INTERNAL_44_MIDDLE = assume_spec MLDSA_VERIFY_INTERNAL_44_MIDDLE_STMT;;
