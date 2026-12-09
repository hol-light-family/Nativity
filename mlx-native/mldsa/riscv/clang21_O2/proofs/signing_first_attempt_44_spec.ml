(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/signing_initialize_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_matrix_return_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/signing_loop_fips204_44_spec.ml";;

needs "mldsa/riscv/clang21_O2/proofs/matrix_expand_44_spec.ml";;

(* The public rho selects the matrix rejection trace before the rest of
   the key is supplied. A 32-byte seed satisfies the FIPS termination
   lemma for all sixteen matrix polynomials. *)
let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT_STMT =
 `!mc mf ea el ev. memcpy_full_contract mc ea el ev /\ memset_full_contract mf ea el ev ==>
   !pc restore work sig m n pre k coins sk ext rb rho.
    aligned 4096 (word pc:int32) /\ pc + libmldsa_size <= 2 EXP 32 /\ aligned 16 restore /\
    word_and (word_sub restore (word 0xa490)) (word 4294967264) = work /\
    rho < 2 EXP 256 /\ aligned 4 mc /\ aligned 4 mf /\ n < 2 EXP 32 /\ k < 2 EXP 32 /\ (~(ext = word 0:int32) ==> 64 <= n) /\
    PAIRWISE nonoverlapping [word_sub work (word 5072),5072;work,0x7120;word_add restore (word 1980),52] /\
    ALLPAIRS nonoverlapping [word_sub work (word 5072),5072;work,0x7120;word_add restore (word 1980),52]
                            [sig,2420;m,n;pre,k;coins,32;sk,2560;word pc,libmldsa_size;ea,el]
    ==> ?delta. !e skl ml prel rndl saved ra.
        mld_sk_rho (\j. EL j skl) = rho /\ LENGTH skl = 2560 /\ LENGTH ml = n /\ LENGTH prel = k /\ LENGTH rndl = 32 ==>
      ensures riscv
        (\s. ALL (\(a,b). bytes_loaded s a b) (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
             read PC s = word(pc + mldsa44_signature_internal) /\ read SP s = word_add restore (word 2032) /\
             read RA s = ra /\ C_ARGUMENTS [sig;m;word n;pre;word k;coins;sk;ext] s /\
             read S0 s = saved 0 /\
             read S1 s = saved 1 /\
             read S2 s = saved 2 /\
             read S3 s = saved 3 /\
             read S4 s = saved 4 /\
             read S5 s = saved 5 /\
             read S6 s = saved 6 /\
             read S7 s = saved 7 /\
             read S8 s = saved 8 /\
             read S9 s = saved 9 /\
             read S10 s = saved 10 /\
             read S11 s = saved 11 /\
             read(memory :> bytes(m,n)) s = num_of_bytelist ml /\ read(memory :> bytes(pre,k)) s = num_of_bytelist prel /\
             read(memory :> bytes(coins,32)) s = num_of_bytelist rndl /\ read(memory :> bytes(sk,2560)) s = num_of_bytelist skl /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. ALL (\(a,b). bytes_loaded s a b)
                  (rv32im_mldsa_multilevel_O2_image pc (val mc) (val mf) (val(rb:int32))) /\
             rv32_mldsa44_loop_head pc 0 (APPEND delta e) s /\ read SP s = work /\
             read S0 s = word_add restore (word 2032) /\ read S1 s = sig /\
             read S3 s = word_add work (word 0x70a0) /\ read S4 s = word_add work (word 0x70e0) /\
             read S6 s = word 130994 /\ read S7 s = word_add work (word 0x7520) /\
             read S8 s = word_add work (word 0xac3c) /\ read S9 s = word_add work (word 0x9c20) /\
             read S11 s = word_add work (word 0x2420) /\
             read(memory :> bytes32(word_add work (word 28))) s = word 95154 /\
             read(memory :> bytes32(word_add work (word 24))) s = word_add work (word 0x2820) /\
             read(memory :> bytes32(word_add work (word 20))) s = word_add work (word 0xa420) /\
             read(memory :> bytes32(word_add work (word 16))) s = word_add work (word 0x2c20) /\
             read(memory :> bytes32(word_add work (word 12))) s = word_add work (word 0xa820) /\
             (!i. i<4096 ==> read(memory :> bytes32(word_add (word_add work (word 0x3020)) (word(4*i)))) s =
                              mld_polyvec_matrix_expand 4 rho i) /\
             read(memory :> bytes32(word_add restore (word 2028))) s = ra /\
             read(memory :> bytes32(word_add restore (word 2024))) s = saved 0 /\
             read(memory :> bytes32(word_add restore (word 2020))) s = saved 1 /\
             read(memory :> bytes32(word_add restore (word 2016))) s = saved 2 /\
             read(memory :> bytes32(word_add restore (word 2012))) s = saved 3 /\
             read(memory :> bytes32(word_add restore (word 2008))) s = saved 4 /\
             read(memory :> bytes32(word_add restore (word 2004))) s = saved 5 /\
             read(memory :> bytes32(word_add restore (word 2000))) s = saved 6 /\
             read(memory :> bytes32(word_add restore (word 1996))) s = saved 7 /\
             read(memory :> bytes32(word_add restore (word 1992))) s = saved 8 /\
             read(memory :> bytes32(word_add restore (word 1988))) s = saved 9 /\
             read(memory :> bytes32(word_add restore (word 1984))) s = saved 10 /\
             read(memory :> bytes32(word_add restore (word 1980))) s = saved 11 /\
             read(memory :> bytes(word_add work (word 0x7020),32)) s = mld_sk_rho (\j. EL j skl) /\
             read(memory :> bytes(word_add work (word 0x70a0),64)) s = num_of_bytelist(rv32_mldsa_mu ext skl ml prel) /\
             read(memory :> bytes(word_add work (word 0x70e0),64)) s = mld_sign_rhoprime (\j. EL (32+j) skl)
                (num_of_bytelist rndl) (num_of_bytelist(rv32_mldsa_mu ext skl ml prel)) /\
             (!j. j<1024 ==> read(memory :> bytes32(word_add (word_add work (word 0x2020)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_s1 mld_polyeta_unpack_2 96 (\j. EL j skl)) j) /\
             (!j. j<1024 ==> read(memory :> bytes32(word_add (word_add work (word 0x20)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_s2 4 mld_polyeta_unpack_2 96 (\j. EL j skl)) j) /\
             (!j. j<1024 ==> read(memory :> bytes32(word_add (word_add work (word 0x1020)) (word(4*j)))) s =
                mld_polyvec_map mld_poly_ntt (mld_sk_t0 4 4 96 (\j. EL j skl)) j) /\
             memaccess_inbounds delta [work,0x7120;word_sub work (word 5072),5072;word_add restore (word 1980),52;
                        m,n;pre,k;coins,32;sk,2560;word(pc + rodata_mld_zetas),1024;word(pc + rodata_mld_KeccakF_RoundConstants),192;
                        word(pc + got_memset),4;word(pc + got_memcpy),4;ea,el]
                       [work,0x7120;word_sub work (word 5072),5072;word_add restore (word 1980),52])
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [SP;S0;S1;S2;S3;S4;S5;S6;S7;S8;S9;S10;S11] ,,
         MAYCHANGE [memory :> bytes(work,0x7120);memory :> bytes(word_sub work (word 5072),5072);
                    memory :> bytes(word_add restore (word 1980),52)])`;;

let MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT = assume_spec MLDSA_NATIVE_SIGNATURE_INTERNAL_44_CLANG21_O2_ENTRY_TO_FIRST_ATTEMPT_STMT;;
