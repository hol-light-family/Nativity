(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/enc_derand_spec.ml";;
needs "lib/riscv/relative.ml";;

(* C_ARGUMENTS orders the buffers as ciphertext, message, key, randomness.
   Only rho, the 32-byte suffix of the key, is sampled to form the matrix.
   The caller aligns SP to 32. The second depth covers other ABI callers. *)

let indcpa_enc_full_stmt level ctbytes depth =
  let k = level/256 in
  let stmt = vsubst [parse_term ("mlkem" ^ string_of_int level),`params:num#num#num#num#num`;
          mk_small_numeral k,`k:num`; mk_small_numeral (384*k),`packed:num`;
          mk_small_numeral(384*k+32),`pkbytes:num`; mk_small_numeral ctbytes,`ctbytes:num`;
          mk_small_numeral depth,`depth0:num`; mk_small_numeral(depth+16),`depth16:num`;
          mk_small_numeral(layout("mlkem" ^ string_of_int level ^ "_indcpa_enc")),`entry:num`]
  `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
     ?f. !e ct msg pk coins ek m r pc mr sp ra.
       let depth = if aligned 32 sp then depth0 else depth16 in
       aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
       aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
       ((k = 3 \/ k = 4) ==> nonoverlapping (word 0,1) (word_sub sp (word depth),depth)) /\
       LENGTH ek = pkbytes /\ LENGTH m = 32 /\ LENGTH r = 32 /\
       (!i j. i < k /\ j < k ==> mlkem_samplentt_terminates
         (APPEND (mlkem_slice packed 32 ek) [word j;word i])) /\
       nonoverlapping (pk,pkbytes) (word pc,libmlkem_size) /\
       nonoverlapping (ct,ctbytes) (word_sub sp (word depth),depth) /\
       ALLPAIRS nonoverlapping [ct,ctbytes; word_sub sp (word depth),depth]
         [msg,32; pk,pkbytes; coins,32; word pc,libmlkem_size; ea,el]
       ==> ensures riscv
            (\s. ALL (\(a,bs). bytes_loaded s a bs)
                   (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
                 read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
                 C_ARGUMENTS [ct;msg;pk;coins] s /\ read events s = e /\
                 read (memory :> bytes(ea,el)) s = ev /\
                 read (memory :> bytes(pk,pkbytes)) s = num_of_bytelist ek /\
                 read (memory :> bytes(msg,32)) s = num_of_bytelist m /\
                 read (memory :> bytes(coins,32)) s = num_of_bytelist r)
            (\s. read PC s = ra /\ C_RETURN s = word 0 /\
                 read (memory :> bytes(ct,ctbytes)) s = num_of_bytelist(kpke_encrypt params ek m r) /\
                 (?e2. read events s = APPEND e2 e /\
                       e2 = f ct msg pk coins (mlkem_slice packed 32 ek) pc sp ra /\
                       memaccess_inbounds e2
                        [msg,32; pk,pkbytes; coins,32; ct,ctbytes; word_sub sp (word depth),depth;
                         word(pc+got_memset),4; word(pc+got_memcpy),4; ea,el;
                         word(pc+rodata_mlk_KeccakF_RoundConstants),192; word(pc+rodata_mlk_zetas),256]
                        [ct,ctbytes; word_sub sp (word depth),depth]))
            (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [memory :> bytes(ct,ctbytes); memory :> bytes(word_sub sp (word depth),depth)])` in
  rhs(concl(DEPTH_CONV let_CONV stmt));;

let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  indcpa_enc_full_stmt 512 768 11648;;
let MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_INDCPA_ENC_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  indcpa_enc_full_stmt 768 1088 16832;;
let MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_INDCPA_ENC_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  indcpa_enc_full_stmt 1024 1568 22400;;
let MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_INDCPA_ENC_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
