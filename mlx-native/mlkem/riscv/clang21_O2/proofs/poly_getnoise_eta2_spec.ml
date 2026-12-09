(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;

needs "mlkem/riscv/lib/dec_correct_spec.ml";;

let rv32_noise_eta2_full_statement symbol =
  vsubst[mk_small_numeral(layout symbol),`entry:num`]
  `!mf ea el ev. memset_full_contract mf ea el ev ==>
    ?f. !e r seed sd nonce pc mc mr sp ra.
      let depth = if aligned 32 sp then 848 else 864 in
      let frame = word_sub sp (word depth),depth in
      aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
      aligned 16 sp /\ aligned 4 mf /\ aligned 4 ra /\ aligned 2 r /\ LENGTH sd = 32 /\
      nonoverlapping (r,512) frame /\
      ALLPAIRS nonoverlapping [r,512;frame] [seed,32;word pc,libmlkem_size;ea,el] ==>
      ensures riscv
        (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc mc (val mf) mr) /\
             read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
             C_ARGUMENTS [r;seed;nonce] s /\ read(memory :> bytes(seed,32)) s = num_of_bytelist sd /\
             read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
        (\s. read PC s = ra /\
             (!i. i<256 ==> let x = ival(read(memory :> bytes16(word_add r (word(2*i)))) s) in
                (x == coeff i (mlkem_cbd 2 (mlkem_prf 2 sd (word_zx nonce)))) (mod &3329) /\ abs x <= &2) /\
             (?es. read events s = APPEND es e /\ es = f r seed pc sp ra /\
               memaccess_inbounds es [r,512;frame;seed,32;ea,el;word(pc+got_memset),4;
                                      word(pc+rodata_mlk_KeccakF_RoundConstants),192] [r,512;frame]))
        (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,512); memory :> bytes frame])`;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise_eta2_full_statement "mlkem512_poly_getnoise_eta2";;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise_eta2_full_statement "mlkem1024_poly_getnoise_eta2";;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let rv32_noise_eta2_observe mode stmt = match mode with
  | Dec_joint -> stmt
  | Dec_functional -> dec_correct_stmt stmt
  | Dec_safety -> subst [`memset_safety_contract`,`memset_full_contract`]
      (dec_safe_stmt stmt ["sd"] (fun q -> [hd q;last q]));;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_noise_eta2_observe Dec_functional MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_noise_eta2_observe Dec_safety MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  rv32_noise_eta2_observe Dec_functional MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  rv32_noise_eta2_observe Dec_safety MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA2_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
