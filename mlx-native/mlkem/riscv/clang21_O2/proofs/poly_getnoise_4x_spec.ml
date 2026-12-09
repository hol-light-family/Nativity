(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


needs "mlkem/riscv/clang21_O2/proofs/random_wrapper.ml";;
needs "lib/riscv/mlkem_native_libc_full.ml";;
needs "mlkem/riscv/lib/dec_correct_spec.ml";;
needs "mlkem/riscv/clang21_O2/proofs/shake256x4_noise_spec.ml";;

(* The ninth RV32 integer argument occupies a word at the incoming SP.
   The code uses its low byte as the fourth nonce. eta1_4x accepts a
   null fourth output. eta1122_4x writes every output. *)
let rv32_noise4_stmt symbol local mixed eta1 =
  let at = vsubst[mk_small_numeral(layout symbol),`entry:num`;
                  mk_small_numeral(local+1792),`deep:num`;mk_small_numeral(local+1808),`padded:num`;
                  (if mixed then `T` else `F`),`mixed:bool`;mk_small_numeral eta1,`eta1:num`] in
  at `!mf mc ea el ev. memset_full_contract mf ea el ev /\ memcpy_full_contract mc ea el ev ==>
    ?f. !e (out:num->int32) seed (sd:byte list) (nonce:num->int32) pc mr sp ra.
    let depth = if aligned 32 sp then deep else padded in
    let frame = word_sub sp (word depth),depth in
    let fourth = if mixed \/ ~(out 3 = word 0) then 512 else 0 in
    let writes = [out 0,512; out 1,512; out 2,512; out 3,fourth; frame] in
    aligned 4096 (word pc:int32) /\ pc+libmlkem_size <= 2 EXP 32 /\
    aligned 16 sp /\ aligned 4 ra /\ aligned 4 mf /\ aligned 4 mc /\
    LENGTH sd = 32 /\ (!j. j < 4 ==> aligned 2 (out j)) /\
    PAIRWISE nonoverlapping writes /\
    ALLPAIRS nonoverlapping writes [seed,32; sp,4; word pc,libmlkem_size; ea,el]
    ==> ensures riscv
      (\s. ALL (\(a,bs). bytes_loaded s a bs) (rv32im_mlkem_multilevel_O2_image pc (val mc) (val mf) mr) /\
           read PC s = word(pc+entry) /\ read SP s = sp /\ read RA s = ra /\
           C_ARGUMENTS [out 0;out 1;out 2;out 3;seed;nonce 0;nonce 1;nonce 2] s /\
           read(memory :> bytes32 sp) s = nonce 3 /\
           read(memory :> bytes(seed,32)) s = num_of_bytelist sd /\
           read(memory :> bytes(ea,el)) s = ev /\ read events s = e)
      (\s. read PC s = ra /\
           (!j i. j < 4 /\ (j < 3 \/ fourth = 512) /\ i < 256 ==>
             let eta = if mixed /\ 2 <= j then 2 else eta1 in
             let x = ival(read(memory :> bytes16(word_add (out j) (word(2*i)))) s) in
             (x == coeff i (mlkem_cbd eta (mlkem_prf eta sd (word_zx(nonce j))))) (mod &3329) /\
             abs x <= &eta) /\
           (?es. read events s = APPEND es e /\ es = f (out 0) (out 1) (out 2) (out 3) seed pc sp ra /\
                 memaccess_inbounds es (APPEND writes [seed,32; sp,4; ea,el; word(pc+got_memset),4;
                    word(pc+got_memcpy),4; word(pc+rodata_mlk_KeccakF_RoundConstants),192]) writes))
      (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(out 0,512); memory :> bytes(out 1,512);
        memory :> bytes(out 2,512); memory :> bytes(out 3,fourth); memory :> bytes frame])`;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise4_stmt "mlkem512_poly_getnoise_eta1_4x" 1120 false 3;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise4_stmt "mlkem768_poly_getnoise_eta1_4x" 864 false 2;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise4_stmt "mlkem1024_poly_getnoise_eta1_4x" 864 false 2;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  rv32_noise4_stmt "mlkem512_poly_getnoise_eta1122_4x" 1120 true 3;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  dec_correct_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT [] (fun q -> [hd q;last q]);;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT [] (fun q -> [hd q;last q]);;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT [] (fun q -> [hd q;last q]);;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1_4X_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  dec_safe_stmt MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT [] (fun q -> [hd q;last q]);;
let MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_GETNOISE_ETA1122_4X_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;
