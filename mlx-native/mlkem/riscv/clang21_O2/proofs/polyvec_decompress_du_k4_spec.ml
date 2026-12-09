(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/polyvec_decompress_du_k4.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_decompress_d11_spec.ml";;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem1024_polyvec_decompress_du_mc
    (layout_range "mlkem1024_polyvec_decompress_du");;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
        PAIRWISE nonoverlapping
          [(r,2048); (a,1408); (word_sub stackpointer (word 32),32)] /\
        ALLPAIRS nonoverlapping
          [(r,2048); (a,1408); (word_sub stackpointer (word 32),32)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem1024_polyvec_decompress_du) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  read (memory :> bytes(a,1408)) s = n)
             (\s. read PC s = returnaddress /\
                  !i. i < 1024
                      ==> read(memory :> bytes16(word_add r (word(2 * i)))) s =
                          word((3329 * (n DIV 2 EXP (11 * i)) MOD 2048 + 1024) DIV 2048))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,2048);
                memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `exists f_events.
       forall e r a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
           aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
           aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
           PAIRWISE nonoverlapping
           [r,2048; a,1408; word_sub stackpointer (word 32),32] /\
           ALLPAIRS nonoverlapping
           [r,2048; a,1408; word_sub stackpointer (word 32),32]
           [word pc,libmlkem_size]
           ==> ensures riscv
               (\s.
                    ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                    read PC s = word (pc + mlkem1024_polyvec_decompress_du) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [r; a] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events a r pc (word_sub stackpointer (word 32))
                         returnaddress /\
                         memaccess_inbounds e2
                         [a,1408; r,2048; word_sub stackpointer (word 32),32]
                         [r,2048; word_sub stackpointer (word 32),32]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (r,2048);
                 memory :> bytes (word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `exists f_events.
     forall e r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
        PAIRWISE nonoverlapping
          [(r,2048); (a,1408); (word_sub stackpointer (word 32),32)] /\
        ALLPAIRS nonoverlapping
          [(r,2048); (a,1408); (word_sub stackpointer (word 32),32)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem1024_polyvec_decompress_du) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  read (memory :> bytes(a,1408)) s = n /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (!i. i < 1024
                       ==> read(memory :> bytes16
                            (word_add r (word(2 * i)))) s =
                           word((3329 * (n DIV 2 EXP (11 * i)) MOD 2048 + 1024) DIV 2048)) /\
                  (exists e2.
                     read events s = APPEND e2 e /\
                     e2 =
                     f_events a r pc (word_sub stackpointer (word 32))
                     returnaddress /\
                     memaccess_inbounds e2
                     [a,1408; r,2048; word_sub stackpointer (word 32),32]
                     [r,2048; word_sub stackpointer (word 32),32]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,2048);
                memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_DECOMPRESS_DU_K4_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
