(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/polyvec_compress_du_k3.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/relative.ml";;
needs "mlkem/riscv/clang21_O2/proofs/poly_compress_d10_spec.ml";;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem768_polyvec_compress_du_mc
    (layout_range "mlkem768_polyvec_compress_du");;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!r a x pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
        PAIRWISE nonoverlapping
          [(r,960); (a,1536); (word_sub stackpointer (word 16),16)] /\
        ALLPAIRS nonoverlapping
          [(r,960); (word_sub stackpointer (word 16),16)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem768_polyvec_compress_du) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  (!i. i<768 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i))
             (\s. read PC s = returnaddress /\
                  ((!i. i<768 ==> val(x i)<3329) ==> read(memory :> bytes(r,960)) s =
                      nsum {i | i<768} (\i. ((2048*val(x i)+3329) DIV 6658) MOD 1024 * 2 EXP (10*i))))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,960);
                memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `exists f_events.
       forall e r a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
           aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
           aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
           PAIRWISE nonoverlapping
           [r,960; a,1536; word_sub stackpointer (word 16),16] /\
           ALLPAIRS nonoverlapping
           [r,960; word_sub stackpointer (word 16),16]
           [word pc,libmlkem_size]
           ==> ensures riscv
               (\s.
                    ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                    read PC s = word (pc + mlkem768_polyvec_compress_du) /\
                    read SP s = stackpointer /\
                    read RA s = returnaddress /\
                    C_ARGUMENTS [r; a] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 =
                         f_events a r pc (word_sub stackpointer (word 16))
                         returnaddress /\
                         memaccess_inbounds e2
                         [a,1536; r,960; word_sub stackpointer (word 16),16]
                         [r,960; word_sub stackpointer (word 16),16]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (r,960);
                 memory :> bytes (word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `exists f_events.
     forall e r a x pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 a /\
        PAIRWISE nonoverlapping
          [(r,960); (a,1536); (word_sub stackpointer (word 16),16)] /\
        ALLPAIRS nonoverlapping
          [(r,960); (word_sub stackpointer (word 16),16)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem768_polyvec_compress_du) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  (!i. i<768 ==> read(memory :> bytes16(word_add a (word(2*i)))) s = x i) /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  ((!i. i<768 ==> val(x i)<3329) ==> read(memory :> bytes(r,960)) s =
                      nsum {i | i<768} (\i. ((2048*val(x i)+3329) DIV 6658) MOD 1024 * 2 EXP (10*i))) /\
                  (exists e2.
                     read events s = APPEND e2 e /\
                     e2 =
                     f_events a r pc (word_sub stackpointer (word 16))
                     returnaddress /\
                     memaccess_inbounds e2
                     [a,1536; r,960; word_sub stackpointer (word 16),16]
                     [r,960; word_sub stackpointer (word 16),16]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,960);
                memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_COMPRESS_DU_K3_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
