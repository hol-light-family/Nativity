(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "mldsa/riscv/clang21_O2/proofs/polyz_unpack_20_spec.ml";;

needs "mldsa/riscv/clang21_O2/image_code.ml";;

needs "lib/riscv/image_lift.ml";;

let MLDSA_NATIVE_POLYZ_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
 `?trace. !e d a x pc ra addr_memcpy addr_memset addr_randombytes.
     aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,640) /\
     aligned 4096 (word pc:int32) /\ pc+libmldsa_size <= 2 EXP 32 /\
     nonoverlapping (d,1024) (word pc,libmldsa_size)
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs)
           (rv32im_mldsa_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
           read PC s = word(pc + mldsa65_polyz_unpack) /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
           (!j. j<640 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyz_unpack_19 x j) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace d a pc ra /\
                 memaccess_inbounds e2 [a,640;d,1024] [d,1024]))
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(d,1024)])`;;

let MLDSA_NATIVE_POLYZ_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL = assume_spec MLDSA_NATIVE_POLYZ_UNPACK_65_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
