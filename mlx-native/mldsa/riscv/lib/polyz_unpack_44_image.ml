(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

needs "lib/riscv/image.ml";;
needs "mldsa/model/mldsa_native_packing.ml";;

let rv32_mldsa_polyz44_image_code image_def load1 segment_va entry mc =
  let segment = RISCV_SEGMENT_CODE_RULE load1 segment_va mc
                  (entry,entry + 244) in
  let loaded = RISCV_EXECUTABLE_LOADED_RULE image_def load1 segment_va in
  GENL (fst(strip_forall(concl loaded)))
    (IMP_TRANS (SPEC_ALL loaded) (SPEC_ALL segment));;

let rv32_mldsa_polyz44_image_statement image entry image_end =
  let template =
   `?trace. !e d a x pc ra addr_memcpy:num addr_memset:num addr_randombytes:num.
     aligned 4 d /\ aligned 4 ra /\ nonoverlapping (d,1024) (a,576) /\
     aligned 4096 (word pc:int32) /\ pc+poly_z44_end <= 2 EXP 32 /\
     nonoverlapping (d,1024) (word pc,poly_z44_end)
     ==> ensures riscv
      (\s. ALL (\(p,bs). bytes_loaded s p bs)
           (poly_z44_image_fn pc addr_memcpy addr_memset addr_randombytes) /\
           read PC s = word(pc+poly_z44_entry) /\ read RA s = ra /\ C_ARGUMENTS [d;a] s /\
           (!j. j<576 ==> read(memory :> bytes8(word_add a (word j))) s = x j) /\ read events s = e)
      (\s. read PC s = ra /\
           (!j. j<256 ==> read(memory :> bytes32(word_add d (word(4*j)))) s = mld_polyz_unpack_17 x j) /\
           (?e2. read events s = APPEND e2 e /\ e2 = trace d a pc ra /\
                 memaccess_inbounds e2 [a,576;d,1024] [d,1024]))
      (MAYCHANGE [PC;A0;A1;A2;A3;A4;A5;A6;A7;T0] ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(d,1024)])` in
  vsubst [image,`poly_z44_image_fn:num->num->num->num->(int32#byte list)list`;
          mk_small_numeral entry,`poly_z44_entry:num`;
          mk_small_numeral image_end,`poly_z44_end:num`] template;;
