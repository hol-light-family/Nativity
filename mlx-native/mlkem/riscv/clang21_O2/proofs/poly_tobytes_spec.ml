needs "lib/riscv/relative.ml";;

let mlkem_native_poly_tobytes_clang21_O2_mc = define_assert_from_elf
  "mlkem_native_poly_tobytes_clang21_O2_mc"
  "mlkem/riscv/clang21_O2/poly_tobytes.o"
 [0x00250613; 0x00258593; 0x18250513; 0xffe59683;
  0x00059703; 0x0086d793; 0x00471813; 0x00f867b3;
  0x00475713; 0xfed60f23; 0xfef60fa3; 0x00e60023;
  0x00360613; 0x00458593; 0xfca61ae3; 0x00008067];;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_EXEC =
  RISCV_MK_EXEC_RULE mlkem_native_poly_tobytes_clang21_O2_mc;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_CORRECT_STMT =
 `!r a (l:int16 list) pc.
    aligned 2 a /\
    ALL (nonoverlapping (r,384)) [(word pc,64); (a,512)]
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                mlkem_native_poly_tobytes_clang21_O2_mc /\
              read PC s = word pc /\ C_ARGUMENTS [r;a] s /\
              read (memory :> bytes(a,512)) s = num_of_wordlist l)
         (\s. read PC s = word(pc + 60) /\
              (LENGTH l = 256 /\ ALL (\x. val x < 4096) l
               ==> read (memory :> bytes(r,384)) s =
                   num_of_wordlist (MAP word_zx l:(12 word)list)))
         (MAYCHANGE [PC; A0; A1; A2; A3; A4; A5; A6] ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_CORRECT_STMT;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_CORRECT_STMT =
 `!r a (l:int16 list) pc returnaddress.
    aligned 2 a /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,384)) [(word pc,64); (a,512)]
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                mlkem_native_poly_tobytes_clang21_O2_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [r;a] s /\
              read (memory :> bytes(a,512)) s = num_of_wordlist l)
         (\s. read PC s = returnaddress /\
              (LENGTH l = 256 /\ ALL (\x. val x < 4096) l
               ==> read (memory :> bytes(r,384)) s =
                   num_of_wordlist (MAP word_zx l:(12 word)list)))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_CORRECT_STMT;;

needs "riscv/proofs/consttime.ml";;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_SAFE_STMT,_ =
  mk_safety_spec ~keep_maychanges:true
    ([("r","uint8_t[static 384]","false"); ("a","int16_t[static 256]","true")],
     "void",[("a","256",2)],[("r","384",1)],[])
    MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_CORRECT
    MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_EXEC;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_FULL_STMT =
 `?f_events. !e r a (l:int16 list) pc returnaddress.
    aligned 2 a /\ aligned 4 returnaddress /\
    ALL (nonoverlapping (r,384)) [(word pc,64); (a,512)]
    ==> ensures riscv
         (\s. aligned_bytes_loaded s (word pc)
                mlkem_native_poly_tobytes_clang21_O2_mc /\
              read PC s = word pc /\ read RA s = returnaddress /\
              C_ARGUMENTS [r;a] s /\
              read (memory :> bytes(a,512)) s = num_of_wordlist l /\
              read events s = e)
         (\s. read PC s = returnaddress /\
              (LENGTH l = 256 /\ ALL (\x. val x < 4096) l
               ==> read (memory :> bytes(r,384)) s =
                   num_of_wordlist (MAP word_zx l:(12 word)list)) /\
              (?e2. read events s = APPEND e2 e /\
                    e2 = f_events a r pc returnaddress /\
                    memaccess_inbounds e2 [a,512; r,384] [r,384]))
         (MAYCHANGE_REGS_PERMITTED_BY_ABI ,, MAYCHANGE [memory :> bytes(r,384)])`;;

let MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLY_TOBYTES_CLANG21_O2_SUBROUTINE_FULL_STMT;;
