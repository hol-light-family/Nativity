needs "mlkem/riscv/clang21_O2/libmlkem.ml";;
needs "mlkem/riscv/clang21_O2/polyvec_frombytes_k2.ml";;
needs "lib/riscv/image_exec.ml";;
needs "lib/riscv/relative.ml";;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_EXEC =
  RISCV_IMAGE_EXEC_RULE rv32im_mlkem_multilevel_O2_load1 (layout "load1")
    rv32im_mlkem_multilevel_O2_mlkem512_polyvec_frombytes_mc
    (layout_range "mlkem512_polyvec_frombytes");;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  `!r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
        PAIRWISE nonoverlapping
          [(r,1024); (a,768); (word_sub stackpointer (word 16),16)] /\
        ALLPAIRS nonoverlapping
          [(r,1024); (a,768); (word_sub stackpointer (word 16),16)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem512_polyvec_frombytes) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  read (memory :> bytes(a,768)) s = n)
             (\s. read PC s = returnaddress /\
                  !i. i < 512
                      ==> read(memory :> bytes16(word_add r (word(2 * i)))) s =
                          word((n DIV 2 EXP (12 * i)) MOD 2 EXP 12))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,1024);
                memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT =
  `exists f_events.
       forall e r a pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
           aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
           aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
           PAIRWISE nonoverlapping
           [r,1024; a,768; word_sub stackpointer (word 16),16] /\
           ALLPAIRS nonoverlapping
           [r,1024; a,768; word_sub stackpointer (word 16),16]
           [word pc,libmlkem_size]
           ==> ensures riscv
               (\s.
                    ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                    read PC s = word (pc + mlkem512_polyvec_frombytes) /\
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
                         [a,768; r,1024; word_sub stackpointer (word 16),16]
                         [r,1024; word_sub stackpointer (word 16),16]))
               (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                [memory :> bytes (r,1024);
                 memory :> bytes (word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE =
  assume_spec MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_SAFE_STMT;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT =
  `exists f_events.
     forall e r a n pc addr_memcpy addr_memset addr_randombytes stackpointer returnaddress.
        aligned 4096 (word pc:int32) /\ pc + libmlkem_size <= 2 EXP 32 /\
        aligned 16 stackpointer /\ aligned 4 returnaddress /\ aligned 2 r /\
        PAIRWISE nonoverlapping
          [(r,1024); (a,768); (word_sub stackpointer (word 16),16)] /\
        ALLPAIRS nonoverlapping
          [(r,1024); (a,768); (word_sub stackpointer (word 16),16)]
          [(word pc,libmlkem_size)]
        ==> ensures riscv
             (\s. ALL (\(addr,bs). bytes_loaded s addr bs)
                     (rv32im_mlkem_multilevel_O2_image pc addr_memcpy addr_memset addr_randombytes) /\
                  read PC s = word (pc + mlkem512_polyvec_frombytes) /\
                  read SP s = stackpointer /\
                  read RA s = returnaddress /\
                  C_ARGUMENTS [r; a] s /\
                  read (memory :> bytes(a,768)) s = n /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  (!i. i < 512
                       ==> read(memory :> bytes16
                            (word_add r (word(2 * i)))) s =
                           word((n DIV 2 EXP (12 * i)) MOD 2 EXP 12)) /\
                  (exists e2.
                     read events s = APPEND e2 e /\
                     e2 =
                     f_events a r pc (word_sub stackpointer (word 16))
                     returnaddress /\
                     memaccess_inbounds e2
                     [a,768; r,1024; word_sub stackpointer (word 16),16]
                     [r,1024; word_sub stackpointer (word 16),16]))
             (MAYCHANGE_REGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(r,1024);
                memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL =
  assume_spec MLKEM_NATIVE_POLYVEC_FROMBYTES_K2_CLANG21_O2_IMAGE_SUBROUTINE_FULL_STMT;;
