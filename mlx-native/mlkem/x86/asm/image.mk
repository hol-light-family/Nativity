# The ML-KEM API in AVX2 assembly for x86-64 (see README.md), the build asm
# of mlkem/x86: the part of its make rules that tools/native_proofs_mk.py
# does not generate (proofs.mk, generated, has the objects and the proofs).
# The kernels are those of mlkem/x86/asm/kernels/, and mlkem_mulcache_compute,
# mlkem_tobytes and mlkem_tomont, which are s2n-bignum's.
# The proofs of this build are about the image of the functions linked by
# GNU ld (mlkem_native2_image.elf), so every proof reads it, and the
# standalone proofs of the kernels that the proof files load read their
# Windows objects (.obj) too.

# The objects of the image of the functions, for their proofs, in the
# order of the image

MLKEM_X86_ASM_IMAGE_OBJ = mlkem/x86/asm/mlkem512.o \
                          mlkem/x86/asm/mlkem768.o \
                          mlkem/x86/asm/mlkem1024.o \
                          mlkem/x86/asm/mlkem_gen_matrix.o \
                          mlkem/x86/asm/mlkem_getnoise.o \
                          mlkem/x86/asm/mlkem_hash_g.o \
                          mlkem/x86/asm/mlkem_hash_h.o \
                          mlkem/x86/asm/kernels/mlkem_add_reduce.o \
                          mlkem/x86/asm/kernels/mlkem_basemul_k2.o \
                          mlkem/x86/asm/kernels/mlkem_basemul_k3.o \
                          mlkem/x86/asm/kernels/mlkem_basemul_k4.o \
                          mlkem/x86/asm/kernels/mlkem_cbd2.o \
                          mlkem/x86/asm/kernels/mlkem_cbd3.o \
                          mlkem/x86/asm/kernels/mlkem_check_encoding.o \
                          mlkem/x86/asm/kernels/mlkem_compress_d10_x86.o \
                          mlkem/x86/asm/kernels/mlkem_compress_d11_x86.o \
                          mlkem/x86/asm/kernels/mlkem_compress_d4_x86.o \
                          mlkem/x86/asm/kernels/mlkem_compress_d5_x86.o \
                          mlkem/x86/asm/kernels/mlkem_decompress_d10_x86.o \
                          mlkem/x86/asm/kernels/mlkem_decompress_d11_x86.o \
                          mlkem/x86/asm/kernels/mlkem_decompress_d4_x86.o \
                          mlkem/x86/asm/kernels/mlkem_decompress_d5_x86.o \
                          mlkem/x86/asm/kernels/mlkem_frombytes.o \
                          mlkem/x86/asm/kernels/mlkem_frommsg.o \
                          mlkem/x86/asm/kernels/mlkem_intt.o \
                          $(S2N)/x86/mlkem/mlkem_mulcache_compute.o \
                          mlkem/x86/asm/kernels/mlkem_ntt.o \
                          mlkem/x86/asm/kernels/mlkem_reduce.o \
                          mlkem/x86/asm/kernels/mlkem_rej_uniform_alt_VARIABLE_TIME.o \
                          mlkem/x86/asm/kernels/mlkem_sub_reduce.o \
                          $(S2N)/x86/mlkem/mlkem_tobytes.o \
                          $(S2N)/x86/mlkem/mlkem_tomont.o \
                          mlkem/x86/asm/kernels/mlkem_tomsg.o \
                          mlkem/x86/asm/kernels/mlkem_unpack.o \
                          mlkem/x86/asm/kernels/sha3_keccak_f1600_alt2.o \
                          mlkem/x86/asm/kernels/sha3_keccak4_f1600_alt.o \
                          mlkem/x86/asm/mlkem_native2_constants.o

# The image, linked at 0 with GNU ld (the linker script is not for the
# Darwin linker)

mlkem/x86/asm/mlkem_native2_image.elf: $(MLKEM_X86_ASM_IMAGE_OBJ) \
        mlkem/x86/asm/mlkem_native2_image.ld
	$(X86_LINK) --no-relax -e 0 -T mlkem/x86/asm/mlkem_native2_image.ld \
	  -o $@ $(MLKEM_X86_ASM_IMAGE_OBJ)

# The code of the API is in the template that the files for the parameter
# sets include, and all the files of the API include the definitions of
# the layout of the constants, the names of the functions and the
# assembler macros

MLKEM_X86_ASM_N2_DEPS = mlkem/x86/asm/mlkem_native2_consts.h \
                        mlkem/x86/asm/mlkem_native2_names.h \
                        mlkem/x86/asm/mlkem_native2_macros.h
mlkem/x86/asm/mlkem512.o mlkem/x86/asm/mlkem768.o \
mlkem/x86/asm/mlkem1024.o: mlkem/x86/asm/mlkem_kem_template.S \
                           $(MLKEM_X86_ASM_N2_DEPS)
mlkem/x86/asm/mlkem_gen_matrix.o mlkem/x86/asm/mlkem_getnoise.o \
mlkem/x86/asm/mlkem_hash_g.o mlkem/x86/asm/mlkem_hash_h.o: \
        $(MLKEM_X86_ASM_N2_DEPS)

MLKEM_X86_ASM_PROOF_TARGETS = $(filter-out mlkem/x86/asm/kernels/%, \
                            $(filter mlkem/x86/asm/%, $(MLKEM_PROOFS:=.native)))
$(MLKEM_X86_ASM_PROOF_TARGETS): mlkem/x86/asm/mlkem_native2_image.elf \
  $(filter mlkem/x86/asm/kernels/% $(S2N)/%, $(MLKEM_X86_ASM_IMAGE_OBJ:.o=.obj))
