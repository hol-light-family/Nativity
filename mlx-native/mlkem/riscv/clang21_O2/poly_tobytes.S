        .text
        .globl mlkem_poly_tobytes
        .type mlkem_poly_tobytes,@function
mlkem_poly_tobytes:
        addi    a2,a0,2
        addi    a1,a1,2
        addi    a0,a0,386
.Lpair:
        lh      a3,-2(a1)
        lh      a4,0(a1)
        srli    a5,a3,8
        slli    a6,a4,4
        or      a5,a6,a5
        srli    a4,a4,4
        sb      a3,-2(a2)
        sb      a5,-1(a2)
        sb      a4,0(a2)
        addi    a2,a2,3
        addi    a1,a1,4
        bne     a2,a0,.Lpair
        jalr    zero,0(ra)
        .size mlkem_poly_tobytes,.-mlkem_poly_tobytes
