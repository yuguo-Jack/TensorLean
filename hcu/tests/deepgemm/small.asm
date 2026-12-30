0000000000003000 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii>:
	s_load_dwordx4 s[24:27], s[4:5], 0x20                      // 000000003000: C00A0602 00000020
	s_waitcnt lgkmcnt(0)                                       // 000000003008: BF8CC07F
	s_cmp_lt_i32 s24, 1                                        // 00000000300C: BF048118
	s_cbranch_scc1 1877                                        // 000000003010: BF850755 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1d68>
	v_and_b32_e32 v97, 15, v0                                  // 000000003014: 26C2008F
	v_or_b32_e32 v1, 16, v97                                   // 000000003018: 2802C290
	v_mul_lo_u32 v1, s27, v1                                   // 00000000301C: D2850001 0002021B
	s_movk_i32 s54, 0x100                                      // 000000003024: B0360100
	v_or_b32_e32 v2, 48, v97                                   // 000000003028: 2804C2B0
	s_load_dwordx8 s[16:23], s[4:5], 0x0                       // 00000000302C: C00E0402 00000000
	v_lshl_add_u32 v70, v1, 1, s54                             // 000000003034: D1FD0046 00D90301
	v_or_b32_e32 v1, 32, v97                                   // 00000000303C: 2802C2A0
	v_mul_lo_u32 v1, s27, v1                                   // 000000003040: D2850001 0002021B
	v_mul_lo_u32 v2, s27, v2                                   // 000000003048: D2850002 0002041B
	s_load_dword s7, s[4:5], 0x30                              // 000000003050: C00201C2 00000030
	s_load_dword s33, s[4:5], 0x40                             // 000000003058: C0020842 00000040
	v_lshrrev_b32_e32 v96, 6, v0                               // 000000003060: 20C00086
	v_bfe_u32 v98, v0, 4, 2                                    // 000000003064: D1C80062 02090900
	v_lshl_add_u32 v72, v1, 1, s54                             // 00000000306C: D1FD0048 00D90301
	v_mul_lo_u32 v1, s27, v97                                  // 000000003074: D2850001 0002C21B
	v_lshl_add_u32 v74, v2, 1, s54                             // 00000000307C: D1FD004A 00D90302
	v_lshlrev_b32_e32 v2, 11, v96                              // 000000003084: 2404C08B
	v_lshlrev_b32_e32 v99, 8, v98                              // 000000003088: 24C6C488
	v_lshlrev_b32_e32 v100, 4, v97                             // 00000000308C: 24C8C284
	s_waitcnt lgkmcnt(0)                                       // 000000003090: BF8CC07F
	s_add_u32 s34, s16, 0x100                                  // 000000003094: 8022FF10 00000100
	s_mul_hi_i32 s1, s25, s27                                  // 00000000309C: 96811B19
	s_mul_i32 s0, s25, s27                                     // 0000000030A0: 92001B19
	v_or3_b32 v101, v2, v99, v100                              // 0000000030A4: D2020065 0592C702
	v_lshlrev_b32_e32 v2, 5, v96                               // 0000000030AC: 2404C085
	s_mov_b32 s15, 0                                           // 0000000030B0: BE8F0080
	s_addc_u32 s35, s17, 0                                     // 0000000030B4: 82238011
	s_ashr_i32 s41, s27, 31                                    // 0000000030B8: 90299F1B
	s_mov_b32 s40, s27                                         // 0000000030BC: BEA8001B
	s_lshl_b64 s[42:43], s[0:1], 1                             // 0000000030C0: 8EAA8100
	v_mov_b32_e32 v71, 0                                       // 0000000030C4: 7E8E0280
	s_lshl_b32 s0, s27, 7                                      // 0000000030C8: 8E00871B
	v_lshl_or_b32 v102, v98, 3, v2                             // 0000000030CC: D2000066 04090762
	s_ashr_i32 s55, s25, 31                                    // 0000000030D4: 90379F19
	s_mov_b32 s56, s25                                         // 0000000030D8: BEB80019
	s_lshl_b64 s[44:45], s[40:41], 1                           // 0000000030DC: 8EAC8128
	v_mov_b32_e32 v73, v71                                     // 0000000030E0: 7E920347
	v_mov_b32_e32 v75, v71                                     // 0000000030E4: 7E960347
	v_lshl_add_u32 v76, v1, 1, s54                             // 0000000030E8: D1FD004C 00D90301
	v_mov_b32_e32 v77, v71                                     // 0000000030F0: 7E9A0347
	s_lshl_b32 s57, s33, 14                                    // 0000000030F4: 8E398E21
	s_lshl_b32 s58, s7, 14                                     // 0000000030F8: 8E3A8E07
	s_or_b32 s30, s0, 16                                       // 0000000030FC: 871E9000
	s_mov_b32 s39, 0x20000                                     // 000000003100: BEA700FF 00020000
	s_brev_b32 s38, 1                                          // 000000003108: BEA60881
	s_movk_i32 s59, 0x7fff                                     // 00000000310C: B03B7FFF
	s_mov_b32 s60, 0x5040100                                   // 000000003110: BEBC00FF 05040100
	v_add_u32_e32 v103, v1, v102                               // 000000003118: 68CECD01
	s_mov_b32 s61, 0                                           // 00000000311C: BEBD0080
	s_mov_b32 s14, s15                                         // 000000003120: BE8E000F
	s_branch 6                                                 // 000000003124: BF820006 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x140>
	s_add_i32 s14, s14, 1                                      // 000000003128: 810E810E
	s_add_u32 s34, s34, s42                                    // 00000000312C: 80222A22
	s_addc_u32 s35, s35, s43                                   // 000000003130: 82232B23
	s_cmp_eq_u32 s14, s24                                      // 000000003134: BF06180E
	s_mov_b32 s61, s62                                         // 000000003138: BEBD003E
	s_cbranch_scc1 1802                                        // 00000000313C: BF85070A <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1d68>
	s_lshl_b64 s[0:1], s[14:15], 2                             // 000000003140: 8E80820E
	s_add_u32 s0, s22, s0                                      // 000000003144: 80000016
	s_addc_u32 s1, s23, s1                                     // 000000003148: 82010117
	s_load_dword s0, s[0:1], 0x0                               // 00000000314C: C0020000 00000000
	s_waitcnt lgkmcnt(0)                                       // 000000003154: BF8CC07F
	s_min_i32 s0, s0, s25                                      // 000000003158: 83001900
	s_max_i32 s63, s0, 0                                       // 00000000315C: 843F8000
	s_add_i32 s0, s63, 63                                      // 000000003160: 8100BF3F
	s_lshr_b32 s0, s0, 6                                       // 000000003164: 8F008600
	s_mul_i32 s62, s0, s7                                      // 000000003168: 923E0700
	s_add_i32 s62, s62, s61                                    // 00000000316C: 813E3D3E
	s_cmp_ge_i32 s6, s61                                       // 000000003170: BF033D06
	s_cselect_b64 s[0:1], -1, 0                                // 000000003174: 858080C1
	s_cmp_lt_i32 s6, s62                                       // 000000003178: BF043E06
	s_cselect_b64 s[2:3], -1, 0                                // 00000000317C: 858280C1
	s_and_b64 s[0:1], s[0:1], s[2:3]                           // 000000003180: 86800200
	s_andn2_b64 vcc, exec, s[0:1]                              // 000000003184: 89EA007E
	s_cbranch_vccnz 65511                                      // 000000003188: BF87FFE7 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x128>
	s_lshl_b32 s0, s61, 14                                     // 00000000318C: 8E008E3D
	v_lshl_or_b32 v1, s6, 14, v101                             // 000000003190: D2000001 05951C06
	v_subrev_u32_e32 v104, s0, v1                              // 000000003198: 6CD00200
	s_min_i32 s64, s63, s25                                    // 00000000319C: 8340193F
	v_add_u32_e32 v105, 0x400, v104                            // 0000000031A0: 68D2D0FF 00000400
	s_branch 12                                                // 0000000031A8: BF82000C <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1dc>
	s_or_b64 exec, exec, s[0:1]                                // 0000000031AC: 87FE007E
	s_barrier                                                  // 0000000031B0: BF8A0000
	s_add_i32 s6, s6, s33                                      // 0000000031B4: 81062106
	s_cmp_ge_i32 s6, s61                                       // 0000000031B8: BF033D06
	s_cselect_b64 s[0:1], -1, 0                                // 0000000031BC: 858080C1
	s_cmp_lt_i32 s6, s62                                       // 0000000031C0: BF043E06
	s_cselect_b64 s[2:3], -1, 0                                // 0000000031C4: 858280C1
	s_and_b64 s[0:1], s[0:1], s[2:3]                           // 0000000031C8: 86800200
	v_add_u32_e32 v105, s57, v105                              // 0000000031CC: 68D2D239
	v_add_u32_e32 v104, s57, v104                              // 0000000031D0: 68D0D039
	s_and_b64 vcc, exec, s[0:1]                                // 0000000031D4: 86EA007E
	s_cbranch_vccz 65491                                       // 0000000031D8: BF86FFD3 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x128>
	s_ashr_i32 s0, s7, 31                                      // 0000000031DC: 90009F07
	s_add_i32 s1, s0, s7                                       // 0000000031E0: 81010700
	s_xor_b32 s1, s1, s0                                       // 0000000031E4: 88010001
	v_cvt_f32_u32_e32 v1, s1                                   // 0000000031E8: 7E020C01
	s_sub_i32 s13, s6, s61                                     // 0000000031EC: 818D3D06
	s_ashr_i32 s3, s13, 31                                     // 0000000031F0: 90039F0D
	s_add_i32 s4, s3, s13                                      // 0000000031F4: 81040D03
	v_rcp_iflag_f32_e32 v1, v1                                 // 0000000031F8: 7E024701
	s_xor_b32 s0, s3, s0                                       // 0000000031FC: 88000003
	s_xor_b32 s3, s4, s3                                       // 000000003200: 88030304
	s_mul_i32 s2, s14, s55                                     // 000000003204: 9202370E
	v_mul_f32_e32 v1, 0x4f7ffffe, v1                           // 000000003208: 0A0202FF 4F7FFFFE
	v_cvt_u32_f32_e32 v1, v1                                   // 000000003210: 7E020F01
	s_mul_hi_u32 s65, s14, s56                                 // 000000003214: 9641380E
	s_mul_i32 s66, s14, s56                                    // 000000003218: 9242380E
	v_readfirstlane_b32 s4, v1                                 // 00000000321C: 7E080501
	s_mul_i32 s5, s1, s4                                       // 000000003220: 92050401
	s_sub_i32 s5, 0, s5                                        // 000000003224: 81850580
	s_mul_hi_u32 s5, s5, s4                                    // 000000003228: 96050405
	s_add_i32 s5, s5, s4                                       // 00000000322C: 81050405
	s_mul_hi_u32 s4, s3, s5                                    // 000000003230: 96040503
	s_mul_i32 s5, s4, s1                                       // 000000003234: 92050104
	s_sub_i32 s3, s3, s5                                       // 000000003238: 81830503
	s_add_i32 s8, s4, 1                                        // 00000000323C: 81088104
	s_sub_i32 s5, s3, s1                                       // 000000003240: 81850103
	s_cmp_ge_u32 s3, s1                                        // 000000003244: BF090103
	s_cselect_b32 s4, s8, s4                                   // 000000003248: 85040408
	s_cselect_b32 s3, s5, s3                                   // 00000000324C: 85030305
	s_add_i32 s5, s4, 1                                        // 000000003250: 81058104
	s_cmp_ge_u32 s3, s1                                        // 000000003254: BF090103
	s_cselect_b32 s1, s5, s4                                   // 000000003258: 85010405
	s_xor_b32 s1, s1, s0                                       // 00000000325C: 88010001
	s_sub_i32 s12, s1, s0                                      // 000000003260: 818C0001
	s_add_i32 s65, s65, s2                                     // 000000003264: 81410241
	s_mul_i32 s1, s66, s41                                     // 000000003268: 92012942
	s_mul_hi_u32 s2, s66, s40                                  // 00000000326C: 96022842
	s_mul_i32 s0, s65, s40                                     // 000000003270: 92002841
	s_add_i32 s1, s2, s1                                       // 000000003274: 81010102
	s_lshl_b32 s67, s12, 6                                     // 000000003278: 8E43860C
	s_add_i32 s5, s1, s0                                       // 00000000327C: 81050001
	s_mul_i32 s4, s66, s40                                     // 000000003280: 92042842
	v_cmp_gt_u32_e64 s[0:1], s54, v0                           // 000000003284: D0CC0000 00020036
	s_and_saveexec_b64 s[8:9], s[0:1]                          // 00000000328C: BE882000
	s_cbranch_execz 180                                        // 000000003290: BF8800B4 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x564>
	s_add_i32 s2, s67, 64                                      // 000000003294: 8102C043
	s_cmp_le_i32 s2, s64                                       // 000000003298: BF054002
	s_mov_b64 s[2:3], -1                                       // 00000000329C: BE8201C1
	s_cbranch_scc0 48                                          // 0000000032A0: BF840030 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x364>
	s_lshl_b64 s[2:3], s[4:5], 1                               // 0000000032A4: 8E828104
	s_add_u32 s10, s16, s2                                     // 0000000032A8: 800A0210
	s_addc_u32 s11, s17, s3                                    // 0000000032AC: 820B0311
	s_mul_hi_i32 s3, s67, s40                                  // 0000000032B0: 96832843
	s_mul_i32 s2, s67, s40                                     // 0000000032B4: 92022843
	s_lshl_b64 s[2:3], s[2:3], 1                               // 0000000032B8: 8E828102
	s_add_u32 s28, s10, s2                                     // 0000000032BC: 801C020A
	s_addc_u32 s2, s11, s3                                     // 0000000032C0: 8202030B
	s_add_i32 s29, s2, 0x41000000                              // 0000000032C4: 811DFF02 41000000
	s_mov_b32 s31, s39                                         // 0000000032CC: BE9F0027
	v_lshlrev_b32_e32 v1, 1, v103                              // 0000000032D0: 2402CE81
	v_lshl_add_u32 v2, v96, 10, 0                              // 0000000032D4: D1FD0002 02011560
	v_readfirstlane_b32 s2, v2                                 // 0000000032DC: 7E040502
	s_mov_b32 m0, s2                                           // 0000000032E0: BEFC0002
	s_nop 0                                                    // 0000000032E4: BF800000
	buffer_load_dwordx4 v1, s[28:31], 0 offen lds              // 0000000032E8: E05D1000 80070001
	s_lshl_b32 s2, s27, 4                                      // 0000000032F0: 8E02841B
	v_add_u32_e32 v1, s2, v103                                 // 0000000032F4: 6802CE02
	v_lshlrev_b32_e32 v3, 1, v1                                // 0000000032F8: 24060281
	v_add_u32_e32 v4, 0x1000, v2                               // 0000000032FC: 680804FF 00001000
	v_readfirstlane_b32 s3, v4                                 // 000000003304: 7E060504
	s_mov_b32 m0, s3                                           // 000000003308: BEFC0003
	s_nop 0                                                    // 00000000330C: BF800000
	buffer_load_dwordx4 v3, s[28:31], 0 offen lds              // 000000003310: E05D1000 80070003
	v_add_u32_e32 v1, s2, v1                                   // 000000003318: 68020202
	v_lshlrev_b32_e32 v3, 1, v1                                // 00000000331C: 24060281
	v_add_u32_e32 v4, 0x2000, v2                               // 000000003320: 680804FF 00002000
	v_readfirstlane_b32 s3, v4                                 // 000000003328: 7E060504
	s_mov_b32 m0, s3                                           // 00000000332C: BEFC0003
	s_nop 0                                                    // 000000003330: BF800000
	buffer_load_dwordx4 v3, s[28:31], 0 offen lds              // 000000003334: E05D1000 80070003
	v_add_lshl_u32 v1, v1, s2, 1                               // 00000000333C: D1FE0001 02040501
	v_add_u32_e32 v2, 0x3000, v2                               // 000000003344: 680404FF 00003000
	v_readfirstlane_b32 s2, v2                                 // 00000000334C: 7E040502
	s_mov_b32 m0, s2                                           // 000000003350: BEFC0002
	s_nop 0                                                    // 000000003354: BF800000
	buffer_load_dwordx4 v1, s[28:31], 0 offen lds              // 000000003358: E05D1000 80070001
	s_mov_b64 s[2:3], 0                                        // 000000003360: BE820180
	s_andn2_b64 vcc, exec, s[2:3]                              // 000000003364: 89EA027E
	s_cbranch_vccnz 126                                        // 000000003368: BF87007E <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x564>
	s_lshl_b64 s[2:3], s[4:5], 1                               // 00000000336C: 8E828104
	v_or_b32_e32 v6, s67, v97                                  // 000000003370: 280CC243
	v_or_b32_e32 v1, 7, v102                                   // 000000003374: 2802CC87
	s_add_u32 s28, s16, s2                                     // 000000003378: 801C0210
	v_cmp_gt_i32_e32 vcc, s27, v1                              // 00000000337C: 7D88021B
	s_addc_u32 s29, s17, s3                                    // 000000003380: 821D0311
	v_cmp_gt_i32_e64 s[2:3], s64, v6                           // 000000003384: D0C40002 00020C40
	s_and_b64 s[2:3], s[2:3], vcc                              // 00000000338C: 86826A02
	v_mov_b32_e32 v1, 0                                        // 000000003390: 7E020280
	v_mov_b32_e32 v2, 0                                        // 000000003394: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000003398: 7E060280
	v_mov_b32_e32 v4, 0                                        // 00000000339C: 7E080280
	v_mov_b32_e32 v5, 0                                        // 0000000033A0: 7E0A0280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 0000000033A4: BE8A2002
	s_cbranch_execz 16                                         // 0000000033A8: BF880010 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x3ec>
	v_mad_i64_i32 v[2:3], s[2:3], v6, s40, 0                   // 0000000033AC: D1E90202 02005106
	v_lshlrev_b32_e32 v4, 1, v102                              // 0000000033B4: 2408CC81
	v_mov_b32_e32 v5, s29                                      // 0000000033B8: 7E0A021D
	v_add_co_u32_e64 v4, s[2:3], s28, v4                       // 0000000033BC: D1190204 0002081C
	v_lshlrev_b64 v[2:3], 1, v[2:3]                            // 0000000033C4: D28F0002 00020481
	v_addc_co_u32_e64 v5, s[2:3], 0, v5, s[2:3]                // 0000000033CC: D11C0205 000A0A80
	v_add_co_u32_e64 v2, s[2:3], v4, v2                        // 0000000033D4: D1190202 00020504
	v_addc_co_u32_e64 v3, s[2:3], v5, v3, s[2:3]               // 0000000033DC: D11C0203 000A0705
	global_load_dwordx4 v[2:5], v[2:3], off                    // 0000000033E4: DC5C8000 027F0002
	s_or_b64 exec, exec, s[10:11]                              // 0000000033EC: 87FE0A7E
	v_lshl_or_b32 v7, v96, 10, v99                             // 0000000033F0: D2000007 058D1560
	v_add_u32_e32 v7, v7, v100                                 // 0000000033F8: 680EC907
	v_add_u32_e32 v8, 0, v7                                    // 0000000033FC: 68100E80
	s_waitcnt vmcnt(0)                                         // 000000003400: BF8C0F70
	ds_write_b128 v8, v[2:5]                                   // 000000003404: D9BE0000 00000208
	v_or_b32_e32 v5, 16, v6                                    // 00000000340C: 280A0C90
	v_cmp_gt_i32_e64 s[2:3], s64, v5                           // 000000003410: D0C40002 00020A40
	s_and_b64 s[2:3], s[2:3], vcc                              // 000000003418: 86826A02
	v_mov_b32_e32 v2, 0                                        // 00000000341C: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000003420: 7E060280
	v_mov_b32_e32 v4, 0                                        // 000000003424: 7E080280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 000000003428: BE8A2002
	s_cbranch_execz 16                                         // 00000000342C: BF880010 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x470>
	v_mad_i64_i32 v[1:2], s[2:3], v5, s40, 0                   // 000000003430: D1E90201 02005105
	v_lshlrev_b32_e32 v3, 1, v102                              // 000000003438: 2406CC81
	v_mov_b32_e32 v4, s29                                      // 00000000343C: 7E08021D
	v_add_co_u32_e64 v3, s[2:3], s28, v3                       // 000000003440: D1190203 0002061C
	v_lshlrev_b64 v[1:2], 1, v[1:2]                            // 000000003448: D28F0001 00020281
	v_addc_co_u32_e64 v4, s[2:3], 0, v4, s[2:3]                // 000000003450: D11C0204 000A0880
	v_add_co_u32_e64 v1, s[2:3], v3, v1                        // 000000003458: D1190201 00020303
	v_addc_co_u32_e64 v2, s[2:3], v4, v2, s[2:3]               // 000000003460: D11C0202 000A0504
	global_load_dwordx4 v[1:4], v[1:2], off                    // 000000003468: DC5C8000 017F0001
	s_or_b64 exec, exec, s[10:11]                              // 000000003470: 87FE0A7E
	v_or_b32_e32 v9, 32, v6                                    // 000000003474: 28120CA0
	v_cmp_gt_i32_e64 s[2:3], s64, v9                           // 000000003478: D0C40002 00021240
	s_waitcnt vmcnt(0)                                         // 000000003480: BF8C0F70
	ds_write_b128 v8, v[1:4] offset:4096                       // 000000003484: D9BE1000 00000108
	s_and_b64 s[2:3], s[2:3], vcc                              // 00000000348C: 86826A02
	v_mov_b32_e32 v1, 0                                        // 000000003490: 7E020280
	v_mov_b32_e32 v2, 0                                        // 000000003494: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000003498: 7E060280
	v_mov_b32_e32 v4, 0                                        // 00000000349C: 7E080280
	v_mov_b32_e32 v5, 0                                        // 0000000034A0: 7E0A0280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 0000000034A4: BE8A2002
	s_cbranch_execz 16                                         // 0000000034A8: BF880010 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x4ec>
	v_mad_i64_i32 v[2:3], s[2:3], v9, s40, 0                   // 0000000034AC: D1E90202 02005109
	v_lshlrev_b32_e32 v4, 1, v102                              // 0000000034B4: 2408CC81
	v_mov_b32_e32 v5, s29                                      // 0000000034B8: 7E0A021D
	v_add_co_u32_e64 v4, s[2:3], s28, v4                       // 0000000034BC: D1190204 0002081C
	v_lshlrev_b64 v[2:3], 1, v[2:3]                            // 0000000034C4: D28F0002 00020481
	v_addc_co_u32_e64 v5, s[2:3], 0, v5, s[2:3]                // 0000000034CC: D11C0205 000A0A80
	v_add_co_u32_e64 v2, s[2:3], v4, v2                        // 0000000034D4: D1190202 00020504
	v_addc_co_u32_e64 v3, s[2:3], v5, v3, s[2:3]               // 0000000034DC: D11C0203 000A0705
	global_load_dwordx4 v[2:5], v[2:3], off                    // 0000000034E4: DC5C8000 027F0002
	s_or_b64 exec, exec, s[10:11]                              // 0000000034EC: 87FE0A7E
	s_waitcnt vmcnt(0)                                         // 0000000034F0: BF8C0F70
	ds_write_b128 v8, v[2:5] offset:8192                       // 0000000034F4: D9BE2000 00000208
	v_or_b32_e32 v5, 48, v6                                    // 0000000034FC: 280A0CB0
	v_cmp_gt_i32_e64 s[2:3], s64, v5                           // 000000003500: D0C40002 00020A40
	s_and_b64 s[10:11], s[2:3], vcc                            // 000000003508: 868A6A02
	v_mov_b32_e32 v2, 0                                        // 00000000350C: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000003510: 7E060280
	v_mov_b32_e32 v4, 0                                        // 000000003514: 7E080280
	s_and_saveexec_b64 s[2:3], s[10:11]                        // 000000003518: BE82200A
	s_cbranch_execz 12                                         // 00000000351C: BF88000C <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x550>
	v_mad_i64_i32 v[1:2], s[10:11], v5, s40, 0                 // 000000003520: D1E90A01 02005105
	v_lshlrev_b32_e32 v3, 1, v102                              // 000000003528: 2406CC81
	v_mov_b32_e32 v4, s29                                      // 00000000352C: 7E08021D
	v_add_co_u32_e32 v3, vcc, s28, v3                          // 000000003530: 3206061C
	v_lshlrev_b64 v[1:2], 1, v[1:2]                            // 000000003534: D28F0001 00020281
	v_addc_co_u32_e32 v4, vcc, 0, v4, vcc                      // 00000000353C: 38080880
	v_add_co_u32_e32 v1, vcc, v3, v1                           // 000000003540: 32020303
	v_addc_co_u32_e32 v2, vcc, v4, v2, vcc                     // 000000003544: 38040504
	global_load_dwordx4 v[1:4], v[1:2], off                    // 000000003548: DC5C8000 017F0001
	s_or_b64 exec, exec, s[2:3]                                // 000000003550: 87FE027E
	v_add_u32_e32 v5, 0, v7                                    // 000000003554: 680A0E80
	s_waitcnt vmcnt(0)                                         // 000000003558: BF8C0F70
	ds_write_b128 v5, v[1:4] offset:12288                      // 00000000355C: D9BE3000 00000105
	s_or_b64 exec, exec, s[8:9]                                // 000000003564: 87FE087E
	s_ashr_i32 s68, s26, 31                                    // 000000003568: 90449F1A
	s_waitcnt vmcnt(0)                                         // 00000000356C: BF8C0F70
	s_barrier                                                  // 000000003570: BF8A0000
	s_cmp_gt_i32 s27, 0                                        // 000000003574: BF02801B
	s_cbranch_scc1 9                                           // 000000003578: BF850009 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x5a0>
	v_lshlrev_b32_e32 v1, 5, v96                               // 00000000357C: 2402C085
	v_or_b32_e32 v107, s67, v97                                // 000000003580: 28D6C243
	v_lshl_or_b32 v106, v98, 3, v1                             // 000000003584: D200006A 04050762
	v_ashrrev_i32_e32 v79, 31, v107                            // 00000000358C: 229ED69F
	s_mov_b64 s[2:3], 0                                        // 000000003590: BE820180
	s_mov_b32 s8, 0                                            // 000000003594: BE880080
	s_mov_b32 s9, 0                                            // 000000003598: BE890080
	s_branch 1                                                 // 00000000359C: BF820001 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x5a4>
	s_mov_b64 s[2:3], -1                                       // 0000000035A0: BE8201C1
	s_mul_i32 s10, s12, s7                                     // 0000000035A4: 920A070C
	s_sub_i32 s69, s13, s10                                    // 0000000035A8: 81C50A0D
	s_andn2_b64 vcc, exec, s[2:3]                              // 0000000035AC: 89EA027E
	v_mov_b32_e32 v64, s9                                      // 0000000035B0: 7E800209
	v_mov_b32_e32 v60, s8                                      // 0000000035B4: 7E780208
	v_mov_b32_e32 v63, s9                                      // 0000000035B8: 7E7E0209
	v_mov_b32_e32 v62, s9                                      // 0000000035BC: 7E7C0209
	v_mov_b32_e32 v61, s9                                      // 0000000035C0: 7E7A0209
	v_mov_b32_e32 v59, s8                                      // 0000000035C4: 7E760208
	v_mov_b32_e32 v58, s8                                      // 0000000035C8: 7E740208
	v_mov_b32_e32 v57, s8                                      // 0000000035CC: 7E720208
	v_mov_b32_e32 v56, s8                                      // 0000000035D0: 7E700208
	v_mov_b32_e32 v55, s8                                      // 0000000035D4: 7E6E0208
	v_mov_b32_e32 v54, s8                                      // 0000000035D8: 7E6C0208
	v_mov_b32_e32 v53, s8                                      // 0000000035DC: 7E6A0208
	v_mov_b32_e32 v52, s8                                      // 0000000035E0: 7E680208
	v_mov_b32_e32 v51, s8                                      // 0000000035E4: 7E660208
	v_mov_b32_e32 v50, s8                                      // 0000000035E8: 7E640208
	v_mov_b32_e32 v49, s8                                      // 0000000035EC: 7E620208
	v_mov_b32_e32 v48, s8                                      // 0000000035F0: 7E600208
	v_mov_b32_e32 v47, s8                                      // 0000000035F4: 7E5E0208
	v_mov_b32_e32 v46, s8                                      // 0000000035F8: 7E5C0208
	v_mov_b32_e32 v45, s8                                      // 0000000035FC: 7E5A0208
	v_mov_b32_e32 v44, s8                                      // 000000003600: 7E580208
	v_mov_b32_e32 v43, s8                                      // 000000003604: 7E560208
	v_mov_b32_e32 v42, s8                                      // 000000003608: 7E540208
	v_mov_b32_e32 v41, s8                                      // 00000000360C: 7E520208
	v_mov_b32_e32 v40, s8                                      // 000000003610: 7E500208
	v_mov_b32_e32 v39, s8                                      // 000000003614: 7E4E0208
	v_mov_b32_e32 v38, s8                                      // 000000003618: 7E4C0208
	v_mov_b32_e32 v37, s8                                      // 00000000361C: 7E4A0208
	v_mov_b32_e32 v36, s8                                      // 000000003620: 7E480208
	v_mov_b32_e32 v35, s8                                      // 000000003624: 7E460208
	v_mov_b32_e32 v34, s8                                      // 000000003628: 7E440208
	v_mov_b32_e32 v33, s8                                      // 00000000362C: 7E420208
	v_mov_b32_e32 v32, s8                                      // 000000003630: 7E400208
	v_mov_b32_e32 v31, s8                                      // 000000003634: 7E3E0208
	v_mov_b32_e32 v30, s8                                      // 000000003638: 7E3C0208
	v_mov_b32_e32 v29, s8                                      // 00000000363C: 7E3A0208
	v_mov_b32_e32 v28, s8                                      // 000000003640: 7E380208
	v_mov_b32_e32 v27, s8                                      // 000000003644: 7E360208
	v_mov_b32_e32 v26, s8                                      // 000000003648: 7E340208
	v_mov_b32_e32 v25, s8                                      // 00000000364C: 7E320208
	v_mov_b32_e32 v24, s8                                      // 000000003650: 7E300208
	v_mov_b32_e32 v23, s8                                      // 000000003654: 7E2E0208
	v_mov_b32_e32 v22, s8                                      // 000000003658: 7E2C0208
	v_mov_b32_e32 v21, s8                                      // 00000000365C: 7E2A0208
	v_mov_b32_e32 v20, s8                                      // 000000003660: 7E280208
	v_mov_b32_e32 v19, s8                                      // 000000003664: 7E260208
	v_mov_b32_e32 v18, s8                                      // 000000003668: 7E240208
	v_mov_b32_e32 v17, s8                                      // 00000000366C: 7E220208
	v_mov_b32_e32 v16, s8                                      // 000000003670: 7E200208
	v_mov_b32_e32 v15, s8                                      // 000000003674: 7E1E0208
	v_mov_b32_e32 v14, s8                                      // 000000003678: 7E1C0208
	v_mov_b32_e32 v13, s8                                      // 00000000367C: 7E1A0208
	v_mov_b32_e32 v12, s8                                      // 000000003680: 7E180208
	v_mov_b32_e32 v11, s8                                      // 000000003684: 7E160208
	v_mov_b32_e32 v10, s8                                      // 000000003688: 7E140208
	v_mov_b32_e32 v9, s8                                       // 00000000368C: 7E120208
	v_mov_b32_e32 v8, s8                                       // 000000003690: 7E100208
	v_mov_b32_e32 v7, s8                                       // 000000003694: 7E0E0208
	v_mov_b32_e32 v6, s8                                       // 000000003698: 7E0C0208
	v_mov_b32_e32 v5, s8                                       // 00000000369C: 7E0A0208
	v_mov_b32_e32 v4, s8                                       // 0000000036A0: 7E080208
	v_mov_b32_e32 v3, s8                                       // 0000000036A4: 7E060208
	v_mov_b32_e32 v2, s8                                       // 0000000036A8: 7E040208
	v_mov_b32_e32 v1, s8                                       // 0000000036AC: 7E020208
	s_cbranch_vccnz 725                                        // 0000000036B0: BF8702D5 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1208>
	s_mul_i32 s2, s40, s26                                     // 0000000036B4: 92021A28
	s_mul_hi_i32 s3, s40, s26                                  // 0000000036B8: 96831A28
	s_mul_i32 s3, s3, s14                                      // 0000000036BC: 92030E03
	s_mul_hi_u32 s8, s2, s14                                   // 0000000036C0: 96080E02
	s_add_i32 s37, s8, s3                                      // 0000000036C4: 81250308
	s_mul_i32 s36, s2, s14                                     // 0000000036C8: 92240E02
	s_add_i32 s2, s67, 64                                      // 0000000036CC: 8102C043
	s_cmp_le_i32 s2, s64                                       // 0000000036D0: BF054002
	s_cselect_b64 s[46:47], -1, 0                              // 0000000036D4: 85AE80C1
	s_lshl_b64 s[2:3], s[4:5], 1                               // 0000000036D8: 8E828104
	s_add_u32 s4, s16, s2                                      // 0000000036DC: 80040210
	s_addc_u32 s5, s17, s3                                     // 0000000036E0: 82050311
	s_mul_hi_i32 s3, s67, s40                                  // 0000000036E4: 96832843
	s_mul_i32 s2, s67, s40                                     // 0000000036E8: 92022843
	s_lshl_b64 s[2:3], s[2:3], 1                               // 0000000036EC: 8E828102
	s_add_u32 s28, s4, s2                                      // 0000000036F0: 801C0204
	s_addc_u32 s2, s5, s3                                      // 0000000036F4: 82020305
	v_lshlrev_b32_e32 v1, 5, v96                               // 0000000036F8: 2402C085
	s_add_i32 s29, s2, 0x41000000                              // 0000000036FC: 811DFF02 41000000
	s_ashr_i32 s71, s26, 4                                     // 000000003704: 9047841A
	s_lshl_b64 s[36:37], s[36:37], 1                           // 000000003708: 8EA48124
	v_lshl_or_b32 v106, v98, 3, v1                             // 00000000370C: D200006A 04050762
	v_or_b32_e32 v107, s67, v97                                // 000000003714: 28D6C243
	s_add_u32 s36, s18, s36                                    // 000000003718: 80242412
	v_lshlrev_b32_e32 v1, 1, v96                               // 00000000371C: 2402C081
	v_ashrrev_i32_e32 v79, 31, v107                            // 000000003720: 229ED69F
	v_or_b32_e32 v3, 16, v107                                  // 000000003724: 2806D690
	v_or_b32_e32 v4, 32, v107                                  // 000000003728: 2808D6A0
	v_or_b32_e32 v5, 48, v107                                  // 00000000372C: 280AD6B0
	s_addc_u32 s13, s19, s37                                   // 000000003730: 820D2513
	v_lshl_or_b32 v110, s69, 4, v1                             // 000000003734: D200006E 04050845
	v_mov_b64_e32 v[1:2], s[34:35]                             // 00000000373C: 7E027022
	v_cmp_gt_i32_e64 s[4:5], s64, v3                           // 000000003740: D0C40004 00020640
	v_cmp_gt_i32_e64 s[10:11], s64, v4                         // 000000003748: D0C4000A 00020840
	v_cmp_gt_i32_e64 s[8:9], s64, v5                           // 000000003750: D0C40008 00020A40
	s_add_i32 s37, s13, 4.0                                    // 000000003758: 8125F60D
	v_mul_lo_u32 v6, v5, s45                                   // 00000000375C: D2850006 00005B05
	v_mad_u64_u32 v[80:81], s[48:49], v5, s44, v[1:2]          // 000000003764: D1E83050 04045905
	v_mul_lo_u32 v5, v79, s44                                  // 00000000376C: D2850005 0000594F
	v_mul_lo_u32 v7, v4, s45                                   // 000000003774: D2850007 00005B04
	v_mad_u64_u32 v[82:83], s[48:49], v4, s44, v[1:2]          // 00000000377C: D1E83052 04045904
	v_mul_lo_u32 v4, v3, s45                                   // 000000003784: D2850004 00005B03
	v_mad_u64_u32 v[84:85], s[48:49], v3, s44, v[1:2]          // 00000000378C: D1E83054 04045903
	v_mul_lo_u32 v3, v107, s45                                 // 000000003794: D2850003 00005B6B
	v_mad_u64_u32 v[86:87], s[48:49], v107, s44, v[1:2]        // 00000000379C: D1E83056 0404596B
	s_lshl_b32 s13, s71, 10                                    // 0000000037A4: 8E0D8A47
	v_add_u32_e32 v1, s13, v105                                // 0000000037A8: 6802D20D
	s_mul_i32 s12, s58, s12                                    // 0000000037AC: 920C0C3A
	v_subrev_u32_e32 v113, s12, v1                             // 0000000037B0: 6CE2020C
	v_add_u32_e32 v1, s13, v104                                // 0000000037B4: 6802D00D
	v_lshlrev_b32_e32 v78, 10, v96                             // 0000000037B8: 249CC08A
	v_or_b32_e32 v108, v99, v100                               // 0000000037BC: 28D8C963
	v_subrev_u32_e32 v114, s12, v1                             // 0000000037C0: 6CE4020C
	v_mov_b32_e32 v1, 0                                        // 0000000037C4: 7E020280
	s_mov_b32 s70, 1                                           // 0000000037C8: BEC60081
	s_mov_b32 s31, s39                                         // 0000000037CC: BE9F0027
	v_or_b32_e32 v109, v108, v78                               // 0000000037D0: 28DA9D6C
	v_cmp_gt_i32_e64 s[2:3], s64, v107                         // 0000000037D4: D0C40002 0002D640
	v_or_b32_e32 v111, 8, v110                                 // 0000000037DC: 28DEDC88
	v_lshlrev_b32_e32 v112, 1, v106                            // 0000000037E0: 24E0D481
	v_add3_u32 v81, v5, v81, v6                                // 0000000037E4: D1FF0051 041AA305
	v_add3_u32 v83, v5, v83, v7                                // 0000000037EC: D1FF0053 041EA705
	v_add3_u32 v85, v5, v85, v4                                // 0000000037F4: D1FF0055 0412AB05
	v_add3_u32 v87, v5, v87, v3                                // 0000000037FC: D1FF0057 040EAF05
	s_lshl_b32 s72, s71, 12                                    // 000000003804: 8E488C47
	s_mov_b32 s75, 0                                           // 000000003808: BECB0080
	s_movk_i32 s73, 0x80                                       // 00000000380C: B0490080
	v_mov_b64_e32 v[88:89], v[76:77]                           // 000000003810: 7EB0714C
	v_mov_b64_e32 v[90:91], v[74:75]                           // 000000003814: 7EB4714A
	v_mov_b64_e32 v[92:93], v[72:73]                           // 000000003818: 7EB87148
	v_mov_b64_e32 v[94:95], v[70:71]                           // 00000000381C: 7EBC7146
	s_mov_b32 s74, 0                                           // 000000003820: BECA0080
	s_mov_b32 s76, 0                                           // 000000003824: BECC0080
	v_mov_b32_e32 v2, v1                                       // 000000003828: 7E040301
	v_mov_b32_e32 v3, v1                                       // 00000000382C: 7E060301
	v_mov_b32_e32 v4, v1                                       // 000000003830: 7E080301
	v_mov_b32_e32 v5, v1                                       // 000000003834: 7E0A0301
	v_mov_b32_e32 v6, v1                                       // 000000003838: 7E0C0301
	v_mov_b32_e32 v7, v1                                       // 00000000383C: 7E0E0301
	v_mov_b32_e32 v8, v1                                       // 000000003840: 7E100301
	v_mov_b32_e32 v9, v1                                       // 000000003844: 7E120301
	v_mov_b32_e32 v10, v1                                      // 000000003848: 7E140301
	v_mov_b32_e32 v11, v1                                      // 00000000384C: 7E160301
	v_mov_b32_e32 v12, v1                                      // 000000003850: 7E180301
	v_mov_b32_e32 v13, v1                                      // 000000003854: 7E1A0301
	v_mov_b32_e32 v14, v1                                      // 000000003858: 7E1C0301
	v_mov_b32_e32 v15, v1                                      // 00000000385C: 7E1E0301
	v_mov_b32_e32 v16, v1                                      // 000000003860: 7E200301
	v_mov_b32_e32 v17, v1                                      // 000000003864: 7E220301
	v_mov_b32_e32 v18, v1                                      // 000000003868: 7E240301
	v_mov_b32_e32 v19, v1                                      // 00000000386C: 7E260301
	v_mov_b32_e32 v20, v1                                      // 000000003870: 7E280301
	v_mov_b32_e32 v21, v1                                      // 000000003874: 7E2A0301
	v_mov_b32_e32 v22, v1                                      // 000000003878: 7E2C0301
	v_mov_b32_e32 v23, v1                                      // 00000000387C: 7E2E0301
	v_mov_b32_e32 v24, v1                                      // 000000003880: 7E300301
	v_mov_b32_e32 v25, v1                                      // 000000003884: 7E320301
	v_mov_b32_e32 v26, v1                                      // 000000003888: 7E340301
	v_mov_b32_e32 v27, v1                                      // 00000000388C: 7E360301
	v_mov_b32_e32 v28, v1                                      // 000000003890: 7E380301
	v_mov_b32_e32 v29, v1                                      // 000000003894: 7E3A0301
	v_mov_b32_e32 v30, v1                                      // 000000003898: 7E3C0301
	v_mov_b32_e32 v31, v1                                      // 00000000389C: 7E3E0301
	v_mov_b32_e32 v32, v1                                      // 0000000038A0: 7E400301
	v_mov_b32_e32 v33, v1                                      // 0000000038A4: 7E420301
	v_mov_b32_e32 v34, v1                                      // 0000000038A8: 7E440301
	v_mov_b32_e32 v35, v1                                      // 0000000038AC: 7E460301
	v_mov_b32_e32 v36, v1                                      // 0000000038B0: 7E480301
	v_mov_b32_e32 v37, v1                                      // 0000000038B4: 7E4A0301
	v_mov_b32_e32 v38, v1                                      // 0000000038B8: 7E4C0301
	v_mov_b32_e32 v39, v1                                      // 0000000038BC: 7E4E0301
	v_mov_b32_e32 v40, v1                                      // 0000000038C0: 7E500301
	v_mov_b32_e32 v41, v1                                      // 0000000038C4: 7E520301
	v_mov_b32_e32 v42, v1                                      // 0000000038C8: 7E540301
	v_mov_b32_e32 v43, v1                                      // 0000000038CC: 7E560301
	v_mov_b32_e32 v44, v1                                      // 0000000038D0: 7E580301
	v_mov_b32_e32 v45, v1                                      // 0000000038D4: 7E5A0301
	v_mov_b32_e32 v46, v1                                      // 0000000038D8: 7E5C0301
	v_mov_b32_e32 v47, v1                                      // 0000000038DC: 7E5E0301
	v_mov_b32_e32 v48, v1                                      // 0000000038E0: 7E600301
	v_mov_b32_e32 v49, v1                                      // 0000000038E4: 7E620301
	v_mov_b32_e32 v50, v1                                      // 0000000038E8: 7E640301
	v_mov_b32_e32 v51, v1                                      // 0000000038EC: 7E660301
	v_mov_b32_e32 v52, v1                                      // 0000000038F0: 7E680301
	v_mov_b32_e32 v53, v1                                      // 0000000038F4: 7E6A0301
	v_mov_b32_e32 v54, v1                                      // 0000000038F8: 7E6C0301
	v_mov_b32_e32 v55, v1                                      // 0000000038FC: 7E6E0301
	v_mov_b32_e32 v56, v1                                      // 000000003900: 7E700301
	v_mov_b32_e32 v57, v1                                      // 000000003904: 7E720301
	v_mov_b32_e32 v58, v1                                      // 000000003908: 7E740301
	v_mov_b32_e32 v59, v1                                      // 00000000390C: 7E760301
	v_mov_b32_e32 v60, v1                                      // 000000003910: 7E780301
	v_mov_b32_e32 v61, v1                                      // 000000003914: 7E7A0301
	v_mov_b32_e32 v62, v1                                      // 000000003918: 7E7C0301
	v_mov_b32_e32 v63, v1                                      // 00000000391C: 7E7E0301
	v_mov_b32_e32 v64, v1                                      // 000000003920: 7E800301
	s_branch 28                                                // 000000003924: BF82001C <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x998>
	s_waitcnt vmcnt(0)                                         // 000000003928: BF8C0F70
	s_barrier                                                  // 00000000392C: BF8A0000
	v_add_co_u32_e32 v80, vcc, s54, v80                        // 000000003930: 32A0A036
	v_addc_co_u32_e32 v81, vcc, 0, v81, vcc                    // 000000003934: 38A2A280
	v_add_co_u32_e32 v82, vcc, s54, v82                        // 000000003938: 32A4A436
	v_addc_co_u32_e32 v83, vcc, 0, v83, vcc                    // 00000000393C: 38A6A680
	v_add_co_u32_e32 v84, vcc, s54, v84                        // 000000003940: 32A8A836
	v_addc_co_u32_e32 v85, vcc, 0, v85, vcc                    // 000000003944: 38AAAA80
	v_add_co_u32_e32 v86, vcc, s54, v86                        // 000000003948: 32ACAC36
	v_addc_co_u32_e32 v87, vcc, 0, v87, vcc                    // 00000000394C: 38AEAE80
	v_add_co_u32_e32 v94, vcc, s54, v94                        // 000000003950: 32BCBC36
	v_addc_co_u32_e32 v95, vcc, 0, v95, vcc                    // 000000003954: 38BEBE80
	v_add_co_u32_e32 v92, vcc, s54, v92                        // 000000003958: 32B8B836
	v_addc_co_u32_e32 v93, vcc, 0, v93, vcc                    // 00000000395C: 38BABA80
	v_add_co_u32_e32 v90, vcc, 0x100, v90                      // 000000003960: 32B4B4FF 00000100
	v_addc_co_u32_e32 v91, vcc, 0, v91, vcc                    // 000000003968: 38B6B680
	v_add_co_u32_e32 v88, vcc, 0x100, v88                      // 00000000396C: 32B0B0FF 00000100
	s_sub_i32 s74, 1, s74                                      // 000000003974: 81CA4A81
	s_sub_i32 s70, 1, s70                                      // 000000003978: 81C64681
	v_addc_co_u32_e32 v89, vcc, 0, v89, vcc                    // 00000000397C: 38B2B280
	s_add_i32 s48, s73, 0x80                                   // 000000003980: 8130FF49 00000080
	s_add_i32 s75, s75, s72                                    // 000000003988: 814B484B
	s_mov_b32 s76, s73                                         // 00000000398C: BECC0049
	s_mov_b32 s73, s48                                         // 000000003990: BEC90030
	s_cbranch_execz 540                                        // 000000003994: BF88021C <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1208>
	s_cmp_lt_i32 s73, s27                                      // 000000003998: BF041B49
	s_cselect_b64 s[48:49], -1, 0                              // 00000000399C: 85B080C1
	s_cmp_ge_i32 s73, s27                                      // 0000000039A0: BF031B49
	s_cbranch_scc1 113                                         // 0000000039A4: BF850071 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb6c>
	s_and_saveexec_b64 s[50:51], s[0:1]                        // 0000000039A8: BEB22000
	s_cbranch_execz 110                                        // 0000000039AC: BF88006E <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb68>
	s_lshl_b32 s12, s70, 14                                    // 0000000039B0: 8E0C8E46
	s_add_i32 s77, s12, 0                                      // 0000000039B4: 814D800C
	s_mov_b64 s[12:13], -1                                     // 0000000039B8: BE8C01C1
	s_and_b64 vcc, exec, s[46:47]                              // 0000000039BC: 86EA2E7E
	s_cbranch_vccz 32                                          // 0000000039C0: BF860020 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xa44>
	v_add_u32_e32 v65, v88, v112                               // 0000000039C4: 6882E158
	v_add_u32_e32 v66, s77, v78                                // 0000000039C8: 68849C4D
	v_readfirstlane_b32 s12, v66                               // 0000000039CC: 7E180542
	s_mov_b32 m0, s12                                          // 0000000039D0: BEFC000C
	s_nop 0                                                    // 0000000039D4: BF800000
	buffer_load_dwordx4 v65, s[28:31], 0 offen lds             // 0000000039D8: E05D1000 80070041
	v_add_u32_e32 v65, v94, v112                               // 0000000039E0: 6882E15E
	v_add_u32_e32 v67, 0x1000, v66                             // 0000000039E4: 688684FF 00001000
	v_readfirstlane_b32 s12, v67                               // 0000000039EC: 7E180543
	s_mov_b32 m0, s12                                          // 0000000039F0: BEFC000C
	s_nop 0                                                    // 0000000039F4: BF800000
	buffer_load_dwordx4 v65, s[28:31], 0 offen lds             // 0000000039F8: E05D1000 80070041
	v_add_u32_e32 v65, v92, v112                               // 000000003A00: 6882E15C
	v_add_u32_e32 v67, 0x2000, v66                             // 000000003A04: 688684FF 00002000
	v_readfirstlane_b32 s12, v67                               // 000000003A0C: 7E180543
	s_mov_b32 m0, s12                                          // 000000003A10: BEFC000C
	s_nop 0                                                    // 000000003A14: BF800000
	buffer_load_dwordx4 v65, s[28:31], 0 offen lds             // 000000003A18: E05D1000 80070041
	v_add_u32_e32 v65, v90, v112                               // 000000003A20: 6882E15A
	v_add_u32_e32 v66, 0x3000, v66                             // 000000003A24: 688484FF 00003000
	v_readfirstlane_b32 s12, v66                               // 000000003A2C: 7E180542
	s_mov_b32 m0, s12                                          // 000000003A30: BEFC000C
	s_nop 0                                                    // 000000003A34: BF800000
	buffer_load_dwordx4 v65, s[28:31], 0 offen lds             // 000000003A38: E05D1000 80070041
	s_mov_b64 s[12:13], 0                                      // 000000003A40: BE8C0180
	s_andn2_b64 vcc, exec, s[12:13]                            // 000000003A44: 89EA0C7E
	s_cbranch_vccnz 71                                         // 000000003A48: BF870047 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb68>
	v_add3_u32 v65, v106, s73, 7                               // 000000003A4C: D1FF0041 021C936A
	v_cmp_gt_i32_e32 vcc, s27, v65                             // 000000003A54: 7D88821B
	s_and_b64 s[12:13], s[2:3], vcc                            // 000000003A58: 868C6A02
	v_mov_b32_e32 v65, 0                                       // 000000003A5C: 7E820280
	v_mov_b32_e32 v66, 0                                       // 000000003A60: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000003A64: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000003A68: 7E880280
	v_mov_b32_e32 v69, 0                                       // 000000003A6C: 7E8A0280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000003A70: BEB4200C
	s_cbranch_execz 6                                          // 000000003A74: BF880006 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xa90>
	v_add_co_u32_e64 v66, s[12:13], v86, v112                  // 000000003A78: D1190C42 0002E156
	v_addc_co_u32_e64 v67, s[12:13], 0, v87, s[12:13]          // 000000003A80: D11C0C43 0032AE80
	global_load_dwordx4 v[66:69], v[66:67], off                // 000000003A88: DC5C8000 427F0042
	s_or_b64 exec, exec, s[52:53]                              // 000000003A90: 87FE347E
	v_add_u32_e32 v115, s77, v109                              // 000000003A94: 68E6DA4D
	s_waitcnt vmcnt(0)                                         // 000000003A98: BF8C0F70
	ds_write_b128 v115, v[66:69]                               // 000000003A9C: D9BE0000 00004273
	s_and_b64 s[12:13], s[4:5], vcc                            // 000000003AA4: 868C6A04
	v_mov_b32_e32 v66, 0                                       // 000000003AA8: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000003AAC: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000003AB0: 7E880280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000003AB4: BEB4200C
	s_cbranch_execz 6                                          // 000000003AB8: BF880006 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xad4>
	v_add_co_u32_e64 v65, s[12:13], v84, v112                  // 000000003ABC: D1190C41 0002E154
	v_addc_co_u32_e64 v66, s[12:13], 0, v85, s[12:13]          // 000000003AC4: D11C0C42 0032AA80
	global_load_dwordx4 v[65:68], v[65:66], off                // 000000003ACC: DC5C8000 417F0041
	s_or_b64 exec, exec, s[52:53]                              // 000000003AD4: 87FE347E
	s_waitcnt vmcnt(0)                                         // 000000003AD8: BF8C0F70
	ds_write_b128 v115, v[65:68] offset:4096                   // 000000003ADC: D9BE1000 00004173
	s_and_b64 s[12:13], s[10:11], vcc                          // 000000003AE4: 868C6A0A
	v_mov_b32_e32 v65, 0                                       // 000000003AE8: 7E820280
	v_mov_b32_e32 v66, 0                                       // 000000003AEC: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000003AF0: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000003AF4: 7E880280
	v_mov_b32_e32 v69, 0                                       // 000000003AF8: 7E8A0280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000003AFC: BEB4200C
	s_cbranch_execz 6                                          // 000000003B00: BF880006 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb1c>
	v_add_co_u32_e64 v66, s[12:13], v82, v112                  // 000000003B04: D1190C42 0002E152
	v_addc_co_u32_e64 v67, s[12:13], 0, v83, s[12:13]          // 000000003B0C: D11C0C43 0032A680
	global_load_dwordx4 v[66:69], v[66:67], off                // 000000003B14: DC5C8000 427F0042
	s_or_b64 exec, exec, s[52:53]                              // 000000003B1C: 87FE347E
	s_waitcnt vmcnt(0)                                         // 000000003B20: BF8C0F70
	ds_write_b128 v115, v[66:69] offset:8192                   // 000000003B24: D9BE2000 00004273
	s_and_b64 s[52:53], s[8:9], vcc                            // 000000003B2C: 86B46A08
	v_mov_b32_e32 v66, 0                                       // 000000003B30: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000003B34: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000003B38: 7E880280
	s_and_saveexec_b64 s[12:13], s[52:53]                      // 000000003B3C: BE8C2034
	s_cbranch_execz 4                                          // 000000003B40: BF880004 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb54>
	v_add_co_u32_e32 v65, vcc, v80, v112                       // 000000003B44: 3282E150
	v_addc_co_u32_e32 v66, vcc, 0, v81, vcc                    // 000000003B48: 3884A280
	global_load_dwordx4 v[65:68], v[65:66], off                // 000000003B4C: DC5C8000 417F0041
	s_or_b64 exec, exec, s[12:13]                              // 000000003B54: 87FE0C7E
	v_add_u32_e32 v69, s77, v109                               // 000000003B58: 688ADA4D
	s_waitcnt vmcnt(0)                                         // 000000003B5C: BF8C0F70
	ds_write_b128 v69, v[65:68] offset:12288                   // 000000003B60: D9BE3000 00004145
	s_or_b64 exec, exec, s[50:51]                              // 000000003B68: 87FE327E
	s_setprio 1                                                // 000000003B6C: BF8F0001
	s_lshr_b32 s12, s76, 5                                     // 000000003B70: 8F0C854C
	s_mul_i32 s12, s12, s71                                    // 000000003B74: 920C470C
	v_add_u32_e32 v65, s12, v110                               // 000000003B78: 6882DC0C
	v_lshl_or_b32 v65, v65, 10, v108                           // 000000003B7C: D2000041 05B11541
	v_add_u32_e32 v69, 0x400, v65                              // 000000003B84: 688A82FF 00000400
	buffer_load_dwordx4 v[65:68], v65, s[36:39], 0 offen       // 000000003B8C: E05C1000 80094141
	buffer_load_dwordx4 v[115:118], v69, s[36:39], 0 offen     // 000000003B94: E05C1000 80097345
	v_add_u32_e32 v69, s12, v111                               // 000000003B9C: 688ADE0C
	v_lshl_or_b32 v69, v69, 10, v108                           // 000000003BA0: D2000045 05B11545
	v_add_u32_e32 v123, 0x400, v69                             // 000000003BA8: 68F68AFF 00000400
	buffer_load_dwordx4 v[119:122], v69, s[36:39], 0 offen     // 000000003BB0: E05C1000 80097745
	buffer_load_dwordx4 v[123:126], v123, s[36:39], 0 offen    // 000000003BB8: E05C1000 80097B7B
	s_waitcnt vmcnt(0)                                         // 000000003BC0: BF8C0F70
	v_add_u32_e32 v69, s75, v114                               // 000000003BC4: 688AE44B
	v_add_u32_e32 v131, s75, v113                              // 000000003BC8: 6906E24B
	buffer_load_dwordx4 v[127:130], v69, s[36:39], 0 offen     // 000000003BCC: E05C1000 80097F45
	buffer_load_dwordx4 v[131:134], v131, s[36:39], 0 offen    // 000000003BD4: E05C1000 80098383
	v_add_u32_e32 v135, 0x2000, v69                            // 000000003BDC: 690E8AFF 00002000
	v_add_u32_e32 v69, 0x2400, v69                             // 000000003BE4: 688A8AFF 00002400
	buffer_load_dwordx4 v[135:138], v135, s[36:39], 0 offen    // 000000003BEC: E05C1000 80098787
	buffer_load_dwordx4 v[139:142], v69, s[36:39], 0 offen     // 000000003BF4: E05C1000 80098B45
	s_lshl_b32 s13, s74, 14                                    // 000000003BFC: 8E0D8E4A
	s_add_i32 s13, s13, 0                                      // 000000003C00: 810D800D
	v_add3_u32 v69, v99, v100, s13                             // 000000003C04: D1FF0045 0036C963
	ds_read_b128 v[143:146], v69                               // 000000003C0C: D9FE0000 8F000045
	s_waitcnt lgkmcnt(0)                                       // 000000003C14: BF8CC07F
	v_add_u32_e32 v147, 0x1000, v69                            // 000000003C18: 69268AFF 00001000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[143:144], v[65:66], v[61:64]  // 000000003C20: FFD4003D 04F6838F
	v_mmac_f32_16x16x16_bf16 v[61:64], v[145:146], v[67:68], v[61:64]  // 000000003C28: FFD4003D 04F68791
	v_mmac_f32_16x16x16_bf16 v[57:60], v[143:144], v[115:116], v[57:60]  // 000000003C30: FFD40039 04E6E78F
	v_mmac_f32_16x16x16_bf16 v[57:60], v[145:146], v[117:118], v[57:60]  // 000000003C38: FFD40039 04E6EB91
	v_mmac_f32_16x16x16_bf16 v[53:56], v[143:144], v[119:120], v[53:56]  // 000000003C40: FFD40035 04D6EF8F
	v_mmac_f32_16x16x16_bf16 v[53:56], v[145:146], v[121:122], v[53:56]  // 000000003C48: FFD40035 04D6F391
	v_mmac_f32_16x16x16_bf16 v[49:52], v[143:144], v[123:124], v[49:52]  // 000000003C50: FFD40031 04C6F78F
	v_mmac_f32_16x16x16_bf16 v[49:52], v[145:146], v[125:126], v[49:52]  // 000000003C58: FFD40031 04C6FB91
	ds_read_b128 v[143:146], v147                              // 000000003C60: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003C68: BF8CC07F
	v_add_u32_e32 v147, 0x2000, v69                            // 000000003C6C: 69268AFF 00002000
	v_mmac_f32_16x16x16_bf16 v[45:48], v[143:144], v[65:66], v[45:48]  // 000000003C74: FFD4002D 04B6838F
	v_mmac_f32_16x16x16_bf16 v[45:48], v[145:146], v[67:68], v[45:48]  // 000000003C7C: FFD4002D 04B68791
	v_mmac_f32_16x16x16_bf16 v[41:44], v[143:144], v[115:116], v[41:44]  // 000000003C84: FFD40029 04A6E78F
	v_mmac_f32_16x16x16_bf16 v[41:44], v[145:146], v[117:118], v[41:44]  // 000000003C8C: FFD40029 04A6EB91
	v_mmac_f32_16x16x16_bf16 v[37:40], v[143:144], v[119:120], v[37:40]  // 000000003C94: FFD40025 0496EF8F
	v_mmac_f32_16x16x16_bf16 v[37:40], v[145:146], v[121:122], v[37:40]  // 000000003C9C: FFD40025 0496F391
	v_mmac_f32_16x16x16_bf16 v[33:36], v[143:144], v[123:124], v[33:36]  // 000000003CA4: FFD40021 0486F78F
	v_mmac_f32_16x16x16_bf16 v[33:36], v[145:146], v[125:126], v[33:36]  // 000000003CAC: FFD40021 0486FB91
	ds_read_b128 v[143:146], v147                              // 000000003CB4: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003CBC: BF8CC07F
	v_add_u32_e32 v147, 0x3000, v69                            // 000000003CC0: 69268AFF 00003000
	v_mmac_f32_16x16x16_bf16 v[29:32], v[143:144], v[65:66], v[29:32]  // 000000003CC8: FFD4001D 0476838F
	v_mmac_f32_16x16x16_bf16 v[29:32], v[145:146], v[67:68], v[29:32]  // 000000003CD0: FFD4001D 04768791
	v_mmac_f32_16x16x16_bf16 v[25:28], v[143:144], v[115:116], v[25:28]  // 000000003CD8: FFD40019 0466E78F
	v_mmac_f32_16x16x16_bf16 v[25:28], v[145:146], v[117:118], v[25:28]  // 000000003CE0: FFD40019 0466EB91
	v_mmac_f32_16x16x16_bf16 v[21:24], v[143:144], v[119:120], v[21:24]  // 000000003CE8: FFD40015 0456EF8F
	v_mmac_f32_16x16x16_bf16 v[21:24], v[145:146], v[121:122], v[21:24]  // 000000003CF0: FFD40015 0456F391
	v_mmac_f32_16x16x16_bf16 v[17:20], v[143:144], v[123:124], v[17:20]  // 000000003CF8: FFD40011 0446F78F
	v_mmac_f32_16x16x16_bf16 v[17:20], v[145:146], v[125:126], v[17:20]  // 000000003D00: FFD40011 0446FB91
	ds_read_b128 v[143:146], v147                              // 000000003D08: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003D10: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[143:144], v[65:66], v[13:16]  // 000000003D14: FFD4000D 0436838F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[145:146], v[67:68], v[13:16]  // 000000003D1C: FFD4000D 04368791
	v_mmac_f32_16x16x16_bf16 v[9:12], v[143:144], v[115:116], v[9:12]  // 000000003D24: FFD40009 0426E78F
	v_mmac_f32_16x16x16_bf16 v[9:12], v[145:146], v[117:118], v[9:12]  // 000000003D2C: FFD40009 0426EB91
	v_mmac_f32_16x16x16_bf16 v[5:8], v[143:144], v[119:120], v[5:8]  // 000000003D34: FFD40005 0416EF8F
	v_mmac_f32_16x16x16_bf16 v[5:8], v[145:146], v[121:122], v[5:8]  // 000000003D3C: FFD40005 0416F391
	v_mmac_f32_16x16x16_bf16 v[1:4], v[143:144], v[123:124], v[1:4]  // 000000003D44: FFD40001 0406F78F
	v_mmac_f32_16x16x16_bf16 v[1:4], v[145:146], v[125:126], v[1:4]  // 000000003D4C: FFD40001 0406FB91
	s_waitcnt vmcnt(0)                                         // 000000003D54: BF8C0F70
	s_lshl_b32 s13, s71, 1                                     // 000000003D58: 8E0D8147
	s_add_i32 s12, s12, s13                                    // 000000003D5C: 810C0D0C
	v_add_u32_e32 v65, s12, v110                               // 000000003D60: 6882DC0C
	v_lshl_or_b32 v65, v65, 10, v108                           // 000000003D64: D2000041 05B11541
	v_add_u32_e32 v115, 0x400, v65                             // 000000003D6C: 68E682FF 00000400
	buffer_load_dwordx4 v[65:68], v65, s[36:39], 0 offen       // 000000003D74: E05C1000 80094141
	buffer_load_dwordx4 v[115:118], v115, s[36:39], 0 offen    // 000000003D7C: E05C1000 80097373
	v_add_u32_e32 v119, s12, v111                              // 000000003D84: 68EEDE0C
	v_lshl_or_b32 v119, v119, 10, v108                         // 000000003D88: D2000077 05B11577
	v_add_u32_e32 v123, 0x400, v119                            // 000000003D90: 68F6EEFF 00000400
	buffer_load_dwordx4 v[119:122], v119, s[36:39], 0 offen    // 000000003D98: E05C1000 80097777
	buffer_load_dwordx4 v[123:126], v123, s[36:39], 0 offen    // 000000003DA0: E05C1000 80097B7B
	v_add_u32_e32 v143, 0x400, v69                             // 000000003DA8: 691E8AFF 00000400
	ds_read_b128 v[143:146], v143                              // 000000003DB0: D9FE0000 8F00008F
	s_waitcnt lgkmcnt(0)                                       // 000000003DB8: BF8CC07F
	v_add_u32_e32 v147, 0x1400, v69                            // 000000003DBC: 69268AFF 00001400
	s_nop 0                                                    // 000000003DC4: BF800000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[143:144], v[127:128], v[61:64]  // 000000003DC8: FFD4003D 04F6FF8F
	v_mmac_f32_16x16x16_bf16 v[61:64], v[145:146], v[129:130], v[61:64]  // 000000003DD0: FFD4003D 04F70391
	v_mmac_f32_16x16x16_bf16 v[57:60], v[143:144], v[131:132], v[57:60]  // 000000003DD8: FFD40039 04E7078F
	v_mmac_f32_16x16x16_bf16 v[57:60], v[145:146], v[133:134], v[57:60]  // 000000003DE0: FFD40039 04E70B91
	v_mmac_f32_16x16x16_bf16 v[53:56], v[143:144], v[135:136], v[53:56]  // 000000003DE8: FFD40035 04D70F8F
	v_mmac_f32_16x16x16_bf16 v[53:56], v[145:146], v[137:138], v[53:56]  // 000000003DF0: FFD40035 04D71391
	v_mmac_f32_16x16x16_bf16 v[49:52], v[143:144], v[139:140], v[49:52]  // 000000003DF8: FFD40031 04C7178F
	v_mmac_f32_16x16x16_bf16 v[49:52], v[145:146], v[141:142], v[49:52]  // 000000003E00: FFD40031 04C71B91
	ds_read_b128 v[143:146], v147                              // 000000003E08: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003E10: BF8CC07F
	v_add_u32_e32 v147, 0x2400, v69                            // 000000003E14: 69268AFF 00002400
	v_mmac_f32_16x16x16_bf16 v[45:48], v[143:144], v[127:128], v[45:48]  // 000000003E1C: FFD4002D 04B6FF8F
	v_mmac_f32_16x16x16_bf16 v[45:48], v[145:146], v[129:130], v[45:48]  // 000000003E24: FFD4002D 04B70391
	v_mmac_f32_16x16x16_bf16 v[41:44], v[143:144], v[131:132], v[41:44]  // 000000003E2C: FFD40029 04A7078F
	v_mmac_f32_16x16x16_bf16 v[41:44], v[145:146], v[133:134], v[41:44]  // 000000003E34: FFD40029 04A70B91
	v_mmac_f32_16x16x16_bf16 v[37:40], v[143:144], v[135:136], v[37:40]  // 000000003E3C: FFD40025 04970F8F
	v_mmac_f32_16x16x16_bf16 v[37:40], v[145:146], v[137:138], v[37:40]  // 000000003E44: FFD40025 04971391
	v_mmac_f32_16x16x16_bf16 v[33:36], v[143:144], v[139:140], v[33:36]  // 000000003E4C: FFD40021 0487178F
	v_mmac_f32_16x16x16_bf16 v[33:36], v[145:146], v[141:142], v[33:36]  // 000000003E54: FFD40021 04871B91
	ds_read_b128 v[143:146], v147                              // 000000003E5C: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003E64: BF8CC07F
	v_add_u32_e32 v147, 0x3400, v69                            // 000000003E68: 69268AFF 00003400
	v_mmac_f32_16x16x16_bf16 v[29:32], v[143:144], v[127:128], v[29:32]  // 000000003E70: FFD4001D 0476FF8F
	v_mmac_f32_16x16x16_bf16 v[29:32], v[145:146], v[129:130], v[29:32]  // 000000003E78: FFD4001D 04770391
	v_mmac_f32_16x16x16_bf16 v[25:28], v[143:144], v[131:132], v[25:28]  // 000000003E80: FFD40019 0467078F
	v_mmac_f32_16x16x16_bf16 v[25:28], v[145:146], v[133:134], v[25:28]  // 000000003E88: FFD40019 04670B91
	v_mmac_f32_16x16x16_bf16 v[21:24], v[143:144], v[135:136], v[21:24]  // 000000003E90: FFD40015 04570F8F
	v_mmac_f32_16x16x16_bf16 v[21:24], v[145:146], v[137:138], v[21:24]  // 000000003E98: FFD40015 04571391
	v_mmac_f32_16x16x16_bf16 v[17:20], v[143:144], v[139:140], v[17:20]  // 000000003EA0: FFD40011 0447178F
	v_mmac_f32_16x16x16_bf16 v[17:20], v[145:146], v[141:142], v[17:20]  // 000000003EA8: FFD40011 04471B91
	ds_read_b128 v[143:146], v147                              // 000000003EB0: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003EB8: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[143:144], v[127:128], v[13:16]  // 000000003EBC: FFD4000D 0436FF8F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[145:146], v[129:130], v[13:16]  // 000000003EC4: FFD4000D 04370391
	v_mmac_f32_16x16x16_bf16 v[9:12], v[143:144], v[131:132], v[9:12]  // 000000003ECC: FFD40009 0427078F
	v_mmac_f32_16x16x16_bf16 v[9:12], v[145:146], v[133:134], v[9:12]  // 000000003ED4: FFD40009 04270B91
	v_mmac_f32_16x16x16_bf16 v[5:8], v[143:144], v[135:136], v[5:8]  // 000000003EDC: FFD40005 04170F8F
	v_mmac_f32_16x16x16_bf16 v[5:8], v[145:146], v[137:138], v[5:8]  // 000000003EE4: FFD40005 04171391
	v_mmac_f32_16x16x16_bf16 v[1:4], v[143:144], v[139:140], v[1:4]  // 000000003EEC: FFD40001 0407178F
	v_mmac_f32_16x16x16_bf16 v[1:4], v[145:146], v[141:142], v[1:4]  // 000000003EF4: FFD40001 04071B91
	s_waitcnt vmcnt(0)                                         // 000000003EFC: BF8C0F70
	s_add_i32 s12, s12, s71                                    // 000000003F00: 810C470C
	v_add_u32_e32 v127, s12, v110                              // 000000003F04: 68FEDC0C
	v_lshl_or_b32 v127, v127, 10, v108                         // 000000003F08: D200007F 05B1157F
	v_add_u32_e32 v131, 0x400, v127                            // 000000003F10: 6906FEFF 00000400
	buffer_load_dwordx4 v[127:130], v127, s[36:39], 0 offen    // 000000003F18: E05C1000 80097F7F
	buffer_load_dwordx4 v[131:134], v131, s[36:39], 0 offen    // 000000003F20: E05C1000 80098383
	v_add_u32_e32 v135, s12, v111                              // 000000003F28: 690EDE0C
	v_lshl_or_b32 v135, v135, 10, v108                         // 000000003F2C: D2000087 05B11587
	v_add_u32_e32 v139, 0x400, v135                            // 000000003F34: 69170EFF 00000400
	buffer_load_dwordx4 v[135:138], v135, s[36:39], 0 offen    // 000000003F3C: E05C1000 80098787
	buffer_load_dwordx4 v[139:142], v139, s[36:39], 0 offen    // 000000003F44: E05C1000 80098B8B
	v_add_u32_e32 v143, 0x800, v69                             // 000000003F4C: 691E8AFF 00000800
	ds_read_b128 v[143:146], v143                              // 000000003F54: D9FE0000 8F00008F
	s_waitcnt lgkmcnt(0)                                       // 000000003F5C: BF8CC07F
	v_add_u32_e32 v147, 0x1800, v69                            // 000000003F60: 69268AFF 00001800
	s_nop 0                                                    // 000000003F68: BF800000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[143:144], v[65:66], v[61:64]  // 000000003F6C: FFD4003D 04F6838F
	v_mmac_f32_16x16x16_bf16 v[61:64], v[145:146], v[67:68], v[61:64]  // 000000003F74: FFD4003D 04F68791
	v_mmac_f32_16x16x16_bf16 v[57:60], v[143:144], v[115:116], v[57:60]  // 000000003F7C: FFD40039 04E6E78F
	v_mmac_f32_16x16x16_bf16 v[57:60], v[145:146], v[117:118], v[57:60]  // 000000003F84: FFD40039 04E6EB91
	v_mmac_f32_16x16x16_bf16 v[53:56], v[143:144], v[119:120], v[53:56]  // 000000003F8C: FFD40035 04D6EF8F
	v_mmac_f32_16x16x16_bf16 v[53:56], v[145:146], v[121:122], v[53:56]  // 000000003F94: FFD40035 04D6F391
	v_mmac_f32_16x16x16_bf16 v[49:52], v[143:144], v[123:124], v[49:52]  // 000000003F9C: FFD40031 04C6F78F
	v_mmac_f32_16x16x16_bf16 v[49:52], v[145:146], v[125:126], v[49:52]  // 000000003FA4: FFD40031 04C6FB91
	ds_read_b128 v[143:146], v147                              // 000000003FAC: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000003FB4: BF8CC07F
	v_add_u32_e32 v147, 0x2800, v69                            // 000000003FB8: 69268AFF 00002800
	v_mmac_f32_16x16x16_bf16 v[45:48], v[143:144], v[65:66], v[45:48]  // 000000003FC0: FFD4002D 04B6838F
	v_mmac_f32_16x16x16_bf16 v[45:48], v[145:146], v[67:68], v[45:48]  // 000000003FC8: FFD4002D 04B68791
	v_mmac_f32_16x16x16_bf16 v[41:44], v[143:144], v[115:116], v[41:44]  // 000000003FD0: FFD40029 04A6E78F
	v_mmac_f32_16x16x16_bf16 v[41:44], v[145:146], v[117:118], v[41:44]  // 000000003FD8: FFD40029 04A6EB91
	v_mmac_f32_16x16x16_bf16 v[37:40], v[143:144], v[119:120], v[37:40]  // 000000003FE0: FFD40025 0496EF8F
	v_mmac_f32_16x16x16_bf16 v[37:40], v[145:146], v[121:122], v[37:40]  // 000000003FE8: FFD40025 0496F391
	v_mmac_f32_16x16x16_bf16 v[33:36], v[143:144], v[123:124], v[33:36]  // 000000003FF0: FFD40021 0486F78F
	v_mmac_f32_16x16x16_bf16 v[33:36], v[145:146], v[125:126], v[33:36]  // 000000003FF8: FFD40021 0486FB91
	ds_read_b128 v[143:146], v147                              // 000000004000: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 000000004008: BF8CC07F
	v_add_u32_e32 v147, 0x3800, v69                            // 00000000400C: 69268AFF 00003800
	v_mmac_f32_16x16x16_bf16 v[29:32], v[143:144], v[65:66], v[29:32]  // 000000004014: FFD4001D 0476838F
	v_mmac_f32_16x16x16_bf16 v[29:32], v[145:146], v[67:68], v[29:32]  // 00000000401C: FFD4001D 04768791
	v_mmac_f32_16x16x16_bf16 v[25:28], v[143:144], v[115:116], v[25:28]  // 000000004024: FFD40019 0466E78F
	v_mmac_f32_16x16x16_bf16 v[25:28], v[145:146], v[117:118], v[25:28]  // 00000000402C: FFD40019 0466EB91
	v_mmac_f32_16x16x16_bf16 v[21:24], v[143:144], v[119:120], v[21:24]  // 000000004034: FFD40015 0456EF8F
	v_mmac_f32_16x16x16_bf16 v[21:24], v[145:146], v[121:122], v[21:24]  // 00000000403C: FFD40015 0456F391
	v_mmac_f32_16x16x16_bf16 v[17:20], v[143:144], v[123:124], v[17:20]  // 000000004044: FFD40011 0446F78F
	v_mmac_f32_16x16x16_bf16 v[17:20], v[145:146], v[125:126], v[17:20]  // 00000000404C: FFD40011 0446FB91
	ds_read_b128 v[143:146], v147                              // 000000004054: D9FE0000 8F000093
	s_waitcnt lgkmcnt(0)                                       // 00000000405C: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[143:144], v[65:66], v[13:16]  // 000000004060: FFD4000D 0436838F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[145:146], v[67:68], v[13:16]  // 000000004068: FFD4000D 04368791
	v_mmac_f32_16x16x16_bf16 v[9:12], v[143:144], v[115:116], v[9:12]  // 000000004070: FFD40009 0426E78F
	v_mmac_f32_16x16x16_bf16 v[9:12], v[145:146], v[117:118], v[9:12]  // 000000004078: FFD40009 0426EB91
	v_mmac_f32_16x16x16_bf16 v[5:8], v[143:144], v[119:120], v[5:8]  // 000000004080: FFD40005 0416EF8F
	v_mmac_f32_16x16x16_bf16 v[5:8], v[145:146], v[121:122], v[5:8]  // 000000004088: FFD40005 0416F391
	v_mmac_f32_16x16x16_bf16 v[1:4], v[143:144], v[123:124], v[1:4]  // 000000004090: FFD40001 0406F78F
	v_mmac_f32_16x16x16_bf16 v[1:4], v[145:146], v[125:126], v[1:4]  // 000000004098: FFD40001 0406FB91
	s_waitcnt vmcnt(0)                                         // 0000000040A0: BF8C0F70
	v_add_u32_e32 v65, 0xc00, v69                              // 0000000040A4: 68828AFF 00000C00
	v_add_u32_e32 v115, 0x1c00, v69                            // 0000000040AC: 68E68AFF 00001C00
	v_add_u32_e32 v116, 0x2c00, v69                            // 0000000040B4: 68E88AFF 00002C00
	v_add_u32_e32 v69, 0x3c00, v69                             // 0000000040BC: 688A8AFF 00003C00
	ds_read_b128 v[65:68], v65                                 // 0000000040C4: D9FE0000 41000041
	s_waitcnt lgkmcnt(0)                                       // 0000000040CC: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[61:64], v[65:66], v[127:128], v[61:64]  // 0000000040D0: FFD4003D 04F6FF41
	v_mmac_f32_16x16x16_bf16 v[61:64], v[67:68], v[129:130], v[61:64]  // 0000000040D8: FFD4003D 04F70343
	v_mmac_f32_16x16x16_bf16 v[57:60], v[65:66], v[131:132], v[57:60]  // 0000000040E0: FFD40039 04E70741
	v_mmac_f32_16x16x16_bf16 v[57:60], v[67:68], v[133:134], v[57:60]  // 0000000040E8: FFD40039 04E70B43
	v_mmac_f32_16x16x16_bf16 v[53:56], v[65:66], v[135:136], v[53:56]  // 0000000040F0: FFD40035 04D70F41
	v_mmac_f32_16x16x16_bf16 v[53:56], v[67:68], v[137:138], v[53:56]  // 0000000040F8: FFD40035 04D71343
	v_mmac_f32_16x16x16_bf16 v[49:52], v[65:66], v[139:140], v[49:52]  // 000000004100: FFD40031 04C71741
	v_mmac_f32_16x16x16_bf16 v[49:52], v[67:68], v[141:142], v[49:52]  // 000000004108: FFD40031 04C71B43
	ds_read_b128 v[65:68], v115                                // 000000004110: D9FE0000 41000073
	s_waitcnt lgkmcnt(0)                                       // 000000004118: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[45:48], v[65:66], v[127:128], v[45:48]  // 00000000411C: FFD4002D 04B6FF41
	v_mmac_f32_16x16x16_bf16 v[45:48], v[67:68], v[129:130], v[45:48]  // 000000004124: FFD4002D 04B70343
	v_mmac_f32_16x16x16_bf16 v[41:44], v[65:66], v[131:132], v[41:44]  // 00000000412C: FFD40029 04A70741
	v_mmac_f32_16x16x16_bf16 v[41:44], v[67:68], v[133:134], v[41:44]  // 000000004134: FFD40029 04A70B43
	v_mmac_f32_16x16x16_bf16 v[37:40], v[65:66], v[135:136], v[37:40]  // 00000000413C: FFD40025 04970F41
	v_mmac_f32_16x16x16_bf16 v[37:40], v[67:68], v[137:138], v[37:40]  // 000000004144: FFD40025 04971343
	v_mmac_f32_16x16x16_bf16 v[33:36], v[65:66], v[139:140], v[33:36]  // 00000000414C: FFD40021 04871741
	v_mmac_f32_16x16x16_bf16 v[33:36], v[67:68], v[141:142], v[33:36]  // 000000004154: FFD40021 04871B43
	ds_read_b128 v[65:68], v116                                // 00000000415C: D9FE0000 41000074
	s_waitcnt lgkmcnt(0)                                       // 000000004164: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[29:32], v[65:66], v[127:128], v[29:32]  // 000000004168: FFD4001D 0476FF41
	v_mmac_f32_16x16x16_bf16 v[29:32], v[67:68], v[129:130], v[29:32]  // 000000004170: FFD4001D 04770343
	v_mmac_f32_16x16x16_bf16 v[25:28], v[65:66], v[131:132], v[25:28]  // 000000004178: FFD40019 04670741
	v_mmac_f32_16x16x16_bf16 v[25:28], v[67:68], v[133:134], v[25:28]  // 000000004180: FFD40019 04670B43
	v_mmac_f32_16x16x16_bf16 v[21:24], v[65:66], v[135:136], v[21:24]  // 000000004188: FFD40015 04570F41
	v_mmac_f32_16x16x16_bf16 v[21:24], v[67:68], v[137:138], v[21:24]  // 000000004190: FFD40015 04571343
	v_mmac_f32_16x16x16_bf16 v[17:20], v[65:66], v[139:140], v[17:20]  // 000000004198: FFD40011 04471741
	v_mmac_f32_16x16x16_bf16 v[17:20], v[67:68], v[141:142], v[17:20]  // 0000000041A0: FFD40011 04471B43
	ds_read_b128 v[65:68], v69                                 // 0000000041A8: D9FE0000 41000045
	s_waitcnt lgkmcnt(0)                                       // 0000000041B0: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[65:66], v[127:128], v[13:16]  // 0000000041B4: FFD4000D 0436FF41
	v_mmac_f32_16x16x16_bf16 v[13:16], v[67:68], v[129:130], v[13:16]  // 0000000041BC: FFD4000D 04370343
	v_mmac_f32_16x16x16_bf16 v[9:12], v[65:66], v[131:132], v[9:12]  // 0000000041C4: FFD40009 04270741
	v_mmac_f32_16x16x16_bf16 v[9:12], v[67:68], v[133:134], v[9:12]  // 0000000041CC: FFD40009 04270B43
	v_mmac_f32_16x16x16_bf16 v[5:8], v[65:66], v[135:136], v[5:8]  // 0000000041D4: FFD40005 04170F41
	v_mmac_f32_16x16x16_bf16 v[5:8], v[67:68], v[137:138], v[5:8]  // 0000000041DC: FFD40005 04171343
	v_mmac_f32_16x16x16_bf16 v[1:4], v[65:66], v[139:140], v[1:4]  // 0000000041E4: FFD40001 04071741
	v_mmac_f32_16x16x16_bf16 v[1:4], v[67:68], v[141:142], v[1:4]  // 0000000041EC: FFD40001 04071B43
	s_setprio 0                                                // 0000000041F4: BF8F0000
	s_andn2_b64 vcc, exec, s[48:49]                            // 0000000041F8: 89EA307E
	s_cbranch_vccz 64970                                       // 0000000041FC: BF86FDCA <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x928>
	s_mov_b32 s76, s73                                         // 000000004200: BECC0049
	s_mov_b32 s73, s48                                         // 000000004204: BEC90030
	v_mov_b32_e32 v66, s65                                     // 000000004208: 7E840241
	v_add_co_u32_e32 v67, vcc, s66, v107                       // 00000000420C: 3286D642
	v_addc_co_u32_e32 v66, vcc, v79, v66, vcc                  // 000000004210: 3884854F
	v_mul_lo_u32 v68, v66, s26                                 // 000000004214: D2850044 00003542
	v_mul_lo_u32 v69, v67, s68                                 // 00000000421C: D2850045 00008943
	v_mad_u64_u32 v[66:67], s[0:1], v67, s26, 0                // 000000004224: D1E80042 02003543
	v_cmp_gt_i32_e32 vcc, s63, v107                            // 00000000422C: 7D88D63F
	v_cmp_gt_i32_e64 s[4:5], s25, v107                         // 000000004230: D0C40004 0002D619
	v_add3_u32 v67, v67, v69, v68                              // 000000004238: D1FF0043 05128B43
	v_lshlrev_b64 v[66:67], 1, v[66:67]                        // 000000004240: D28F0042 00028481
	v_lshl_add_u32 v65, s69, 8, v106                           // 000000004248: D1FD0041 05A91045
	s_and_b64 s[2:3], vcc, s[4:5]                              // 000000004250: 8682046A
	v_mov_b32_e32 v69, s21                                     // 000000004254: 7E8A0215
	v_add_co_u32_e32 v68, vcc, s20, v66                        // 000000004258: 32888414
	v_addc_co_u32_e32 v67, vcc, v69, v67, vcc                  // 00000000425C: 38868745
	v_or_b32_e32 v66, 7, v65                                   // 000000004260: 28848287
	v_cmp_gt_i32_e32 vcc, s26, v66                             // 000000004264: 7D88841A
	s_and_b64 s[0:1], s[4:5], vcc                              // 000000004268: 86806A04
	s_and_saveexec_b64 s[8:9], s[0:1]                          // 00000000426C: BE882000
	s_cbranch_execz 73                                         // 000000004270: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1398>
	v_bfe_u32 v66, v61, 16, 1                                  // 000000004274: D1C80042 0205213D
	v_add3_u32 v61, v61, v66, s59                              // 00000000427C: D1FF003D 00EE853D
	v_bfe_u32 v66, v57, 16, 1                                  // 000000004284: D1C80042 02052139
	v_add3_u32 v57, v57, v66, s59                              // 00000000428C: D1FF0039 00EE8539
	v_bfe_u32 v66, v62, 16, 1                                  // 000000004294: D1C80042 0205213E
	v_add3_u32 v62, v62, v66, s59                              // 00000000429C: D1FF003E 00EE853E
	v_bfe_u32 v66, v58, 16, 1                                  // 0000000042A4: D1C80042 0205213A
	v_add3_u32 v58, v58, v66, s59                              // 0000000042AC: D1FF003A 00EE853A
	v_bfe_u32 v66, v63, 16, 1                                  // 0000000042B4: D1C80042 0205213F
	v_add3_u32 v63, v63, v66, s59                              // 0000000042BC: D1FF003F 00EE853F
	v_bfe_u32 v66, v59, 16, 1                                  // 0000000042C4: D1C80042 0205213B
	v_add3_u32 v59, v59, v66, s59                              // 0000000042CC: D1FF003B 00EE853B
	v_bfe_u32 v66, v64, 16, 1                                  // 0000000042D4: D1C80042 02052140
	v_lshrrev_b32_e32 v61, 16, v61                             // 0000000042DC: 207A7A90
	v_lshrrev_b32_e32 v57, 16, v57                             // 0000000042E0: 20727290
	v_lshrrev_b32_e32 v62, 16, v62                             // 0000000042E4: 207C7C90
	v_lshrrev_b32_e32 v58, 16, v58                             // 0000000042E8: 20747490
	v_add3_u32 v64, v64, v66, s59                              // 0000000042EC: D1FF0040 00EE8540
	v_bfe_u32 v66, v60, 16, 1                                  // 0000000042F4: D1C80042 0205213C
	v_cndmask_b32_e64 v61, 0, v61, s[2:3]                      // 0000000042FC: D100003D 000A7A80
	v_cndmask_b32_e64 v57, 0, v57, s[2:3]                      // 000000004304: D1000039 000A7280
	v_cndmask_b32_e64 v62, 0, v62, s[2:3]                      // 00000000430C: D100003E 000A7C80
	v_cndmask_b32_e64 v58, 0, v58, s[2:3]                      // 000000004314: D100003A 000A7480
	v_add3_u32 v60, v60, v66, s59                              // 00000000431C: D1FF003C 00EE853C
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004324: 2284829F
	v_perm_b32 v58, v58, v62, s60                              // 000000004328: D1ED003A 00F27D3A
	v_perm_b32 v57, v57, v61, s60                              // 000000004330: D1ED0039 00F27B39
	v_lshlrev_b64 v[61:62], 1, v[65:66]                        // 000000004338: D28F003D 00028281
	v_lshrrev_b32_e32 v63, 16, v63                             // 000000004340: 207E7E90
	v_lshrrev_b32_e32 v59, 16, v59                             // 000000004344: 20767690
	v_lshrrev_b32_e32 v64, 16, v64                             // 000000004348: 20808090
	v_lshrrev_b32_e32 v60, 16, v60                             // 00000000434C: 20787890
	v_cndmask_b32_e64 v63, 0, v63, s[2:3]                      // 000000004350: D100003F 000A7E80
	v_cndmask_b32_e64 v59, 0, v59, s[2:3]                      // 000000004358: D100003B 000A7680
	v_cndmask_b32_e64 v64, 0, v64, s[2:3]                      // 000000004360: D1000040 000A8080
	v_cndmask_b32_e64 v60, 0, v60, s[2:3]                      // 000000004368: D100003C 000A7880
	v_add_co_u32_e64 v61, s[0:1], v68, v61                     // 000000004370: D119003D 00027B44
	v_perm_b32 v60, v60, v64, s60                              // 000000004378: D1ED003C 00F2813C
	v_perm_b32 v59, v59, v63, s60                              // 000000004380: D1ED003B 00F27F3B
	v_addc_co_u32_e64 v62, s[0:1], v67, v62, s[0:1]            // 000000004388: D11C003E 00027D43
	global_store_dwordx4 v[61:62], v[57:60], off               // 000000004390: DC7C8000 007F393D
	s_or_b64 exec, exec, s[8:9]                                // 000000004398: 87FE087E
	s_nop 0                                                    // 00000000439C: BF800000
	v_add_u32_e32 v57, 0x87, v65                               // 0000000043A0: 687282FF 00000087
	v_cmp_gt_i32_e64 s[0:1], s26, v57                          // 0000000043A8: D0C40000 0002721A
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 0000000043B0: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 0000000043B4: BE842008
	s_cbranch_execz 73                                         // 0000000043B8: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x14e0>
	v_bfe_u32 v57, v53, 16, 1                                  // 0000000043BC: D1C80039 02052135
	v_add3_u32 v53, v53, v57, s59                              // 0000000043C4: D1FF0035 00EE7335
	v_bfe_u32 v57, v49, 16, 1                                  // 0000000043CC: D1C80039 02052131
	v_add3_u32 v49, v49, v57, s59                              // 0000000043D4: D1FF0031 00EE7331
	v_bfe_u32 v57, v54, 16, 1                                  // 0000000043DC: D1C80039 02052136
	v_add3_u32 v54, v54, v57, s59                              // 0000000043E4: D1FF0036 00EE7336
	v_bfe_u32 v57, v50, 16, 1                                  // 0000000043EC: D1C80039 02052132
	v_add3_u32 v50, v50, v57, s59                              // 0000000043F4: D1FF0032 00EE7332
	v_bfe_u32 v57, v55, 16, 1                                  // 0000000043FC: D1C80039 02052137
	v_add3_u32 v55, v55, v57, s59                              // 000000004404: D1FF0037 00EE7337
	v_bfe_u32 v57, v51, 16, 1                                  // 00000000440C: D1C80039 02052133
	v_lshrrev_b32_e32 v53, 16, v53                             // 000000004414: 206A6A90
	v_lshrrev_b32_e32 v49, 16, v49                             // 000000004418: 20626290
	v_lshrrev_b32_e32 v54, 16, v54                             // 00000000441C: 206C6C90
	v_lshrrev_b32_e32 v50, 16, v50                             // 000000004420: 20646490
	v_add3_u32 v51, v51, v57, s59                              // 000000004424: D1FF0033 00EE7333
	v_bfe_u32 v57, v56, 16, 1                                  // 00000000442C: D1C80039 02052138
	v_cndmask_b32_e64 v53, 0, v53, s[2:3]                      // 000000004434: D1000035 000A6A80
	v_cndmask_b32_e64 v49, 0, v49, s[2:3]                      // 00000000443C: D1000031 000A6280
	v_cndmask_b32_e64 v54, 0, v54, s[2:3]                      // 000000004444: D1000036 000A6C80
	v_cndmask_b32_e64 v50, 0, v50, s[2:3]                      // 00000000444C: D1000032 000A6480
	v_add3_u32 v56, v56, v57, s59                              // 000000004454: D1FF0038 00EE7338
	v_bfe_u32 v57, v52, 16, 1                                  // 00000000445C: D1C80039 02052134
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004464: 2284829F
	v_add3_u32 v52, v52, v57, s59                              // 000000004468: D1FF0034 00EE7334
	v_perm_b32 v50, v50, v54, s60                              // 000000004470: D1ED0032 00F26D32
	v_perm_b32 v49, v49, v53, s60                              // 000000004478: D1ED0031 00F26B31
	v_lshlrev_b64 v[53:54], 1, v[65:66]                        // 000000004480: D28F0035 00028281
	v_lshrrev_b32_e32 v55, 16, v55                             // 000000004488: 206E6E90
	v_lshrrev_b32_e32 v51, 16, v51                             // 00000000448C: 20666690
	v_lshrrev_b32_e32 v56, 16, v56                             // 000000004490: 20707090
	v_lshrrev_b32_e32 v52, 16, v52                             // 000000004494: 20686890
	v_cndmask_b32_e64 v55, 0, v55, s[2:3]                      // 000000004498: D1000037 000A6E80
	v_cndmask_b32_e64 v51, 0, v51, s[2:3]                      // 0000000044A0: D1000033 000A6680
	v_cndmask_b32_e64 v56, 0, v56, s[2:3]                      // 0000000044A8: D1000038 000A7080
	v_cndmask_b32_e64 v52, 0, v52, s[2:3]                      // 0000000044B0: D1000034 000A6880
	v_add_co_u32_e64 v53, s[2:3], v68, v53                     // 0000000044B8: D1190235 00026B44
	v_perm_b32 v52, v52, v56, s60                              // 0000000044C0: D1ED0034 00F27134
	v_perm_b32 v51, v51, v55, s60                              // 0000000044C8: D1ED0033 00F26F33
	v_addc_co_u32_e64 v54, s[2:3], v67, v54, s[2:3]            // 0000000044D0: D11C0236 000A6D43
	global_store_dwordx4 v[53:54], v[49:52], off offset:256    // 0000000044D8: DC7C8100 007F3135
	s_or_b64 exec, exec, s[4:5]                                // 0000000044E0: 87FE047E
	s_nop 0                                                    // 0000000044E4: BF800000
	v_add3_u32 v51, s67, 16, v97                               // 0000000044E8: D1FF0033 05852043
	v_ashrrev_i32_e32 v49, 31, v51                             // 0000000044F0: 2262669F
	v_mov_b32_e32 v50, s65                                     // 0000000044F4: 7E640241
	v_add_co_u32_e64 v52, s[2:3], s66, v51                     // 0000000044F8: D1190234 00026642
	v_addc_co_u32_e64 v49, s[2:3], v49, v50, s[2:3]            // 000000004500: D11C0231 000A6531
	v_mul_lo_u32 v53, v49, s26                                 // 000000004508: D2850035 00003531
	v_mul_lo_u32 v54, v52, s68                                 // 000000004510: D2850036 00008934
	v_mad_u64_u32 v[49:50], s[2:3], v52, s26, 0                // 000000004518: D1E80231 02003534
	v_cmp_gt_i32_e64 s[2:3], s63, v51                          // 000000004520: D0C40002 0002663F
	v_cmp_gt_i32_e64 s[4:5], s25, v51                          // 000000004528: D0C40004 00026619
	v_add3_u32 v50, v50, v54, v53                              // 000000004530: D1FF0032 04D66D32
	v_lshlrev_b64 v[50:51], 1, v[49:50]                        // 000000004538: D28F0032 00026281
	v_mov_b32_e32 v49, s21                                     // 000000004540: 7E620215
	v_add_co_u32_e64 v50, s[8:9], s20, v50                     // 000000004544: D1190832 00026414
	v_addc_co_u32_e64 v49, s[8:9], v49, v51, s[8:9]            // 00000000454C: D11C0831 00226731
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000004554: 86820402
	s_and_b64 s[8:9], s[4:5], vcc                              // 000000004558: 86886A04
	s_and_saveexec_b64 s[10:11], s[8:9]                        // 00000000455C: BE8A2008
	s_cbranch_execz 73                                         // 000000004560: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1688>
	v_bfe_u32 v51, v45, 16, 1                                  // 000000004564: D1C80033 0205212D
	v_add3_u32 v45, v45, v51, s59                              // 00000000456C: D1FF002D 00EE672D
	v_bfe_u32 v51, v41, 16, 1                                  // 000000004574: D1C80033 02052129
	v_add3_u32 v41, v41, v51, s59                              // 00000000457C: D1FF0029 00EE6729
	v_bfe_u32 v51, v46, 16, 1                                  // 000000004584: D1C80033 0205212E
	v_add3_u32 v46, v46, v51, s59                              // 00000000458C: D1FF002E 00EE672E
	v_bfe_u32 v51, v42, 16, 1                                  // 000000004594: D1C80033 0205212A
	v_add3_u32 v42, v42, v51, s59                              // 00000000459C: D1FF002A 00EE672A
	v_bfe_u32 v51, v47, 16, 1                                  // 0000000045A4: D1C80033 0205212F
	v_add3_u32 v47, v47, v51, s59                              // 0000000045AC: D1FF002F 00EE672F
	v_bfe_u32 v51, v43, 16, 1                                  // 0000000045B4: D1C80033 0205212B
	v_lshrrev_b32_e32 v45, 16, v45                             // 0000000045BC: 205A5A90
	v_lshrrev_b32_e32 v41, 16, v41                             // 0000000045C0: 20525290
	v_lshrrev_b32_e32 v46, 16, v46                             // 0000000045C4: 205C5C90
	v_lshrrev_b32_e32 v42, 16, v42                             // 0000000045C8: 20545490
	v_add3_u32 v43, v43, v51, s59                              // 0000000045CC: D1FF002B 00EE672B
	v_bfe_u32 v51, v48, 16, 1                                  // 0000000045D4: D1C80033 02052130
	v_cndmask_b32_e64 v45, 0, v45, s[2:3]                      // 0000000045DC: D100002D 000A5A80
	v_cndmask_b32_e64 v41, 0, v41, s[2:3]                      // 0000000045E4: D1000029 000A5280
	v_cndmask_b32_e64 v46, 0, v46, s[2:3]                      // 0000000045EC: D100002E 000A5C80
	v_cndmask_b32_e64 v42, 0, v42, s[2:3]                      // 0000000045F4: D100002A 000A5480
	v_add3_u32 v48, v48, v51, s59                              // 0000000045FC: D1FF0030 00EE6730
	v_bfe_u32 v51, v44, 16, 1                                  // 000000004604: D1C80033 0205212C
	v_ashrrev_i32_e32 v66, 31, v65                             // 00000000460C: 2284829F
	v_add3_u32 v44, v44, v51, s59                              // 000000004610: D1FF002C 00EE672C
	v_perm_b32 v42, v42, v46, s60                              // 000000004618: D1ED002A 00F25D2A
	v_perm_b32 v41, v41, v45, s60                              // 000000004620: D1ED0029 00F25B29
	v_lshlrev_b64 v[45:46], 1, v[65:66]                        // 000000004628: D28F002D 00028281
	v_lshrrev_b32_e32 v47, 16, v47                             // 000000004630: 205E5E90
	v_lshrrev_b32_e32 v43, 16, v43                             // 000000004634: 20565690
	v_lshrrev_b32_e32 v48, 16, v48                             // 000000004638: 20606090
	v_lshrrev_b32_e32 v44, 16, v44                             // 00000000463C: 20585890
	v_cndmask_b32_e64 v47, 0, v47, s[2:3]                      // 000000004640: D100002F 000A5E80
	v_cndmask_b32_e64 v43, 0, v43, s[2:3]                      // 000000004648: D100002B 000A5680
	v_cndmask_b32_e64 v48, 0, v48, s[2:3]                      // 000000004650: D1000030 000A6080
	v_cndmask_b32_e64 v44, 0, v44, s[2:3]                      // 000000004658: D100002C 000A5880
	v_add_co_u32_e64 v45, s[8:9], v50, v45                     // 000000004660: D119082D 00025B32
	v_perm_b32 v44, v44, v48, s60                              // 000000004668: D1ED002C 00F2612C
	v_perm_b32 v43, v43, v47, s60                              // 000000004670: D1ED002B 00F25F2B
	v_addc_co_u32_e64 v46, s[8:9], v49, v46, s[8:9]            // 000000004678: D11C082E 00225D31
	global_store_dwordx4 v[45:46], v[41:44], off               // 000000004680: DC7C8000 007F292D
	s_or_b64 exec, exec, s[10:11]                              // 000000004688: 87FE0A7E
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 00000000468C: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 000000004690: BE842008
	s_cbranch_execz 73                                         // 000000004694: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x17bc>
	v_bfe_u32 v41, v37, 16, 1                                  // 000000004698: D1C80029 02052125
	v_add3_u32 v37, v37, v41, s59                              // 0000000046A0: D1FF0025 00EE5325
	v_bfe_u32 v41, v33, 16, 1                                  // 0000000046A8: D1C80029 02052121
	v_add3_u32 v33, v33, v41, s59                              // 0000000046B0: D1FF0021 00EE5321
	v_bfe_u32 v41, v38, 16, 1                                  // 0000000046B8: D1C80029 02052126
	v_add3_u32 v38, v38, v41, s59                              // 0000000046C0: D1FF0026 00EE5326
	v_bfe_u32 v41, v34, 16, 1                                  // 0000000046C8: D1C80029 02052122
	v_add3_u32 v34, v34, v41, s59                              // 0000000046D0: D1FF0022 00EE5322
	v_bfe_u32 v41, v39, 16, 1                                  // 0000000046D8: D1C80029 02052127
	v_add3_u32 v39, v39, v41, s59                              // 0000000046E0: D1FF0027 00EE5327
	v_bfe_u32 v41, v35, 16, 1                                  // 0000000046E8: D1C80029 02052123
	v_lshrrev_b32_e32 v37, 16, v37                             // 0000000046F0: 204A4A90
	v_lshrrev_b32_e32 v33, 16, v33                             // 0000000046F4: 20424290
	v_lshrrev_b32_e32 v38, 16, v38                             // 0000000046F8: 204C4C90
	v_lshrrev_b32_e32 v34, 16, v34                             // 0000000046FC: 20444490
	v_add3_u32 v35, v35, v41, s59                              // 000000004700: D1FF0023 00EE5323
	v_bfe_u32 v41, v40, 16, 1                                  // 000000004708: D1C80029 02052128
	v_cndmask_b32_e64 v37, 0, v37, s[2:3]                      // 000000004710: D1000025 000A4A80
	v_cndmask_b32_e64 v33, 0, v33, s[2:3]                      // 000000004718: D1000021 000A4280
	v_cndmask_b32_e64 v38, 0, v38, s[2:3]                      // 000000004720: D1000026 000A4C80
	v_cndmask_b32_e64 v34, 0, v34, s[2:3]                      // 000000004728: D1000022 000A4480
	v_add3_u32 v40, v40, v41, s59                              // 000000004730: D1FF0028 00EE5328
	v_bfe_u32 v41, v36, 16, 1                                  // 000000004738: D1C80029 02052124
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004740: 2284829F
	v_add3_u32 v36, v36, v41, s59                              // 000000004744: D1FF0024 00EE5324
	v_perm_b32 v34, v34, v38, s60                              // 00000000474C: D1ED0022 00F24D22
	v_perm_b32 v33, v33, v37, s60                              // 000000004754: D1ED0021 00F24B21
	v_lshlrev_b64 v[37:38], 1, v[65:66]                        // 00000000475C: D28F0025 00028281
	v_lshrrev_b32_e32 v39, 16, v39                             // 000000004764: 204E4E90
	v_lshrrev_b32_e32 v35, 16, v35                             // 000000004768: 20464690
	v_lshrrev_b32_e32 v40, 16, v40                             // 00000000476C: 20505090
	v_lshrrev_b32_e32 v36, 16, v36                             // 000000004770: 20484890
	v_cndmask_b32_e64 v39, 0, v39, s[2:3]                      // 000000004774: D1000027 000A4E80
	v_cndmask_b32_e64 v35, 0, v35, s[2:3]                      // 00000000477C: D1000023 000A4680
	v_cndmask_b32_e64 v40, 0, v40, s[2:3]                      // 000000004784: D1000028 000A5080
	v_cndmask_b32_e64 v36, 0, v36, s[2:3]                      // 00000000478C: D1000024 000A4880
	v_add_co_u32_e64 v37, s[2:3], v50, v37                     // 000000004794: D1190225 00024B32
	v_perm_b32 v36, v36, v40, s60                              // 00000000479C: D1ED0024 00F25124
	v_perm_b32 v35, v35, v39, s60                              // 0000000047A4: D1ED0023 00F24F23
	v_addc_co_u32_e64 v38, s[2:3], v49, v38, s[2:3]            // 0000000047AC: D11C0226 000A4D31
	global_store_dwordx4 v[37:38], v[33:36], off offset:256    // 0000000047B4: DC7C8100 007F2125
	s_or_b64 exec, exec, s[4:5]                                // 0000000047BC: 87FE047E
	s_nop 0                                                    // 0000000047C0: BF800000
	v_add3_u32 v35, s67, 32, v97                               // 0000000047C4: D1FF0023 05854043
	v_ashrrev_i32_e32 v33, 31, v35                             // 0000000047CC: 2242469F
	v_mov_b32_e32 v34, s65                                     // 0000000047D0: 7E440241
	v_add_co_u32_e64 v36, s[2:3], s66, v35                     // 0000000047D4: D1190224 00024642
	v_addc_co_u32_e64 v33, s[2:3], v33, v34, s[2:3]            // 0000000047DC: D11C0221 000A4521
	v_mul_lo_u32 v37, v33, s26                                 // 0000000047E4: D2850025 00003521
	v_mul_lo_u32 v38, v36, s68                                 // 0000000047EC: D2850026 00008924
	v_mad_u64_u32 v[33:34], s[2:3], v36, s26, 0                // 0000000047F4: D1E80221 02003524
	v_cmp_gt_i32_e64 s[2:3], s63, v35                          // 0000000047FC: D0C40002 0002463F
	v_cmp_gt_i32_e64 s[4:5], s25, v35                          // 000000004804: D0C40004 00024619
	v_add3_u32 v34, v34, v38, v37                              // 00000000480C: D1FF0022 04964D22
	v_lshlrev_b64 v[34:35], 1, v[33:34]                        // 000000004814: D28F0022 00024281
	v_mov_b32_e32 v33, s21                                     // 00000000481C: 7E420215
	v_add_co_u32_e64 v34, s[8:9], s20, v34                     // 000000004820: D1190822 00024414
	v_addc_co_u32_e64 v33, s[8:9], v33, v35, s[8:9]            // 000000004828: D11C0821 00224721
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000004830: 86820402
	s_and_b64 s[8:9], s[4:5], vcc                              // 000000004834: 86886A04
	s_and_saveexec_b64 s[10:11], s[8:9]                        // 000000004838: BE8A2008
	s_cbranch_execz 73                                         // 00000000483C: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1964>
	v_bfe_u32 v35, v29, 16, 1                                  // 000000004840: D1C80023 0205211D
	v_add3_u32 v29, v29, v35, s59                              // 000000004848: D1FF001D 00EE471D
	v_bfe_u32 v35, v25, 16, 1                                  // 000000004850: D1C80023 02052119
	v_add3_u32 v25, v25, v35, s59                              // 000000004858: D1FF0019 00EE4719
	v_bfe_u32 v35, v30, 16, 1                                  // 000000004860: D1C80023 0205211E
	v_add3_u32 v30, v30, v35, s59                              // 000000004868: D1FF001E 00EE471E
	v_bfe_u32 v35, v26, 16, 1                                  // 000000004870: D1C80023 0205211A
	v_add3_u32 v26, v26, v35, s59                              // 000000004878: D1FF001A 00EE471A
	v_bfe_u32 v35, v31, 16, 1                                  // 000000004880: D1C80023 0205211F
	v_add3_u32 v31, v31, v35, s59                              // 000000004888: D1FF001F 00EE471F
	v_bfe_u32 v35, v27, 16, 1                                  // 000000004890: D1C80023 0205211B
	v_lshrrev_b32_e32 v29, 16, v29                             // 000000004898: 203A3A90
	v_lshrrev_b32_e32 v25, 16, v25                             // 00000000489C: 20323290
	v_lshrrev_b32_e32 v30, 16, v30                             // 0000000048A0: 203C3C90
	v_lshrrev_b32_e32 v26, 16, v26                             // 0000000048A4: 20343490
	v_add3_u32 v27, v27, v35, s59                              // 0000000048A8: D1FF001B 00EE471B
	v_bfe_u32 v35, v32, 16, 1                                  // 0000000048B0: D1C80023 02052120
	v_cndmask_b32_e64 v29, 0, v29, s[2:3]                      // 0000000048B8: D100001D 000A3A80
	v_cndmask_b32_e64 v25, 0, v25, s[2:3]                      // 0000000048C0: D1000019 000A3280
	v_cndmask_b32_e64 v30, 0, v30, s[2:3]                      // 0000000048C8: D100001E 000A3C80
	v_cndmask_b32_e64 v26, 0, v26, s[2:3]                      // 0000000048D0: D100001A 000A3480
	v_add3_u32 v32, v32, v35, s59                              // 0000000048D8: D1FF0020 00EE4720
	v_bfe_u32 v35, v28, 16, 1                                  // 0000000048E0: D1C80023 0205211C
	v_ashrrev_i32_e32 v66, 31, v65                             // 0000000048E8: 2284829F
	v_add3_u32 v28, v28, v35, s59                              // 0000000048EC: D1FF001C 00EE471C
	v_perm_b32 v26, v26, v30, s60                              // 0000000048F4: D1ED001A 00F23D1A
	v_perm_b32 v25, v25, v29, s60                              // 0000000048FC: D1ED0019 00F23B19
	v_lshlrev_b64 v[29:30], 1, v[65:66]                        // 000000004904: D28F001D 00028281
	v_lshrrev_b32_e32 v31, 16, v31                             // 00000000490C: 203E3E90
	v_lshrrev_b32_e32 v27, 16, v27                             // 000000004910: 20363690
	v_lshrrev_b32_e32 v32, 16, v32                             // 000000004914: 20404090
	v_lshrrev_b32_e32 v28, 16, v28                             // 000000004918: 20383890
	v_cndmask_b32_e64 v31, 0, v31, s[2:3]                      // 00000000491C: D100001F 000A3E80
	v_cndmask_b32_e64 v27, 0, v27, s[2:3]                      // 000000004924: D100001B 000A3680
	v_cndmask_b32_e64 v32, 0, v32, s[2:3]                      // 00000000492C: D1000020 000A4080
	v_cndmask_b32_e64 v28, 0, v28, s[2:3]                      // 000000004934: D100001C 000A3880
	v_add_co_u32_e64 v29, s[8:9], v34, v29                     // 00000000493C: D119081D 00023B22
	v_perm_b32 v28, v28, v32, s60                              // 000000004944: D1ED001C 00F2411C
	v_perm_b32 v27, v27, v31, s60                              // 00000000494C: D1ED001B 00F23F1B
	v_addc_co_u32_e64 v30, s[8:9], v33, v30, s[8:9]            // 000000004954: D11C081E 00223D21
	global_store_dwordx4 v[29:30], v[25:28], off               // 00000000495C: DC7C8000 007F191D
	s_or_b64 exec, exec, s[10:11]                              // 000000004964: 87FE0A7E
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 000000004968: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 00000000496C: BE842008
	s_cbranch_execz 73                                         // 000000004970: BF880049 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1a98>
	v_bfe_u32 v25, v21, 16, 1                                  // 000000004974: D1C80019 02052115
	v_add3_u32 v21, v21, v25, s59                              // 00000000497C: D1FF0015 00EE3315
	v_bfe_u32 v25, v17, 16, 1                                  // 000000004984: D1C80019 02052111
	v_add3_u32 v17, v17, v25, s59                              // 00000000498C: D1FF0011 00EE3311
	v_bfe_u32 v25, v22, 16, 1                                  // 000000004994: D1C80019 02052116
	v_add3_u32 v22, v22, v25, s59                              // 00000000499C: D1FF0016 00EE3316
	v_bfe_u32 v25, v18, 16, 1                                  // 0000000049A4: D1C80019 02052112
	v_add3_u32 v18, v18, v25, s59                              // 0000000049AC: D1FF0012 00EE3312
	v_bfe_u32 v25, v23, 16, 1                                  // 0000000049B4: D1C80019 02052117
	v_add3_u32 v23, v23, v25, s59                              // 0000000049BC: D1FF0017 00EE3317
	v_bfe_u32 v25, v19, 16, 1                                  // 0000000049C4: D1C80019 02052113
	v_lshrrev_b32_e32 v21, 16, v21                             // 0000000049CC: 202A2A90
	v_lshrrev_b32_e32 v17, 16, v17                             // 0000000049D0: 20222290
	v_lshrrev_b32_e32 v22, 16, v22                             // 0000000049D4: 202C2C90
	v_lshrrev_b32_e32 v18, 16, v18                             // 0000000049D8: 20242490
	v_add3_u32 v19, v19, v25, s59                              // 0000000049DC: D1FF0013 00EE3313
	v_bfe_u32 v25, v24, 16, 1                                  // 0000000049E4: D1C80019 02052118
	v_cndmask_b32_e64 v21, 0, v21, s[2:3]                      // 0000000049EC: D1000015 000A2A80
	v_cndmask_b32_e64 v17, 0, v17, s[2:3]                      // 0000000049F4: D1000011 000A2280
	v_cndmask_b32_e64 v22, 0, v22, s[2:3]                      // 0000000049FC: D1000016 000A2C80
	v_cndmask_b32_e64 v18, 0, v18, s[2:3]                      // 000000004A04: D1000012 000A2480
	v_add3_u32 v24, v24, v25, s59                              // 000000004A0C: D1FF0018 00EE3318
	v_bfe_u32 v25, v20, 16, 1                                  // 000000004A14: D1C80019 02052114
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004A1C: 2284829F
	v_add3_u32 v20, v20, v25, s59                              // 000000004A20: D1FF0014 00EE3314
	v_perm_b32 v18, v18, v22, s60                              // 000000004A28: D1ED0012 00F22D12
	v_perm_b32 v17, v17, v21, s60                              // 000000004A30: D1ED0011 00F22B11
	v_lshlrev_b64 v[21:22], 1, v[65:66]                        // 000000004A38: D28F0015 00028281
	v_lshrrev_b32_e32 v23, 16, v23                             // 000000004A40: 202E2E90
	v_lshrrev_b32_e32 v19, 16, v19                             // 000000004A44: 20262690
	v_lshrrev_b32_e32 v24, 16, v24                             // 000000004A48: 20303090
	v_lshrrev_b32_e32 v20, 16, v20                             // 000000004A4C: 20282890
	v_cndmask_b32_e64 v23, 0, v23, s[2:3]                      // 000000004A50: D1000017 000A2E80
	v_cndmask_b32_e64 v19, 0, v19, s[2:3]                      // 000000004A58: D1000013 000A2680
	v_cndmask_b32_e64 v24, 0, v24, s[2:3]                      // 000000004A60: D1000018 000A3080
	v_cndmask_b32_e64 v20, 0, v20, s[2:3]                      // 000000004A68: D1000014 000A2880
	v_add_co_u32_e64 v21, s[2:3], v34, v21                     // 000000004A70: D1190215 00022B22
	v_perm_b32 v20, v20, v24, s60                              // 000000004A78: D1ED0014 00F23114
	v_perm_b32 v19, v19, v23, s60                              // 000000004A80: D1ED0013 00F22F13
	v_addc_co_u32_e64 v22, s[2:3], v33, v22, s[2:3]            // 000000004A88: D11C0216 000A2D21
	global_store_dwordx4 v[21:22], v[17:20], off offset:256    // 000000004A90: DC7C8100 007F1115
	s_or_b64 exec, exec, s[4:5]                                // 000000004A98: 87FE047E
	s_nop 0                                                    // 000000004A9C: BF800000
	v_add3_u32 v19, s67, 48, v97                               // 000000004AA0: D1FF0013 05856043
	v_ashrrev_i32_e32 v17, 31, v19                             // 000000004AA8: 2222269F
	v_mov_b32_e32 v18, s65                                     // 000000004AAC: 7E240241
	v_add_co_u32_e64 v20, s[2:3], s66, v19                     // 000000004AB0: D1190214 00022642
	v_addc_co_u32_e64 v17, s[2:3], v17, v18, s[2:3]            // 000000004AB8: D11C0211 000A2511
	v_mul_lo_u32 v21, v17, s26                                 // 000000004AC0: D2850015 00003511
	v_mul_lo_u32 v22, v20, s68                                 // 000000004AC8: D2850016 00008914
	v_mad_u64_u32 v[17:18], s[2:3], v20, s26, 0                // 000000004AD0: D1E80211 02003514
	v_cmp_gt_i32_e64 s[2:3], s63, v19                          // 000000004AD8: D0C40002 0002263F
	v_cmp_gt_i32_e64 s[4:5], s25, v19                          // 000000004AE0: D0C40004 00022619
	v_add3_u32 v18, v18, v22, v21                              // 000000004AE8: D1FF0012 04562D12
	v_lshlrev_b64 v[18:19], 1, v[17:18]                        // 000000004AF0: D28F0012 00022281
	v_mov_b32_e32 v17, s21                                     // 000000004AF8: 7E220215
	v_add_co_u32_e64 v18, s[8:9], s20, v18                     // 000000004AFC: D1190812 00022414
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000004B04: 86820402
	v_addc_co_u32_e64 v17, s[8:9], v17, v19, s[8:9]            // 000000004B08: D11C0811 00222711
	s_and_b64 s[10:11], s[4:5], vcc                            // 000000004B10: 868A6A04
	s_and_saveexec_b64 s[8:9], s[10:11]                        // 000000004B14: BE88200A
	s_cbranch_execz 71                                         // 000000004B18: BF880047 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1c38>
	v_bfe_u32 v19, v13, 16, 1                                  // 000000004B1C: D1C80013 0205210D
	v_add3_u32 v13, v13, v19, s59                              // 000000004B24: D1FF000D 00EE270D
	v_bfe_u32 v19, v9, 16, 1                                   // 000000004B2C: D1C80013 02052109
	v_add3_u32 v9, v9, v19, s59                                // 000000004B34: D1FF0009 00EE2709
	v_bfe_u32 v19, v14, 16, 1                                  // 000000004B3C: D1C80013 0205210E
	v_add3_u32 v14, v14, v19, s59                              // 000000004B44: D1FF000E 00EE270E
	v_bfe_u32 v19, v10, 16, 1                                  // 000000004B4C: D1C80013 0205210A
	v_add3_u32 v10, v10, v19, s59                              // 000000004B54: D1FF000A 00EE270A
	v_bfe_u32 v19, v15, 16, 1                                  // 000000004B5C: D1C80013 0205210F
	v_add3_u32 v15, v15, v19, s59                              // 000000004B64: D1FF000F 00EE270F
	v_bfe_u32 v19, v11, 16, 1                                  // 000000004B6C: D1C80013 0205210B
	v_lshrrev_b32_e32 v13, 16, v13                             // 000000004B74: 201A1A90
	v_lshrrev_b32_e32 v9, 16, v9                               // 000000004B78: 20121290
	v_lshrrev_b32_e32 v14, 16, v14                             // 000000004B7C: 201C1C90
	v_lshrrev_b32_e32 v10, 16, v10                             // 000000004B80: 20141490
	v_add3_u32 v11, v11, v19, s59                              // 000000004B84: D1FF000B 00EE270B
	v_bfe_u32 v19, v16, 16, 1                                  // 000000004B8C: D1C80013 02052110
	v_cndmask_b32_e64 v13, 0, v13, s[2:3]                      // 000000004B94: D100000D 000A1A80
	v_cndmask_b32_e64 v9, 0, v9, s[2:3]                        // 000000004B9C: D1000009 000A1280
	v_cndmask_b32_e64 v14, 0, v14, s[2:3]                      // 000000004BA4: D100000E 000A1C80
	v_cndmask_b32_e64 v10, 0, v10, s[2:3]                      // 000000004BAC: D100000A 000A1480
	v_add3_u32 v16, v16, v19, s59                              // 000000004BB4: D1FF0010 00EE2710
	v_bfe_u32 v19, v12, 16, 1                                  // 000000004BBC: D1C80013 0205210C
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004BC4: 2284829F
	v_add3_u32 v12, v12, v19, s59                              // 000000004BC8: D1FF000C 00EE270C
	v_perm_b32 v10, v10, v14, s60                              // 000000004BD0: D1ED000A 00F21D0A
	v_perm_b32 v9, v9, v13, s60                                // 000000004BD8: D1ED0009 00F21B09
	v_lshlrev_b64 v[13:14], 1, v[65:66]                        // 000000004BE0: D28F000D 00028281
	v_lshrrev_b32_e32 v15, 16, v15                             // 000000004BE8: 201E1E90
	v_lshrrev_b32_e32 v11, 16, v11                             // 000000004BEC: 20161690
	v_lshrrev_b32_e32 v16, 16, v16                             // 000000004BF0: 20202090
	v_lshrrev_b32_e32 v12, 16, v12                             // 000000004BF4: 20181890
	v_cndmask_b32_e64 v15, 0, v15, s[2:3]                      // 000000004BF8: D100000F 000A1E80
	v_cndmask_b32_e64 v11, 0, v11, s[2:3]                      // 000000004C00: D100000B 000A1680
	v_cndmask_b32_e64 v16, 0, v16, s[2:3]                      // 000000004C08: D1000010 000A2080
	v_cndmask_b32_e64 v12, 0, v12, s[2:3]                      // 000000004C10: D100000C 000A1880
	v_add_co_u32_e32 v13, vcc, v18, v13                        // 000000004C18: 321A1B12
	v_perm_b32 v12, v12, v16, s60                              // 000000004C1C: D1ED000C 00F2210C
	v_perm_b32 v11, v11, v15, s60                              // 000000004C24: D1ED000B 00F21F0B
	v_addc_co_u32_e32 v14, vcc, v17, v14, vcc                  // 000000004C2C: 381C1D11
	global_store_dwordx4 v[13:14], v[9:12], off                // 000000004C30: DC7C8000 007F090D
	s_or_b64 exec, exec, s[8:9]                                // 000000004C38: 87FE087E
	s_and_b64 s[4:5], s[4:5], s[0:1]                           // 000000004C3C: 86840004
	s_and_saveexec_b64 s[0:1], s[4:5]                          // 000000004C40: BE802004
	s_cbranch_execz 63833                                      // 000000004C44: BF88F959 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1ac>
	v_bfe_u32 v9, v5, 16, 1                                    // 000000004C48: D1C80009 02052105
	v_add3_u32 v5, v5, v9, s59                                 // 000000004C50: D1FF0005 00EE1305
	v_bfe_u32 v9, v1, 16, 1                                    // 000000004C58: D1C80009 02052101
	v_add3_u32 v1, v1, v9, s59                                 // 000000004C60: D1FF0001 00EE1301
	v_bfe_u32 v9, v6, 16, 1                                    // 000000004C68: D1C80009 02052106
	v_add3_u32 v6, v6, v9, s59                                 // 000000004C70: D1FF0006 00EE1306
	v_bfe_u32 v9, v2, 16, 1                                    // 000000004C78: D1C80009 02052102
	v_add3_u32 v2, v2, v9, s59                                 // 000000004C80: D1FF0002 00EE1302
	v_bfe_u32 v9, v7, 16, 1                                    // 000000004C88: D1C80009 02052107
	v_add3_u32 v7, v7, v9, s59                                 // 000000004C90: D1FF0007 00EE1307
	v_bfe_u32 v9, v3, 16, 1                                    // 000000004C98: D1C80009 02052103
	v_lshrrev_b32_e32 v5, 16, v5                               // 000000004CA0: 200A0A90
	v_lshrrev_b32_e32 v1, 16, v1                               // 000000004CA4: 20020290
	v_lshrrev_b32_e32 v6, 16, v6                               // 000000004CA8: 200C0C90
	v_lshrrev_b32_e32 v2, 16, v2                               // 000000004CAC: 20040490
	v_add3_u32 v3, v3, v9, s59                                 // 000000004CB0: D1FF0003 00EE1303
	v_bfe_u32 v9, v8, 16, 1                                    // 000000004CB8: D1C80009 02052108
	v_cndmask_b32_e64 v5, 0, v5, s[2:3]                        // 000000004CC0: D1000005 000A0A80
	v_cndmask_b32_e64 v1, 0, v1, s[2:3]                        // 000000004CC8: D1000001 000A0280
	v_cndmask_b32_e64 v6, 0, v6, s[2:3]                        // 000000004CD0: D1000006 000A0C80
	v_cndmask_b32_e64 v2, 0, v2, s[2:3]                        // 000000004CD8: D1000002 000A0480
	v_add3_u32 v8, v8, v9, s59                                 // 000000004CE0: D1FF0008 00EE1308
	v_bfe_u32 v9, v4, 16, 1                                    // 000000004CE8: D1C80009 02052104
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000004CF0: 2284829F
	v_add3_u32 v4, v4, v9, s59                                 // 000000004CF4: D1FF0004 00EE1304
	v_perm_b32 v2, v2, v6, s60                                 // 000000004CFC: D1ED0002 00F20D02
	v_perm_b32 v1, v1, v5, s60                                 // 000000004D04: D1ED0001 00F20B01
	v_lshlrev_b64 v[5:6], 1, v[65:66]                          // 000000004D0C: D28F0005 00028281
	v_lshrrev_b32_e32 v7, 16, v7                               // 000000004D14: 200E0E90
	v_lshrrev_b32_e32 v3, 16, v3                               // 000000004D18: 20060690
	v_lshrrev_b32_e32 v8, 16, v8                               // 000000004D1C: 20101090
	v_lshrrev_b32_e32 v4, 16, v4                               // 000000004D20: 20080890
	v_cndmask_b32_e64 v7, 0, v7, s[2:3]                        // 000000004D24: D1000007 000A0E80
	v_cndmask_b32_e64 v3, 0, v3, s[2:3]                        // 000000004D2C: D1000003 000A0680
	v_cndmask_b32_e64 v8, 0, v8, s[2:3]                        // 000000004D34: D1000008 000A1080
	v_cndmask_b32_e64 v4, 0, v4, s[2:3]                        // 000000004D3C: D1000004 000A0880
	v_add_co_u32_e32 v5, vcc, v18, v5                          // 000000004D44: 320A0B12
	v_perm_b32 v4, v4, v8, s60                                 // 000000004D48: D1ED0004 00F21104
	v_perm_b32 v3, v3, v7, s60                                 // 000000004D50: D1ED0003 00F20F03
	v_addc_co_u32_e32 v6, vcc, v17, v6, vcc                    // 000000004D58: 380C0D11
	global_store_dwordx4 v[5:6], v[1:4], off offset:256        // 000000004D5C: DC7C8100 007F0105
	s_branch 63761                                             // 000000004D64: BF82F911 <_ZN8deepgemm52grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m59grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_small_m_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1ac>
	s_endpgm                                                   // 000000004D68: BF810000
