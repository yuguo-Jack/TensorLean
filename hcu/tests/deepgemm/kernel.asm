
kernel.co:	file format elf64-amdgpu

Disassembly of section .text:

0000000000002200 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii>:
	s_load_dwordx4 s[24:27], s[4:5], 0x20                      // 000000002200: C00A0602 00000020
	s_waitcnt lgkmcnt(0)                                       // 000000002208: BF8CC07F
	s_cmp_lt_i32 s24, 1                                        // 00000000220C: BF048118
	s_cbranch_scc1 1889                                        // 000000002210: BF850761 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1d98>
	v_and_b32_e32 v101, 15, v0                                 // 000000002214: 26CA008F
	v_or_b32_e32 v1, 16, v101                                  // 000000002218: 2802CA90
	v_mul_lo_u32 v1, s27, v1                                   // 00000000221C: D2850001 0002021B
	s_movk_i32 s54, 0x100                                      // 000000002224: B0360100
	s_load_dwordx8 s[16:23], s[4:5], 0x0                       // 000000002228: C00E0402 00000000
	v_or_b32_e32 v2, 48, v101                                  // 000000002230: 2804CAB0
	v_lshl_add_u32 v70, v1, 1, s54                             // 000000002234: D1FD0046 00D90301
	v_or_b32_e32 v1, 32, v101                                  // 00000000223C: 2802CAA0
	v_mul_lo_u32 v1, s27, v1                                   // 000000002240: D2850001 0002021B
	v_mul_lo_u32 v2, s27, v2                                   // 000000002248: D2850002 0002041B
	s_load_dword s7, s[4:5], 0x30                              // 000000002250: C00201C2 00000030
	s_load_dword s33, s[4:5], 0x40                             // 000000002258: C0020842 00000040
	v_mul_lo_u32 v103, s27, v101                               // 000000002260: D2850067 0002CA1B
	v_mov_b32_e32 v71, 0                                       // 000000002268: 7E8E0280
	v_lshrrev_b32_e32 v100, 6, v0                              // 00000000226C: 20C80086
	v_bfe_u32 v102, v0, 4, 2                                   // 000000002270: D1C80066 02090900
	v_mov_b64_e32 v[72:73], v[70:71]                           // 000000002278: 7E907146
	v_lshl_add_u32 v70, v1, 1, s54                             // 00000000227C: D1FD0046 00D90301
	s_waitcnt lgkmcnt(0)                                       // 000000002284: BF8CC07F
	s_add_u32 s34, s16, 0x100                                  // 000000002288: 8022FF10 00000100
	v_mov_b64_e32 v[74:75], v[70:71]                           // 000000002290: 7E947146
	v_lshl_add_u32 v70, v2, 1, s54                             // 000000002294: D1FD0046 00D90302
	v_lshlrev_b32_e32 v1, 11, v100                             // 00000000229C: 2402C88B
	v_lshlrev_b32_e32 v104, 8, v102                            // 0000000022A0: 24D0CC88
	v_lshlrev_b32_e32 v105, 4, v101                            // 0000000022A4: 24D2CA84
	s_mov_b32 s15, 0                                           // 0000000022A8: BE8F0080
	s_addc_u32 s35, s17, 0                                     // 0000000022AC: 82238011
	s_ashr_i32 s41, s27, 31                                    // 0000000022B0: 90299F1B
	s_mov_b32 s40, s27                                         // 0000000022B4: BEA8001B
	s_mul_hi_i32 s1, s25, s27                                  // 0000000022B8: 96811B19
	s_mul_i32 s0, s25, s27                                     // 0000000022BC: 92001B19
	v_mov_b64_e32 v[76:77], v[70:71]                           // 0000000022C0: 7E987146
	v_lshl_add_u32 v70, v103, 1, s54                           // 0000000022C4: D1FD0046 00D90367
	v_or3_b32 v106, v1, v104, v105                             // 0000000022CC: D202006A 05A6D101
	v_lshlrev_b32_e32 v1, 5, v100                              // 0000000022D4: 2402C885
	s_ashr_i32 s55, s25, 31                                    // 0000000022D8: 90379F19
	s_mov_b32 s56, s25                                         // 0000000022DC: BEB80019
	s_lshl_b64 s[42:43], s[0:1], 1                             // 0000000022E0: 8EAA8100
	s_lshl_b64 s[44:45], s[40:41], 1                           // 0000000022E4: 8EAC8128
	v_mov_b64_e32 v[78:79], v[70:71]                           // 0000000022E8: 7E9C7146
	s_lshl_b32 s57, s33, 14                                    // 0000000022EC: 8E398E21
	s_lshl_b32 s58, s7, 14                                     // 0000000022F0: 8E3A8E07
	s_mov_b32 s31, 0x20000                                     // 0000000022F4: BE9F00FF 00020000
	s_brev_b32 s30, 1                                          // 0000000022FC: BE9E0881
	s_movk_i32 s59, 0x7fff                                     // 000000002300: B03B7FFF
	s_mov_b32 s60, 0x5040100                                   // 000000002304: BEBC00FF 05040100
	v_lshl_or_b32 v107, v102, 3, v1                            // 00000000230C: D200006B 04050766
	s_mov_b32 s61, 0                                           // 000000002314: BEBD0080
	s_mov_b32 s14, s15                                         // 000000002318: BE8E000F
	s_branch 6                                                 // 00000000231C: BF820006 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x138>
	s_add_i32 s14, s14, 1                                      // 000000002320: 810E810E
	s_add_u32 s34, s34, s42                                    // 000000002324: 80222A22
	s_addc_u32 s35, s35, s43                                   // 000000002328: 82232B23
	s_cmp_eq_u32 s14, s24                                      // 00000000232C: BF06180E
	s_mov_b32 s61, s62                                         // 000000002330: BEBD003E
	s_cbranch_scc1 1816                                        // 000000002334: BF850718 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1d98>
	s_lshl_b64 s[0:1], s[14:15], 2                             // 000000002338: 8E80820E
	s_add_u32 s0, s22, s0                                      // 00000000233C: 80000016
	s_addc_u32 s1, s23, s1                                     // 000000002340: 82010117
	s_load_dword s0, s[0:1], 0x0                               // 000000002344: C0020000 00000000
	s_waitcnt lgkmcnt(0)                                       // 00000000234C: BF8CC07F
	s_min_i32 s0, s0, s25                                      // 000000002350: 83001900
	s_max_i32 s63, s0, 0                                       // 000000002354: 843F8000
	s_add_i32 s0, s63, 63                                      // 000000002358: 8100BF3F
	s_lshr_b32 s0, s0, 6                                       // 00000000235C: 8F008600
	s_mul_i32 s62, s0, s7                                      // 000000002360: 923E0700
	s_add_i32 s62, s62, s61                                    // 000000002364: 813E3D3E
	s_cmp_ge_i32 s6, s61                                       // 000000002368: BF033D06
	s_cselect_b64 s[0:1], -1, 0                                // 00000000236C: 858080C1
	s_cmp_lt_i32 s6, s62                                       // 000000002370: BF043E06
	s_cselect_b64 s[2:3], -1, 0                                // 000000002374: 858280C1
	s_and_b64 s[0:1], s[0:1], s[2:3]                           // 000000002378: 86800200
	s_andn2_b64 vcc, exec, s[0:1]                              // 00000000237C: 89EA007E
	s_cbranch_vccnz 65511                                      // 000000002380: BF87FFE7 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x120>
	v_lshl_or_b32 v1, s6, 14, v106                             // 000000002384: D2000001 05A91C06
	s_lshl_b32 s0, s61, 14                                     // 00000000238C: 8E008E3D
	v_subrev_u32_e32 v108, s0, v1                              // 000000002390: 6CD80200
	v_add_u32_e32 v109, 0x400, v108                            // 000000002394: 68DAD8FF 00000400
	s_branch 12                                                // 00000000239C: BF82000C <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1d0>
	s_or_b64 exec, exec, s[0:1]                                // 0000000023A0: 87FE007E
	s_barrier                                                  // 0000000023A4: BF8A0000
	s_add_i32 s6, s6, s33                                      // 0000000023A8: 81062106
	s_cmp_ge_i32 s6, s61                                       // 0000000023AC: BF033D06
	s_cselect_b64 s[0:1], -1, 0                                // 0000000023B0: 858080C1
	s_cmp_lt_i32 s6, s62                                       // 0000000023B4: BF043E06
	s_cselect_b64 s[2:3], -1, 0                                // 0000000023B8: 858280C1
	s_and_b64 s[0:1], s[0:1], s[2:3]                           // 0000000023BC: 86800200
	v_add_u32_e32 v108, s57, v108                              // 0000000023C0: 68D8D839
	v_add_u32_e32 v109, s57, v109                              // 0000000023C4: 68DADA39
	s_and_b64 vcc, exec, s[0:1]                                // 0000000023C8: 86EA007E
	s_cbranch_vccz 65492                                       // 0000000023CC: BF86FFD4 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x120>
	s_ashr_i32 s0, s7, 31                                      // 0000000023D0: 90009F07
	s_add_i32 s1, s0, s7                                       // 0000000023D4: 81010700
	s_xor_b32 s1, s1, s0                                       // 0000000023D8: 88010001
	v_cvt_f32_u32_e32 v1, s1                                   // 0000000023DC: 7E020C01
	s_sub_i32 s13, s6, s61                                     // 0000000023E0: 818D3D06
	s_ashr_i32 s3, s13, 31                                     // 0000000023E4: 90039F0D
	s_add_i32 s4, s3, s13                                      // 0000000023E8: 81040D03
	v_rcp_iflag_f32_e32 v1, v1                                 // 0000000023EC: 7E024701
	s_xor_b32 s0, s3, s0                                       // 0000000023F0: 88000003
	s_xor_b32 s3, s4, s3                                       // 0000000023F4: 88030304
	s_mul_i32 s2, s14, s55                                     // 0000000023F8: 9202370E
	v_mul_f32_e32 v1, 0x4f7ffffe, v1                           // 0000000023FC: 0A0202FF 4F7FFFFE
	v_cvt_u32_f32_e32 v1, v1                                   // 000000002404: 7E020F01
	s_mul_hi_u32 s64, s14, s56                                 // 000000002408: 9640380E
	s_mul_i32 s65, s14, s56                                    // 00000000240C: 9241380E
	v_readfirstlane_b32 s4, v1                                 // 000000002410: 7E080501
	s_mul_i32 s5, s1, s4                                       // 000000002414: 92050401
	s_sub_i32 s5, 0, s5                                        // 000000002418: 81850580
	s_mul_hi_u32 s5, s5, s4                                    // 00000000241C: 96050405
	s_add_i32 s5, s5, s4                                       // 000000002420: 81050405
	s_mul_hi_u32 s4, s3, s5                                    // 000000002424: 96040503
	s_mul_i32 s5, s4, s1                                       // 000000002428: 92050104
	s_sub_i32 s3, s3, s5                                       // 00000000242C: 81830503
	s_add_i32 s8, s4, 1                                        // 000000002430: 81088104
	s_sub_i32 s5, s3, s1                                       // 000000002434: 81850103
	s_cmp_ge_u32 s3, s1                                        // 000000002438: BF090103
	s_cselect_b32 s4, s8, s4                                   // 00000000243C: 85040408
	s_cselect_b32 s3, s5, s3                                   // 000000002440: 85030305
	s_add_i32 s5, s4, 1                                        // 000000002444: 81058104
	s_cmp_ge_u32 s3, s1                                        // 000000002448: BF090103
	s_cselect_b32 s1, s5, s4                                   // 00000000244C: 85010405
	s_xor_b32 s1, s1, s0                                       // 000000002450: 88010001
	s_sub_i32 s12, s1, s0                                      // 000000002454: 818C0001
	s_add_i32 s64, s64, s2                                     // 000000002458: 81400240
	s_mul_i32 s1, s65, s41                                     // 00000000245C: 92012941
	s_mul_hi_u32 s2, s65, s40                                  // 000000002460: 96022841
	s_mul_i32 s0, s64, s40                                     // 000000002464: 92002840
	s_add_i32 s1, s2, s1                                       // 000000002468: 81010102
	s_lshl_b32 s66, s12, 6                                     // 00000000246C: 8E42860C
	s_add_i32 s5, s1, s0                                       // 000000002470: 81050001
	s_mul_i32 s4, s65, s40                                     // 000000002474: 92042841
	v_cmp_gt_u32_e64 s[0:1], s54, v0                           // 000000002478: D0CC0000 00020036
	s_and_saveexec_b64 s[2:3], s[0:1]                          // 000000002480: BE822000
	s_xor_b64 s[8:9], exec, s[2:3]                             // 000000002484: 8888027E
	s_cbranch_execz 188                                        // 000000002488: BF8800BC <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x57c>
	s_add_i32 s2, s66, 64                                      // 00000000248C: 8102C042
	s_cmp_le_i32 s2, s25                                       // 000000002490: BF051902
	s_cselect_b64 s[2:3], -1, 0                                // 000000002494: 858280C1
	s_cmpk_gt_i32 s27, 0x7f                                    // 000000002498: B21B007F
	s_cselect_b64 s[10:11], -1, 0                              // 00000000249C: 858A80C1
	s_and_b64 s[2:3], s[2:3], s[10:11]                         // 0000000024A0: 86820A02
	s_and_b64 vcc, exec, s[2:3]                                // 0000000024A4: 86EA027E
	s_cbranch_vccnz 128                                        // 0000000024A8: BF870080 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x4ac>
	s_min_i32 s36, s63, s25                                    // 0000000024AC: 8324193F
	s_lshl_b64 s[2:3], s[4:5], 1                               // 0000000024B0: 8E828104
	v_or_b32_e32 v6, s66, v101                                 // 0000000024B4: 280CCA42
	v_or_b32_e32 v1, 7, v107                                   // 0000000024B8: 2802D687
	s_add_u32 s28, s16, s2                                     // 0000000024BC: 801C0210
	v_cmp_gt_i32_e32 vcc, s27, v1                              // 0000000024C0: 7D88021B
	s_addc_u32 s29, s17, s3                                    // 0000000024C4: 821D0311
	v_cmp_gt_i32_e64 s[2:3], s36, v6                           // 0000000024C8: D0C40002 00020C24
	s_and_b64 s[2:3], s[2:3], vcc                              // 0000000024D0: 86826A02
	v_mov_b32_e32 v1, 0                                        // 0000000024D4: 7E020280
	v_mov_b32_e32 v2, 0                                        // 0000000024D8: 7E040280
	v_mov_b32_e32 v3, 0                                        // 0000000024DC: 7E060280
	v_mov_b32_e32 v4, 0                                        // 0000000024E0: 7E080280
	v_mov_b32_e32 v5, 0                                        // 0000000024E4: 7E0A0280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 0000000024E8: BE8A2002
	s_cbranch_execz 16                                         // 0000000024EC: BF880010 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x330>
	v_mad_i64_i32 v[2:3], s[2:3], v6, s40, 0                   // 0000000024F0: D1E90202 02005106
	v_lshlrev_b32_e32 v4, 1, v107                              // 0000000024F8: 2408D681
	v_mov_b32_e32 v5, s29                                      // 0000000024FC: 7E0A021D
	v_add_co_u32_e64 v4, s[2:3], s28, v4                       // 000000002500: D1190204 0002081C
	v_lshlrev_b64 v[2:3], 1, v[2:3]                            // 000000002508: D28F0002 00020481
	v_addc_co_u32_e64 v5, s[2:3], 0, v5, s[2:3]                // 000000002510: D11C0205 000A0A80
	v_add_co_u32_e64 v2, s[2:3], v4, v2                        // 000000002518: D1190202 00020504
	v_addc_co_u32_e64 v3, s[2:3], v5, v3, s[2:3]               // 000000002520: D11C0203 000A0705
	global_load_dwordx4 v[2:5], v[2:3], off                    // 000000002528: DC5C8000 027F0002
	s_or_b64 exec, exec, s[10:11]                              // 000000002530: 87FE0A7E
	v_lshl_or_b32 v7, v100, 10, v104                           // 000000002534: D2000007 05A11564
	v_add_u32_e32 v7, v7, v105                                 // 00000000253C: 680ED307
	v_add_u32_e32 v8, 0, v7                                    // 000000002540: 68100E80
	s_waitcnt vmcnt(0)                                         // 000000002544: BF8C0F70
	ds_write_b128 v8, v[2:5]                                   // 000000002548: D9BE0000 00000208
	v_or_b32_e32 v5, 16, v6                                    // 000000002550: 280A0C90
	v_cmp_gt_i32_e64 s[2:3], s36, v5                           // 000000002554: D0C40002 00020A24
	s_and_b64 s[2:3], s[2:3], vcc                              // 00000000255C: 86826A02
	v_mov_b32_e32 v2, 0                                        // 000000002560: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000002564: 7E060280
	v_mov_b32_e32 v4, 0                                        // 000000002568: 7E080280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 00000000256C: BE8A2002
	s_cbranch_execz 16                                         // 000000002570: BF880010 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x3b4>
	v_mad_i64_i32 v[1:2], s[2:3], v5, s40, 0                   // 000000002574: D1E90201 02005105
	v_lshlrev_b32_e32 v3, 1, v107                              // 00000000257C: 2406D681
	v_mov_b32_e32 v4, s29                                      // 000000002580: 7E08021D
	v_add_co_u32_e64 v3, s[2:3], s28, v3                       // 000000002584: D1190203 0002061C
	v_lshlrev_b64 v[1:2], 1, v[1:2]                            // 00000000258C: D28F0001 00020281
	v_addc_co_u32_e64 v4, s[2:3], 0, v4, s[2:3]                // 000000002594: D11C0204 000A0880
	v_add_co_u32_e64 v1, s[2:3], v3, v1                        // 00000000259C: D1190201 00020303
	v_addc_co_u32_e64 v2, s[2:3], v4, v2, s[2:3]               // 0000000025A4: D11C0202 000A0504
	global_load_dwordx4 v[1:4], v[1:2], off                    // 0000000025AC: DC5C8000 017F0001
	s_or_b64 exec, exec, s[10:11]                              // 0000000025B4: 87FE0A7E
	v_or_b32_e32 v9, 32, v6                                    // 0000000025B8: 28120CA0
	v_cmp_gt_i32_e64 s[2:3], s36, v9                           // 0000000025BC: D0C40002 00021224
	s_waitcnt vmcnt(0)                                         // 0000000025C4: BF8C0F70
	ds_write_b128 v8, v[1:4] offset:4096                       // 0000000025C8: D9BE1000 00000108
	s_and_b64 s[2:3], s[2:3], vcc                              // 0000000025D0: 86826A02
	v_mov_b32_e32 v1, 0                                        // 0000000025D4: 7E020280
	v_mov_b32_e32 v2, 0                                        // 0000000025D8: 7E040280
	v_mov_b32_e32 v3, 0                                        // 0000000025DC: 7E060280
	v_mov_b32_e32 v4, 0                                        // 0000000025E0: 7E080280
	v_mov_b32_e32 v5, 0                                        // 0000000025E4: 7E0A0280
	s_and_saveexec_b64 s[10:11], s[2:3]                        // 0000000025E8: BE8A2002
	s_cbranch_execz 16                                         // 0000000025EC: BF880010 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x430>
	v_mad_i64_i32 v[2:3], s[2:3], v9, s40, 0                   // 0000000025F0: D1E90202 02005109
	v_lshlrev_b32_e32 v4, 1, v107                              // 0000000025F8: 2408D681
	v_mov_b32_e32 v5, s29                                      // 0000000025FC: 7E0A021D
	v_add_co_u32_e64 v4, s[2:3], s28, v4                       // 000000002600: D1190204 0002081C
	v_lshlrev_b64 v[2:3], 1, v[2:3]                            // 000000002608: D28F0002 00020481
	v_addc_co_u32_e64 v5, s[2:3], 0, v5, s[2:3]                // 000000002610: D11C0205 000A0A80
	v_add_co_u32_e64 v2, s[2:3], v4, v2                        // 000000002618: D1190202 00020504
	v_addc_co_u32_e64 v3, s[2:3], v5, v3, s[2:3]               // 000000002620: D11C0203 000A0705
	global_load_dwordx4 v[2:5], v[2:3], off                    // 000000002628: DC5C8000 027F0002
	s_or_b64 exec, exec, s[10:11]                              // 000000002630: 87FE0A7E
	s_waitcnt vmcnt(0)                                         // 000000002634: BF8C0F70
	ds_write_b128 v8, v[2:5] offset:8192                       // 000000002638: D9BE2000 00000208
	v_or_b32_e32 v5, 48, v6                                    // 000000002640: 280A0CB0
	v_cmp_gt_i32_e64 s[2:3], s36, v5                           // 000000002644: D0C40002 00020A24
	s_and_b64 s[10:11], s[2:3], vcc                            // 00000000264C: 868A6A02
	v_mov_b32_e32 v2, 0                                        // 000000002650: 7E040280
	v_mov_b32_e32 v3, 0                                        // 000000002654: 7E060280
	v_mov_b32_e32 v4, 0                                        // 000000002658: 7E080280
	s_and_saveexec_b64 s[2:3], s[10:11]                        // 00000000265C: BE82200A
	s_cbranch_execz 12                                         // 000000002660: BF88000C <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x494>
	v_mad_i64_i32 v[1:2], s[10:11], v5, s40, 0                 // 000000002664: D1E90A01 02005105
	v_lshlrev_b32_e32 v3, 1, v107                              // 00000000266C: 2406D681
	v_mov_b32_e32 v4, s29                                      // 000000002670: 7E08021D
	v_add_co_u32_e32 v3, vcc, s28, v3                          // 000000002674: 3206061C
	v_lshlrev_b64 v[1:2], 1, v[1:2]                            // 000000002678: D28F0001 00020281
	v_addc_co_u32_e32 v4, vcc, 0, v4, vcc                      // 000000002680: 38080880
	v_add_co_u32_e32 v1, vcc, v3, v1                           // 000000002684: 32020303
	v_addc_co_u32_e32 v2, vcc, v4, v2, vcc                     // 000000002688: 38040504
	global_load_dwordx4 v[1:4], v[1:2], off                    // 00000000268C: DC5C8000 017F0001
	s_or_b64 exec, exec, s[2:3]                                // 000000002694: 87FE027E
	v_add_u32_e32 v5, 0, v7                                    // 000000002698: 680A0E80
	s_waitcnt vmcnt(0)                                         // 00000000269C: BF8C0F70
	ds_write_b128 v5, v[1:4] offset:12288                      // 0000000026A0: D9BE3000 00000105
	s_branch 51                                                // 0000000026A8: BF820033 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x578>
	s_cbranch_execz 50                                         // 0000000026AC: BF880032 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x578>
	s_lshl_b64 s[2:3], s[4:5], 1                               // 0000000026B0: 8E828104
	s_add_u32 s10, s16, s2                                     // 0000000026B4: 800A0210
	s_addc_u32 s11, s17, s3                                    // 0000000026B8: 820B0311
	s_mul_hi_i32 s3, s66, s40                                  // 0000000026BC: 96832842
	s_mul_i32 s2, s66, s40                                     // 0000000026C0: 92022842
	s_lshl_b64 s[2:3], s[2:3], 1                               // 0000000026C4: 8E828102
	s_add_u32 s36, s10, s2                                     // 0000000026C8: 8024020A
	s_addc_u32 s2, s11, s3                                     // 0000000026CC: 8202030B
	s_add_i32 s37, s2, 0x41000000                              // 0000000026D0: 8125FF02 41000000
	s_lshl_b32 s2, s27, 7                                      // 0000000026D8: 8E02871B
	v_add_u32_e32 v1, v103, v107                               // 0000000026DC: 6802D767
	s_or_b32 s38, s2, 16                                       // 0000000026E0: 87269002
	s_mov_b32 s39, s31                                         // 0000000026E4: BEA7001F
	v_lshlrev_b32_e32 v2, 1, v1                                // 0000000026E8: 24040281
	v_lshl_add_u32 v3, v100, 10, 0                             // 0000000026EC: D1FD0003 02011564
	v_readfirstlane_b32 s2, v3                                 // 0000000026F4: 7E040503
	s_mov_b32 m0, s2                                           // 0000000026F8: BEFC0002
	s_nop 0                                                    // 0000000026FC: BF800000
	buffer_load_dwordx4 v2, s[36:39], 0 offen lds              // 000000002700: E05D1000 80090002
	s_lshl_b32 s2, s27, 4                                      // 000000002708: 8E02841B
	v_add_u32_e32 v1, s2, v1                                   // 00000000270C: 68020202
	v_lshlrev_b32_e32 v2, 1, v1                                // 000000002710: 24040281
	v_add_u32_e32 v4, 0x1000, v3                               // 000000002714: 680806FF 00001000
	v_readfirstlane_b32 s3, v4                                 // 00000000271C: 7E060504
	s_mov_b32 m0, s3                                           // 000000002720: BEFC0003
	s_nop 0                                                    // 000000002724: BF800000
	buffer_load_dwordx4 v2, s[36:39], 0 offen lds              // 000000002728: E05D1000 80090002
	v_add_u32_e32 v1, s2, v1                                   // 000000002730: 68020202
	v_lshlrev_b32_e32 v2, 1, v1                                // 000000002734: 24040281
	v_add_u32_e32 v4, 0x2000, v3                               // 000000002738: 680806FF 00002000
	v_readfirstlane_b32 s3, v4                                 // 000000002740: 7E060504
	s_mov_b32 m0, s3                                           // 000000002744: BEFC0003
	s_nop 0                                                    // 000000002748: BF800000
	buffer_load_dwordx4 v2, s[36:39], 0 offen lds              // 00000000274C: E05D1000 80090002
	v_add_lshl_u32 v1, v1, s2, 1                               // 000000002754: D1FE0001 02040501
	v_add_u32_e32 v2, 0x3000, v3                               // 00000000275C: 680406FF 00003000
	v_readfirstlane_b32 s2, v2                                 // 000000002764: 7E040502
	s_mov_b32 m0, s2                                           // 000000002768: BEFC0002
	s_nop 0                                                    // 00000000276C: BF800000
	buffer_load_dwordx4 v1, s[36:39], 0 offen lds              // 000000002770: E05D1000 80090001
	v_mov_b32_e32 v70, v107                                    // 000000002778: 7E8C036B
	s_andn2_saveexec_b64 s[2:3], s[8:9]                        // 00000000277C: BE822308
	v_lshlrev_b32_e32 v1, 5, v100                              // 000000002780: 2402C885
	v_lshl_or_b32 v70, v102, 3, v1                             // 000000002784: D2000046 04050766
	s_or_b64 exec, exec, s[2:3]                                // 00000000278C: 87FE027E
	s_ashr_i32 s67, s26, 31                                    // 000000002790: 90439F1A
	s_waitcnt vmcnt(0)                                         // 000000002794: BF8C0F70
	s_barrier                                                  // 000000002798: BF8A0000
	s_cmp_gt_i32 s27, 0                                        // 00000000279C: BF02801B
	s_cbranch_scc1 5                                           // 0000000027A0: BF850005 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x5b8>
	v_or_b32_e32 v110, s66, v101                               // 0000000027A4: 28DCCA42
	v_ashrrev_i32_e32 v81, 31, v110                            // 0000000027A8: 22A2DC9F
	s_mov_b64 s[2:3], 0                                        // 0000000027AC: BE820180
	s_mov_b32 s8, 0                                            // 0000000027B0: BE880080
	s_branch 1                                                 // 0000000027B4: BF820001 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x5bc>
	s_mov_b64 s[2:3], -1                                       // 0000000027B8: BE8201C1
	s_mul_i32 s9, s12, s7                                      // 0000000027BC: 9209070C
	s_sub_i32 s68, s13, s9                                     // 0000000027C0: 81C4090D
	s_andn2_b64 vcc, exec, s[2:3]                              // 0000000027C4: 89EA027E
	v_mov_b32_e32 v64, s8                                      // 0000000027C8: 7E800208
	v_mov_b32_e32 v63, s8                                      // 0000000027CC: 7E7E0208
	v_mov_b32_e32 v62, s8                                      // 0000000027D0: 7E7C0208
	v_mov_b32_e32 v61, s8                                      // 0000000027D4: 7E7A0208
	v_mov_b32_e32 v60, s8                                      // 0000000027D8: 7E780208
	v_mov_b32_e32 v59, s8                                      // 0000000027DC: 7E760208
	v_mov_b32_e32 v58, s8                                      // 0000000027E0: 7E740208
	v_mov_b32_e32 v57, s8                                      // 0000000027E4: 7E720208
	v_mov_b32_e32 v56, s8                                      // 0000000027E8: 7E700208
	v_mov_b32_e32 v55, s8                                      // 0000000027EC: 7E6E0208
	v_mov_b32_e32 v54, s8                                      // 0000000027F0: 7E6C0208
	v_mov_b32_e32 v53, s8                                      // 0000000027F4: 7E6A0208
	v_mov_b32_e32 v52, s8                                      // 0000000027F8: 7E680208
	v_mov_b32_e32 v51, s8                                      // 0000000027FC: 7E660208
	v_mov_b32_e32 v50, s8                                      // 000000002800: 7E640208
	v_mov_b32_e32 v49, s8                                      // 000000002804: 7E620208
	v_mov_b32_e32 v48, s8                                      // 000000002808: 7E600208
	v_mov_b32_e32 v47, s8                                      // 00000000280C: 7E5E0208
	v_mov_b32_e32 v46, s8                                      // 000000002810: 7E5C0208
	v_mov_b32_e32 v45, s8                                      // 000000002814: 7E5A0208
	v_mov_b32_e32 v44, s8                                      // 000000002818: 7E580208
	v_mov_b32_e32 v43, s8                                      // 00000000281C: 7E560208
	v_mov_b32_e32 v42, s8                                      // 000000002820: 7E540208
	v_mov_b32_e32 v41, s8                                      // 000000002824: 7E520208
	v_mov_b32_e32 v40, s8                                      // 000000002828: 7E500208
	v_mov_b32_e32 v39, s8                                      // 00000000282C: 7E4E0208
	v_mov_b32_e32 v38, s8                                      // 000000002830: 7E4C0208
	v_mov_b32_e32 v37, s8                                      // 000000002834: 7E4A0208
	v_mov_b32_e32 v36, s8                                      // 000000002838: 7E480208
	v_mov_b32_e32 v35, s8                                      // 00000000283C: 7E460208
	v_mov_b32_e32 v34, s8                                      // 000000002840: 7E440208
	v_mov_b32_e32 v33, s8                                      // 000000002844: 7E420208
	v_mov_b32_e32 v32, s8                                      // 000000002848: 7E400208
	v_mov_b32_e32 v31, s8                                      // 00000000284C: 7E3E0208
	v_mov_b32_e32 v30, s8                                      // 000000002850: 7E3C0208
	v_mov_b32_e32 v29, s8                                      // 000000002854: 7E3A0208
	v_mov_b32_e32 v28, s8                                      // 000000002858: 7E380208
	v_mov_b32_e32 v27, s8                                      // 00000000285C: 7E360208
	v_mov_b32_e32 v26, s8                                      // 000000002860: 7E340208
	v_mov_b32_e32 v25, s8                                      // 000000002864: 7E320208
	v_mov_b32_e32 v24, s8                                      // 000000002868: 7E300208
	v_mov_b32_e32 v23, s8                                      // 00000000286C: 7E2E0208
	v_mov_b32_e32 v22, s8                                      // 000000002870: 7E2C0208
	v_mov_b32_e32 v21, s8                                      // 000000002874: 7E2A0208
	v_mov_b32_e32 v20, s8                                      // 000000002878: 7E280208
	v_mov_b32_e32 v19, s8                                      // 00000000287C: 7E260208
	v_mov_b32_e32 v18, s8                                      // 000000002880: 7E240208
	v_mov_b32_e32 v17, s8                                      // 000000002884: 7E220208
	v_mov_b32_e32 v16, s8                                      // 000000002888: 7E200208
	v_mov_b32_e32 v15, s8                                      // 00000000288C: 7E1E0208
	v_mov_b32_e32 v14, s8                                      // 000000002890: 7E1C0208
	v_mov_b32_e32 v13, s8                                      // 000000002894: 7E1A0208
	v_mov_b32_e32 v12, s8                                      // 000000002898: 7E180208
	v_mov_b32_e32 v11, s8                                      // 00000000289C: 7E160208
	v_mov_b32_e32 v10, s8                                      // 0000000028A0: 7E140208
	v_mov_b32_e32 v9, s8                                       // 0000000028A4: 7E120208
	v_mov_b32_e32 v8, s8                                       // 0000000028A8: 7E100208
	v_mov_b32_e32 v7, s8                                       // 0000000028AC: 7E0E0208
	v_mov_b32_e32 v6, s8                                       // 0000000028B0: 7E0C0208
	v_mov_b32_e32 v5, s8                                       // 0000000028B4: 7E0A0208
	v_mov_b32_e32 v4, s8                                       // 0000000028B8: 7E080208
	v_mov_b32_e32 v3, s8                                       // 0000000028BC: 7E060208
	v_mov_b32_e32 v2, s8                                       // 0000000028C0: 7E040208
	v_mov_b32_e32 v1, s8                                       // 0000000028C4: 7E020208
	s_cbranch_vccnz 731                                        // 0000000028C8: BF8702DB <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1238>
	s_mul_i32 s2, s40, s26                                     // 0000000028CC: 92021A28
	s_mul_hi_i32 s3, s40, s26                                  // 0000000028D0: 96831A28
	s_mul_i32 s3, s3, s14                                      // 0000000028D4: 92030E03
	s_mul_hi_u32 s8, s2, s14                                   // 0000000028D8: 96080E02
	s_add_i32 s29, s8, s3                                      // 0000000028DC: 811D0308
	s_mul_i32 s28, s2, s14                                     // 0000000028E0: 921C0E02
	s_add_i32 s2, s66, 64                                      // 0000000028E4: 8102C042
	s_cmp_le_i32 s2, s25                                       // 0000000028E8: BF051902
	s_cselect_b64 s[46:47], -1, 0                              // 0000000028EC: 85AE80C1
	s_min_i32 s8, s63, s25                                     // 0000000028F0: 8308193F
	s_lshl_b64 s[2:3], s[4:5], 1                               // 0000000028F4: 8E828104
	s_add_u32 s13, s16, s2                                     // 0000000028F8: 800D0210
	s_mul_hi_i32 s37, s66, s40                                 // 0000000028FC: 96A52842
	s_mul_i32 s36, s66, s40                                    // 000000002900: 92242842
	s_addc_u32 s38, s17, s3                                    // 000000002904: 82260311
	s_lshl_b64 s[36:37], s[36:37], 1                           // 000000002908: 8EA48124
	s_add_u32 s36, s13, s36                                    // 00000000290C: 8024240D
	s_addc_u32 s13, s38, s37                                   // 000000002910: 820D2526
	s_add_i32 s37, s13, 0x41000000                             // 000000002914: 8125FF0D 41000000
	s_lshl_b32 s13, s27, 7                                     // 00000000291C: 8E0D871B
	v_or_b32_e32 v110, s66, v101                               // 000000002920: 28DCCA42
	s_or_b32 s38, s13, 16                                      // 000000002924: 8726900D
	s_ashr_i32 s70, s26, 4                                     // 000000002928: 9046841A
	s_lshl_b64 s[28:29], s[28:29], 1                           // 00000000292C: 8E9C811C
	v_lshlrev_b32_e32 v1, 1, v100                              // 000000002930: 2402C881
	v_ashrrev_i32_e32 v81, 31, v110                            // 000000002934: 22A2DC9F
	v_or_b32_e32 v3, 16, v110                                  // 000000002938: 2806DC90
	v_or_b32_e32 v4, 32, v110                                  // 00000000293C: 2808DCA0
	v_or_b32_e32 v5, 48, v110                                  // 000000002940: 280ADCB0
	s_add_u32 s28, s18, s28                                    // 000000002944: 801C1C12
	v_lshl_or_b32 v113, s68, 4, v1                             // 000000002948: D2000071 04050844
	v_mov_b64_e32 v[1:2], s[34:35]                             // 000000002950: 7E027022
	v_cmp_gt_i32_e64 s[2:3], s8, v110                          // 000000002954: D0C40002 0002DC08
	v_cmp_gt_i32_e64 s[4:5], s8, v3                            // 00000000295C: D0C40004 00020608
	v_cmp_gt_i32_e64 s[10:11], s8, v4                          // 000000002964: D0C4000A 00020808
	v_cmp_gt_i32_e64 s[8:9], s8, v5                            // 00000000296C: D0C40008 00020A08
	s_addc_u32 s29, s19, s29                                   // 000000002974: 821D1D13
	v_mul_lo_u32 v6, v5, s45                                   // 000000002978: D2850006 00005B05
	v_mad_u64_u32 v[84:85], s[48:49], v5, s44, v[1:2]          // 000000002980: D1E83054 04045905
	v_mul_lo_u32 v5, v81, s44                                  // 000000002988: D2850005 00005951
	v_mul_lo_u32 v7, v4, s45                                   // 000000002990: D2850007 00005B04
	v_mad_u64_u32 v[86:87], s[48:49], v4, s44, v[1:2]          // 000000002998: D1E83056 04045904
	v_mul_lo_u32 v4, v3, s45                                   // 0000000029A0: D2850004 00005B03
	v_mad_u64_u32 v[88:89], s[48:49], v3, s44, v[1:2]          // 0000000029A8: D1E83058 04045903
	v_mul_lo_u32 v3, v110, s45                                 // 0000000029B0: D2850003 00005B6E
	v_mad_u64_u32 v[90:91], s[48:49], v110, s44, v[1:2]        // 0000000029B8: D1E8305A 0404596E
	s_lshl_b32 s13, s70, 10                                    // 0000000029C0: 8E0D8A46
	v_add_u32_e32 v1, s13, v108                                // 0000000029C4: 6802D80D
	s_mul_i32 s12, s58, s12                                    // 0000000029C8: 920C0C3A
	v_subrev_u32_e32 v115, s12, v1                             // 0000000029CC: 6CE6020C
	v_add_u32_e32 v1, s13, v109                                // 0000000029D0: 6802DA0D
	v_lshlrev_b32_e32 v80, 10, v100                            // 0000000029D4: 24A0C88A
	v_or_b32_e32 v111, v104, v105                              // 0000000029D8: 28DED368
	v_lshlrev_b64 v[82:83], 1, v[70:71]                        // 0000000029DC: D28F0052 00028C81
	v_subrev_u32_e32 v116, s12, v1                             // 0000000029E4: 6CE8020C
	v_mov_b32_e32 v1, 0                                        // 0000000029E8: 7E020280
	v_or_b32_e32 v112, v111, v80                               // 0000000029EC: 28E0A16F
	s_mov_b32 s69, 1                                           // 0000000029F0: BEC50081
	s_mov_b32 s39, s31                                         // 0000000029F4: BEA7001F
	v_or_b32_e32 v114, 8, v113                                 // 0000000029F8: 28E4E288
	v_add3_u32 v85, v5, v85, v6                                // 0000000029FC: D1FF0055 041AAB05
	v_add3_u32 v87, v5, v87, v7                                // 000000002A04: D1FF0057 041EAF05
	v_add3_u32 v89, v5, v89, v4                                // 000000002A0C: D1FF0059 0412B305
	v_add3_u32 v91, v5, v91, v3                                // 000000002A14: D1FF005B 040EB705
	s_lshl_b32 s71, s70, 12                                    // 000000002A1C: 8E478C46
	s_mov_b32 s74, 0                                           // 000000002A20: BECA0080
	s_movk_i32 s72, 0x80                                       // 000000002A24: B0480080
	v_mov_b64_e32 v[92:93], v[78:79]                           // 000000002A28: 7EB8714E
	v_mov_b64_e32 v[94:95], v[76:77]                           // 000000002A2C: 7EBC714C
	v_mov_b64_e32 v[96:97], v[74:75]                           // 000000002A30: 7EC0714A
	v_mov_b64_e32 v[98:99], v[72:73]                           // 000000002A34: 7EC47148
	s_mov_b32 s73, 0                                           // 000000002A38: BEC90080
	s_mov_b32 s75, 0                                           // 000000002A3C: BECB0080
	v_mov_b32_e32 v2, v1                                       // 000000002A40: 7E040301
	v_mov_b32_e32 v3, v1                                       // 000000002A44: 7E060301
	v_mov_b32_e32 v4, v1                                       // 000000002A48: 7E080301
	v_mov_b32_e32 v5, v1                                       // 000000002A4C: 7E0A0301
	v_mov_b32_e32 v6, v1                                       // 000000002A50: 7E0C0301
	v_mov_b32_e32 v7, v1                                       // 000000002A54: 7E0E0301
	v_mov_b32_e32 v8, v1                                       // 000000002A58: 7E100301
	v_mov_b32_e32 v9, v1                                       // 000000002A5C: 7E120301
	v_mov_b32_e32 v10, v1                                      // 000000002A60: 7E140301
	v_mov_b32_e32 v11, v1                                      // 000000002A64: 7E160301
	v_mov_b32_e32 v12, v1                                      // 000000002A68: 7E180301
	v_mov_b32_e32 v13, v1                                      // 000000002A6C: 7E1A0301
	v_mov_b32_e32 v14, v1                                      // 000000002A70: 7E1C0301
	v_mov_b32_e32 v15, v1                                      // 000000002A74: 7E1E0301
	v_mov_b32_e32 v16, v1                                      // 000000002A78: 7E200301
	v_mov_b32_e32 v17, v1                                      // 000000002A7C: 7E220301
	v_mov_b32_e32 v18, v1                                      // 000000002A80: 7E240301
	v_mov_b32_e32 v19, v1                                      // 000000002A84: 7E260301
	v_mov_b32_e32 v20, v1                                      // 000000002A88: 7E280301
	v_mov_b32_e32 v21, v1                                      // 000000002A8C: 7E2A0301
	v_mov_b32_e32 v22, v1                                      // 000000002A90: 7E2C0301
	v_mov_b32_e32 v23, v1                                      // 000000002A94: 7E2E0301
	v_mov_b32_e32 v24, v1                                      // 000000002A98: 7E300301
	v_mov_b32_e32 v25, v1                                      // 000000002A9C: 7E320301
	v_mov_b32_e32 v26, v1                                      // 000000002AA0: 7E340301
	v_mov_b32_e32 v27, v1                                      // 000000002AA4: 7E360301
	v_mov_b32_e32 v28, v1                                      // 000000002AA8: 7E380301
	v_mov_b32_e32 v29, v1                                      // 000000002AAC: 7E3A0301
	v_mov_b32_e32 v30, v1                                      // 000000002AB0: 7E3C0301
	v_mov_b32_e32 v31, v1                                      // 000000002AB4: 7E3E0301
	v_mov_b32_e32 v32, v1                                      // 000000002AB8: 7E400301
	v_mov_b32_e32 v33, v1                                      // 000000002ABC: 7E420301
	v_mov_b32_e32 v34, v1                                      // 000000002AC0: 7E440301
	v_mov_b32_e32 v35, v1                                      // 000000002AC4: 7E460301
	v_mov_b32_e32 v36, v1                                      // 000000002AC8: 7E480301
	v_mov_b32_e32 v37, v1                                      // 000000002ACC: 7E4A0301
	v_mov_b32_e32 v38, v1                                      // 000000002AD0: 7E4C0301
	v_mov_b32_e32 v39, v1                                      // 000000002AD4: 7E4E0301
	v_mov_b32_e32 v40, v1                                      // 000000002AD8: 7E500301
	v_mov_b32_e32 v41, v1                                      // 000000002ADC: 7E520301
	v_mov_b32_e32 v42, v1                                      // 000000002AE0: 7E540301
	v_mov_b32_e32 v43, v1                                      // 000000002AE4: 7E560301
	v_mov_b32_e32 v44, v1                                      // 000000002AE8: 7E580301
	v_mov_b32_e32 v45, v1                                      // 000000002AEC: 7E5A0301
	v_mov_b32_e32 v46, v1                                      // 000000002AF0: 7E5C0301
	v_mov_b32_e32 v47, v1                                      // 000000002AF4: 7E5E0301
	v_mov_b32_e32 v48, v1                                      // 000000002AF8: 7E600301
	v_mov_b32_e32 v49, v1                                      // 000000002AFC: 7E620301
	v_mov_b32_e32 v50, v1                                      // 000000002B00: 7E640301
	v_mov_b32_e32 v51, v1                                      // 000000002B04: 7E660301
	v_mov_b32_e32 v52, v1                                      // 000000002B08: 7E680301
	v_mov_b32_e32 v53, v1                                      // 000000002B0C: 7E6A0301
	v_mov_b32_e32 v54, v1                                      // 000000002B10: 7E6C0301
	v_mov_b32_e32 v55, v1                                      // 000000002B14: 7E6E0301
	v_mov_b32_e32 v56, v1                                      // 000000002B18: 7E700301
	v_mov_b32_e32 v57, v1                                      // 000000002B1C: 7E720301
	v_mov_b32_e32 v58, v1                                      // 000000002B20: 7E740301
	v_mov_b32_e32 v59, v1                                      // 000000002B24: 7E760301
	v_mov_b32_e32 v60, v1                                      // 000000002B28: 7E780301
	v_mov_b32_e32 v61, v1                                      // 000000002B2C: 7E7A0301
	v_mov_b32_e32 v62, v1                                      // 000000002B30: 7E7C0301
	v_mov_b32_e32 v63, v1                                      // 000000002B34: 7E7E0301
	v_mov_b32_e32 v64, v1                                      // 000000002B38: 7E800301
	s_branch 28                                                // 000000002B3C: BF82001C <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x9b0>
	s_waitcnt vmcnt(0)                                         // 000000002B40: BF8C0F70
	s_barrier                                                  // 000000002B44: BF8A0000
	v_add_co_u32_e32 v84, vcc, s54, v84                        // 000000002B48: 32A8A836
	v_addc_co_u32_e32 v85, vcc, 0, v85, vcc                    // 000000002B4C: 38AAAA80
	v_add_co_u32_e32 v86, vcc, s54, v86                        // 000000002B50: 32ACAC36
	v_addc_co_u32_e32 v87, vcc, 0, v87, vcc                    // 000000002B54: 38AEAE80
	v_add_co_u32_e32 v88, vcc, s54, v88                        // 000000002B58: 32B0B036
	v_addc_co_u32_e32 v89, vcc, 0, v89, vcc                    // 000000002B5C: 38B2B280
	v_add_co_u32_e32 v90, vcc, s54, v90                        // 000000002B60: 32B4B436
	v_addc_co_u32_e32 v91, vcc, 0, v91, vcc                    // 000000002B64: 38B6B680
	v_add_co_u32_e32 v98, vcc, s54, v98                        // 000000002B68: 32C4C436
	v_addc_co_u32_e32 v99, vcc, 0, v99, vcc                    // 000000002B6C: 38C6C680
	v_add_co_u32_e32 v96, vcc, s54, v96                        // 000000002B70: 32C0C036
	v_addc_co_u32_e32 v97, vcc, 0, v97, vcc                    // 000000002B74: 38C2C280
	v_add_co_u32_e32 v94, vcc, 0x100, v94                      // 000000002B78: 32BCBCFF 00000100
	v_addc_co_u32_e32 v95, vcc, 0, v95, vcc                    // 000000002B80: 38BEBE80
	v_add_co_u32_e32 v92, vcc, 0x100, v92                      // 000000002B84: 32B8B8FF 00000100
	s_sub_i32 s73, 1, s73                                      // 000000002B8C: 81C94981
	s_sub_i32 s69, 1, s69                                      // 000000002B90: 81C54581
	s_add_i32 s48, s72, 0x80                                   // 000000002B94: 8130FF48 00000080
	v_addc_co_u32_e32 v93, vcc, 0, v93, vcc                    // 000000002B9C: 38BABA80
	s_add_i32 s74, s74, s71                                    // 000000002BA0: 814A474A
	s_mov_b32 s75, s72                                         // 000000002BA4: BECB0048
	s_mov_b32 s72, s48                                         // 000000002BA8: BEC80030
	s_cbranch_execz 546                                        // 000000002BAC: BF880222 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1238>
	s_cmp_lt_i32 s72, s27                                      // 000000002BB0: BF041B48
	s_cselect_b64 s[48:49], -1, 0                              // 000000002BB4: 85B080C1
	s_cmp_ge_i32 s72, s27                                      // 000000002BB8: BF031B48
	s_cbranch_scc1 118                                         // 000000002BBC: BF850076 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb98>
	s_and_saveexec_b64 s[50:51], s[0:1]                        // 000000002BC0: BEB22000
	s_cbranch_execz 115                                        // 000000002BC4: BF880073 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb94>
	s_lshl_b32 s12, s69, 14                                    // 000000002BC8: 8E0C8E45
	s_add_i32 s76, s12, 0                                      // 000000002BCC: 814C800C
	s_add_i32 s12, s72, 0x80                                   // 000000002BD0: 810CFF48 00000080
	s_cmp_le_i32 s12, s27                                      // 000000002BD8: BF051B0C
	s_cselect_b64 s[12:13], -1, 0                              // 000000002BDC: 858C80C1
	s_and_b64 s[52:53], s[46:47], s[12:13]                     // 000000002BE0: 86B40C2E
	s_mov_b64 s[12:13], -1                                     // 000000002BE4: BE8C01C1
	s_and_b64 vcc, exec, s[52:53]                              // 000000002BE8: 86EA347E
	s_cbranch_vccnz 72                                         // 000000002BEC: BF870048 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb10>
	v_add3_u32 v65, v70, s72, 7                                // 000000002BF0: D1FF0041 021C9146
	v_cmp_gt_i32_e32 vcc, s27, v65                             // 000000002BF8: 7D88821B
	s_and_b64 s[12:13], s[2:3], vcc                            // 000000002BFC: 868C6A02
	v_mov_b32_e32 v65, 0                                       // 000000002C00: 7E820280
	v_mov_b32_e32 v66, 0                                       // 000000002C04: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000002C08: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000002C0C: 7E880280
	v_mov_b32_e32 v69, 0                                       // 000000002C10: 7E8A0280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000002C14: BEB4200C
	s_cbranch_execz 6                                          // 000000002C18: BF880006 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xa34>
	v_add_co_u32_e64 v66, s[12:13], v90, v82                   // 000000002C1C: D1190C42 0002A55A
	v_addc_co_u32_e64 v67, s[12:13], v91, v83, s[12:13]        // 000000002C24: D11C0C43 0032A75B
	global_load_dwordx4 v[66:69], v[66:67], off                // 000000002C2C: DC5C8000 427F0042
	s_or_b64 exec, exec, s[52:53]                              // 000000002C34: 87FE347E
	v_add_u32_e32 v117, s76, v112                              // 000000002C38: 68EAE04C
	s_waitcnt vmcnt(0)                                         // 000000002C3C: BF8C0F70
	ds_write_b128 v117, v[66:69]                               // 000000002C40: D9BE0000 00004275
	s_and_b64 s[12:13], s[4:5], vcc                            // 000000002C48: 868C6A04
	v_mov_b32_e32 v66, 0                                       // 000000002C4C: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000002C50: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000002C54: 7E880280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000002C58: BEB4200C
	s_cbranch_execz 6                                          // 000000002C5C: BF880006 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xa78>
	v_add_co_u32_e64 v65, s[12:13], v88, v82                   // 000000002C60: D1190C41 0002A558
	v_addc_co_u32_e64 v66, s[12:13], v89, v83, s[12:13]        // 000000002C68: D11C0C42 0032A759
	global_load_dwordx4 v[65:68], v[65:66], off                // 000000002C70: DC5C8000 417F0041
	s_or_b64 exec, exec, s[52:53]                              // 000000002C78: 87FE347E
	s_waitcnt vmcnt(0)                                         // 000000002C7C: BF8C0F70
	ds_write_b128 v117, v[65:68] offset:4096                   // 000000002C80: D9BE1000 00004175
	s_and_b64 s[12:13], s[10:11], vcc                          // 000000002C88: 868C6A0A
	v_mov_b32_e32 v65, 0                                       // 000000002C8C: 7E820280
	v_mov_b32_e32 v66, 0                                       // 000000002C90: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000002C94: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000002C98: 7E880280
	v_mov_b32_e32 v69, 0                                       // 000000002C9C: 7E8A0280
	s_and_saveexec_b64 s[52:53], s[12:13]                      // 000000002CA0: BEB4200C
	s_cbranch_execz 6                                          // 000000002CA4: BF880006 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xac0>
	v_add_co_u32_e64 v66, s[12:13], v86, v82                   // 000000002CA8: D1190C42 0002A556
	v_addc_co_u32_e64 v67, s[12:13], v87, v83, s[12:13]        // 000000002CB0: D11C0C43 0032A757
	global_load_dwordx4 v[66:69], v[66:67], off                // 000000002CB8: DC5C8000 427F0042
	s_or_b64 exec, exec, s[52:53]                              // 000000002CC0: 87FE347E
	s_waitcnt vmcnt(0)                                         // 000000002CC4: BF8C0F70
	ds_write_b128 v117, v[66:69] offset:8192                   // 000000002CC8: D9BE2000 00004275
	s_and_b64 s[52:53], s[8:9], vcc                            // 000000002CD0: 86B46A08
	v_mov_b32_e32 v66, 0                                       // 000000002CD4: 7E840280
	v_mov_b32_e32 v67, 0                                       // 000000002CD8: 7E860280
	v_mov_b32_e32 v68, 0                                       // 000000002CDC: 7E880280
	s_and_saveexec_b64 s[12:13], s[52:53]                      // 000000002CE0: BE8C2034
	s_cbranch_execz 4                                          // 000000002CE4: BF880004 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xaf8>
	v_add_co_u32_e32 v65, vcc, v84, v82                        // 000000002CE8: 3282A554
	v_addc_co_u32_e32 v66, vcc, v85, v83, vcc                  // 000000002CEC: 3884A755
	global_load_dwordx4 v[65:68], v[65:66], off                // 000000002CF0: DC5C8000 417F0041
	s_or_b64 exec, exec, s[12:13]                              // 000000002CF8: 87FE0C7E
	v_add_u32_e32 v69, s76, v112                               // 000000002CFC: 688AE04C
	s_mov_b64 s[12:13], 0                                      // 000000002D00: BE8C0180
	s_waitcnt vmcnt(0)                                         // 000000002D04: BF8C0F70
	ds_write_b128 v69, v[65:68] offset:12288                   // 000000002D08: D9BE3000 00004145
	s_and_b64 vcc, exec, s[12:13]                              // 000000002D10: 86EA0C7E
	s_cbranch_vccz 31                                          // 000000002D14: BF86001F <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0xb94>
	v_add_u32_e32 v65, v92, v82                                // 000000002D18: 6882A55C
	v_add_u32_e32 v66, s76, v80                                // 000000002D1C: 6884A04C
	v_readfirstlane_b32 s12, v66                               // 000000002D20: 7E180542
	s_mov_b32 m0, s12                                          // 000000002D24: BEFC000C
	s_nop 0                                                    // 000000002D28: BF800000
	buffer_load_dwordx4 v65, s[36:39], 0 offen lds             // 000000002D2C: E05D1000 80090041
	v_add_u32_e32 v65, v98, v82                                // 000000002D34: 6882A562
	v_add_u32_e32 v67, 0x1000, v66                             // 000000002D38: 688684FF 00001000
	v_readfirstlane_b32 s12, v67                               // 000000002D40: 7E180543
	s_mov_b32 m0, s12                                          // 000000002D44: BEFC000C
	s_nop 0                                                    // 000000002D48: BF800000
	buffer_load_dwordx4 v65, s[36:39], 0 offen lds             // 000000002D4C: E05D1000 80090041
	v_add_u32_e32 v65, v96, v82                                // 000000002D54: 6882A560
	v_add_u32_e32 v67, 0x2000, v66                             // 000000002D58: 688684FF 00002000
	v_readfirstlane_b32 s12, v67                               // 000000002D60: 7E180543
	s_mov_b32 m0, s12                                          // 000000002D64: BEFC000C
	s_nop 0                                                    // 000000002D68: BF800000
	buffer_load_dwordx4 v65, s[36:39], 0 offen lds             // 000000002D6C: E05D1000 80090041
	v_add_u32_e32 v65, v94, v82                                // 000000002D74: 6882A55E
	v_add_u32_e32 v66, 0x3000, v66                             // 000000002D78: 688484FF 00003000
	v_readfirstlane_b32 s12, v66                               // 000000002D80: 7E180542
	s_mov_b32 m0, s12                                          // 000000002D84: BEFC000C
	s_nop 0                                                    // 000000002D88: BF800000
	buffer_load_dwordx4 v65, s[36:39], 0 offen lds             // 000000002D8C: E05D1000 80090041
	s_or_b64 exec, exec, s[50:51]                              // 000000002D94: 87FE327E
	s_setprio 1                                                // 000000002D98: BF8F0001
	s_lshr_b32 s12, s75, 5                                     // 000000002D9C: 8F0C854B
	s_mul_i32 s12, s12, s70                                    // 000000002DA0: 920C460C
	v_add_u32_e32 v65, s12, v113                               // 000000002DA4: 6882E20C
	v_lshl_or_b32 v65, v65, 10, v111                           // 000000002DA8: D2000041 05BD1541
	v_add_u32_e32 v69, 0x400, v65                              // 000000002DB0: 688A82FF 00000400
	buffer_load_dwordx4 v[65:68], v65, s[28:31], 0 offen       // 000000002DB8: E05C1000 80074141
	buffer_load_dwordx4 v[117:120], v69, s[28:31], 0 offen     // 000000002DC0: E05C1000 80077545
	v_add_u32_e32 v69, s12, v114                               // 000000002DC8: 688AE40C
	v_lshl_or_b32 v69, v69, 10, v111                           // 000000002DCC: D2000045 05BD1545
	v_add_u32_e32 v125, 0x400, v69                             // 000000002DD4: 68FA8AFF 00000400
	buffer_load_dwordx4 v[121:124], v69, s[28:31], 0 offen     // 000000002DDC: E05C1000 80077945
	buffer_load_dwordx4 v[125:128], v125, s[28:31], 0 offen    // 000000002DE4: E05C1000 80077D7D
	v_add_u32_e32 v69, s74, v115                               // 000000002DEC: 688AE64A
	v_add_u32_e32 v133, s74, v116                              // 000000002DF0: 690AE84A
	buffer_load_dwordx4 v[129:132], v69, s[28:31], 0 offen     // 000000002DF4: E05C1000 80078145
	buffer_load_dwordx4 v[133:136], v133, s[28:31], 0 offen    // 000000002DFC: E05C1000 80078585
	v_add_u32_e32 v137, 0x2000, v69                            // 000000002E04: 69128AFF 00002000
	v_add_u32_e32 v69, 0x2400, v69                             // 000000002E0C: 688A8AFF 00002400
	buffer_load_dwordx4 v[137:140], v137, s[28:31], 0 offen    // 000000002E14: E05C1000 80078989
	buffer_load_dwordx4 v[141:144], v69, s[28:31], 0 offen     // 000000002E1C: E05C1000 80078D45
	s_lshl_b32 s13, s70, 1                                     // 000000002E24: 8E0D8146
	s_add_i32 s12, s12, s13                                    // 000000002E28: 810C0D0C
	v_add_u32_e32 v69, s12, v113                               // 000000002E2C: 688AE20C
	v_lshl_or_b32 v69, v69, 10, v111                           // 000000002E30: D2000045 05BD1545
	v_add_u32_e32 v149, 0x400, v69                             // 000000002E38: 692A8AFF 00000400
	buffer_load_dwordx4 v[145:148], v69, s[28:31], 0 offen     // 000000002E40: E05C1000 80079145
	buffer_load_dwordx4 v[149:152], v149, s[28:31], 0 offen    // 000000002E48: E05C1000 80079595
	v_add_u32_e32 v69, s12, v114                               // 000000002E50: 688AE40C
	v_lshl_or_b32 v69, v69, 10, v111                           // 000000002E54: D2000045 05BD1545
	v_add_u32_e32 v157, 0x400, v69                             // 000000002E5C: 693A8AFF 00000400
	buffer_load_dwordx4 v[153:156], v69, s[28:31], 0 offen     // 000000002E64: E05C1000 80079945
	buffer_load_dwordx4 v[157:160], v157, s[28:31], 0 offen    // 000000002E6C: E05C1000 80079D9D
	s_add_i32 s12, s12, s70                                    // 000000002E74: 810C460C
	v_add_u32_e32 v69, s12, v113                               // 000000002E78: 688AE20C
	v_lshl_or_b32 v69, v69, 10, v111                           // 000000002E7C: D2000045 05BD1545
	v_add_u32_e32 v165, 0x400, v69                             // 000000002E84: 694A8AFF 00000400
	buffer_load_dwordx4 v[161:164], v69, s[28:31], 0 offen     // 000000002E8C: E05C1000 8007A145
	buffer_load_dwordx4 v[165:168], v165, s[28:31], 0 offen    // 000000002E94: E05C1000 8007A5A5
	v_add_u32_e32 v69, s12, v114                               // 000000002E9C: 688AE40C
	v_lshl_or_b32 v69, v69, 10, v111                           // 000000002EA0: D2000045 05BD1545
	v_add_u32_e32 v173, 0x400, v69                             // 000000002EA8: 695A8AFF 00000400
	buffer_load_dwordx4 v[169:172], v69, s[28:31], 0 offen     // 000000002EB0: E05C1000 8007A945
	buffer_load_dwordx4 v[173:176], v173, s[28:31], 0 offen    // 000000002EB8: E05C1000 8007ADAD
	s_waitcnt vmcnt(12)                                        // 000000002EC0: BF8C0F7C
	s_lshl_b32 s12, s73, 14                                    // 000000002EC4: 8E0C8E49
	s_add_i32 s12, s12, 0                                      // 000000002EC8: 810C800C
	v_add3_u32 v69, v104, v105, s12                            // 000000002ECC: D1FF0045 0032D368
	ds_read_b128 v[177:180], v69                               // 000000002ED4: D9FE0000 B1000045
	s_waitcnt lgkmcnt(0)                                       // 000000002EDC: BF8CC07F
	v_add_u32_e32 v181, 0x1000, v69                            // 000000002EE0: 696A8AFF 00001000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[177:178], v[65:66], v[61:64]  // 000000002EE8: FFD4003D 04F683B1
	v_mmac_f32_16x16x16_bf16 v[61:64], v[179:180], v[67:68], v[61:64]  // 000000002EF0: FFD4003D 04F687B3
	v_mmac_f32_16x16x16_bf16 v[57:60], v[177:178], v[117:118], v[57:60]  // 000000002EF8: FFD40039 04E6EBB1
	v_mmac_f32_16x16x16_bf16 v[57:60], v[179:180], v[119:120], v[57:60]  // 000000002F00: FFD40039 04E6EFB3
	v_mmac_f32_16x16x16_bf16 v[53:56], v[177:178], v[121:122], v[53:56]  // 000000002F08: FFD40035 04D6F3B1
	v_mmac_f32_16x16x16_bf16 v[53:56], v[179:180], v[123:124], v[53:56]  // 000000002F10: FFD40035 04D6F7B3
	v_mmac_f32_16x16x16_bf16 v[49:52], v[177:178], v[125:126], v[49:52]  // 000000002F18: FFD40031 04C6FBB1
	v_mmac_f32_16x16x16_bf16 v[49:52], v[179:180], v[127:128], v[49:52]  // 000000002F20: FFD40031 04C6FFB3
	ds_read_b128 v[177:180], v181                              // 000000002F28: D9FE0000 B10000B5
	s_waitcnt lgkmcnt(0)                                       // 000000002F30: BF8CC07F
	v_add_u32_e32 v181, 0x2000, v69                            // 000000002F34: 696A8AFF 00002000
	v_mmac_f32_16x16x16_bf16 v[45:48], v[177:178], v[65:66], v[45:48]  // 000000002F3C: FFD4002D 04B683B1
	v_mmac_f32_16x16x16_bf16 v[45:48], v[179:180], v[67:68], v[45:48]  // 000000002F44: FFD4002D 04B687B3
	v_mmac_f32_16x16x16_bf16 v[41:44], v[177:178], v[117:118], v[41:44]  // 000000002F4C: FFD40029 04A6EBB1
	v_mmac_f32_16x16x16_bf16 v[41:44], v[179:180], v[119:120], v[41:44]  // 000000002F54: FFD40029 04A6EFB3
	v_mmac_f32_16x16x16_bf16 v[37:40], v[177:178], v[121:122], v[37:40]  // 000000002F5C: FFD40025 0496F3B1
	v_mmac_f32_16x16x16_bf16 v[37:40], v[179:180], v[123:124], v[37:40]  // 000000002F64: FFD40025 0496F7B3
	v_mmac_f32_16x16x16_bf16 v[33:36], v[177:178], v[125:126], v[33:36]  // 000000002F6C: FFD40021 0486FBB1
	v_mmac_f32_16x16x16_bf16 v[33:36], v[179:180], v[127:128], v[33:36]  // 000000002F74: FFD40021 0486FFB3
	ds_read_b128 v[177:180], v181                              // 000000002F7C: D9FE0000 B10000B5
	s_waitcnt lgkmcnt(0)                                       // 000000002F84: BF8CC07F
	v_add_u32_e32 v181, 0x3000, v69                            // 000000002F88: 696A8AFF 00003000
	v_mmac_f32_16x16x16_bf16 v[29:32], v[177:178], v[65:66], v[29:32]  // 000000002F90: FFD4001D 047683B1
	v_mmac_f32_16x16x16_bf16 v[29:32], v[179:180], v[67:68], v[29:32]  // 000000002F98: FFD4001D 047687B3
	v_mmac_f32_16x16x16_bf16 v[25:28], v[177:178], v[117:118], v[25:28]  // 000000002FA0: FFD40019 0466EBB1
	v_mmac_f32_16x16x16_bf16 v[25:28], v[179:180], v[119:120], v[25:28]  // 000000002FA8: FFD40019 0466EFB3
	v_mmac_f32_16x16x16_bf16 v[21:24], v[177:178], v[121:122], v[21:24]  // 000000002FB0: FFD40015 0456F3B1
	v_mmac_f32_16x16x16_bf16 v[21:24], v[179:180], v[123:124], v[21:24]  // 000000002FB8: FFD40015 0456F7B3
	v_mmac_f32_16x16x16_bf16 v[17:20], v[177:178], v[125:126], v[17:20]  // 000000002FC0: FFD40011 0446FBB1
	v_mmac_f32_16x16x16_bf16 v[17:20], v[179:180], v[127:128], v[17:20]  // 000000002FC8: FFD40011 0446FFB3
	ds_read_b128 v[177:180], v181                              // 000000002FD0: D9FE0000 B10000B5
	s_waitcnt lgkmcnt(0)                                       // 000000002FD8: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[177:178], v[65:66], v[13:16]  // 000000002FDC: FFD4000D 043683B1
	v_mmac_f32_16x16x16_bf16 v[13:16], v[179:180], v[67:68], v[13:16]  // 000000002FE4: FFD4000D 043687B3
	v_mmac_f32_16x16x16_bf16 v[9:12], v[177:178], v[117:118], v[9:12]  // 000000002FEC: FFD40009 0426EBB1
	v_mmac_f32_16x16x16_bf16 v[9:12], v[179:180], v[119:120], v[9:12]  // 000000002FF4: FFD40009 0426EFB3
	v_mmac_f32_16x16x16_bf16 v[5:8], v[177:178], v[121:122], v[5:8]  // 000000002FFC: FFD40005 0416F3B1
	v_mmac_f32_16x16x16_bf16 v[5:8], v[179:180], v[123:124], v[5:8]  // 000000003004: FFD40005 0416F7B3
	v_mmac_f32_16x16x16_bf16 v[1:4], v[177:178], v[125:126], v[1:4]  // 00000000300C: FFD40001 0406FBB1
	v_mmac_f32_16x16x16_bf16 v[1:4], v[179:180], v[127:128], v[1:4]  // 000000003014: FFD40001 0406FFB3
	s_waitcnt vmcnt(8)                                         // 00000000301C: BF8C0F78
	v_add_u32_e32 v65, 0x400, v69                              // 000000003020: 68828AFF 00000400
	ds_read_b128 v[65:68], v65                                 // 000000003028: D9FE0000 41000041
	s_waitcnt lgkmcnt(0)                                       // 000000003030: BF8CC07F
	v_add_u32_e32 v117, 0x1400, v69                            // 000000003034: 68EA8AFF 00001400
	s_nop 0                                                    // 00000000303C: BF800000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[65:66], v[129:130], v[61:64]  // 000000003040: FFD4003D 04F70341
	v_mmac_f32_16x16x16_bf16 v[61:64], v[67:68], v[131:132], v[61:64]  // 000000003048: FFD4003D 04F70743
	v_mmac_f32_16x16x16_bf16 v[57:60], v[65:66], v[133:134], v[57:60]  // 000000003050: FFD40039 04E70B41
	v_mmac_f32_16x16x16_bf16 v[57:60], v[67:68], v[135:136], v[57:60]  // 000000003058: FFD40039 04E70F43
	v_mmac_f32_16x16x16_bf16 v[53:56], v[65:66], v[137:138], v[53:56]  // 000000003060: FFD40035 04D71341
	v_mmac_f32_16x16x16_bf16 v[53:56], v[67:68], v[139:140], v[53:56]  // 000000003068: FFD40035 04D71743
	v_mmac_f32_16x16x16_bf16 v[49:52], v[65:66], v[141:142], v[49:52]  // 000000003070: FFD40031 04C71B41
	v_mmac_f32_16x16x16_bf16 v[49:52], v[67:68], v[143:144], v[49:52]  // 000000003078: FFD40031 04C71F43
	ds_read_b128 v[65:68], v117                                // 000000003080: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 000000003088: BF8CC07F
	v_add_u32_e32 v117, 0x2400, v69                            // 00000000308C: 68EA8AFF 00002400
	v_mmac_f32_16x16x16_bf16 v[45:48], v[65:66], v[129:130], v[45:48]  // 000000003094: FFD4002D 04B70341
	v_mmac_f32_16x16x16_bf16 v[45:48], v[67:68], v[131:132], v[45:48]  // 00000000309C: FFD4002D 04B70743
	v_mmac_f32_16x16x16_bf16 v[41:44], v[65:66], v[133:134], v[41:44]  // 0000000030A4: FFD40029 04A70B41
	v_mmac_f32_16x16x16_bf16 v[41:44], v[67:68], v[135:136], v[41:44]  // 0000000030AC: FFD40029 04A70F43
	v_mmac_f32_16x16x16_bf16 v[37:40], v[65:66], v[137:138], v[37:40]  // 0000000030B4: FFD40025 04971341
	v_mmac_f32_16x16x16_bf16 v[37:40], v[67:68], v[139:140], v[37:40]  // 0000000030BC: FFD40025 04971743
	v_mmac_f32_16x16x16_bf16 v[33:36], v[65:66], v[141:142], v[33:36]  // 0000000030C4: FFD40021 04871B41
	v_mmac_f32_16x16x16_bf16 v[33:36], v[67:68], v[143:144], v[33:36]  // 0000000030CC: FFD40021 04871F43
	ds_read_b128 v[65:68], v117                                // 0000000030D4: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 0000000030DC: BF8CC07F
	v_add_u32_e32 v117, 0x3400, v69                            // 0000000030E0: 68EA8AFF 00003400
	v_mmac_f32_16x16x16_bf16 v[29:32], v[65:66], v[129:130], v[29:32]  // 0000000030E8: FFD4001D 04770341
	v_mmac_f32_16x16x16_bf16 v[29:32], v[67:68], v[131:132], v[29:32]  // 0000000030F0: FFD4001D 04770743
	v_mmac_f32_16x16x16_bf16 v[25:28], v[65:66], v[133:134], v[25:28]  // 0000000030F8: FFD40019 04670B41
	v_mmac_f32_16x16x16_bf16 v[25:28], v[67:68], v[135:136], v[25:28]  // 000000003100: FFD40019 04670F43
	v_mmac_f32_16x16x16_bf16 v[21:24], v[65:66], v[137:138], v[21:24]  // 000000003108: FFD40015 04571341
	v_mmac_f32_16x16x16_bf16 v[21:24], v[67:68], v[139:140], v[21:24]  // 000000003110: FFD40015 04571743
	v_mmac_f32_16x16x16_bf16 v[17:20], v[65:66], v[141:142], v[17:20]  // 000000003118: FFD40011 04471B41
	v_mmac_f32_16x16x16_bf16 v[17:20], v[67:68], v[143:144], v[17:20]  // 000000003120: FFD40011 04471F43
	ds_read_b128 v[65:68], v117                                // 000000003128: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 000000003130: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[65:66], v[129:130], v[13:16]  // 000000003134: FFD4000D 04370341
	v_mmac_f32_16x16x16_bf16 v[13:16], v[67:68], v[131:132], v[13:16]  // 00000000313C: FFD4000D 04370743
	v_mmac_f32_16x16x16_bf16 v[9:12], v[65:66], v[133:134], v[9:12]  // 000000003144: FFD40009 04270B41
	v_mmac_f32_16x16x16_bf16 v[9:12], v[67:68], v[135:136], v[9:12]  // 00000000314C: FFD40009 04270F43
	v_mmac_f32_16x16x16_bf16 v[5:8], v[65:66], v[137:138], v[5:8]  // 000000003154: FFD40005 04171341
	v_mmac_f32_16x16x16_bf16 v[5:8], v[67:68], v[139:140], v[5:8]  // 00000000315C: FFD40005 04171743
	v_mmac_f32_16x16x16_bf16 v[1:4], v[65:66], v[141:142], v[1:4]  // 000000003164: FFD40001 04071B41
	v_mmac_f32_16x16x16_bf16 v[1:4], v[67:68], v[143:144], v[1:4]  // 00000000316C: FFD40001 04071F43
	s_waitcnt vmcnt(4)                                         // 000000003174: BF8C0F74
	v_add_u32_e32 v65, 0x800, v69                              // 000000003178: 68828AFF 00000800
	ds_read_b128 v[65:68], v65                                 // 000000003180: D9FE0000 41000041
	s_waitcnt lgkmcnt(0)                                       // 000000003188: BF8CC07F
	v_add_u32_e32 v117, 0x1800, v69                            // 00000000318C: 68EA8AFF 00001800
	s_nop 0                                                    // 000000003194: BF800000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[65:66], v[145:146], v[61:64]  // 000000003198: FFD4003D 04F72341
	v_mmac_f32_16x16x16_bf16 v[61:64], v[67:68], v[147:148], v[61:64]  // 0000000031A0: FFD4003D 04F72743
	v_mmac_f32_16x16x16_bf16 v[57:60], v[65:66], v[149:150], v[57:60]  // 0000000031A8: FFD40039 04E72B41
	v_mmac_f32_16x16x16_bf16 v[57:60], v[67:68], v[151:152], v[57:60]  // 0000000031B0: FFD40039 04E72F43
	v_mmac_f32_16x16x16_bf16 v[53:56], v[65:66], v[153:154], v[53:56]  // 0000000031B8: FFD40035 04D73341
	v_mmac_f32_16x16x16_bf16 v[53:56], v[67:68], v[155:156], v[53:56]  // 0000000031C0: FFD40035 04D73743
	v_mmac_f32_16x16x16_bf16 v[49:52], v[65:66], v[157:158], v[49:52]  // 0000000031C8: FFD40031 04C73B41
	v_mmac_f32_16x16x16_bf16 v[49:52], v[67:68], v[159:160], v[49:52]  // 0000000031D0: FFD40031 04C73F43
	ds_read_b128 v[65:68], v117                                // 0000000031D8: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 0000000031E0: BF8CC07F
	v_add_u32_e32 v117, 0x2800, v69                            // 0000000031E4: 68EA8AFF 00002800
	v_mmac_f32_16x16x16_bf16 v[45:48], v[65:66], v[145:146], v[45:48]  // 0000000031EC: FFD4002D 04B72341
	v_mmac_f32_16x16x16_bf16 v[45:48], v[67:68], v[147:148], v[45:48]  // 0000000031F4: FFD4002D 04B72743
	v_mmac_f32_16x16x16_bf16 v[41:44], v[65:66], v[149:150], v[41:44]  // 0000000031FC: FFD40029 04A72B41
	v_mmac_f32_16x16x16_bf16 v[41:44], v[67:68], v[151:152], v[41:44]  // 000000003204: FFD40029 04A72F43
	v_mmac_f32_16x16x16_bf16 v[37:40], v[65:66], v[153:154], v[37:40]  // 00000000320C: FFD40025 04973341
	v_mmac_f32_16x16x16_bf16 v[37:40], v[67:68], v[155:156], v[37:40]  // 000000003214: FFD40025 04973743
	v_mmac_f32_16x16x16_bf16 v[33:36], v[65:66], v[157:158], v[33:36]  // 00000000321C: FFD40021 04873B41
	v_mmac_f32_16x16x16_bf16 v[33:36], v[67:68], v[159:160], v[33:36]  // 000000003224: FFD40021 04873F43
	ds_read_b128 v[65:68], v117                                // 00000000322C: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 000000003234: BF8CC07F
	v_add_u32_e32 v117, 0x3800, v69                            // 000000003238: 68EA8AFF 00003800
	v_mmac_f32_16x16x16_bf16 v[29:32], v[65:66], v[145:146], v[29:32]  // 000000003240: FFD4001D 04772341
	v_mmac_f32_16x16x16_bf16 v[29:32], v[67:68], v[147:148], v[29:32]  // 000000003248: FFD4001D 04772743
	v_mmac_f32_16x16x16_bf16 v[25:28], v[65:66], v[149:150], v[25:28]  // 000000003250: FFD40019 04672B41
	v_mmac_f32_16x16x16_bf16 v[25:28], v[67:68], v[151:152], v[25:28]  // 000000003258: FFD40019 04672F43
	v_mmac_f32_16x16x16_bf16 v[21:24], v[65:66], v[153:154], v[21:24]  // 000000003260: FFD40015 04573341
	v_mmac_f32_16x16x16_bf16 v[21:24], v[67:68], v[155:156], v[21:24]  // 000000003268: FFD40015 04573743
	v_mmac_f32_16x16x16_bf16 v[17:20], v[65:66], v[157:158], v[17:20]  // 000000003270: FFD40011 04473B41
	v_mmac_f32_16x16x16_bf16 v[17:20], v[67:68], v[159:160], v[17:20]  // 000000003278: FFD40011 04473F43
	ds_read_b128 v[65:68], v117                                // 000000003280: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 000000003288: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[65:66], v[145:146], v[13:16]  // 00000000328C: FFD4000D 04372341
	v_mmac_f32_16x16x16_bf16 v[13:16], v[67:68], v[147:148], v[13:16]  // 000000003294: FFD4000D 04372743
	v_mmac_f32_16x16x16_bf16 v[9:12], v[65:66], v[149:150], v[9:12]  // 00000000329C: FFD40009 04272B41
	v_mmac_f32_16x16x16_bf16 v[9:12], v[67:68], v[151:152], v[9:12]  // 0000000032A4: FFD40009 04272F43
	v_mmac_f32_16x16x16_bf16 v[5:8], v[65:66], v[153:154], v[5:8]  // 0000000032AC: FFD40005 04173341
	v_mmac_f32_16x16x16_bf16 v[5:8], v[67:68], v[155:156], v[5:8]  // 0000000032B4: FFD40005 04173743
	v_mmac_f32_16x16x16_bf16 v[1:4], v[65:66], v[157:158], v[1:4]  // 0000000032BC: FFD40001 04073B41
	v_mmac_f32_16x16x16_bf16 v[1:4], v[67:68], v[159:160], v[1:4]  // 0000000032C4: FFD40001 04073F43
	s_waitcnt vmcnt(0)                                         // 0000000032CC: BF8C0F70
	v_add_u32_e32 v65, 0xc00, v69                              // 0000000032D0: 68828AFF 00000C00
	ds_read_b128 v[65:68], v65                                 // 0000000032D8: D9FE0000 41000041
	s_waitcnt lgkmcnt(0)                                       // 0000000032E0: BF8CC07F
	v_add_u32_e32 v117, 0x1c00, v69                            // 0000000032E4: 68EA8AFF 00001C00
	s_nop 0                                                    // 0000000032EC: BF800000
	v_mmac_f32_16x16x16_bf16 v[61:64], v[65:66], v[161:162], v[61:64]  // 0000000032F0: FFD4003D 04F74341
	v_mmac_f32_16x16x16_bf16 v[61:64], v[67:68], v[163:164], v[61:64]  // 0000000032F8: FFD4003D 04F74743
	v_mmac_f32_16x16x16_bf16 v[57:60], v[65:66], v[165:166], v[57:60]  // 000000003300: FFD40039 04E74B41
	v_mmac_f32_16x16x16_bf16 v[57:60], v[67:68], v[167:168], v[57:60]  // 000000003308: FFD40039 04E74F43
	v_mmac_f32_16x16x16_bf16 v[53:56], v[65:66], v[169:170], v[53:56]  // 000000003310: FFD40035 04D75341
	v_mmac_f32_16x16x16_bf16 v[53:56], v[67:68], v[171:172], v[53:56]  // 000000003318: FFD40035 04D75743
	v_mmac_f32_16x16x16_bf16 v[49:52], v[65:66], v[173:174], v[49:52]  // 000000003320: FFD40031 04C75B41
	v_mmac_f32_16x16x16_bf16 v[49:52], v[67:68], v[175:176], v[49:52]  // 000000003328: FFD40031 04C75F43
	ds_read_b128 v[65:68], v117                                // 000000003330: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 000000003338: BF8CC07F
	v_add_u32_e32 v117, 0x2c00, v69                            // 00000000333C: 68EA8AFF 00002C00
	v_mmac_f32_16x16x16_bf16 v[45:48], v[65:66], v[161:162], v[45:48]  // 000000003344: FFD4002D 04B74341
	v_mmac_f32_16x16x16_bf16 v[45:48], v[67:68], v[163:164], v[45:48]  // 00000000334C: FFD4002D 04B74743
	v_mmac_f32_16x16x16_bf16 v[41:44], v[65:66], v[165:166], v[41:44]  // 000000003354: FFD40029 04A74B41
	v_mmac_f32_16x16x16_bf16 v[41:44], v[67:68], v[167:168], v[41:44]  // 00000000335C: FFD40029 04A74F43
	v_mmac_f32_16x16x16_bf16 v[37:40], v[65:66], v[169:170], v[37:40]  // 000000003364: FFD40025 04975341
	v_mmac_f32_16x16x16_bf16 v[37:40], v[67:68], v[171:172], v[37:40]  // 00000000336C: FFD40025 04975743
	v_mmac_f32_16x16x16_bf16 v[33:36], v[65:66], v[173:174], v[33:36]  // 000000003374: FFD40021 04875B41
	v_mmac_f32_16x16x16_bf16 v[33:36], v[67:68], v[175:176], v[33:36]  // 00000000337C: FFD40021 04875F43
	ds_read_b128 v[65:68], v117                                // 000000003384: D9FE0000 41000075
	s_waitcnt lgkmcnt(0)                                       // 00000000338C: BF8CC07F
	v_add_u32_e32 v69, 0x3c00, v69                             // 000000003390: 688A8AFF 00003C00
	v_mmac_f32_16x16x16_bf16 v[29:32], v[65:66], v[161:162], v[29:32]  // 000000003398: FFD4001D 04774341
	v_mmac_f32_16x16x16_bf16 v[29:32], v[67:68], v[163:164], v[29:32]  // 0000000033A0: FFD4001D 04774743
	v_mmac_f32_16x16x16_bf16 v[25:28], v[65:66], v[165:166], v[25:28]  // 0000000033A8: FFD40019 04674B41
	v_mmac_f32_16x16x16_bf16 v[25:28], v[67:68], v[167:168], v[25:28]  // 0000000033B0: FFD40019 04674F43
	v_mmac_f32_16x16x16_bf16 v[21:24], v[65:66], v[169:170], v[21:24]  // 0000000033B8: FFD40015 04575341
	v_mmac_f32_16x16x16_bf16 v[21:24], v[67:68], v[171:172], v[21:24]  // 0000000033C0: FFD40015 04575743
	v_mmac_f32_16x16x16_bf16 v[17:20], v[65:66], v[173:174], v[17:20]  // 0000000033C8: FFD40011 04475B41
	v_mmac_f32_16x16x16_bf16 v[17:20], v[67:68], v[175:176], v[17:20]  // 0000000033D0: FFD40011 04475F43
	ds_read_b128 v[65:68], v69                                 // 0000000033D8: D9FE0000 41000045
	s_waitcnt lgkmcnt(0)                                       // 0000000033E0: BF8CC07F
	v_mmac_f32_16x16x16_bf16 v[13:16], v[65:66], v[161:162], v[13:16]  // 0000000033E4: FFD4000D 04374341
	v_mmac_f32_16x16x16_bf16 v[13:16], v[67:68], v[163:164], v[13:16]  // 0000000033EC: FFD4000D 04374743
	v_mmac_f32_16x16x16_bf16 v[9:12], v[65:66], v[165:166], v[9:12]  // 0000000033F4: FFD40009 04274B41
	v_mmac_f32_16x16x16_bf16 v[9:12], v[67:68], v[167:168], v[9:12]  // 0000000033FC: FFD40009 04274F43
	v_mmac_f32_16x16x16_bf16 v[5:8], v[65:66], v[169:170], v[5:8]  // 000000003404: FFD40005 04175341
	v_mmac_f32_16x16x16_bf16 v[5:8], v[67:68], v[171:172], v[5:8]  // 00000000340C: FFD40005 04175743
	v_mmac_f32_16x16x16_bf16 v[1:4], v[65:66], v[173:174], v[1:4]  // 000000003414: FFD40001 04075B41
	v_mmac_f32_16x16x16_bf16 v[1:4], v[67:68], v[175:176], v[1:4]  // 00000000341C: FFD40001 04075F43
	s_setprio 0                                                // 000000003424: BF8F0000
	s_andn2_b64 vcc, exec, s[48:49]                            // 000000003428: 89EA307E
	s_cbranch_vccz 64964                                       // 00000000342C: BF86FDC4 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x940>
	s_mov_b32 s75, s72                                         // 000000003430: BECB0048
	s_mov_b32 s72, s48                                         // 000000003434: BEC80030
	v_mov_b32_e32 v66, s64                                     // 000000003438: 7E840240
	v_add_co_u32_e32 v67, vcc, s65, v110                       // 00000000343C: 3286DC41
	v_addc_co_u32_e32 v66, vcc, v81, v66, vcc                  // 000000003440: 38848551
	v_mul_lo_u32 v68, v66, s26                                 // 000000003444: D2850044 00003542
	v_mul_lo_u32 v69, v67, s67                                 // 00000000344C: D2850045 00008743
	v_mad_u64_u32 v[66:67], s[0:1], v67, s26, 0                // 000000003454: D1E80042 02003543
	v_cmp_gt_i32_e32 vcc, s63, v110                            // 00000000345C: 7D88DC3F
	v_cmp_gt_i32_e64 s[4:5], s25, v110                         // 000000003460: D0C40004 0002DC19
	v_add3_u32 v67, v67, v69, v68                              // 000000003468: D1FF0043 05128B43
	v_lshlrev_b64 v[66:67], 1, v[66:67]                        // 000000003470: D28F0042 00028481
	v_lshl_add_u32 v65, s68, 8, v70                            // 000000003478: D1FD0041 05191044
	s_and_b64 s[2:3], vcc, s[4:5]                              // 000000003480: 8682046A
	v_mov_b32_e32 v69, s21                                     // 000000003484: 7E8A0215
	v_add_co_u32_e32 v68, vcc, s20, v66                        // 000000003488: 32888414
	v_addc_co_u32_e32 v67, vcc, v69, v67, vcc                  // 00000000348C: 38868745
	v_or_b32_e32 v66, 7, v65                                   // 000000003490: 28848287
	v_cmp_gt_i32_e32 vcc, s26, v66                             // 000000003494: 7D88841A
	s_and_b64 s[0:1], s[4:5], vcc                              // 000000003498: 86806A04
	s_and_saveexec_b64 s[8:9], s[0:1]                          // 00000000349C: BE882000
	s_cbranch_execz 73                                         // 0000000034A0: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x13c8>
	v_bfe_u32 v66, v61, 16, 1                                  // 0000000034A4: D1C80042 0205213D
	v_add3_u32 v61, v61, v66, s59                              // 0000000034AC: D1FF003D 00EE853D
	v_bfe_u32 v66, v57, 16, 1                                  // 0000000034B4: D1C80042 02052139
	v_add3_u32 v57, v57, v66, s59                              // 0000000034BC: D1FF0039 00EE8539
	v_bfe_u32 v66, v62, 16, 1                                  // 0000000034C4: D1C80042 0205213E
	v_add3_u32 v62, v62, v66, s59                              // 0000000034CC: D1FF003E 00EE853E
	v_bfe_u32 v66, v58, 16, 1                                  // 0000000034D4: D1C80042 0205213A
	v_add3_u32 v58, v58, v66, s59                              // 0000000034DC: D1FF003A 00EE853A
	v_bfe_u32 v66, v63, 16, 1                                  // 0000000034E4: D1C80042 0205213F
	v_add3_u32 v63, v63, v66, s59                              // 0000000034EC: D1FF003F 00EE853F
	v_bfe_u32 v66, v59, 16, 1                                  // 0000000034F4: D1C80042 0205213B
	v_add3_u32 v59, v59, v66, s59                              // 0000000034FC: D1FF003B 00EE853B
	v_bfe_u32 v66, v64, 16, 1                                  // 000000003504: D1C80042 02052140
	v_lshrrev_b32_e32 v61, 16, v61                             // 00000000350C: 207A7A90
	v_lshrrev_b32_e32 v57, 16, v57                             // 000000003510: 20727290
	v_lshrrev_b32_e32 v62, 16, v62                             // 000000003514: 207C7C90
	v_lshrrev_b32_e32 v58, 16, v58                             // 000000003518: 20747490
	v_add3_u32 v64, v64, v66, s59                              // 00000000351C: D1FF0040 00EE8540
	v_bfe_u32 v66, v60, 16, 1                                  // 000000003524: D1C80042 0205213C
	v_cndmask_b32_e64 v61, 0, v61, s[2:3]                      // 00000000352C: D100003D 000A7A80
	v_cndmask_b32_e64 v57, 0, v57, s[2:3]                      // 000000003534: D1000039 000A7280
	v_cndmask_b32_e64 v62, 0, v62, s[2:3]                      // 00000000353C: D100003E 000A7C80
	v_cndmask_b32_e64 v58, 0, v58, s[2:3]                      // 000000003544: D100003A 000A7480
	v_add3_u32 v60, v60, v66, s59                              // 00000000354C: D1FF003C 00EE853C
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003554: 2284829F
	v_perm_b32 v58, v58, v62, s60                              // 000000003558: D1ED003A 00F27D3A
	v_perm_b32 v57, v57, v61, s60                              // 000000003560: D1ED0039 00F27B39
	v_lshlrev_b64 v[61:62], 1, v[65:66]                        // 000000003568: D28F003D 00028281
	v_lshrrev_b32_e32 v63, 16, v63                             // 000000003570: 207E7E90
	v_lshrrev_b32_e32 v59, 16, v59                             // 000000003574: 20767690
	v_lshrrev_b32_e32 v64, 16, v64                             // 000000003578: 20808090
	v_lshrrev_b32_e32 v60, 16, v60                             // 00000000357C: 20787890
	v_cndmask_b32_e64 v63, 0, v63, s[2:3]                      // 000000003580: D100003F 000A7E80
	v_cndmask_b32_e64 v59, 0, v59, s[2:3]                      // 000000003588: D100003B 000A7680
	v_cndmask_b32_e64 v64, 0, v64, s[2:3]                      // 000000003590: D1000040 000A8080
	v_cndmask_b32_e64 v60, 0, v60, s[2:3]                      // 000000003598: D100003C 000A7880
	v_add_co_u32_e64 v61, s[0:1], v68, v61                     // 0000000035A0: D119003D 00027B44
	v_perm_b32 v60, v60, v64, s60                              // 0000000035A8: D1ED003C 00F2813C
	v_perm_b32 v59, v59, v63, s60                              // 0000000035B0: D1ED003B 00F27F3B
	v_addc_co_u32_e64 v62, s[0:1], v67, v62, s[0:1]            // 0000000035B8: D11C003E 00027D43
	global_store_dwordx4 v[61:62], v[57:60], off               // 0000000035C0: DC7C8000 007F393D
	s_or_b64 exec, exec, s[8:9]                                // 0000000035C8: 87FE087E
	s_nop 0                                                    // 0000000035CC: BF800000
	v_add_u32_e32 v57, 0x87, v65                               // 0000000035D0: 687282FF 00000087
	v_cmp_gt_i32_e64 s[0:1], s26, v57                          // 0000000035D8: D0C40000 0002721A
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 0000000035E0: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 0000000035E4: BE842008
	s_cbranch_execz 73                                         // 0000000035E8: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1510>
	v_bfe_u32 v57, v53, 16, 1                                  // 0000000035EC: D1C80039 02052135
	v_add3_u32 v53, v53, v57, s59                              // 0000000035F4: D1FF0035 00EE7335
	v_bfe_u32 v57, v49, 16, 1                                  // 0000000035FC: D1C80039 02052131
	v_add3_u32 v49, v49, v57, s59                              // 000000003604: D1FF0031 00EE7331
	v_bfe_u32 v57, v54, 16, 1                                  // 00000000360C: D1C80039 02052136
	v_add3_u32 v54, v54, v57, s59                              // 000000003614: D1FF0036 00EE7336
	v_bfe_u32 v57, v50, 16, 1                                  // 00000000361C: D1C80039 02052132
	v_add3_u32 v50, v50, v57, s59                              // 000000003624: D1FF0032 00EE7332
	v_bfe_u32 v57, v55, 16, 1                                  // 00000000362C: D1C80039 02052137
	v_add3_u32 v55, v55, v57, s59                              // 000000003634: D1FF0037 00EE7337
	v_bfe_u32 v57, v51, 16, 1                                  // 00000000363C: D1C80039 02052133
	v_lshrrev_b32_e32 v53, 16, v53                             // 000000003644: 206A6A90
	v_lshrrev_b32_e32 v49, 16, v49                             // 000000003648: 20626290
	v_lshrrev_b32_e32 v54, 16, v54                             // 00000000364C: 206C6C90
	v_lshrrev_b32_e32 v50, 16, v50                             // 000000003650: 20646490
	v_add3_u32 v51, v51, v57, s59                              // 000000003654: D1FF0033 00EE7333
	v_bfe_u32 v57, v56, 16, 1                                  // 00000000365C: D1C80039 02052138
	v_cndmask_b32_e64 v53, 0, v53, s[2:3]                      // 000000003664: D1000035 000A6A80
	v_cndmask_b32_e64 v49, 0, v49, s[2:3]                      // 00000000366C: D1000031 000A6280
	v_cndmask_b32_e64 v54, 0, v54, s[2:3]                      // 000000003674: D1000036 000A6C80
	v_cndmask_b32_e64 v50, 0, v50, s[2:3]                      // 00000000367C: D1000032 000A6480
	v_add3_u32 v56, v56, v57, s59                              // 000000003684: D1FF0038 00EE7338
	v_bfe_u32 v57, v52, 16, 1                                  // 00000000368C: D1C80039 02052134
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003694: 2284829F
	v_add3_u32 v52, v52, v57, s59                              // 000000003698: D1FF0034 00EE7334
	v_perm_b32 v50, v50, v54, s60                              // 0000000036A0: D1ED0032 00F26D32
	v_perm_b32 v49, v49, v53, s60                              // 0000000036A8: D1ED0031 00F26B31
	v_lshlrev_b64 v[53:54], 1, v[65:66]                        // 0000000036B0: D28F0035 00028281
	v_lshrrev_b32_e32 v55, 16, v55                             // 0000000036B8: 206E6E90
	v_lshrrev_b32_e32 v51, 16, v51                             // 0000000036BC: 20666690
	v_lshrrev_b32_e32 v56, 16, v56                             // 0000000036C0: 20707090
	v_lshrrev_b32_e32 v52, 16, v52                             // 0000000036C4: 20686890
	v_cndmask_b32_e64 v55, 0, v55, s[2:3]                      // 0000000036C8: D1000037 000A6E80
	v_cndmask_b32_e64 v51, 0, v51, s[2:3]                      // 0000000036D0: D1000033 000A6680
	v_cndmask_b32_e64 v56, 0, v56, s[2:3]                      // 0000000036D8: D1000038 000A7080
	v_cndmask_b32_e64 v52, 0, v52, s[2:3]                      // 0000000036E0: D1000034 000A6880
	v_add_co_u32_e64 v53, s[2:3], v68, v53                     // 0000000036E8: D1190235 00026B44
	v_perm_b32 v52, v52, v56, s60                              // 0000000036F0: D1ED0034 00F27134
	v_perm_b32 v51, v51, v55, s60                              // 0000000036F8: D1ED0033 00F26F33
	v_addc_co_u32_e64 v54, s[2:3], v67, v54, s[2:3]            // 000000003700: D11C0236 000A6D43
	global_store_dwordx4 v[53:54], v[49:52], off offset:256    // 000000003708: DC7C8100 007F3135
	s_or_b64 exec, exec, s[4:5]                                // 000000003710: 87FE047E
	s_nop 0                                                    // 000000003714: BF800000
	v_add3_u32 v51, s66, 16, v101                              // 000000003718: D1FF0033 05952042
	v_ashrrev_i32_e32 v49, 31, v51                             // 000000003720: 2262669F
	v_mov_b32_e32 v50, s64                                     // 000000003724: 7E640240
	v_add_co_u32_e64 v52, s[2:3], s65, v51                     // 000000003728: D1190234 00026641
	v_addc_co_u32_e64 v49, s[2:3], v49, v50, s[2:3]            // 000000003730: D11C0231 000A6531
	v_mul_lo_u32 v53, v49, s26                                 // 000000003738: D2850035 00003531
	v_mul_lo_u32 v54, v52, s67                                 // 000000003740: D2850036 00008734
	v_mad_u64_u32 v[49:50], s[2:3], v52, s26, 0                // 000000003748: D1E80231 02003534
	v_cmp_gt_i32_e64 s[2:3], s63, v51                          // 000000003750: D0C40002 0002663F
	v_cmp_gt_i32_e64 s[4:5], s25, v51                          // 000000003758: D0C40004 00026619
	v_add3_u32 v50, v50, v54, v53                              // 000000003760: D1FF0032 04D66D32
	v_lshlrev_b64 v[50:51], 1, v[49:50]                        // 000000003768: D28F0032 00026281
	v_mov_b32_e32 v49, s21                                     // 000000003770: 7E620215
	v_add_co_u32_e64 v50, s[8:9], s20, v50                     // 000000003774: D1190832 00026414
	v_addc_co_u32_e64 v49, s[8:9], v49, v51, s[8:9]            // 00000000377C: D11C0831 00226731
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000003784: 86820402
	s_and_b64 s[8:9], s[4:5], vcc                              // 000000003788: 86886A04
	s_and_saveexec_b64 s[10:11], s[8:9]                        // 00000000378C: BE8A2008
	s_cbranch_execz 73                                         // 000000003790: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x16b8>
	v_bfe_u32 v51, v45, 16, 1                                  // 000000003794: D1C80033 0205212D
	v_add3_u32 v45, v45, v51, s59                              // 00000000379C: D1FF002D 00EE672D
	v_bfe_u32 v51, v41, 16, 1                                  // 0000000037A4: D1C80033 02052129
	v_add3_u32 v41, v41, v51, s59                              // 0000000037AC: D1FF0029 00EE6729
	v_bfe_u32 v51, v46, 16, 1                                  // 0000000037B4: D1C80033 0205212E
	v_add3_u32 v46, v46, v51, s59                              // 0000000037BC: D1FF002E 00EE672E
	v_bfe_u32 v51, v42, 16, 1                                  // 0000000037C4: D1C80033 0205212A
	v_add3_u32 v42, v42, v51, s59                              // 0000000037CC: D1FF002A 00EE672A
	v_bfe_u32 v51, v47, 16, 1                                  // 0000000037D4: D1C80033 0205212F
	v_add3_u32 v47, v47, v51, s59                              // 0000000037DC: D1FF002F 00EE672F
	v_bfe_u32 v51, v43, 16, 1                                  // 0000000037E4: D1C80033 0205212B
	v_lshrrev_b32_e32 v45, 16, v45                             // 0000000037EC: 205A5A90
	v_lshrrev_b32_e32 v41, 16, v41                             // 0000000037F0: 20525290
	v_lshrrev_b32_e32 v46, 16, v46                             // 0000000037F4: 205C5C90
	v_lshrrev_b32_e32 v42, 16, v42                             // 0000000037F8: 20545490
	v_add3_u32 v43, v43, v51, s59                              // 0000000037FC: D1FF002B 00EE672B
	v_bfe_u32 v51, v48, 16, 1                                  // 000000003804: D1C80033 02052130
	v_cndmask_b32_e64 v45, 0, v45, s[2:3]                      // 00000000380C: D100002D 000A5A80
	v_cndmask_b32_e64 v41, 0, v41, s[2:3]                      // 000000003814: D1000029 000A5280
	v_cndmask_b32_e64 v46, 0, v46, s[2:3]                      // 00000000381C: D100002E 000A5C80
	v_cndmask_b32_e64 v42, 0, v42, s[2:3]                      // 000000003824: D100002A 000A5480
	v_add3_u32 v48, v48, v51, s59                              // 00000000382C: D1FF0030 00EE6730
	v_bfe_u32 v51, v44, 16, 1                                  // 000000003834: D1C80033 0205212C
	v_ashrrev_i32_e32 v66, 31, v65                             // 00000000383C: 2284829F
	v_add3_u32 v44, v44, v51, s59                              // 000000003840: D1FF002C 00EE672C
	v_perm_b32 v42, v42, v46, s60                              // 000000003848: D1ED002A 00F25D2A
	v_perm_b32 v41, v41, v45, s60                              // 000000003850: D1ED0029 00F25B29
	v_lshlrev_b64 v[45:46], 1, v[65:66]                        // 000000003858: D28F002D 00028281
	v_lshrrev_b32_e32 v47, 16, v47                             // 000000003860: 205E5E90
	v_lshrrev_b32_e32 v43, 16, v43                             // 000000003864: 20565690
	v_lshrrev_b32_e32 v48, 16, v48                             // 000000003868: 20606090
	v_lshrrev_b32_e32 v44, 16, v44                             // 00000000386C: 20585890
	v_cndmask_b32_e64 v47, 0, v47, s[2:3]                      // 000000003870: D100002F 000A5E80
	v_cndmask_b32_e64 v43, 0, v43, s[2:3]                      // 000000003878: D100002B 000A5680
	v_cndmask_b32_e64 v48, 0, v48, s[2:3]                      // 000000003880: D1000030 000A6080
	v_cndmask_b32_e64 v44, 0, v44, s[2:3]                      // 000000003888: D100002C 000A5880
	v_add_co_u32_e64 v45, s[8:9], v50, v45                     // 000000003890: D119082D 00025B32
	v_perm_b32 v44, v44, v48, s60                              // 000000003898: D1ED002C 00F2612C
	v_perm_b32 v43, v43, v47, s60                              // 0000000038A0: D1ED002B 00F25F2B
	v_addc_co_u32_e64 v46, s[8:9], v49, v46, s[8:9]            // 0000000038A8: D11C082E 00225D31
	global_store_dwordx4 v[45:46], v[41:44], off               // 0000000038B0: DC7C8000 007F292D
	s_or_b64 exec, exec, s[10:11]                              // 0000000038B8: 87FE0A7E
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 0000000038BC: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 0000000038C0: BE842008
	s_cbranch_execz 73                                         // 0000000038C4: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x17ec>
	v_bfe_u32 v41, v37, 16, 1                                  // 0000000038C8: D1C80029 02052125
	v_add3_u32 v37, v37, v41, s59                              // 0000000038D0: D1FF0025 00EE5325
	v_bfe_u32 v41, v33, 16, 1                                  // 0000000038D8: D1C80029 02052121
	v_add3_u32 v33, v33, v41, s59                              // 0000000038E0: D1FF0021 00EE5321
	v_bfe_u32 v41, v38, 16, 1                                  // 0000000038E8: D1C80029 02052126
	v_add3_u32 v38, v38, v41, s59                              // 0000000038F0: D1FF0026 00EE5326
	v_bfe_u32 v41, v34, 16, 1                                  // 0000000038F8: D1C80029 02052122
	v_add3_u32 v34, v34, v41, s59                              // 000000003900: D1FF0022 00EE5322
	v_bfe_u32 v41, v39, 16, 1                                  // 000000003908: D1C80029 02052127
	v_add3_u32 v39, v39, v41, s59                              // 000000003910: D1FF0027 00EE5327
	v_bfe_u32 v41, v35, 16, 1                                  // 000000003918: D1C80029 02052123
	v_lshrrev_b32_e32 v37, 16, v37                             // 000000003920: 204A4A90
	v_lshrrev_b32_e32 v33, 16, v33                             // 000000003924: 20424290
	v_lshrrev_b32_e32 v38, 16, v38                             // 000000003928: 204C4C90
	v_lshrrev_b32_e32 v34, 16, v34                             // 00000000392C: 20444490
	v_add3_u32 v35, v35, v41, s59                              // 000000003930: D1FF0023 00EE5323
	v_bfe_u32 v41, v40, 16, 1                                  // 000000003938: D1C80029 02052128
	v_cndmask_b32_e64 v37, 0, v37, s[2:3]                      // 000000003940: D1000025 000A4A80
	v_cndmask_b32_e64 v33, 0, v33, s[2:3]                      // 000000003948: D1000021 000A4280
	v_cndmask_b32_e64 v38, 0, v38, s[2:3]                      // 000000003950: D1000026 000A4C80
	v_cndmask_b32_e64 v34, 0, v34, s[2:3]                      // 000000003958: D1000022 000A4480
	v_add3_u32 v40, v40, v41, s59                              // 000000003960: D1FF0028 00EE5328
	v_bfe_u32 v41, v36, 16, 1                                  // 000000003968: D1C80029 02052124
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003970: 2284829F
	v_add3_u32 v36, v36, v41, s59                              // 000000003974: D1FF0024 00EE5324
	v_perm_b32 v34, v34, v38, s60                              // 00000000397C: D1ED0022 00F24D22
	v_perm_b32 v33, v33, v37, s60                              // 000000003984: D1ED0021 00F24B21
	v_lshlrev_b64 v[37:38], 1, v[65:66]                        // 00000000398C: D28F0025 00028281
	v_lshrrev_b32_e32 v39, 16, v39                             // 000000003994: 204E4E90
	v_lshrrev_b32_e32 v35, 16, v35                             // 000000003998: 20464690
	v_lshrrev_b32_e32 v40, 16, v40                             // 00000000399C: 20505090
	v_lshrrev_b32_e32 v36, 16, v36                             // 0000000039A0: 20484890
	v_cndmask_b32_e64 v39, 0, v39, s[2:3]                      // 0000000039A4: D1000027 000A4E80
	v_cndmask_b32_e64 v35, 0, v35, s[2:3]                      // 0000000039AC: D1000023 000A4680
	v_cndmask_b32_e64 v40, 0, v40, s[2:3]                      // 0000000039B4: D1000028 000A5080
	v_cndmask_b32_e64 v36, 0, v36, s[2:3]                      // 0000000039BC: D1000024 000A4880
	v_add_co_u32_e64 v37, s[2:3], v50, v37                     // 0000000039C4: D1190225 00024B32
	v_perm_b32 v36, v36, v40, s60                              // 0000000039CC: D1ED0024 00F25124
	v_perm_b32 v35, v35, v39, s60                              // 0000000039D4: D1ED0023 00F24F23
	v_addc_co_u32_e64 v38, s[2:3], v49, v38, s[2:3]            // 0000000039DC: D11C0226 000A4D31
	global_store_dwordx4 v[37:38], v[33:36], off offset:256    // 0000000039E4: DC7C8100 007F2125
	s_or_b64 exec, exec, s[4:5]                                // 0000000039EC: 87FE047E
	s_nop 0                                                    // 0000000039F0: BF800000
	v_add3_u32 v35, s66, 32, v101                              // 0000000039F4: D1FF0023 05954042
	v_ashrrev_i32_e32 v33, 31, v35                             // 0000000039FC: 2242469F
	v_mov_b32_e32 v34, s64                                     // 000000003A00: 7E440240
	v_add_co_u32_e64 v36, s[2:3], s65, v35                     // 000000003A04: D1190224 00024641
	v_addc_co_u32_e64 v33, s[2:3], v33, v34, s[2:3]            // 000000003A0C: D11C0221 000A4521
	v_mul_lo_u32 v37, v33, s26                                 // 000000003A14: D2850025 00003521
	v_mul_lo_u32 v38, v36, s67                                 // 000000003A1C: D2850026 00008724
	v_mad_u64_u32 v[33:34], s[2:3], v36, s26, 0                // 000000003A24: D1E80221 02003524
	v_cmp_gt_i32_e64 s[2:3], s63, v35                          // 000000003A2C: D0C40002 0002463F
	v_cmp_gt_i32_e64 s[4:5], s25, v35                          // 000000003A34: D0C40004 00024619
	v_add3_u32 v34, v34, v38, v37                              // 000000003A3C: D1FF0022 04964D22
	v_lshlrev_b64 v[34:35], 1, v[33:34]                        // 000000003A44: D28F0022 00024281
	v_mov_b32_e32 v33, s21                                     // 000000003A4C: 7E420215
	v_add_co_u32_e64 v34, s[8:9], s20, v34                     // 000000003A50: D1190822 00024414
	v_addc_co_u32_e64 v33, s[8:9], v33, v35, s[8:9]            // 000000003A58: D11C0821 00224721
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000003A60: 86820402
	s_and_b64 s[8:9], s[4:5], vcc                              // 000000003A64: 86886A04
	s_and_saveexec_b64 s[10:11], s[8:9]                        // 000000003A68: BE8A2008
	s_cbranch_execz 73                                         // 000000003A6C: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1994>
	v_bfe_u32 v35, v29, 16, 1                                  // 000000003A70: D1C80023 0205211D
	v_add3_u32 v29, v29, v35, s59                              // 000000003A78: D1FF001D 00EE471D
	v_bfe_u32 v35, v25, 16, 1                                  // 000000003A80: D1C80023 02052119
	v_add3_u32 v25, v25, v35, s59                              // 000000003A88: D1FF0019 00EE4719
	v_bfe_u32 v35, v30, 16, 1                                  // 000000003A90: D1C80023 0205211E
	v_add3_u32 v30, v30, v35, s59                              // 000000003A98: D1FF001E 00EE471E
	v_bfe_u32 v35, v26, 16, 1                                  // 000000003AA0: D1C80023 0205211A
	v_add3_u32 v26, v26, v35, s59                              // 000000003AA8: D1FF001A 00EE471A
	v_bfe_u32 v35, v31, 16, 1                                  // 000000003AB0: D1C80023 0205211F
	v_add3_u32 v31, v31, v35, s59                              // 000000003AB8: D1FF001F 00EE471F
	v_bfe_u32 v35, v27, 16, 1                                  // 000000003AC0: D1C80023 0205211B
	v_lshrrev_b32_e32 v29, 16, v29                             // 000000003AC8: 203A3A90
	v_lshrrev_b32_e32 v25, 16, v25                             // 000000003ACC: 20323290
	v_lshrrev_b32_e32 v30, 16, v30                             // 000000003AD0: 203C3C90
	v_lshrrev_b32_e32 v26, 16, v26                             // 000000003AD4: 20343490
	v_add3_u32 v27, v27, v35, s59                              // 000000003AD8: D1FF001B 00EE471B
	v_bfe_u32 v35, v32, 16, 1                                  // 000000003AE0: D1C80023 02052120
	v_cndmask_b32_e64 v29, 0, v29, s[2:3]                      // 000000003AE8: D100001D 000A3A80
	v_cndmask_b32_e64 v25, 0, v25, s[2:3]                      // 000000003AF0: D1000019 000A3280
	v_cndmask_b32_e64 v30, 0, v30, s[2:3]                      // 000000003AF8: D100001E 000A3C80
	v_cndmask_b32_e64 v26, 0, v26, s[2:3]                      // 000000003B00: D100001A 000A3480
	v_add3_u32 v32, v32, v35, s59                              // 000000003B08: D1FF0020 00EE4720
	v_bfe_u32 v35, v28, 16, 1                                  // 000000003B10: D1C80023 0205211C
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003B18: 2284829F
	v_add3_u32 v28, v28, v35, s59                              // 000000003B1C: D1FF001C 00EE471C
	v_perm_b32 v26, v26, v30, s60                              // 000000003B24: D1ED001A 00F23D1A
	v_perm_b32 v25, v25, v29, s60                              // 000000003B2C: D1ED0019 00F23B19
	v_lshlrev_b64 v[29:30], 1, v[65:66]                        // 000000003B34: D28F001D 00028281
	v_lshrrev_b32_e32 v31, 16, v31                             // 000000003B3C: 203E3E90
	v_lshrrev_b32_e32 v27, 16, v27                             // 000000003B40: 20363690
	v_lshrrev_b32_e32 v32, 16, v32                             // 000000003B44: 20404090
	v_lshrrev_b32_e32 v28, 16, v28                             // 000000003B48: 20383890
	v_cndmask_b32_e64 v31, 0, v31, s[2:3]                      // 000000003B4C: D100001F 000A3E80
	v_cndmask_b32_e64 v27, 0, v27, s[2:3]                      // 000000003B54: D100001B 000A3680
	v_cndmask_b32_e64 v32, 0, v32, s[2:3]                      // 000000003B5C: D1000020 000A4080
	v_cndmask_b32_e64 v28, 0, v28, s[2:3]                      // 000000003B64: D100001C 000A3880
	v_add_co_u32_e64 v29, s[8:9], v34, v29                     // 000000003B6C: D119081D 00023B22
	v_perm_b32 v28, v28, v32, s60                              // 000000003B74: D1ED001C 00F2411C
	v_perm_b32 v27, v27, v31, s60                              // 000000003B7C: D1ED001B 00F23F1B
	v_addc_co_u32_e64 v30, s[8:9], v33, v30, s[8:9]            // 000000003B84: D11C081E 00223D21
	global_store_dwordx4 v[29:30], v[25:28], off               // 000000003B8C: DC7C8000 007F191D
	s_or_b64 exec, exec, s[10:11]                              // 000000003B94: 87FE0A7E
	s_and_b64 s[8:9], s[4:5], s[0:1]                           // 000000003B98: 86880004
	s_and_saveexec_b64 s[4:5], s[8:9]                          // 000000003B9C: BE842008
	s_cbranch_execz 73                                         // 000000003BA0: BF880049 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1ac8>
	v_bfe_u32 v25, v21, 16, 1                                  // 000000003BA4: D1C80019 02052115
	v_add3_u32 v21, v21, v25, s59                              // 000000003BAC: D1FF0015 00EE3315
	v_bfe_u32 v25, v17, 16, 1                                  // 000000003BB4: D1C80019 02052111
	v_add3_u32 v17, v17, v25, s59                              // 000000003BBC: D1FF0011 00EE3311
	v_bfe_u32 v25, v22, 16, 1                                  // 000000003BC4: D1C80019 02052116
	v_add3_u32 v22, v22, v25, s59                              // 000000003BCC: D1FF0016 00EE3316
	v_bfe_u32 v25, v18, 16, 1                                  // 000000003BD4: D1C80019 02052112
	v_add3_u32 v18, v18, v25, s59                              // 000000003BDC: D1FF0012 00EE3312
	v_bfe_u32 v25, v23, 16, 1                                  // 000000003BE4: D1C80019 02052117
	v_add3_u32 v23, v23, v25, s59                              // 000000003BEC: D1FF0017 00EE3317
	v_bfe_u32 v25, v19, 16, 1                                  // 000000003BF4: D1C80019 02052113
	v_lshrrev_b32_e32 v21, 16, v21                             // 000000003BFC: 202A2A90
	v_lshrrev_b32_e32 v17, 16, v17                             // 000000003C00: 20222290
	v_lshrrev_b32_e32 v22, 16, v22                             // 000000003C04: 202C2C90
	v_lshrrev_b32_e32 v18, 16, v18                             // 000000003C08: 20242490
	v_add3_u32 v19, v19, v25, s59                              // 000000003C0C: D1FF0013 00EE3313
	v_bfe_u32 v25, v24, 16, 1                                  // 000000003C14: D1C80019 02052118
	v_cndmask_b32_e64 v21, 0, v21, s[2:3]                      // 000000003C1C: D1000015 000A2A80
	v_cndmask_b32_e64 v17, 0, v17, s[2:3]                      // 000000003C24: D1000011 000A2280
	v_cndmask_b32_e64 v22, 0, v22, s[2:3]                      // 000000003C2C: D1000016 000A2C80
	v_cndmask_b32_e64 v18, 0, v18, s[2:3]                      // 000000003C34: D1000012 000A2480
	v_add3_u32 v24, v24, v25, s59                              // 000000003C3C: D1FF0018 00EE3318
	v_bfe_u32 v25, v20, 16, 1                                  // 000000003C44: D1C80019 02052114
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003C4C: 2284829F
	v_add3_u32 v20, v20, v25, s59                              // 000000003C50: D1FF0014 00EE3314
	v_perm_b32 v18, v18, v22, s60                              // 000000003C58: D1ED0012 00F22D12
	v_perm_b32 v17, v17, v21, s60                              // 000000003C60: D1ED0011 00F22B11
	v_lshlrev_b64 v[21:22], 1, v[65:66]                        // 000000003C68: D28F0015 00028281
	v_lshrrev_b32_e32 v23, 16, v23                             // 000000003C70: 202E2E90
	v_lshrrev_b32_e32 v19, 16, v19                             // 000000003C74: 20262690
	v_lshrrev_b32_e32 v24, 16, v24                             // 000000003C78: 20303090
	v_lshrrev_b32_e32 v20, 16, v20                             // 000000003C7C: 20282890
	v_cndmask_b32_e64 v23, 0, v23, s[2:3]                      // 000000003C80: D1000017 000A2E80
	v_cndmask_b32_e64 v19, 0, v19, s[2:3]                      // 000000003C88: D1000013 000A2680
	v_cndmask_b32_e64 v24, 0, v24, s[2:3]                      // 000000003C90: D1000018 000A3080
	v_cndmask_b32_e64 v20, 0, v20, s[2:3]                      // 000000003C98: D1000014 000A2880
	v_add_co_u32_e64 v21, s[2:3], v34, v21                     // 000000003CA0: D1190215 00022B22
	v_perm_b32 v20, v20, v24, s60                              // 000000003CA8: D1ED0014 00F23114
	v_perm_b32 v19, v19, v23, s60                              // 000000003CB0: D1ED0013 00F22F13
	v_addc_co_u32_e64 v22, s[2:3], v33, v22, s[2:3]            // 000000003CB8: D11C0216 000A2D21
	global_store_dwordx4 v[21:22], v[17:20], off offset:256    // 000000003CC0: DC7C8100 007F1115
	s_or_b64 exec, exec, s[4:5]                                // 000000003CC8: 87FE047E
	s_nop 0                                                    // 000000003CCC: BF800000
	v_add3_u32 v19, s66, 48, v101                              // 000000003CD0: D1FF0013 05956042
	v_ashrrev_i32_e32 v17, 31, v19                             // 000000003CD8: 2222269F
	v_mov_b32_e32 v18, s64                                     // 000000003CDC: 7E240240
	v_add_co_u32_e64 v20, s[2:3], s65, v19                     // 000000003CE0: D1190214 00022641
	v_addc_co_u32_e64 v17, s[2:3], v17, v18, s[2:3]            // 000000003CE8: D11C0211 000A2511
	v_mul_lo_u32 v21, v17, s26                                 // 000000003CF0: D2850015 00003511
	v_mul_lo_u32 v22, v20, s67                                 // 000000003CF8: D2850016 00008714
	v_mad_u64_u32 v[17:18], s[2:3], v20, s26, 0                // 000000003D00: D1E80211 02003514
	v_cmp_gt_i32_e64 s[2:3], s63, v19                          // 000000003D08: D0C40002 0002263F
	v_cmp_gt_i32_e64 s[4:5], s25, v19                          // 000000003D10: D0C40004 00022619
	v_add3_u32 v18, v18, v22, v21                              // 000000003D18: D1FF0012 04562D12
	v_lshlrev_b64 v[18:19], 1, v[17:18]                        // 000000003D20: D28F0012 00022281
	v_mov_b32_e32 v17, s21                                     // 000000003D28: 7E220215
	v_add_co_u32_e64 v18, s[8:9], s20, v18                     // 000000003D2C: D1190812 00022414
	s_and_b64 s[2:3], s[2:3], s[4:5]                           // 000000003D34: 86820402
	v_addc_co_u32_e64 v17, s[8:9], v17, v19, s[8:9]            // 000000003D38: D11C0811 00222711
	s_and_b64 s[10:11], s[4:5], vcc                            // 000000003D40: 868A6A04
	s_and_saveexec_b64 s[8:9], s[10:11]                        // 000000003D44: BE88200A
	s_cbranch_execz 71                                         // 000000003D48: BF880047 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1c68>
	v_bfe_u32 v19, v13, 16, 1                                  // 000000003D4C: D1C80013 0205210D
	v_add3_u32 v13, v13, v19, s59                              // 000000003D54: D1FF000D 00EE270D
	v_bfe_u32 v19, v9, 16, 1                                   // 000000003D5C: D1C80013 02052109
	v_add3_u32 v9, v9, v19, s59                                // 000000003D64: D1FF0009 00EE2709
	v_bfe_u32 v19, v14, 16, 1                                  // 000000003D6C: D1C80013 0205210E
	v_add3_u32 v14, v14, v19, s59                              // 000000003D74: D1FF000E 00EE270E
	v_bfe_u32 v19, v10, 16, 1                                  // 000000003D7C: D1C80013 0205210A
	v_add3_u32 v10, v10, v19, s59                              // 000000003D84: D1FF000A 00EE270A
	v_bfe_u32 v19, v15, 16, 1                                  // 000000003D8C: D1C80013 0205210F
	v_add3_u32 v15, v15, v19, s59                              // 000000003D94: D1FF000F 00EE270F
	v_bfe_u32 v19, v11, 16, 1                                  // 000000003D9C: D1C80013 0205210B
	v_lshrrev_b32_e32 v13, 16, v13                             // 000000003DA4: 201A1A90
	v_lshrrev_b32_e32 v9, 16, v9                               // 000000003DA8: 20121290
	v_lshrrev_b32_e32 v14, 16, v14                             // 000000003DAC: 201C1C90
	v_lshrrev_b32_e32 v10, 16, v10                             // 000000003DB0: 20141490
	v_add3_u32 v11, v11, v19, s59                              // 000000003DB4: D1FF000B 00EE270B
	v_bfe_u32 v19, v16, 16, 1                                  // 000000003DBC: D1C80013 02052110
	v_cndmask_b32_e64 v13, 0, v13, s[2:3]                      // 000000003DC4: D100000D 000A1A80
	v_cndmask_b32_e64 v9, 0, v9, s[2:3]                        // 000000003DCC: D1000009 000A1280
	v_cndmask_b32_e64 v14, 0, v14, s[2:3]                      // 000000003DD4: D100000E 000A1C80
	v_cndmask_b32_e64 v10, 0, v10, s[2:3]                      // 000000003DDC: D100000A 000A1480
	v_add3_u32 v16, v16, v19, s59                              // 000000003DE4: D1FF0010 00EE2710
	v_bfe_u32 v19, v12, 16, 1                                  // 000000003DEC: D1C80013 0205210C
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003DF4: 2284829F
	v_add3_u32 v12, v12, v19, s59                              // 000000003DF8: D1FF000C 00EE270C
	v_perm_b32 v10, v10, v14, s60                              // 000000003E00: D1ED000A 00F21D0A
	v_perm_b32 v9, v9, v13, s60                                // 000000003E08: D1ED0009 00F21B09
	v_lshlrev_b64 v[13:14], 1, v[65:66]                        // 000000003E10: D28F000D 00028281
	v_lshrrev_b32_e32 v15, 16, v15                             // 000000003E18: 201E1E90
	v_lshrrev_b32_e32 v11, 16, v11                             // 000000003E1C: 20161690
	v_lshrrev_b32_e32 v16, 16, v16                             // 000000003E20: 20202090
	v_lshrrev_b32_e32 v12, 16, v12                             // 000000003E24: 20181890
	v_cndmask_b32_e64 v15, 0, v15, s[2:3]                      // 000000003E28: D100000F 000A1E80
	v_cndmask_b32_e64 v11, 0, v11, s[2:3]                      // 000000003E30: D100000B 000A1680
	v_cndmask_b32_e64 v16, 0, v16, s[2:3]                      // 000000003E38: D1000010 000A2080
	v_cndmask_b32_e64 v12, 0, v12, s[2:3]                      // 000000003E40: D100000C 000A1880
	v_add_co_u32_e32 v13, vcc, v18, v13                        // 000000003E48: 321A1B12
	v_perm_b32 v12, v12, v16, s60                              // 000000003E4C: D1ED000C 00F2210C
	v_perm_b32 v11, v11, v15, s60                              // 000000003E54: D1ED000B 00F21F0B
	v_addc_co_u32_e32 v14, vcc, v17, v14, vcc                  // 000000003E5C: 381C1D11
	global_store_dwordx4 v[13:14], v[9:12], off                // 000000003E60: DC7C8000 007F090D
	s_or_b64 exec, exec, s[8:9]                                // 000000003E68: 87FE087E
	s_and_b64 s[4:5], s[4:5], s[0:1]                           // 000000003E6C: 86840004
	s_and_saveexec_b64 s[0:1], s[4:5]                          // 000000003E70: BE802004
	s_cbranch_execz 63818                                      // 000000003E74: BF88F94A <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1a0>
	v_bfe_u32 v9, v5, 16, 1                                    // 000000003E78: D1C80009 02052105
	v_add3_u32 v5, v5, v9, s59                                 // 000000003E80: D1FF0005 00EE1305
	v_bfe_u32 v9, v1, 16, 1                                    // 000000003E88: D1C80009 02052101
	v_add3_u32 v1, v1, v9, s59                                 // 000000003E90: D1FF0001 00EE1301
	v_bfe_u32 v9, v6, 16, 1                                    // 000000003E98: D1C80009 02052106
	v_add3_u32 v6, v6, v9, s59                                 // 000000003EA0: D1FF0006 00EE1306
	v_bfe_u32 v9, v2, 16, 1                                    // 000000003EA8: D1C80009 02052102
	v_add3_u32 v2, v2, v9, s59                                 // 000000003EB0: D1FF0002 00EE1302
	v_bfe_u32 v9, v7, 16, 1                                    // 000000003EB8: D1C80009 02052107
	v_add3_u32 v7, v7, v9, s59                                 // 000000003EC0: D1FF0007 00EE1307
	v_bfe_u32 v9, v3, 16, 1                                    // 000000003EC8: D1C80009 02052103
	v_lshrrev_b32_e32 v5, 16, v5                               // 000000003ED0: 200A0A90
	v_lshrrev_b32_e32 v1, 16, v1                               // 000000003ED4: 20020290
	v_lshrrev_b32_e32 v6, 16, v6                               // 000000003ED8: 200C0C90
	v_lshrrev_b32_e32 v2, 16, v2                               // 000000003EDC: 20040490
	v_add3_u32 v3, v3, v9, s59                                 // 000000003EE0: D1FF0003 00EE1303
	v_bfe_u32 v9, v8, 16, 1                                    // 000000003EE8: D1C80009 02052108
	v_cndmask_b32_e64 v5, 0, v5, s[2:3]                        // 000000003EF0: D1000005 000A0A80
	v_cndmask_b32_e64 v1, 0, v1, s[2:3]                        // 000000003EF8: D1000001 000A0280
	v_cndmask_b32_e64 v6, 0, v6, s[2:3]                        // 000000003F00: D1000006 000A0C80
	v_cndmask_b32_e64 v2, 0, v2, s[2:3]                        // 000000003F08: D1000002 000A0480
	v_add3_u32 v8, v8, v9, s59                                 // 000000003F10: D1FF0008 00EE1308
	v_bfe_u32 v9, v4, 16, 1                                    // 000000003F18: D1C80009 02052104
	v_ashrrev_i32_e32 v66, 31, v65                             // 000000003F20: 2284829F
	v_add3_u32 v4, v4, v9, s59                                 // 000000003F24: D1FF0004 00EE1304
	v_perm_b32 v2, v2, v6, s60                                 // 000000003F2C: D1ED0002 00F20D02
	v_perm_b32 v1, v1, v5, s60                                 // 000000003F34: D1ED0001 00F20B01
	v_lshlrev_b64 v[5:6], 1, v[65:66]                          // 000000003F3C: D28F0005 00028281
	v_lshrrev_b32_e32 v7, 16, v7                               // 000000003F44: 200E0E90
	v_lshrrev_b32_e32 v3, 16, v3                               // 000000003F48: 20060690
	v_lshrrev_b32_e32 v8, 16, v8                               // 000000003F4C: 20101090
	v_lshrrev_b32_e32 v4, 16, v4                               // 000000003F50: 20080890
	v_cndmask_b32_e64 v7, 0, v7, s[2:3]                        // 000000003F54: D1000007 000A0E80
	v_cndmask_b32_e64 v3, 0, v3, s[2:3]                        // 000000003F5C: D1000003 000A0680
	v_cndmask_b32_e64 v8, 0, v8, s[2:3]                        // 000000003F64: D1000008 000A1080
	v_cndmask_b32_e64 v4, 0, v4, s[2:3]                        // 000000003F6C: D1000004 000A0880
	v_add_co_u32_e32 v5, vcc, v18, v5                          // 000000003F74: 320A0B12
	v_perm_b32 v4, v4, v8, s60                                 // 000000003F78: D1ED0004 00F21104
	v_perm_b32 v3, v3, v7, s60                                 // 000000003F80: D1ED0003 00F20F03
	v_addc_co_u32_e32 v6, vcc, v17, v6, vcc                    // 000000003F88: 380C0D11
	global_store_dwordx4 v[5:6], v[1:4], off offset:256        // 000000003F8C: DC7C8100 007F0105
	s_branch 63746                                             // 000000003F94: BF82F902 <_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii+0x1a0>
	s_endpgm                                                   // 000000003F98: BF810000
