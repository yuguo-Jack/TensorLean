
hip.co:	file format elf64-amdgpu

Disassembly of section .text:

0000000000001a00 <_Z6streamILb1EEvPKjPj>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000001A00: C00A0002 00000000
	s_lshl_b32 s4, s6, 16                                      // 000000001A08: 8E049006
	s_mov_b32 s5, 0                                            // 000000001A0C: BE850080
	s_lshl_b64 s[16:17], s[4:5], 2                             // 000000001A10: 8E908204
	v_and_b32_e32 v1, 0xc0, v0                                 // 000000001A14: 260200FF 000000C0
	s_waitcnt lgkmcnt(0)                                       // 000000001A1C: BF8CC07F
	s_add_u32 s4, s0, s16                                      // 000000001A20: 80041000
	v_lshlrev_b32_e32 v2, 4, v1                                // 000000001A24: 24040284
	v_lshlrev_b32_e32 v1, 3, v1                                // 000000001A28: 24020283
	s_addc_u32 s0, s1, s17                                     // 000000001A2C: 82001101
	v_readfirstlane_b32 s8, v2                                 // 000000001A30: 7E100502
	v_readfirstlane_b32 s1, v1                                 // 000000001A34: 7E020501
	v_add_u32_e32 v2, 13, v0                                   // 000000001A38: 6804008D
	s_or_b32 s5, s0, 0x41000000                                // 000000001A3C: 8705FF00 41000000
	s_movk_i32 s0, 0xc0                                        // 000000001A44: B00000C0
	s_add_i32 s10, s1, 0x2000                                  // 000000001A48: 810AFF01 00002000
	v_add_u32_e32 v1, 64, v0                                   // 000000001A50: 680200C0
	v_and_b32_e32 v2, 63, v2                                   // 000000001A54: 260404BF
	s_add_i32 s12, s8, 0x1000                                  // 000000001A58: 810CFF08 00001000
	s_add_i32 s13, s1, 0x2800                                  // 000000001A60: 810DFF01 00002800
	s_add_i32 s14, s1, 0x3000                                  // 000000001A68: 810EFF01 00003000
	s_add_i32 s15, s1, 0x3800                                  // 000000001A70: 810FFF01 00003800
	v_and_or_b32 v2, v1, s0, v2                                // 000000001A78: D2010002 04080101
	s_add_u32 s0, s2, s16                                      // 000000001A80: 80001002
	v_lshlrev_b32_e32 v3, 4, v0                                // 000000001A84: 24060084
	s_addc_u32 s1, s3, s17                                     // 000000001A88: 82011103
	v_mul_u32_u24_e32 v6, 17, v0                               // 000000001A8C: 100C0091
	v_mov_b32_e32 v4, s1                                       // 000000001A90: 7E080201
	v_add_co_u32_e32 v3, vcc, s0, v3                           // 000000001A94: 32060600
	v_addc_co_u32_e32 v4, vcc, 0, v4, vcc                      // 000000001A98: 38080880
	v_lshlrev_b32_e32 v0, 3, v0                                // 000000001A9C: 24000083
	v_add_u16_e32 v6, 29, v6                                   // 000000001AA0: 4C0C0C9D
	v_mov_b32_e32 v5, s1                                       // 000000001AA4: 7E0A0201
	v_add_co_u32_e32 v0, vcc, s0, v0                           // 000000001AA8: 32000000
	v_and_b32_e32 v7, 0xff, v6                                 // 000000001AAC: 260E0CFF 000000FF
	s_mov_b32 s7, 0x20000                                      // 000000001AB4: BE8700FF 00020000
	s_mov_b32 s6, 0x40010                                      // 000000001ABC: BE8600FF 00040010
	s_movk_i32 s9, 0x2000                                      // 000000001AC4: B0092000
	s_movk_i32 s11, 0x1000                                     // 000000001AC8: B00B1000
	v_lshlrev_b32_e32 v1, 4, v2                                // 000000001ACC: 24020484
	v_lshlrev_b32_e32 v2, 3, v2                                // 000000001AD0: 24040483
	v_addc_co_u32_e32 v5, vcc, 0, v5, vcc                      // 000000001AD4: 380A0A80
	v_lshlrev_b32_e32 v6, 4, v7                                // 000000001AD8: 240C0E84
	v_lshlrev_b32_e32 v7, 3, v7                                // 000000001ADC: 240E0E83
	s_mov_b64 s[2:3], 0                                        // 000000001AE0: BE820180
	v_add_u32_e32 v24, s2, v6                                  // 000000001AE4: 68300C02
	v_add_u32_e32 v8, s2, v7                                   // 000000001AE8: 68100E02
	v_add_u32_e32 v25, 0x2000, v8                              // 000000001AEC: 683210FF 00002000
	v_add_u32_e32 v26, 0x1000, v24                             // 000000001AF4: 683430FF 00001000
	v_add_u32_e32 v27, 0x2800, v8                              // 000000001AFC: 683610FF 00002800
	v_add_u32_e32 v28, 0x3000, v8                              // 000000001B04: 683810FF 00003000
	v_add_u32_e32 v29, 0x3800, v8                              // 000000001B0C: 683A10FF 00003800
	s_waitcnt vmcnt(0)                                         // 000000001B14: BF8C0F70
	s_waitcnt lgkmcnt(0)                                       // 000000001B18: BF8CC07F
	s_mov_b32 m0, s8                                           // 000000001B1C: BEFC0008
	buffer_load_dwordx4 v24, s[4:7], 0 offen lds               // 000000001B20: E05D1000 80010018
	s_mov_b32 m0, s12                                          // 000000001B28: BEFC000C
	buffer_load_dwordx4 v26, s[4:7], 0 offen lds               // 000000001B2C: E05D1000 8001001A
	s_mov_b32 m0, s10                                          // 000000001B34: BEFC000A
	buffer_load_dwordx2 v25, s[4:7], 0 offen lds               // 000000001B38: E0551000 80010019
	s_mov_b32 m0, s13                                          // 000000001B40: BEFC000D
	buffer_load_dwordx2 v27, s[4:7], 0 offen lds               // 000000001B44: E0551000 8001001B
	s_mov_b32 m0, s14                                          // 000000001B4C: BEFC000E
	buffer_load_dwordx2 v28, s[4:7], 0 offen lds               // 000000001B50: E0551000 8001001C
	s_mov_b32 m0, s15                                          // 000000001B58: BEFC000F
	buffer_load_dwordx2 v29, s[4:7], 0 offen lds               // 000000001B5C: E0551000 8001001D
	s_mov_b32 m0, -1                                           // 000000001B64: BEFC00C1
	s_waitcnt vmcnt(0)                                         // 000000001B68: BF8C0F70
	s_barrier                                                  // 000000001B6C: BF8A0000
	ds_read_b128 v[8:11], v1                                   // 000000001B70: D9FE0000 08000001
	s_waitcnt lgkmcnt(0)                                       // 000000001B78: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001B7C: BF8C0F70
	s_barrier                                                  // 000000001B80: BF8A0000
	ds_read_b128 v[12:15], v1 offset:4096                      // 000000001B84: D9FE1000 0C000001
	s_waitcnt lgkmcnt(0)                                       // 000000001B8C: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001B90: BF8C0F70
	s_barrier                                                  // 000000001B94: BF8A0000
	ds_read_b64 v[16:17], v2 offset:8192                       // 000000001B98: D8EC2000 10000002
	s_waitcnt lgkmcnt(0)                                       // 000000001BA0: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001BA4: BF8C0F70
	s_barrier                                                  // 000000001BA8: BF8A0000
	ds_read_b64 v[18:19], v2 offset:10240                      // 000000001BAC: D8EC2800 12000002
	s_waitcnt lgkmcnt(0)                                       // 000000001BB4: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001BB8: BF8C0F70
	s_barrier                                                  // 000000001BBC: BF8A0000
	ds_read_b64 v[20:21], v2 offset:12288                      // 000000001BC0: D8EC3000 14000002
	s_waitcnt lgkmcnt(0)                                       // 000000001BC8: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001BCC: BF8C0F70
	s_barrier                                                  // 000000001BD0: BF8A0000
	ds_read_b64 v[22:23], v2 offset:14336                      // 000000001BD4: D8EC3800 16000002
	s_waitcnt lgkmcnt(0)                                       // 000000001BDC: BF8CC07F
	s_barrier                                                  // 000000001BE0: BF8A0000
	v_mov_b32_e32 v26, s3                                      // 000000001BE4: 7E340203
	v_add_co_u32_e32 v24, vcc, s2, v3                          // 000000001BE8: 32300602
	v_addc_co_u32_e32 v25, vcc, v4, v26, vcc                   // 000000001BEC: 38323504
	global_store_dwordx4 v[24:25], v[8:11], off                // 000000001BF0: DC7C8000 007F0818
	v_add_co_u32_e64 v27, s[0:1], s2, v0                       // 000000001BF8: D119001B 00020002
	s_nop 0                                                    // 000000001C00: BF800000
	v_add_co_u32_e32 v8, vcc, s11, v24                         // 000000001C04: 3210300B
	v_addc_co_u32_e32 v9, vcc, 0, v25, vcc                     // 000000001C08: 38123280
	v_addc_co_u32_e64 v24, s[0:1], v5, v26, s[0:1]             // 000000001C0C: D11C0018 00023505
	v_add_co_u32_e32 v10, vcc, s9, v27                         // 000000001C14: 32143609
	s_add_u32 s2, s2, 0x4000                                   // 000000001C18: 8002FF02 00004000
	v_addc_co_u32_e32 v11, vcc, 0, v24, vcc                    // 000000001C20: 38163080
	s_addc_u32 s3, s3, 0                                       // 000000001C24: 82038003
	global_store_dwordx4 v[8:9], v[12:15], off                 // 000000001C28: DC7C8000 007F0C08
	v_add_co_u32_e32 v8, vcc, 0x3000, v27                      // 000000001C30: 321036FF 00003000
	s_cmp_eq_u32 s2, 0x40000                                   // 000000001C38: BF06FF02 00040000
	v_addc_co_u32_e32 v9, vcc, 0, v24, vcc                     // 000000001C40: 38123080
	global_store_dwordx2 v[10:11], v[16:17], off               // 000000001C44: DC748000 007F100A
	global_store_dwordx2 v[10:11], v[18:19], off offset:2048   // 000000001C4C: DC748800 007F120A
	global_store_dwordx2 v[8:9], v[20:21], off                 // 000000001C54: DC748000 007F1408
	global_store_dwordx2 v[8:9], v[22:23], off offset:2048     // 000000001C5C: DC748800 007F1608
	s_cbranch_scc0 65439                                       // 000000001C64: BF84FF9F <_Z6streamILb1EEvPKjPj+0xe4>
	s_endpgm                                                   // 000000001C68: BF810000
		...

0000000000001d00 <_Z6streamILb0EEvPKjPj>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000001D00: C00A0002 00000000
	s_lshl_b32 s4, s6, 16                                      // 000000001D08: 8E049006
	s_mov_b32 s5, 0                                            // 000000001D0C: BE850080
	s_lshl_b64 s[16:17], s[4:5], 2                             // 000000001D10: 8E908204
	v_and_b32_e32 v1, 0xc0, v0                                 // 000000001D14: 260200FF 000000C0
	s_waitcnt lgkmcnt(0)                                       // 000000001D1C: BF8CC07F
	s_add_u32 s4, s0, s16                                      // 000000001D20: 80041000
	v_lshlrev_b32_e32 v2, 4, v1                                // 000000001D24: 24040284
	v_lshlrev_b32_e32 v1, 3, v1                                // 000000001D28: 24020283
	s_addc_u32 s0, s1, s17                                     // 000000001D2C: 82001101
	v_readfirstlane_b32 s8, v2                                 // 000000001D30: 7E100502
	v_readfirstlane_b32 s1, v1                                 // 000000001D34: 7E020501
	v_add_u32_e32 v2, 13, v0                                   // 000000001D38: 6804008D
	s_or_b32 s5, s0, 0x41000000                                // 000000001D3C: 8705FF00 41000000
	s_movk_i32 s0, 0xc0                                        // 000000001D44: B00000C0
	s_add_i32 s10, s1, 0x2000                                  // 000000001D48: 810AFF01 00002000
	v_add_u32_e32 v1, 64, v0                                   // 000000001D50: 680200C0
	v_and_b32_e32 v2, 63, v2                                   // 000000001D54: 260404BF
	s_add_i32 s12, s8, 0x1000                                  // 000000001D58: 810CFF08 00001000
	s_add_i32 s13, s1, 0x2800                                  // 000000001D60: 810DFF01 00002800
	s_add_i32 s14, s1, 0x3000                                  // 000000001D68: 810EFF01 00003000
	s_add_i32 s15, s1, 0x3800                                  // 000000001D70: 810FFF01 00003800
	v_and_or_b32 v2, v1, s0, v2                                // 000000001D78: D2010002 04080101
	s_add_u32 s0, s2, s16                                      // 000000001D80: 80001002
	v_lshlrev_b32_e32 v3, 4, v0                                // 000000001D84: 24060084
	s_addc_u32 s1, s3, s17                                     // 000000001D88: 82011103
	v_mul_u32_u24_e32 v6, 17, v0                               // 000000001D8C: 100C0091
	v_mov_b32_e32 v4, s1                                       // 000000001D90: 7E080201
	v_add_co_u32_e32 v3, vcc, s0, v3                           // 000000001D94: 32060600
	v_addc_co_u32_e32 v4, vcc, 0, v4, vcc                      // 000000001D98: 38080880
	v_lshlrev_b32_e32 v0, 3, v0                                // 000000001D9C: 24000083
	v_add_u16_e32 v6, 29, v6                                   // 000000001DA0: 4C0C0C9D
	v_mov_b32_e32 v5, s1                                       // 000000001DA4: 7E0A0201
	v_add_co_u32_e32 v0, vcc, s0, v0                           // 000000001DA8: 32000000
	v_and_b32_e32 v7, 0xff, v6                                 // 000000001DAC: 260E0CFF 000000FF
	s_mov_b32 s7, 0x20000                                      // 000000001DB4: BE8700FF 00020000
	s_mov_b32 s6, 0x40010                                      // 000000001DBC: BE8600FF 00040010
	s_movk_i32 s9, 0x2000                                      // 000000001DC4: B0092000
	s_movk_i32 s11, 0x1000                                     // 000000001DC8: B00B1000
	v_lshlrev_b32_e32 v1, 4, v2                                // 000000001DCC: 24020484
	v_lshlrev_b32_e32 v2, 3, v2                                // 000000001DD0: 24040483
	v_addc_co_u32_e32 v5, vcc, 0, v5, vcc                      // 000000001DD4: 380A0A80
	v_lshlrev_b32_e32 v6, 4, v7                                // 000000001DD8: 240C0E84
	v_lshlrev_b32_e32 v7, 3, v7                                // 000000001DDC: 240E0E83
	s_mov_b64 s[2:3], 0                                        // 000000001DE0: BE820180
	v_add_u32_e32 v24, s2, v6                                  // 000000001DE4: 68300C02
	v_add_u32_e32 v8, s2, v7                                   // 000000001DE8: 68100E02
	v_add_u32_e32 v25, 0x2000, v8                              // 000000001DEC: 683210FF 00002000
	v_add_u32_e32 v26, 0x1000, v24                             // 000000001DF4: 683430FF 00001000
	v_add_u32_e32 v27, 0x2800, v8                              // 000000001DFC: 683610FF 00002800
	v_add_u32_e32 v28, 0x3000, v8                              // 000000001E04: 683810FF 00003000
	v_add_u32_e32 v29, 0x3800, v8                              // 000000001E0C: 683A10FF 00003800
	s_waitcnt vmcnt(0)                                         // 000000001E14: BF8C0F70
	s_waitcnt lgkmcnt(0)                                       // 000000001E18: BF8CC07F
	s_mov_b32 m0, s8                                           // 000000001E1C: BEFC0008
	buffer_load_dwordx4 v24, s[4:7], 0 offen lds               // 000000001E20: E05D1000 80010018
	s_mov_b32 m0, s12                                          // 000000001E28: BEFC000C
	buffer_load_dwordx4 v26, s[4:7], 0 offen lds               // 000000001E2C: E05D1000 8001001A
	s_mov_b32 m0, s10                                          // 000000001E34: BEFC000A
	buffer_load_dwordx2 v25, s[4:7], 0 offen lds               // 000000001E38: E0551000 80010019
	s_mov_b32 m0, s13                                          // 000000001E40: BEFC000D
	buffer_load_dwordx2 v27, s[4:7], 0 offen lds               // 000000001E44: E0551000 8001001B
	s_mov_b32 m0, s14                                          // 000000001E4C: BEFC000E
	buffer_load_dwordx2 v28, s[4:7], 0 offen lds               // 000000001E50: E0551000 8001001C
	s_mov_b32 m0, s15                                          // 000000001E58: BEFC000F
	buffer_load_dwordx2 v29, s[4:7], 0 offen lds               // 000000001E5C: E0551000 8001001D
	s_mov_b32 m0, -1                                           // 000000001E64: BEFC00C1
	s_waitcnt vmcnt(5)                                         // 000000001E68: BF8C0F75
	s_barrier                                                  // 000000001E6C: BF8A0000
	ds_read_b128 v[8:11], v1                                   // 000000001E70: D9FE0000 08000001
	s_waitcnt lgkmcnt(0)                                       // 000000001E78: BF8CC07F
	s_waitcnt vmcnt(4)                                         // 000000001E7C: BF8C0F74
	s_barrier                                                  // 000000001E80: BF8A0000
	ds_read_b128 v[12:15], v1 offset:4096                      // 000000001E84: D9FE1000 0C000001
	s_waitcnt lgkmcnt(0)                                       // 000000001E8C: BF8CC07F
	s_waitcnt vmcnt(3)                                         // 000000001E90: BF8C0F73
	s_barrier                                                  // 000000001E94: BF8A0000
	ds_read_b64 v[16:17], v2 offset:8192                       // 000000001E98: D8EC2000 10000002
	s_waitcnt lgkmcnt(0)                                       // 000000001EA0: BF8CC07F
	s_waitcnt vmcnt(2)                                         // 000000001EA4: BF8C0F72
	s_barrier                                                  // 000000001EA8: BF8A0000
	ds_read_b64 v[18:19], v2 offset:10240                      // 000000001EAC: D8EC2800 12000002
	s_waitcnt lgkmcnt(0)                                       // 000000001EB4: BF8CC07F
	s_waitcnt vmcnt(1)                                         // 000000001EB8: BF8C0F71
	s_barrier                                                  // 000000001EBC: BF8A0000
	ds_read_b64 v[20:21], v2 offset:12288                      // 000000001EC0: D8EC3000 14000002
	s_waitcnt lgkmcnt(0)                                       // 000000001EC8: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 000000001ECC: BF8C0F70
	s_barrier                                                  // 000000001ED0: BF8A0000
	ds_read_b64 v[22:23], v2 offset:14336                      // 000000001ED4: D8EC3800 16000002
	s_waitcnt lgkmcnt(0)                                       // 000000001EDC: BF8CC07F
	s_barrier                                                  // 000000001EE0: BF8A0000
	v_mov_b32_e32 v26, s3                                      // 000000001EE4: 7E340203
	v_add_co_u32_e32 v24, vcc, s2, v3                          // 000000001EE8: 32300602
	v_addc_co_u32_e32 v25, vcc, v4, v26, vcc                   // 000000001EEC: 38323504
	global_store_dwordx4 v[24:25], v[8:11], off                // 000000001EF0: DC7C8000 007F0818
	v_add_co_u32_e64 v27, s[0:1], s2, v0                       // 000000001EF8: D119001B 00020002
	s_nop 0                                                    // 000000001F00: BF800000
	v_add_co_u32_e32 v8, vcc, s11, v24                         // 000000001F04: 3210300B
	v_addc_co_u32_e32 v9, vcc, 0, v25, vcc                     // 000000001F08: 38123280
	v_addc_co_u32_e64 v24, s[0:1], v5, v26, s[0:1]             // 000000001F0C: D11C0018 00023505
	v_add_co_u32_e32 v10, vcc, s9, v27                         // 000000001F14: 32143609
	s_add_u32 s2, s2, 0x4000                                   // 000000001F18: 8002FF02 00004000
	v_addc_co_u32_e32 v11, vcc, 0, v24, vcc                    // 000000001F20: 38163080
	s_addc_u32 s3, s3, 0                                       // 000000001F24: 82038003
	global_store_dwordx4 v[8:9], v[12:15], off                 // 000000001F28: DC7C8000 007F0C08
	v_add_co_u32_e32 v8, vcc, 0x3000, v27                      // 000000001F30: 321036FF 00003000
	s_cmp_eq_u32 s2, 0x40000                                   // 000000001F38: BF06FF02 00040000
	v_addc_co_u32_e32 v9, vcc, 0, v24, vcc                     // 000000001F40: 38123080
	global_store_dwordx2 v[10:11], v[16:17], off               // 000000001F44: DC748000 007F100A
	global_store_dwordx2 v[10:11], v[18:19], off offset:2048   // 000000001F4C: DC748800 007F120A
	global_store_dwordx2 v[8:9], v[20:21], off                 // 000000001F54: DC748000 007F1408
	global_store_dwordx2 v[8:9], v[22:23], off offset:2048     // 000000001F5C: DC748800 007F1608
	s_cbranch_scc0 65439                                       // 000000001F64: BF84FF9F <_Z6streamILb0EEvPKjPj+0xe4>
	s_endpgm                                                   // 000000001F68: BF810000
