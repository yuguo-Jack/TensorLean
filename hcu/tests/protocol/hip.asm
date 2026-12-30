
hip.co:	file format elf64-amdgpu

Disassembly of section .text:

0000000000002800 <_Z7publishILb0ELb1EEvPKjPDv4_j>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000002800: C00A0002 00000000
	v_add_u32_e32 v2, 13, v0                                   // 000000002808: 6804008D
	v_add_u32_e32 v1, 64, v0                                   // 00000000280C: 680200C0
	v_and_b32_e32 v2, 63, v2                                   // 000000002810: 260404BF
	s_movk_i32 s4, 0xc0                                        // 000000002814: B00400C0
	v_and_or_b32 v1, v1, s4, v2                                // 000000002818: D2010001 04080901
	s_lshl_b32 s4, s6, 15                                      // 000000002820: 8E048F06
	s_mov_b32 s5, 0                                            // 000000002824: BE850080
	s_movk_i32 s7, 0x110                                       // 000000002828: B0070110
	v_mov_b32_e32 v2, 0x1d0                                    // 00000000282C: 7E0402FF 000001D0
	v_mad_u32_u24 v2, v0, s7, v2                               // 000000002834: D1C30002 04080F00
	v_lshlrev_b32_e32 v4, 4, v0                                // 00000000283C: 24080084
	v_lshl_or_b32 v0, s6, 13, v0                               // 000000002840: D2000000 04011A06
	s_lshl_b64 s[6:7], s[4:5], 2                               // 000000002848: 8E868204
	s_waitcnt lgkmcnt(0)                                       // 00000000284C: BF8CC07F
	s_add_u32 s0, s0, s6                                       // 000000002850: 80000600
	v_lshlrev_b32_e32 v5, 4, v1                                // 000000002854: 240A0284
	v_and_b32_e32 v1, 0xff0, v2                                // 000000002858: 260204FF 00000FF0
	s_addc_u32 s1, s1, s7                                      // 000000002860: 82010701
	v_mov_b32_e32 v3, s1                                       // 000000002864: 7E060201
	v_add_co_u32_e32 v2, vcc, s0, v1                           // 000000002868: 32040200
	v_addc_co_u32_e32 v3, vcc, 0, v3, vcc                      // 00000000286C: 38060680
	v_mov_b32_e32 v1, 0                                        // 000000002870: 7E020280
	s_mov_b32 s0, s5                                           // 000000002874: BE800005
	global_load_dwordx4 v[6:9], v[2:3], off                    // 000000002878: DC5C8000 067F0002
	s_and_b32 s1, s5, 0x4000                                   // 000000002880: 8601FF05 00004000
	s_and_b32 s4, s0, 0x3000                                   // 000000002888: 8604FF00 00003000
	s_or_b32 s1, s4, s1                                        // 000000002890: 87010104
	v_or_b32_e32 v10, s1, v4                                   // 000000002894: 28140801
	v_or_b32_e32 v11, s1, v5                                   // 000000002898: 28160A01
	s_waitcnt vmcnt(0)                                         // 00000000289C: BF8C0F70
	s_waitcnt vmcnt(0)                                         // 0000000028A0: BF8C0F70
	ds_write_b128 v10, v[6:9]                                  // 0000000028A4: D9BE0000 0000060A
	s_waitcnt lgkmcnt(0)                                       // 0000000028AC: BF8CC07F
	s_waitcnt vmcnt(0)                                         // 0000000028B0: BF8C0F70
	s_barrier                                                  // 0000000028B4: BF8A0000
	ds_read_b128 v[6:9], v11                                   // 0000000028B8: D9FE0000 0600000B
	s_waitcnt lgkmcnt(0)                                       // 0000000028C0: BF8CC07F
	s_barrier                                                  // 0000000028C4: BF8A0000
	v_lshlrev_b64 v[10:11], 4, v[0:1]                          // 0000000028C8: D28F000A 00020084
	v_add_co_u32_e32 v2, vcc, 0x1000, v2                       // 0000000028D0: 320404FF 00001000
	v_addc_co_u32_e32 v3, vcc, 0, v3, vcc                      // 0000000028D8: 38060680
	v_mov_b32_e32 v12, s3                                      // 0000000028DC: 7E180203
	s_addk_i32 s0, 0x800                                       // 0000000028E0: B7000800
	s_addk_i32 s5, 0x4000                                      // 0000000028E4: B7054000
	v_add_co_u32_e32 v10, vcc, s2, v10                         // 0000000028E8: 32141402
	v_add_u32_e32 v0, 0x100, v0                                // 0000000028EC: 680000FF 00000100
	s_cmp_eq_u32 s0, 0x10000                                   // 0000000028F4: BF06FF00 00010000
	v_addc_co_u32_e32 v11, vcc, v12, v11, vcc                  // 0000000028FC: 3816170C
	global_store_dwordx4 v[10:11], v[6:9], off                 // 000000002900: DC7C8000 007F060A
	s_cbranch_scc0 65499                                       // 000000002908: BF84FFDB <_Z7publishILb0ELb1EEvPKjPDv4_j+0x78>
	s_endpgm                                                   // 00000000290C: BF810000
		...

0000000000002a00 <_Z7publishILb0ELb0EEvPKjPDv4_j>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000002A00: C00A0002 00000000
	v_add_u32_e32 v2, 13, v0                                   // 000000002A08: 6804008D
	v_add_u32_e32 v1, 64, v0                                   // 000000002A0C: 680200C0
	v_and_b32_e32 v2, 63, v2                                   // 000000002A10: 260404BF
	s_movk_i32 s4, 0xc0                                        // 000000002A14: B00400C0
	v_and_or_b32 v1, v1, s4, v2                                // 000000002A18: D2010001 04080901
	s_lshl_b32 s4, s6, 15                                      // 000000002A20: 8E048F06
	s_mov_b32 s5, 0                                            // 000000002A24: BE850080
	s_movk_i32 s7, 0x110                                       // 000000002A28: B0070110
	v_mov_b32_e32 v2, 0x1d0                                    // 000000002A2C: 7E0402FF 000001D0
	v_mad_u32_u24 v2, v0, s7, v2                               // 000000002A34: D1C30002 04080F00
	v_lshlrev_b32_e32 v4, 4, v0                                // 000000002A3C: 24080084
	v_lshl_or_b32 v0, s6, 13, v0                               // 000000002A40: D2000000 04011A06
	s_lshl_b64 s[6:7], s[4:5], 2                               // 000000002A48: 8E868204
	s_waitcnt lgkmcnt(0)                                       // 000000002A4C: BF8CC07F
	s_add_u32 s0, s0, s6                                       // 000000002A50: 80000600
	v_lshlrev_b32_e32 v5, 4, v1                                // 000000002A54: 240A0284
	v_and_b32_e32 v1, 0xff0, v2                                // 000000002A58: 260204FF 00000FF0
	s_addc_u32 s1, s1, s7                                      // 000000002A60: 82010701
	v_mov_b32_e32 v3, s1                                       // 000000002A64: 7E060201
	v_add_co_u32_e32 v2, vcc, s0, v1                           // 000000002A68: 32040200
	v_addc_co_u32_e32 v3, vcc, 0, v3, vcc                      // 000000002A6C: 38060680
	v_mov_b32_e32 v1, 0                                        // 000000002A70: 7E020280
	s_mov_b32 s0, s5                                           // 000000002A74: BE800005
	global_load_dwordx4 v[6:9], v[2:3], off                    // 000000002A78: DC5C8000 067F0002
	s_and_b32 s1, s5, 0x4000                                   // 000000002A80: 8601FF05 00004000
	s_and_b32 s4, s0, 0x3000                                   // 000000002A88: 8604FF00 00003000
	s_or_b32 s1, s4, s1                                        // 000000002A90: 87010104
	v_or_b32_e32 v10, s1, v4                                   // 000000002A94: 28140801
	v_or_b32_e32 v11, s1, v5                                   // 000000002A98: 28160A01
	s_waitcnt vmcnt(0)                                         // 000000002A9C: BF8C0F70
	s_waitcnt vmcnt(0)                                         // 000000002AA0: BF8C0F70
	ds_write_b128 v10, v[6:9]                                  // 000000002AA4: D9BE0000 0000060A
	s_waitcnt vmcnt(0)                                         // 000000002AAC: BF8C0F70
	s_barrier                                                  // 000000002AB0: BF8A0000
	ds_read_b128 v[6:9], v11                                   // 000000002AB4: D9FE0000 0600000B
	s_waitcnt lgkmcnt(0)                                       // 000000002ABC: BF8CC07F
	s_barrier                                                  // 000000002AC0: BF8A0000
	v_lshlrev_b64 v[10:11], 4, v[0:1]                          // 000000002AC4: D28F000A 00020084
	v_add_co_u32_e32 v2, vcc, 0x1000, v2                       // 000000002ACC: 320404FF 00001000
	v_addc_co_u32_e32 v3, vcc, 0, v3, vcc                      // 000000002AD4: 38060680
	v_mov_b32_e32 v12, s3                                      // 000000002AD8: 7E180203
	s_addk_i32 s0, 0x800                                       // 000000002ADC: B7000800
	s_addk_i32 s5, 0x4000                                      // 000000002AE0: B7054000
	v_add_co_u32_e32 v10, vcc, s2, v10                         // 000000002AE4: 32141402
	v_add_u32_e32 v0, 0x100, v0                                // 000000002AE8: 680000FF 00000100
	s_cmp_eq_u32 s0, 0x10000                                   // 000000002AF0: BF06FF00 00010000
	v_addc_co_u32_e32 v11, vcc, v12, v11, vcc                  // 000000002AF8: 3816170C
	global_store_dwordx4 v[10:11], v[6:9], off                 // 000000002AFC: DC7C8000 007F060A
	s_cbranch_scc0 65500                                       // 000000002B04: BF84FFDC <_Z7publishILb0ELb0EEvPKjPDv4_j+0x78>
	s_endpgm                                                   // 000000002B08: BF810000
		...

0000000000002c00 <_Z7publishILb1ELb0EEvPKjPDv4_j>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000002C00: C00A0002 00000000
	v_add_u32_e32 v2, 13, v0                                   // 000000002C08: 6804008D
	v_add_u32_e32 v1, 64, v0                                   // 000000002C0C: 680200C0
	v_and_b32_e32 v2, 63, v2                                   // 000000002C10: 260404BF
	s_movk_i32 s4, 0xc0                                        // 000000002C14: B00400C0
	v_and_or_b32 v1, v1, s4, v2                                // 000000002C18: D2010001 04080901
	s_lshl_b32 s4, s6, 15                                      // 000000002C20: 8E048F06
	s_mov_b32 s5, 0                                            // 000000002C24: BE850080
	s_lshl_b64 s[8:9], s[4:5], 2                               // 000000002C28: 8E888204
	s_waitcnt lgkmcnt(0)                                       // 000000002C2C: BF8CC07F
	s_add_u32 s8, s0, s8                                       // 000000002C30: 80080800
	s_addc_u32 s0, s1, s9                                      // 000000002C34: 82000901
	s_or_b32 s9, s0, 0x41000000                                // 000000002C38: 8709FF00 41000000
	s_movk_i32 s0, 0x110                                       // 000000002C40: B0000110
	v_mov_b32_e32 v2, 0x1d0                                    // 000000002C44: 7E0402FF 000001D0
	v_mad_u32_u24 v2, v0, s0, v2                               // 000000002C4C: D1C30002 04080100
	s_mov_b32 s11, 0x20000                                     // 000000002C54: BE8B00FF 00020000
	s_mov_b32 s10, 0x20010                                     // 000000002C5C: BE8A00FF 00020010
	v_and_b32_e32 v2, 0xff0, v2                                // 000000002C64: 260404FF 00000FF0
	v_lshlrev_b32_e32 v3, 4, v0                                // 000000002C6C: 24060084
	v_lshlrev_b32_e32 v4, 4, v1                                // 000000002C70: 24080284
	v_lshl_or_b32 v0, s6, 13, v0                               // 000000002C74: D2000000 04011A06
	v_mov_b32_e32 v1, 0                                        // 000000002C7C: 7E020280
	s_mov_b32 s0, s5                                           // 000000002C80: BE800005
	s_and_b32 s1, s5, 0x4000                                   // 000000002C84: 8601FF05 00004000
	s_and_b32 s4, s0, 0x3000                                   // 000000002C8C: 8604FF00 00003000
	s_or_b32 s1, s4, s1                                        // 000000002C94: 87010104
	v_or_b32_e32 v5, s1, v3                                    // 000000002C98: 280A0601
	v_and_b32_e32 v5, 0x7c00, v5                               // 000000002C9C: 260A0AFF 00007C00
	v_readfirstlane_b32 s4, v5                                 // 000000002CA4: 7E080505
	v_or_b32_e32 v9, s1, v4                                    // 000000002CA8: 28120801
	s_nop 3                                                    // 000000002CAC: BF800003
	s_mov_b32 m0, s4                                           // 000000002CB0: BEFC0004
	s_nop 0                                                    // 000000002CB4: BF800000
	buffer_load_dwordx4 v2, s[8:11], 0 offen lds               // 000000002CB8: E05D1000 80020002
	s_waitcnt vmcnt(0)                                         // 000000002CC0: BF8C0F70
	s_mov_b32 m0, -1                                           // 000000002CC4: BEFC00C1
	s_barrier                                                  // 000000002CC8: BF8A0000
	ds_read_b128 v[5:8], v9                                    // 000000002CCC: D9FE0000 05000009
	s_waitcnt lgkmcnt(0)                                       // 000000002CD4: BF8CC07F
	s_barrier                                                  // 000000002CD8: BF8A0000
	v_lshlrev_b64 v[9:10], 4, v[0:1]                           // 000000002CDC: D28F0009 00020084
	v_mov_b32_e32 v11, s3                                      // 000000002CE4: 7E160203
	s_addk_i32 s0, 0x800                                       // 000000002CE8: B7000800
	s_addk_i32 s5, 0x4000                                      // 000000002CEC: B7054000
	v_add_co_u32_e32 v9, vcc, s2, v9                           // 000000002CF0: 32121202
	v_add_u32_e32 v0, 0x100, v0                                // 000000002CF4: 680000FF 00000100
	v_add_u32_e32 v2, 0x1000, v2                               // 000000002CFC: 680404FF 00001000
	s_cmp_eq_u32 s0, 0x10000                                   // 000000002D04: BF06FF00 00010000
	v_addc_co_u32_e32 v10, vcc, v11, v10, vcc                  // 000000002D0C: 3814150B
	global_store_dwordx4 v[9:10], v[5:8], off                  // 000000002D10: DC7C8000 007F0509
	s_cbranch_scc0 65498                                       // 000000002D18: BF84FFDA <_Z7publishILb1ELb0EEvPKjPDv4_j+0x84>
	s_endpgm                                                   // 000000002D1C: BF810000
		...

0000000000002e00 <_Z5waitsILb1ELb0EEvPKjPj>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000002E00: C00A0002 00000000
	v_lshlrev_b32_e32 v0, 12, v0                               // 000000002E08: 2400008C
	s_mov_b32 s7, 0x20000                                      // 000000002E0C: BE8700FF 00020000
	v_lshl_or_b32 v0, s6, 20, v0                               // 000000002E14: D2000000 04012806
	s_brev_b32 s6, 1                                           // 000000002E1C: BE860881
	s_waitcnt lgkmcnt(0)                                       // 000000002E20: BF8CC07F
	s_mov_b32 s4, s0                                           // 000000002E24: BE840000
	s_mov_b32 s5, s1                                           // 000000002E28: BE850001
	s_brev_b32 s10, 64                                         // 000000002E2C: BE8A08C0
	s_mov_b32 s8, s2                                           // 000000002E30: BE880002
	s_mov_b32 s9, s3                                           // 000000002E34: BE890003
	s_mov_b32 s11, s7                                          // 000000002E38: BE8B0007
	s_waitcnt vmcnt(0)                                         // 000000002E3C: BF8C0F70
	buffer_load_dwordx4 v[16:19], v0, s[4:7], 0 offen          // 000000002E40: E05C1000 80011000
	buffer_load_dwordx4 v[20:23], v0, s[4:7], 0 offen offset:256// 000000002E48: E05C1100 80011400
	buffer_load_dwordx4 v[24:27], v0, s[4:7], 0 offen offset:512// 000000002E50: E05C1200 80011800
	buffer_load_dwordx4 v[28:31], v0, s[4:7], 0 offen offset:768// 000000002E58: E05C1300 80011C00
	buffer_load_dwordx4 v[32:35], v0, s[4:7], 0 offen offset:1024// 000000002E60: E05C1400 80012000
	buffer_load_dwordx4 v[36:39], v0, s[4:7], 0 offen offset:1280// 000000002E68: E05C1500 80012400
	buffer_load_dwordx4 v[40:43], v0, s[4:7], 0 offen offset:1536// 000000002E70: E05C1600 80012800
	buffer_load_dwordx4 v[44:47], v0, s[4:7], 0 offen offset:1792// 000000002E78: E05C1700 80012C00
	buffer_load_dwordx4 v[48:51], v0, s[4:7], 0 offen offset:2048// 000000002E80: E05C1800 80013000
	buffer_load_dwordx4 v[52:55], v0, s[4:7], 0 offen offset:2304// 000000002E88: E05C1900 80013400
	buffer_load_dwordx4 v[56:59], v0, s[4:7], 0 offen offset:2560// 000000002E90: E05C1A00 80013800
	buffer_load_dwordx4 v[60:63], v0, s[4:7], 0 offen offset:2816// 000000002E98: E05C1B00 80013C00
	buffer_load_dwordx4 v[64:67], v0, s[4:7], 0 offen offset:3072// 000000002EA0: E05C1C00 80014000
	buffer_load_dwordx4 v[68:71], v0, s[4:7], 0 offen offset:3328// 000000002EA8: E05C1D00 80014400
	buffer_load_dwordx4 v[72:75], v0, s[4:7], 0 offen offset:3584// 000000002EB0: E05C1E00 80014800
	buffer_load_dwordx4 v[76:79], v0, s[4:7], 0 offen offset:3840// 000000002EB8: E05C1F00 80014C00
	s_waitcnt vmcnt(0)                                         // 000000002EC0: BF8C0F70
	v_xor_b32_e32 v16, -1, v16                                 // 000000002EC4: 2A2020C1
	v_xor_b32_e32 v17, -1, v17                                 // 000000002EC8: 2A2222C1
	v_xor_b32_e32 v18, -1, v18                                 // 000000002ECC: 2A2424C1
	v_xor_b32_e32 v19, -1, v19                                 // 000000002ED0: 2A2626C1
	v_xor_b32_e32 v20, -1, v20                                 // 000000002ED4: 2A2828C1
	v_xor_b32_e32 v21, -1, v21                                 // 000000002ED8: 2A2A2AC1
	v_xor_b32_e32 v22, -1, v22                                 // 000000002EDC: 2A2C2CC1
	v_xor_b32_e32 v23, -1, v23                                 // 000000002EE0: 2A2E2EC1
	v_xor_b32_e32 v24, -1, v24                                 // 000000002EE4: 2A3030C1
	v_xor_b32_e32 v25, -1, v25                                 // 000000002EE8: 2A3232C1
	v_xor_b32_e32 v26, -1, v26                                 // 000000002EEC: 2A3434C1
	v_xor_b32_e32 v27, -1, v27                                 // 000000002EF0: 2A3636C1
	v_xor_b32_e32 v28, -1, v28                                 // 000000002EF4: 2A3838C1
	v_xor_b32_e32 v29, -1, v29                                 // 000000002EF8: 2A3A3AC1
	v_xor_b32_e32 v30, -1, v30                                 // 000000002EFC: 2A3C3CC1
	v_xor_b32_e32 v31, -1, v31                                 // 000000002F00: 2A3E3EC1
	s_waitcnt vmcnt(0)                                         // 000000002F04: BF8C0F70
	v_xor_b32_e32 v32, -1, v32                                 // 000000002F08: 2A4040C1
	v_xor_b32_e32 v33, -1, v33                                 // 000000002F0C: 2A4242C1
	v_xor_b32_e32 v34, -1, v34                                 // 000000002F10: 2A4444C1
	v_xor_b32_e32 v35, -1, v35                                 // 000000002F14: 2A4646C1
	v_xor_b32_e32 v36, -1, v36                                 // 000000002F18: 2A4848C1
	v_xor_b32_e32 v37, -1, v37                                 // 000000002F1C: 2A4A4AC1
	v_xor_b32_e32 v38, -1, v38                                 // 000000002F20: 2A4C4CC1
	v_xor_b32_e32 v39, -1, v39                                 // 000000002F24: 2A4E4EC1
	v_xor_b32_e32 v40, -1, v40                                 // 000000002F28: 2A5050C1
	v_xor_b32_e32 v41, -1, v41                                 // 000000002F2C: 2A5252C1
	v_xor_b32_e32 v42, -1, v42                                 // 000000002F30: 2A5454C1
	v_xor_b32_e32 v43, -1, v43                                 // 000000002F34: 2A5656C1
	v_xor_b32_e32 v44, -1, v44                                 // 000000002F38: 2A5858C1
	v_xor_b32_e32 v45, -1, v45                                 // 000000002F3C: 2A5A5AC1
	v_xor_b32_e32 v46, -1, v46                                 // 000000002F40: 2A5C5CC1
	v_xor_b32_e32 v47, -1, v47                                 // 000000002F44: 2A5E5EC1
	s_waitcnt vmcnt(0)                                         // 000000002F48: BF8C0F70
	v_xor_b32_e32 v48, -1, v48                                 // 000000002F4C: 2A6060C1
	v_xor_b32_e32 v49, -1, v49                                 // 000000002F50: 2A6262C1
	v_xor_b32_e32 v50, -1, v50                                 // 000000002F54: 2A6464C1
	v_xor_b32_e32 v51, -1, v51                                 // 000000002F58: 2A6666C1
	v_xor_b32_e32 v52, -1, v52                                 // 000000002F5C: 2A6868C1
	v_xor_b32_e32 v53, -1, v53                                 // 000000002F60: 2A6A6AC1
	v_xor_b32_e32 v54, -1, v54                                 // 000000002F64: 2A6C6CC1
	v_xor_b32_e32 v55, -1, v55                                 // 000000002F68: 2A6E6EC1
	v_xor_b32_e32 v56, -1, v56                                 // 000000002F6C: 2A7070C1
	v_xor_b32_e32 v57, -1, v57                                 // 000000002F70: 2A7272C1
	v_xor_b32_e32 v58, -1, v58                                 // 000000002F74: 2A7474C1
	v_xor_b32_e32 v59, -1, v59                                 // 000000002F78: 2A7676C1
	v_xor_b32_e32 v60, -1, v60                                 // 000000002F7C: 2A7878C1
	v_xor_b32_e32 v61, -1, v61                                 // 000000002F80: 2A7A7AC1
	v_xor_b32_e32 v62, -1, v62                                 // 000000002F84: 2A7C7CC1
	v_xor_b32_e32 v63, -1, v63                                 // 000000002F88: 2A7E7EC1
	s_waitcnt vmcnt(0)                                         // 000000002F8C: BF8C0F70
	v_xor_b32_e32 v64, -1, v64                                 // 000000002F90: 2A8080C1
	v_xor_b32_e32 v65, -1, v65                                 // 000000002F94: 2A8282C1
	v_xor_b32_e32 v66, -1, v66                                 // 000000002F98: 2A8484C1
	v_xor_b32_e32 v67, -1, v67                                 // 000000002F9C: 2A8686C1
	v_xor_b32_e32 v68, -1, v68                                 // 000000002FA0: 2A8888C1
	v_xor_b32_e32 v69, -1, v69                                 // 000000002FA4: 2A8A8AC1
	v_xor_b32_e32 v70, -1, v70                                 // 000000002FA8: 2A8C8CC1
	v_xor_b32_e32 v71, -1, v71                                 // 000000002FAC: 2A8E8EC1
	v_xor_b32_e32 v72, -1, v72                                 // 000000002FB0: 2A9090C1
	v_xor_b32_e32 v73, -1, v73                                 // 000000002FB4: 2A9292C1
	v_xor_b32_e32 v74, -1, v74                                 // 000000002FB8: 2A9494C1
	v_xor_b32_e32 v75, -1, v75                                 // 000000002FBC: 2A9696C1
	v_xor_b32_e32 v76, -1, v76                                 // 000000002FC0: 2A9898C1
	v_xor_b32_e32 v77, -1, v77                                 // 000000002FC4: 2A9A9AC1
	v_xor_b32_e32 v78, -1, v78                                 // 000000002FC8: 2A9C9CC1
	v_xor_b32_e32 v79, -1, v79                                 // 000000002FCC: 2A9E9EC1
	buffer_store_dwordx4 v[16:19], v0, s[8:11], 0 offen        // 000000002FD0: E07C1000 80021000
	buffer_store_dwordx4 v[20:23], v0, s[8:11], 0 offen offset:256// 000000002FD8: E07C1100 80021400
	buffer_store_dwordx4 v[24:27], v0, s[8:11], 0 offen offset:512// 000000002FE0: E07C1200 80021800
	buffer_store_dwordx4 v[28:31], v0, s[8:11], 0 offen offset:768// 000000002FE8: E07C1300 80021C00
	buffer_store_dwordx4 v[32:35], v0, s[8:11], 0 offen offset:1024// 000000002FF0: E07C1400 80022000
	buffer_store_dwordx4 v[36:39], v0, s[8:11], 0 offen offset:1280// 000000002FF8: E07C1500 80022400
	buffer_store_dwordx4 v[40:43], v0, s[8:11], 0 offen offset:1536// 000000003000: E07C1600 80022800
	buffer_store_dwordx4 v[44:47], v0, s[8:11], 0 offen offset:1792// 000000003008: E07C1700 80022C00
	buffer_store_dwordx4 v[48:51], v0, s[8:11], 0 offen offset:2048// 000000003010: E07C1800 80023000
	buffer_store_dwordx4 v[52:55], v0, s[8:11], 0 offen offset:2304// 000000003018: E07C1900 80023400
	buffer_store_dwordx4 v[56:59], v0, s[8:11], 0 offen offset:2560// 000000003020: E07C1A00 80023800
	buffer_store_dwordx4 v[60:63], v0, s[8:11], 0 offen offset:2816// 000000003028: E07C1B00 80023C00
	buffer_store_dwordx4 v[64:67], v0, s[8:11], 0 offen offset:3072// 000000003030: E07C1C00 80024000
	buffer_store_dwordx4 v[68:71], v0, s[8:11], 0 offen offset:3328// 000000003038: E07C1D00 80024400
	buffer_store_dwordx4 v[72:75], v0, s[8:11], 0 offen offset:3584// 000000003040: E07C1E00 80024800
	buffer_store_dwordx4 v[76:79], v0, s[8:11], 0 offen offset:3840// 000000003048: E07C1F00 80024C00
	s_waitcnt vmcnt(0)                                         // 000000003050: BF8C0F70
	s_endpgm                                                   // 000000003054: BF810000
		...

0000000000003100 <_Z5waitsILb0ELb0EEvPKjPj>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000003100: C00A0002 00000000
	v_lshlrev_b32_e32 v0, 12, v0                               // 000000003108: 2400008C
	s_mov_b32 s7, 0x20000                                      // 00000000310C: BE8700FF 00020000
	v_lshl_or_b32 v0, s6, 20, v0                               // 000000003114: D2000000 04012806
	s_brev_b32 s6, 1                                           // 00000000311C: BE860881
	s_waitcnt lgkmcnt(0)                                       // 000000003120: BF8CC07F
	s_mov_b32 s4, s0                                           // 000000003124: BE840000
	s_mov_b32 s5, s1                                           // 000000003128: BE850001
	s_brev_b32 s10, 64                                         // 00000000312C: BE8A08C0
	s_mov_b32 s8, s2                                           // 000000003130: BE880002
	s_mov_b32 s9, s3                                           // 000000003134: BE890003
	s_mov_b32 s11, s7                                          // 000000003138: BE8B0007
	s_waitcnt vmcnt(0)                                         // 00000000313C: BF8C0F70
	buffer_load_dwordx4 v[16:19], v0, s[4:7], 0 offen          // 000000003140: E05C1000 80011000
	buffer_load_dwordx4 v[20:23], v0, s[4:7], 0 offen offset:256// 000000003148: E05C1100 80011400
	buffer_load_dwordx4 v[24:27], v0, s[4:7], 0 offen offset:512// 000000003150: E05C1200 80011800
	buffer_load_dwordx4 v[28:31], v0, s[4:7], 0 offen offset:768// 000000003158: E05C1300 80011C00
	buffer_load_dwordx4 v[32:35], v0, s[4:7], 0 offen offset:1024// 000000003160: E05C1400 80012000
	buffer_load_dwordx4 v[36:39], v0, s[4:7], 0 offen offset:1280// 000000003168: E05C1500 80012400
	buffer_load_dwordx4 v[40:43], v0, s[4:7], 0 offen offset:1536// 000000003170: E05C1600 80012800
	buffer_load_dwordx4 v[44:47], v0, s[4:7], 0 offen offset:1792// 000000003178: E05C1700 80012C00
	buffer_load_dwordx4 v[48:51], v0, s[4:7], 0 offen offset:2048// 000000003180: E05C1800 80013000
	buffer_load_dwordx4 v[52:55], v0, s[4:7], 0 offen offset:2304// 000000003188: E05C1900 80013400
	buffer_load_dwordx4 v[56:59], v0, s[4:7], 0 offen offset:2560// 000000003190: E05C1A00 80013800
	buffer_load_dwordx4 v[60:63], v0, s[4:7], 0 offen offset:2816// 000000003198: E05C1B00 80013C00
	buffer_load_dwordx4 v[64:67], v0, s[4:7], 0 offen offset:3072// 0000000031A0: E05C1C00 80014000
	buffer_load_dwordx4 v[68:71], v0, s[4:7], 0 offen offset:3328// 0000000031A8: E05C1D00 80014400
	buffer_load_dwordx4 v[72:75], v0, s[4:7], 0 offen offset:3584// 0000000031B0: E05C1E00 80014800
	buffer_load_dwordx4 v[76:79], v0, s[4:7], 0 offen offset:3840// 0000000031B8: E05C1F00 80014C00
	s_waitcnt vmcnt(12)                                        // 0000000031C0: BF8C0F7C
	v_xor_b32_e32 v16, -1, v16                                 // 0000000031C4: 2A2020C1
	v_xor_b32_e32 v17, -1, v17                                 // 0000000031C8: 2A2222C1
	v_xor_b32_e32 v18, -1, v18                                 // 0000000031CC: 2A2424C1
	v_xor_b32_e32 v19, -1, v19                                 // 0000000031D0: 2A2626C1
	v_xor_b32_e32 v20, -1, v20                                 // 0000000031D4: 2A2828C1
	v_xor_b32_e32 v21, -1, v21                                 // 0000000031D8: 2A2A2AC1
	v_xor_b32_e32 v22, -1, v22                                 // 0000000031DC: 2A2C2CC1
	v_xor_b32_e32 v23, -1, v23                                 // 0000000031E0: 2A2E2EC1
	v_xor_b32_e32 v24, -1, v24                                 // 0000000031E4: 2A3030C1
	v_xor_b32_e32 v25, -1, v25                                 // 0000000031E8: 2A3232C1
	v_xor_b32_e32 v26, -1, v26                                 // 0000000031EC: 2A3434C1
	v_xor_b32_e32 v27, -1, v27                                 // 0000000031F0: 2A3636C1
	v_xor_b32_e32 v28, -1, v28                                 // 0000000031F4: 2A3838C1
	v_xor_b32_e32 v29, -1, v29                                 // 0000000031F8: 2A3A3AC1
	v_xor_b32_e32 v30, -1, v30                                 // 0000000031FC: 2A3C3CC1
	v_xor_b32_e32 v31, -1, v31                                 // 000000003200: 2A3E3EC1
	s_waitcnt vmcnt(8)                                         // 000000003204: BF8C0F78
	v_xor_b32_e32 v32, -1, v32                                 // 000000003208: 2A4040C1
	v_xor_b32_e32 v33, -1, v33                                 // 00000000320C: 2A4242C1
	v_xor_b32_e32 v34, -1, v34                                 // 000000003210: 2A4444C1
	v_xor_b32_e32 v35, -1, v35                                 // 000000003214: 2A4646C1
	v_xor_b32_e32 v36, -1, v36                                 // 000000003218: 2A4848C1
	v_xor_b32_e32 v37, -1, v37                                 // 00000000321C: 2A4A4AC1
	v_xor_b32_e32 v38, -1, v38                                 // 000000003220: 2A4C4CC1
	v_xor_b32_e32 v39, -1, v39                                 // 000000003224: 2A4E4EC1
	v_xor_b32_e32 v40, -1, v40                                 // 000000003228: 2A5050C1
	v_xor_b32_e32 v41, -1, v41                                 // 00000000322C: 2A5252C1
	v_xor_b32_e32 v42, -1, v42                                 // 000000003230: 2A5454C1
	v_xor_b32_e32 v43, -1, v43                                 // 000000003234: 2A5656C1
	v_xor_b32_e32 v44, -1, v44                                 // 000000003238: 2A5858C1
	v_xor_b32_e32 v45, -1, v45                                 // 00000000323C: 2A5A5AC1
	v_xor_b32_e32 v46, -1, v46                                 // 000000003240: 2A5C5CC1
	v_xor_b32_e32 v47, -1, v47                                 // 000000003244: 2A5E5EC1
	s_waitcnt vmcnt(4)                                         // 000000003248: BF8C0F74
	v_xor_b32_e32 v48, -1, v48                                 // 00000000324C: 2A6060C1
	v_xor_b32_e32 v49, -1, v49                                 // 000000003250: 2A6262C1
	v_xor_b32_e32 v50, -1, v50                                 // 000000003254: 2A6464C1
	v_xor_b32_e32 v51, -1, v51                                 // 000000003258: 2A6666C1
	v_xor_b32_e32 v52, -1, v52                                 // 00000000325C: 2A6868C1
	v_xor_b32_e32 v53, -1, v53                                 // 000000003260: 2A6A6AC1
	v_xor_b32_e32 v54, -1, v54                                 // 000000003264: 2A6C6CC1
	v_xor_b32_e32 v55, -1, v55                                 // 000000003268: 2A6E6EC1
	v_xor_b32_e32 v56, -1, v56                                 // 00000000326C: 2A7070C1
	v_xor_b32_e32 v57, -1, v57                                 // 000000003270: 2A7272C1
	v_xor_b32_e32 v58, -1, v58                                 // 000000003274: 2A7474C1
	v_xor_b32_e32 v59, -1, v59                                 // 000000003278: 2A7676C1
	v_xor_b32_e32 v60, -1, v60                                 // 00000000327C: 2A7878C1
	v_xor_b32_e32 v61, -1, v61                                 // 000000003280: 2A7A7AC1
	v_xor_b32_e32 v62, -1, v62                                 // 000000003284: 2A7C7CC1
	v_xor_b32_e32 v63, -1, v63                                 // 000000003288: 2A7E7EC1
	s_waitcnt vmcnt(0)                                         // 00000000328C: BF8C0F70
	v_xor_b32_e32 v64, -1, v64                                 // 000000003290: 2A8080C1
	v_xor_b32_e32 v65, -1, v65                                 // 000000003294: 2A8282C1
	v_xor_b32_e32 v66, -1, v66                                 // 000000003298: 2A8484C1
	v_xor_b32_e32 v67, -1, v67                                 // 00000000329C: 2A8686C1
	v_xor_b32_e32 v68, -1, v68                                 // 0000000032A0: 2A8888C1
	v_xor_b32_e32 v69, -1, v69                                 // 0000000032A4: 2A8A8AC1
	v_xor_b32_e32 v70, -1, v70                                 // 0000000032A8: 2A8C8CC1
	v_xor_b32_e32 v71, -1, v71                                 // 0000000032AC: 2A8E8EC1
	v_xor_b32_e32 v72, -1, v72                                 // 0000000032B0: 2A9090C1
	v_xor_b32_e32 v73, -1, v73                                 // 0000000032B4: 2A9292C1
	v_xor_b32_e32 v74, -1, v74                                 // 0000000032B8: 2A9494C1
	v_xor_b32_e32 v75, -1, v75                                 // 0000000032BC: 2A9696C1
	v_xor_b32_e32 v76, -1, v76                                 // 0000000032C0: 2A9898C1
	v_xor_b32_e32 v77, -1, v77                                 // 0000000032C4: 2A9A9AC1
	v_xor_b32_e32 v78, -1, v78                                 // 0000000032C8: 2A9C9CC1
	v_xor_b32_e32 v79, -1, v79                                 // 0000000032CC: 2A9E9EC1
	buffer_store_dwordx4 v[16:19], v0, s[8:11], 0 offen        // 0000000032D0: E07C1000 80021000
	buffer_store_dwordx4 v[20:23], v0, s[8:11], 0 offen offset:256// 0000000032D8: E07C1100 80021400
	buffer_store_dwordx4 v[24:27], v0, s[8:11], 0 offen offset:512// 0000000032E0: E07C1200 80021800
	buffer_store_dwordx4 v[28:31], v0, s[8:11], 0 offen offset:768// 0000000032E8: E07C1300 80021C00
	buffer_store_dwordx4 v[32:35], v0, s[8:11], 0 offen offset:1024// 0000000032F0: E07C1400 80022000
	buffer_store_dwordx4 v[36:39], v0, s[8:11], 0 offen offset:1280// 0000000032F8: E07C1500 80022400
	buffer_store_dwordx4 v[40:43], v0, s[8:11], 0 offen offset:1536// 000000003300: E07C1600 80022800
	buffer_store_dwordx4 v[44:47], v0, s[8:11], 0 offen offset:1792// 000000003308: E07C1700 80022C00
	buffer_store_dwordx4 v[48:51], v0, s[8:11], 0 offen offset:2048// 000000003310: E07C1800 80023000
	buffer_store_dwordx4 v[52:55], v0, s[8:11], 0 offen offset:2304// 000000003318: E07C1900 80023400
	buffer_store_dwordx4 v[56:59], v0, s[8:11], 0 offen offset:2560// 000000003320: E07C1A00 80023800
	buffer_store_dwordx4 v[60:63], v0, s[8:11], 0 offen offset:2816// 000000003328: E07C1B00 80023C00
	buffer_store_dwordx4 v[64:67], v0, s[8:11], 0 offen offset:3072// 000000003330: E07C1C00 80024000
	buffer_store_dwordx4 v[68:71], v0, s[8:11], 0 offen offset:3328// 000000003338: E07C1D00 80024400
	buffer_store_dwordx4 v[72:75], v0, s[8:11], 0 offen offset:3584// 000000003340: E07C1E00 80024800
	buffer_store_dwordx4 v[76:79], v0, s[8:11], 0 offen offset:3840// 000000003348: E07C1F00 80024C00
	s_waitcnt vmcnt(0)                                         // 000000003350: BF8C0F70
	s_endpgm                                                   // 000000003354: BF810000
		...

0000000000003400 <_Z5waitsILb1ELb1EEvPKjPj>:
	s_load_dwordx4 s[0:3], s[4:5], 0x0                         // 000000003400: C00A0002 00000000
	v_lshlrev_b32_e32 v0, 12, v0                               // 000000003408: 2400008C
	s_mov_b32 s7, 0x20000                                      // 00000000340C: BE8700FF 00020000
	v_lshl_or_b32 v0, s6, 20, v0                               // 000000003414: D2000000 04012806
	s_brev_b32 s6, 1                                           // 00000000341C: BE860881
	s_waitcnt lgkmcnt(0)                                       // 000000003420: BF8CC07F
	s_or_b32 s5, s1, 4.0                                       // 000000003424: 8705F601
	s_mov_b32 s4, s0                                           // 000000003428: BE840000
	s_brev_b32 s10, 64                                         // 00000000342C: BE8A08C0
	s_mov_b32 s8, s2                                           // 000000003430: BE880002
	s_mov_b32 s9, s3                                           // 000000003434: BE890003
	s_mov_b32 s11, s7                                          // 000000003438: BE8B0007
	s_waitcnt vmcnt(0)                                         // 00000000343C: BF8C0F70
	buffer_load_dwordx4 v[16:19], v0, s[4:7], 0 offen          // 000000003440: E05C1000 80011000
	buffer_load_dwordx4 v[20:23], v0, s[4:7], 0 offen offset:256// 000000003448: E05C1100 80011400
	buffer_load_dwordx4 v[24:27], v0, s[4:7], 0 offen offset:512// 000000003450: E05C1200 80011800
	buffer_load_dwordx4 v[28:31], v0, s[4:7], 0 offen offset:768// 000000003458: E05C1300 80011C00
	buffer_load_dwordx4 v[32:35], v0, s[4:7], 0 offen offset:1024// 000000003460: E05C1400 80012000
	buffer_load_dwordx4 v[36:39], v0, s[4:7], 0 offen offset:1280// 000000003468: E05C1500 80012400
	buffer_load_dwordx4 v[40:43], v0, s[4:7], 0 offen offset:1536// 000000003470: E05C1600 80012800
	buffer_load_dwordx4 v[44:47], v0, s[4:7], 0 offen offset:1792// 000000003478: E05C1700 80012C00
	buffer_load_dwordx4 v[48:51], v0, s[4:7], 0 offen offset:2048// 000000003480: E05C1800 80013000
	buffer_load_dwordx4 v[52:55], v0, s[4:7], 0 offen offset:2304// 000000003488: E05C1900 80013400
	buffer_load_dwordx4 v[56:59], v0, s[4:7], 0 offen offset:2560// 000000003490: E05C1A00 80013800
	buffer_load_dwordx4 v[60:63], v0, s[4:7], 0 offen offset:2816// 000000003498: E05C1B00 80013C00
	buffer_load_dwordx4 v[64:67], v0, s[4:7], 0 offen offset:3072// 0000000034A0: E05C1C00 80014000
	buffer_load_dwordx4 v[68:71], v0, s[4:7], 0 offen offset:3328// 0000000034A8: E05C1D00 80014400
	buffer_load_dwordx4 v[72:75], v0, s[4:7], 0 offen offset:3584// 0000000034B0: E05C1E00 80014800
	buffer_load_dwordx4 v[76:79], v0, s[4:7], 0 offen offset:3840// 0000000034B8: E05C1F00 80014C00
	s_waitcnt vmcnt(0)                                         // 0000000034C0: BF8C0F70
	v_xor_b32_e32 v16, -1, v16                                 // 0000000034C4: 2A2020C1
	v_xor_b32_e32 v17, -1, v17                                 // 0000000034C8: 2A2222C1
	v_xor_b32_e32 v18, -1, v18                                 // 0000000034CC: 2A2424C1
	v_xor_b32_e32 v19, -1, v19                                 // 0000000034D0: 2A2626C1
	v_xor_b32_e32 v20, -1, v20                                 // 0000000034D4: 2A2828C1
	v_xor_b32_e32 v21, -1, v21                                 // 0000000034D8: 2A2A2AC1
	v_xor_b32_e32 v22, -1, v22                                 // 0000000034DC: 2A2C2CC1
	v_xor_b32_e32 v23, -1, v23                                 // 0000000034E0: 2A2E2EC1
	v_xor_b32_e32 v24, -1, v24                                 // 0000000034E4: 2A3030C1
	v_xor_b32_e32 v25, -1, v25                                 // 0000000034E8: 2A3232C1
	v_xor_b32_e32 v26, -1, v26                                 // 0000000034EC: 2A3434C1
	v_xor_b32_e32 v27, -1, v27                                 // 0000000034F0: 2A3636C1
	v_xor_b32_e32 v28, -1, v28                                 // 0000000034F4: 2A3838C1
	v_xor_b32_e32 v29, -1, v29                                 // 0000000034F8: 2A3A3AC1
	v_xor_b32_e32 v30, -1, v30                                 // 0000000034FC: 2A3C3CC1
	v_xor_b32_e32 v31, -1, v31                                 // 000000003500: 2A3E3EC1
	s_waitcnt vmcnt(0)                                         // 000000003504: BF8C0F70
	v_xor_b32_e32 v32, -1, v32                                 // 000000003508: 2A4040C1
	v_xor_b32_e32 v33, -1, v33                                 // 00000000350C: 2A4242C1
	v_xor_b32_e32 v34, -1, v34                                 // 000000003510: 2A4444C1
	v_xor_b32_e32 v35, -1, v35                                 // 000000003514: 2A4646C1
	v_xor_b32_e32 v36, -1, v36                                 // 000000003518: 2A4848C1
	v_xor_b32_e32 v37, -1, v37                                 // 00000000351C: 2A4A4AC1
	v_xor_b32_e32 v38, -1, v38                                 // 000000003520: 2A4C4CC1
	v_xor_b32_e32 v39, -1, v39                                 // 000000003524: 2A4E4EC1
	v_xor_b32_e32 v40, -1, v40                                 // 000000003528: 2A5050C1
	v_xor_b32_e32 v41, -1, v41                                 // 00000000352C: 2A5252C1
	v_xor_b32_e32 v42, -1, v42                                 // 000000003530: 2A5454C1
	v_xor_b32_e32 v43, -1, v43                                 // 000000003534: 2A5656C1
	v_xor_b32_e32 v44, -1, v44                                 // 000000003538: 2A5858C1
	v_xor_b32_e32 v45, -1, v45                                 // 00000000353C: 2A5A5AC1
	v_xor_b32_e32 v46, -1, v46                                 // 000000003540: 2A5C5CC1
	v_xor_b32_e32 v47, -1, v47                                 // 000000003544: 2A5E5EC1
	s_waitcnt vmcnt(0)                                         // 000000003548: BF8C0F70
	v_xor_b32_e32 v48, -1, v48                                 // 00000000354C: 2A6060C1
	v_xor_b32_e32 v49, -1, v49                                 // 000000003550: 2A6262C1
	v_xor_b32_e32 v50, -1, v50                                 // 000000003554: 2A6464C1
	v_xor_b32_e32 v51, -1, v51                                 // 000000003558: 2A6666C1
	v_xor_b32_e32 v52, -1, v52                                 // 00000000355C: 2A6868C1
	v_xor_b32_e32 v53, -1, v53                                 // 000000003560: 2A6A6AC1
	v_xor_b32_e32 v54, -1, v54                                 // 000000003564: 2A6C6CC1
	v_xor_b32_e32 v55, -1, v55                                 // 000000003568: 2A6E6EC1
	v_xor_b32_e32 v56, -1, v56                                 // 00000000356C: 2A7070C1
	v_xor_b32_e32 v57, -1, v57                                 // 000000003570: 2A7272C1
	v_xor_b32_e32 v58, -1, v58                                 // 000000003574: 2A7474C1
	v_xor_b32_e32 v59, -1, v59                                 // 000000003578: 2A7676C1
	v_xor_b32_e32 v60, -1, v60                                 // 00000000357C: 2A7878C1
	v_xor_b32_e32 v61, -1, v61                                 // 000000003580: 2A7A7AC1
	v_xor_b32_e32 v62, -1, v62                                 // 000000003584: 2A7C7CC1
	v_xor_b32_e32 v63, -1, v63                                 // 000000003588: 2A7E7EC1
	s_waitcnt vmcnt(0)                                         // 00000000358C: BF8C0F70
	v_xor_b32_e32 v64, -1, v64                                 // 000000003590: 2A8080C1
	v_xor_b32_e32 v65, -1, v65                                 // 000000003594: 2A8282C1
	v_xor_b32_e32 v66, -1, v66                                 // 000000003598: 2A8484C1
	v_xor_b32_e32 v67, -1, v67                                 // 00000000359C: 2A8686C1
	v_xor_b32_e32 v68, -1, v68                                 // 0000000035A0: 2A8888C1
	v_xor_b32_e32 v69, -1, v69                                 // 0000000035A4: 2A8A8AC1
	v_xor_b32_e32 v70, -1, v70                                 // 0000000035A8: 2A8C8CC1
	v_xor_b32_e32 v71, -1, v71                                 // 0000000035AC: 2A8E8EC1
	v_xor_b32_e32 v72, -1, v72                                 // 0000000035B0: 2A9090C1
	v_xor_b32_e32 v73, -1, v73                                 // 0000000035B4: 2A9292C1
	v_xor_b32_e32 v74, -1, v74                                 // 0000000035B8: 2A9494C1
	v_xor_b32_e32 v75, -1, v75                                 // 0000000035BC: 2A9696C1
	v_xor_b32_e32 v76, -1, v76                                 // 0000000035C0: 2A9898C1
	v_xor_b32_e32 v77, -1, v77                                 // 0000000035C4: 2A9A9AC1
	v_xor_b32_e32 v78, -1, v78                                 // 0000000035C8: 2A9C9CC1
	v_xor_b32_e32 v79, -1, v79                                 // 0000000035CC: 2A9E9EC1
	buffer_store_dwordx4 v[16:19], v0, s[8:11], 0 offen        // 0000000035D0: E07C1000 80021000
	buffer_store_dwordx4 v[20:23], v0, s[8:11], 0 offen offset:256// 0000000035D8: E07C1100 80021400
	buffer_store_dwordx4 v[24:27], v0, s[8:11], 0 offen offset:512// 0000000035E0: E07C1200 80021800
	buffer_store_dwordx4 v[28:31], v0, s[8:11], 0 offen offset:768// 0000000035E8: E07C1300 80021C00
	buffer_store_dwordx4 v[32:35], v0, s[8:11], 0 offen offset:1024// 0000000035F0: E07C1400 80022000
	buffer_store_dwordx4 v[36:39], v0, s[8:11], 0 offen offset:1280// 0000000035F8: E07C1500 80022400
	buffer_store_dwordx4 v[40:43], v0, s[8:11], 0 offen offset:1536// 000000003600: E07C1600 80022800
	buffer_store_dwordx4 v[44:47], v0, s[8:11], 0 offen offset:1792// 000000003608: E07C1700 80022C00
	buffer_store_dwordx4 v[48:51], v0, s[8:11], 0 offen offset:2048// 000000003610: E07C1800 80023000
	buffer_store_dwordx4 v[52:55], v0, s[8:11], 0 offen offset:2304// 000000003618: E07C1900 80023400
	buffer_store_dwordx4 v[56:59], v0, s[8:11], 0 offen offset:2560// 000000003620: E07C1A00 80023800
	buffer_store_dwordx4 v[60:63], v0, s[8:11], 0 offen offset:2816// 000000003628: E07C1B00 80023C00
	buffer_store_dwordx4 v[64:67], v0, s[8:11], 0 offen offset:3072// 000000003630: E07C1C00 80024000
	buffer_store_dwordx4 v[68:71], v0, s[8:11], 0 offen offset:3328// 000000003638: E07C1D00 80024400
	buffer_store_dwordx4 v[72:75], v0, s[8:11], 0 offen offset:3584// 000000003640: E07C1E00 80024800
	buffer_store_dwordx4 v[76:79], v0, s[8:11], 0 offen offset:3840// 000000003648: E07C1F00 80024C00
	s_waitcnt vmcnt(0)                                         // 000000003650: BF8C0F70
	s_endpgm                                                   // 000000003654: BF810000
