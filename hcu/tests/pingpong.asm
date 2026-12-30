0000000000001700 <pingpong>:
	s_load_dwordx4 s[8:11], s[4:5], 0x0                        // 000000001700: C00A0202 00000000
	s_load_dword s6, s[4:5], 0x10                              // 000000001708: C0020182 00000010
	v_add_u32_e32 v1, 1, v0                                    // 000000001710: 68020081
	v_and_b32_e32 v1, 63, v1                                   // 000000001714: 260202BF
	v_and_b32_e32 v3, 63, v0                                   // 000000001718: 260600BF
	s_mov_b32 s4, 0                                            // 00000000171C: BE840080
	s_waitcnt lgkmcnt(0)                                       // 000000001720: BF8CC07F
	s_cmp_eq_u32 s6, 0                                         // 000000001724: BF068006
	v_cmp_lt_u32_e32 vcc, 63, v0                               // 000000001728: 7D9200BF
	v_lshlrev_b32_e32 v4, 2, v1                                // 00000000172C: 24080282
	s_cbranch_scc1 53                                          // 000000001730: BF850035 <pingpong+0x108>
	v_mov_b32_e32 v2, 0                                        // 000000001734: 7E040280
	v_lshlrev_b32_e32 v5, 2, v3                                // 000000001738: 240A0682
	v_mov_b32_e32 v1, v3                                       // 00000000173C: 7E020303
	s_branch 8                                                 // 000000001740: BF820008 <pingpong+0x64>
	s_or_b64 exec, exec, s[2:3]                                // 000000001744: 87FE027E
	s_add_i32 s4, s4, 1                                        // 000000001748: 81048104
	s_cmp_eq_u32 s6, s4                                        // 00000000174C: BF060406
	v_add_u32_e32 v1, 64, v1                                   // 000000001750: 680202C0
	s_waitcnt vmcnt(0) lgkmcnt(0)                              // 000000001754: BF8C0070
	s_barrier                                                  // 000000001758: BF8A0000
	s_waitcnt lgkmcnt(0)                                       // 00000000175C: BF8CC07F
	s_cbranch_scc1 41                                          // 000000001760: BF850029 <pingpong+0x108>
	s_and_saveexec_b64 s[0:1], vcc                             // 000000001764: BE80206A
	s_xor_b64 s[2:3], exec, s[0:1]                             // 000000001768: 8882007E
	s_cbranch_execz 20                                         // 00000000176C: BF880014 <pingpong+0xc0>
	s_cmp_eq_u32 s4, 0                                         // 000000001770: BF068004
	s_cbranch_scc1 18                                          // 000000001774: BF850012 <pingpong+0xc0>
	s_add_i32 s0, s4, -1                                       // 000000001778: 8100C104
	s_and_b32 s0, s0, 1                                        // 00000000177C: 86008100
	v_lshl_or_b32 v6, s0, 8, v4                                // 000000001780: D2000006 04111000
	ds_read_b32 v8, v6                                         // 000000001788: D86C0000 08000006
	v_subrev_u32_e32 v6, 64, v1                                // 000000001790: 6C0C02C0
	v_mov_b32_e32 v7, v2                                       // 000000001794: 7E0E0302
	v_lshlrev_b64 v[6:7], 2, v[6:7]                            // 000000001798: D28F0006 00020C82
	v_mov_b32_e32 v9, s11                                      // 0000000017A0: 7E12020B
	v_add_co_u32_e64 v6, s[0:1], s10, v6                       // 0000000017A4: D1190006 00020C0A
	v_addc_co_u32_e64 v7, s[0:1], v9, v7, s[0:1]               // 0000000017AC: D11C0007 00020F09
	s_waitcnt lgkmcnt(0)                                       // 0000000017B4: BF8CC07F
	global_store_dword v[6:7], v8, off                         // 0000000017B8: DC708000 007F0806
	s_andn2_saveexec_b64 s[2:3], s[2:3]                        // 0000000017C0: BE822302
	s_cbranch_execz 65503                                      // 0000000017C4: BF88FFDF <pingpong+0x44>
	v_lshlrev_b64 v[6:7], 2, v[1:2]                            // 0000000017C8: D28F0006 00020282
	v_mov_b32_e32 v8, s9                                       // 0000000017D0: 7E100209
	v_add_co_u32_e64 v6, s[0:1], s8, v6                        // 0000000017D4: D1190006 00020C08
	v_addc_co_u32_e64 v7, s[0:1], v8, v7, s[0:1]               // 0000000017DC: D11C0007 00020F08
	global_load_dword v6, v[6:7], off                          // 0000000017E4: DC508000 067F0006
	s_and_b32 s0, s4, 1                                        // 0000000017EC: 86008104
	v_lshl_or_b32 v7, s0, 8, v5                                // 0000000017F0: D2000007 04151000
	s_waitcnt vmcnt(0)                                         // 0000000017F8: BF8C0F70
	ds_write_b32 v7, v6                                        // 0000000017FC: D81A0000 00000607
	s_branch 65487                                             // 000000001804: BF82FFCF <pingpong+0x44>
	s_cmp_lg_u32 s6, 0                                         // 000000001808: BF078006
	v_cmp_lt_u32_e32 vcc, 63, v0                               // 00000000180C: 7D9200BF
	s_cselect_b64 s[0:1], -1, 0                                // 000000001810: 858080C1
	s_and_b64 s[0:1], vcc, s[0:1]                              // 000000001814: 8680006A
	s_and_saveexec_b64 s[2:3], s[0:1]                          // 000000001818: BE822000
	s_cbranch_execz 17                                         // 00000000181C: BF880011 <pingpong+0x164>
	s_add_i32 s6, s6, -1                                       // 000000001820: 8106C106
	s_and_b32 s0, s6, 1                                        // 000000001824: 86008106
	v_lshl_or_b32 v0, s0, 8, v4                                // 000000001828: D2000000 04111000
	ds_read_b32 v2, v0                                         // 000000001830: D86C0000 02000000
	v_lshl_or_b32 v0, s6, 6, v3                                // 000000001838: D2000000 040D0C06
	v_mov_b32_e32 v1, 0                                        // 000000001840: 7E020280
	v_lshlrev_b64 v[0:1], 2, v[0:1]                            // 000000001844: D28F0000 00020082
	v_mov_b32_e32 v3, s11                                      // 00000000184C: 7E06020B
	v_add_co_u32_e32 v0, vcc, s10, v0                          // 000000001850: 3200000A
	v_addc_co_u32_e32 v1, vcc, v3, v1, vcc                     // 000000001854: 38020303
	s_waitcnt lgkmcnt(0)                                       // 000000001858: BF8CC07F
	global_store_dword v[0:1], v2, off                         // 00000000185C: DC708000 007F0200
	s_endpgm                                                   // 000000001864: BF810000
