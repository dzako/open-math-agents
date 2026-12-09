import OMAReductions.R_oeis_a069160_R1

theorem OMA.solution : OMA.R_oeis_a069160_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_1_300 : n ≤ 150
  ·
    by_cases _hm_1_150 : n ≤ 75
    ·
      by_cases _hm_1_75 : n ≤ 38
      ·
        by_cases _hm_1_38 : n ≤ 19
        ·
          have _hlo : 1 ≤ n := by omega
          have _hhi : n ≤ 19 := by omega
          interval_cases n
          · exact ⟨2, by norm_num, by decide, by decide⟩
          · exact ⟨5, by norm_num, by decide, by decide⟩
          · exact ⟨11, by norm_num, by decide, by decide⟩
          · exact ⟨17, by norm_num, by decide, by decide⟩
          · exact ⟨29, by norm_num, by decide, by decide⟩
          · exact ⟨37, by norm_num, by decide, by decide⟩
          · exact ⟨53, by norm_num, by decide, by decide⟩
          · exact ⟨67, by norm_num, by decide, by decide⟩
          · exact ⟨83, by norm_num, by decide, by decide⟩
          · exact ⟨101, by norm_num, by decide, by decide⟩
          · exact ⟨127, by norm_num, by decide, by decide⟩
          · exact ⟨149, by norm_num, by decide, by decide⟩
          · exact ⟨173, by norm_num, by decide, by decide⟩
          · exact ⟨197, by norm_num, by decide, by decide⟩
          · exact ⟨227, by norm_num, by decide, by decide⟩
          · exact ⟨257, by norm_num, by decide, by decide⟩
          · exact ⟨293, by norm_num, by decide, by decide⟩
          · exact ⟨331, by norm_num, by decide, by decide⟩
          · exact ⟨367, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 20 ≤ n := by omega
          have _hhi : n ≤ 38 := by omega
          interval_cases n
          · exact ⟨401, by norm_num, by decide, by decide⟩
          · exact ⟨443, by norm_num, by decide, by decide⟩
          · exact ⟨487, by norm_num, by decide, by decide⟩
          · exact ⟨541, by norm_num, by decide, by decide⟩
          · exact ⟨577, by norm_num, by decide, by decide⟩
          · exact ⟨631, by norm_num, by decide, by decide⟩
          · exact ⟨677, by norm_num, by decide, by decide⟩
          · exact ⟨733, by norm_num, by decide, by decide⟩
          · exact ⟨787, by norm_num, by decide, by decide⟩
          · exact ⟨853, by norm_num, by decide, by decide⟩
          · exact ⟨907, by norm_num, by decide, by decide⟩
          · exact ⟨967, by norm_num, by decide, by decide⟩
          · exact ⟨1031, by norm_num, by decide, by decide⟩
          · exact ⟨1091, by norm_num, by decide, by decide⟩
          · exact ⟨1163, by norm_num, by decide, by decide⟩
          · exact ⟨1229, by norm_num, by decide, by decide⟩
          · exact ⟨1297, by norm_num, by decide, by decide⟩
          · exact ⟨1373, by norm_num, by decide, by decide⟩
          · exact ⟨1447, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_39_75 : n ≤ 57
        ·
          have _hlo : 39 ≤ n := by omega
          have _hhi : n ≤ 57 := by omega
          interval_cases n
          · exact ⟨1523, by norm_num, by decide, by decide⟩
          · exact ⟨1601, by norm_num, by decide, by decide⟩
          · exact ⟨1693, by norm_num, by decide, by decide⟩
          · exact ⟨1777, by norm_num, by decide, by decide⟩
          · exact ⟨1861, by norm_num, by decide, by decide⟩
          · exact ⟨1949, by norm_num, by decide, by decide⟩
          · exact ⟨2027, by norm_num, by decide, by decide⟩
          · exact ⟨2129, by norm_num, by decide, by decide⟩
          · exact ⟨2213, by norm_num, by decide, by decide⟩
          · exact ⟨2309, by norm_num, by decide, by decide⟩
          · exact ⟨2411, by norm_num, by decide, by decide⟩
          · exact ⟨2503, by norm_num, by decide, by decide⟩
          · exact ⟨2609, by norm_num, by decide, by decide⟩
          · exact ⟨2707, by norm_num, by decide, by decide⟩
          · exact ⟨2819, by norm_num, by decide, by decide⟩
          · exact ⟨2917, by norm_num, by decide, by decide⟩
          · exact ⟨3037, by norm_num, by decide, by decide⟩
          · exact ⟨3137, by norm_num, by decide, by decide⟩
          · exact ⟨3251, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 58 ≤ n := by omega
          have _hhi : n ≤ 75 := by omega
          interval_cases n
          · exact ⟨3371, by norm_num, by decide, by decide⟩
          · exact ⟨3491, by norm_num, by decide, by decide⟩
          · exact ⟨3607, by norm_num, by decide, by decide⟩
          · exact ⟨3727, by norm_num, by decide, by decide⟩
          · exact ⟨3847, by norm_num, by decide, by decide⟩
          · exact ⟨3989, by norm_num, by decide, by decide⟩
          · exact ⟨4099, by norm_num, by decide, by decide⟩
          · exact ⟨4229, by norm_num, by decide, by decide⟩
          · exact ⟨4357, by norm_num, by decide, by decide⟩
          · exact ⟨4493, by norm_num, by decide, by decide⟩
          · exact ⟨4637, by norm_num, by decide, by decide⟩
          · exact ⟨4783, by norm_num, by decide, by decide⟩
          · exact ⟨4903, by norm_num, by decide, by decide⟩
          · exact ⟨5051, by norm_num, by decide, by decide⟩
          · exact ⟨5189, by norm_num, by decide, by decide⟩
          · exact ⟨5333, by norm_num, by decide, by decide⟩
          · exact ⟨5477, by norm_num, by decide, by decide⟩
          · exact ⟨5639, by norm_num, by decide, by decide⟩
    ·
      by_cases _hm_76_150 : n ≤ 113
      ·
        by_cases _hm_76_113 : n ≤ 94
        ·
          have _hlo : 76 ≤ n := by omega
          have _hhi : n ≤ 94 := by omega
          interval_cases n
          · exact ⟨5779, by norm_num, by decide, by decide⟩
          · exact ⟨5939, by norm_num, by decide, by decide⟩
          · exact ⟨6089, by norm_num, by decide, by decide⟩
          · exact ⟨6247, by norm_num, by decide, by decide⟩
          · exact ⟨6421, by norm_num, by decide, by decide⟩
          · exact ⟨6563, by norm_num, by decide, by decide⟩
          · exact ⟨6733, by norm_num, by decide, by decide⟩
          · exact ⟨6899, by norm_num, by decide, by decide⟩
          · exact ⟨7057, by norm_num, by decide, by decide⟩
          · exact ⟨7229, by norm_num, by decide, by decide⟩
          · exact ⟨7411, by norm_num, by decide, by decide⟩
          · exact ⟨7573, by norm_num, by decide, by decide⟩
          · exact ⟨7753, by norm_num, by decide, by decide⟩
          · exact ⟨7927, by norm_num, by decide, by decide⟩
          · exact ⟨8101, by norm_num, by decide, by decide⟩
          · exact ⟨8287, by norm_num, by decide, by decide⟩
          · exact ⟨8467, by norm_num, by decide, by decide⟩
          · exact ⟨8663, by norm_num, by decide, by decide⟩
          · exact ⟨8837, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 95 ≤ n := by omega
          have _hhi : n ≤ 113 := by omega
          interval_cases n
          · exact ⟨9029, by norm_num, by decide, by decide⟩
          · exact ⟨9221, by norm_num, by decide, by decide⟩
          · exact ⟨9413, by norm_num, by decide, by decide⟩
          · exact ⟨9613, by norm_num, by decide, by decide⟩
          · exact ⟨9803, by norm_num, by decide, by decide⟩
          · exact ⟨10007, by norm_num, by decide, by decide⟩
          · exact ⟨10211, by norm_num, by decide, by decide⟩
          · exact ⟨10427, by norm_num, by decide, by decide⟩
          · exact ⟨10613, by norm_num, by decide, by decide⟩
          · exact ⟨10831, by norm_num, by decide, by decide⟩
          · exact ⟨11027, by norm_num, by decide, by decide⟩
          · exact ⟨11239, by norm_num, by decide, by decide⟩
          · exact ⟨11467, by norm_num, by decide, by decide⟩
          · exact ⟨11677, by norm_num, by decide, by decide⟩
          · exact ⟨11887, by norm_num, by decide, by decide⟩
          · exact ⟨12101, by norm_num, by decide, by decide⟩
          · exact ⟨12323, by norm_num, by decide, by decide⟩
          · exact ⟨12547, by norm_num, by decide, by decide⟩
          · exact ⟨12781, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_114_150 : n ≤ 132
        ·
          have _hlo : 114 ≤ n := by omega
          have _hhi : n ≤ 132 := by omega
          interval_cases n
          · exact ⟨13001, by norm_num, by decide, by decide⟩
          · exact ⟨13229, by norm_num, by decide, by decide⟩
          · exact ⟨13457, by norm_num, by decide, by decide⟩
          · exact ⟨13691, by norm_num, by decide, by decide⟩
          · exact ⟨13931, by norm_num, by decide, by decide⟩
          · exact ⟨14173, by norm_num, by decide, by decide⟩
          · exact ⟨14401, by norm_num, by decide, by decide⟩
          · exact ⟨14653, by norm_num, by decide, by decide⟩
          · exact ⟨14887, by norm_num, by decide, by decide⟩
          · exact ⟨15131, by norm_num, by decide, by decide⟩
          · exact ⟨15377, by norm_num, by decide, by decide⟩
          · exact ⟨15629, by norm_num, by decide, by decide⟩
          · exact ⟨15877, by norm_num, by decide, by decide⟩
          · exact ⟨16139, by norm_num, by decide, by decide⟩
          · exact ⟨16411, by norm_num, by decide, by decide⟩
          · exact ⟨16649, by norm_num, by decide, by decide⟩
          · exact ⟨16901, by norm_num, by decide, by decide⟩
          · exact ⟨17167, by norm_num, by decide, by decide⟩
          · exact ⟨17431, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 133 ≤ n := by omega
          have _hhi : n ≤ 150 := by omega
          interval_cases n
          · exact ⟨17707, by norm_num, by decide, by decide⟩
          · exact ⟨17957, by norm_num, by decide, by decide⟩
          · exact ⟨18229, by norm_num, by decide, by decide⟩
          · exact ⟨18503, by norm_num, by decide, by decide⟩
          · exact ⟨18773, by norm_num, by decide, by decide⟩
          · exact ⟨19051, by norm_num, by decide, by decide⟩
          · exact ⟨19333, by norm_num, by decide, by decide⟩
          · exact ⟨19603, by norm_num, by decide, by decide⟩
          · exact ⟨19889, by norm_num, by decide, by decide⟩
          · exact ⟨20173, by norm_num, by decide, by decide⟩
          · exact ⟨20477, by norm_num, by decide, by decide⟩
          · exact ⟨20743, by norm_num, by decide, by decide⟩
          · exact ⟨21031, by norm_num, by decide, by decide⟩
          · exact ⟨21317, by norm_num, by decide, by decide⟩
          · exact ⟨21611, by norm_num, by decide, by decide⟩
          · exact ⟨21911, by norm_num, by decide, by decide⟩
          · exact ⟨22229, by norm_num, by decide, by decide⟩
          · exact ⟨22501, by norm_num, by decide, by decide⟩
  ·
    by_cases _hm_151_300 : n ≤ 225
    ·
      by_cases _hm_151_225 : n ≤ 188
      ·
        by_cases _hm_151_188 : n ≤ 169
        ·
          have _hlo : 151 ≤ n := by omega
          have _hhi : n ≤ 169 := by omega
          interval_cases n
          · exact ⟨22807, by norm_num, by decide, by decide⟩
          · exact ⟨23117, by norm_num, by decide, by decide⟩
          · exact ⟨23417, by norm_num, by decide, by decide⟩
          · exact ⟨23719, by norm_num, by decide, by decide⟩
          · exact ⟨24029, by norm_num, by decide, by decide⟩
          · exact ⟨24337, by norm_num, by decide, by decide⟩
          · exact ⟨24659, by norm_num, by decide, by decide⟩
          · exact ⟨24967, by norm_num, by decide, by decide⟩
          · exact ⟨25301, by norm_num, by decide, by decide⟩
          · exact ⟨25601, by norm_num, by decide, by decide⟩
          · exact ⟨25931, by norm_num, by decide, by decide⟩
          · exact ⟨26249, by norm_num, by decide, by decide⟩
          · exact ⟨26573, by norm_num, by decide, by decide⟩
          · exact ⟨26903, by norm_num, by decide, by decide⟩
          · exact ⟨27239, by norm_num, by decide, by decide⟩
          · exact ⟨27581, by norm_num, by decide, by decide⟩
          · exact ⟨27893, by norm_num, by decide, by decide⟩
          · exact ⟨28229, by norm_num, by decide, by decide⟩
          · exact ⟨28571, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 170 ≤ n := by omega
          have _hhi : n ≤ 188 := by omega
          interval_cases n
          · exact ⟨28901, by norm_num, by decide, by decide⟩
          · exact ⟨29243, by norm_num, by decide, by decide⟩
          · exact ⟨29587, by norm_num, by decide, by decide⟩
          · exact ⟨29947, by norm_num, by decide, by decide⟩
          · exact ⟨30293, by norm_num, by decide, by decide⟩
          · exact ⟨30631, by norm_num, by decide, by decide⟩
          · exact ⟨30977, by norm_num, by decide, by decide⟩
          · exact ⟨31333, by norm_num, by decide, by decide⟩
          · exact ⟨31687, by norm_num, by decide, by decide⟩
          · exact ⟨32051, by norm_num, by decide, by decide⟩
          · exact ⟨32401, by norm_num, by decide, by decide⟩
          · exact ⟨32771, by norm_num, by decide, by decide⟩
          · exact ⟨33149, by norm_num, by decide, by decide⟩
          · exact ⟨33493, by norm_num, by decide, by decide⟩
          · exact ⟨33857, by norm_num, by decide, by decide⟩
          · exact ⟨34231, by norm_num, by decide, by decide⟩
          · exact ⟨34603, by norm_num, by decide, by decide⟩
          · exact ⟨34981, by norm_num, by decide, by decide⟩
          · exact ⟨35353, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_189_225 : n ≤ 207
        ·
          have _hlo : 189 ≤ n := by omega
          have _hhi : n ≤ 207 := by omega
          interval_cases n
          · exact ⟨35729, by norm_num, by decide, by decide⟩
          · exact ⟨36107, by norm_num, by decide, by decide⟩
          · exact ⟨36493, by norm_num, by decide, by decide⟩
          · exact ⟨36871, by norm_num, by decide, by decide⟩
          · exact ⟨37253, by norm_num, by decide, by decide⟩
          · exact ⟨37643, by norm_num, by decide, by decide⟩
          · exact ⟨38039, by norm_num, by decide, by decide⟩
          · exact ⟨38431, by norm_num, by decide, by decide⟩
          · exact ⟨38821, by norm_num, by decide, by decide⟩
          · exact ⟨39209, by norm_num, by decide, by decide⟩
          · exact ⟨39607, by norm_num, by decide, by decide⟩
          · exact ⟨40009, by norm_num, by decide, by decide⟩
          · exact ⟨40423, by norm_num, by decide, by decide⟩
          · exact ⟨40813, by norm_num, by decide, by decide⟩
          · exact ⟨41213, by norm_num, by decide, by decide⟩
          · exact ⟨41617, by norm_num, by decide, by decide⟩
          · exact ⟨42043, by norm_num, by decide, by decide⟩
          · exact ⟨42437, by norm_num, by decide, by decide⟩
          · exact ⟨42853, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 208 ≤ n := by omega
          have _hhi : n ≤ 225 := by omega
          interval_cases n
          · exact ⟨43271, by norm_num, by decide, by decide⟩
          · exact ⟨43691, by norm_num, by decide, by decide⟩
          · exact ⟨44101, by norm_num, by decide, by decide⟩
          · exact ⟨44531, by norm_num, by decide, by decide⟩
          · exact ⟨44953, by norm_num, by decide, by decide⟩
          · exact ⟨45377, by norm_num, by decide, by decide⟩
          · exact ⟨45817, by norm_num, by decide, by decide⟩
          · exact ⟨46229, by norm_num, by decide, by decide⟩
          · exact ⟨46663, by norm_num, by decide, by decide⟩
          · exact ⟨47093, by norm_num, by decide, by decide⟩
          · exact ⟨47527, by norm_num, by decide, by decide⟩
          · exact ⟨47963, by norm_num, by decide, by decide⟩
          · exact ⟨48407, by norm_num, by decide, by decide⟩
          · exact ⟨48847, by norm_num, by decide, by decide⟩
          · exact ⟨49297, by norm_num, by decide, by decide⟩
          · exact ⟨49739, by norm_num, by decide, by decide⟩
          · exact ⟨50177, by norm_num, by decide, by decide⟩
          · exact ⟨50627, by norm_num, by decide, by decide⟩
    ·
      by_cases _hm_226_300 : n ≤ 263
      ·
        by_cases _hm_226_263 : n ≤ 244
        ·
          have _hlo : 226 ≤ n := by omega
          have _hhi : n ≤ 244 := by omega
          interval_cases n
          · exact ⟨51109, by norm_num, by decide, by decide⟩
          · exact ⟨51539, by norm_num, by decide, by decide⟩
          · exact ⟨51991, by norm_num, by decide, by decide⟩
          · exact ⟨52453, by norm_num, by decide, by decide⟩
          · exact ⟨52901, by norm_num, by decide, by decide⟩
          · exact ⟨53377, by norm_num, by decide, by decide⟩
          · exact ⟨53831, by norm_num, by decide, by decide⟩
          · exact ⟨54293, by norm_num, by decide, by decide⟩
          · exact ⟨54767, by norm_num, by decide, by decide⟩
          · exact ⟨55229, by norm_num, by decide, by decide⟩
          · exact ⟨55697, by norm_num, by decide, by decide⟩
          · exact ⟨56171, by norm_num, by decide, by decide⟩
          · exact ⟨56659, by norm_num, by decide, by decide⟩
          · exact ⟨57131, by norm_num, by decide, by decide⟩
          · exact ⟨57601, by norm_num, by decide, by decide⟩
          · exact ⟨58099, by norm_num, by decide, by decide⟩
          · exact ⟨58567, by norm_num, by decide, by decide⟩
          · exact ⟨59051, by norm_num, by decide, by decide⟩
          · exact ⟨59539, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 245 ≤ n := by omega
          have _hhi : n ≤ 263 := by omega
          interval_cases n
          · exact ⟨60029, by norm_num, by decide, by decide⟩
          · exact ⟨60521, by norm_num, by decide, by decide⟩
          · exact ⟨61027, by norm_num, by decide, by decide⟩
          · exact ⟨61507, by norm_num, by decide, by decide⟩
          · exact ⟨62003, by norm_num, by decide, by decide⟩
          · exact ⟨62501, by norm_num, by decide, by decide⟩
          · exact ⟨63029, by norm_num, by decide, by decide⟩
          · exact ⟨63521, by norm_num, by decide, by decide⟩
          · exact ⟨64013, by norm_num, by decide, by decide⟩
          · exact ⟨64553, by norm_num, by decide, by decide⟩
          · exact ⟨65027, by norm_num, by decide, by decide⟩
          · exact ⟨65537, by norm_num, by decide, by decide⟩
          · exact ⟨66067, by norm_num, by decide, by decide⟩
          · exact ⟨66569, by norm_num, by decide, by decide⟩
          · exact ⟨67103, by norm_num, by decide, by decide⟩
          · exact ⟨67601, by norm_num, by decide, by decide⟩
          · exact ⟨68141, by norm_num, by decide, by decide⟩
          · exact ⟨68659, by norm_num, by decide, by decide⟩
          · exact ⟨69191, by norm_num, by decide, by decide⟩
      ·
        by_cases _hm_264_300 : n ≤ 282
        ·
          have _hlo : 264 ≤ n := by omega
          have _hhi : n ≤ 282 := by omega
          interval_cases n
          · exact ⟨69697, by norm_num, by decide, by decide⟩
          · exact ⟨70229, by norm_num, by decide, by decide⟩
          · exact ⟨70769, by norm_num, by decide, by decide⟩
          · exact ⟨71293, by norm_num, by decide, by decide⟩
          · exact ⟨71837, by norm_num, by decide, by decide⟩
          · exact ⟨72367, by norm_num, by decide, by decide⟩
          · exact ⟨72901, by norm_num, by decide, by decide⟩
          · exact ⟨73453, by norm_num, by decide, by decide⟩
          · exact ⟨73999, by norm_num, by decide, by decide⟩
          · exact ⟨74531, by norm_num, by decide, by decide⟩
          · exact ⟨75079, by norm_num, by decide, by decide⟩
          · exact ⟨75629, by norm_num, by decide, by decide⟩
          · exact ⟨76207, by norm_num, by decide, by decide⟩
          · exact ⟨76733, by norm_num, by decide, by decide⟩
          · exact ⟨77291, by norm_num, by decide, by decide⟩
          · exact ⟨77849, by norm_num, by decide, by decide⟩
          · exact ⟨78401, by norm_num, by decide, by decide⟩
          · exact ⟨78977, by norm_num, by decide, by decide⟩
          · exact ⟨79531, by norm_num, by decide, by decide⟩
        ·
          have _hlo : 283 ≤ n := by omega
          have _hhi : n ≤ 300 := by omega
          interval_cases n
          · exact ⟨80107, by norm_num, by decide, by decide⟩
          · exact ⟨80657, by norm_num, by decide, by decide⟩
          · exact ⟨81233, by norm_num, by decide, by decide⟩
          · exact ⟨81799, by norm_num, by decide, by decide⟩
          · exact ⟨82373, by norm_num, by decide, by decide⟩
          · exact ⟨82963, by norm_num, by decide, by decide⟩
          · exact ⟨83537, by norm_num, by decide, by decide⟩
          · exact ⟨84121, by norm_num, by decide, by decide⟩
          · exact ⟨84691, by norm_num, by decide, by decide⟩
          · exact ⟨85297, by norm_num, by decide, by decide⟩
          · exact ⟨85853, by norm_num, by decide, by decide⟩
          · exact ⟨86441, by norm_num, by decide, by decide⟩
          · exact ⟨87037, by norm_num, by decide, by decide⟩
          · exact ⟨87623, by norm_num, by decide, by decide⟩
          · exact ⟨88211, by norm_num, by decide, by decide⟩
          · exact ⟨88807, by norm_num, by decide, by decide⟩
          · exact ⟨89413, by norm_num, by decide, by decide⟩
          · exact ⟨90001, by norm_num, by decide, by decide⟩
