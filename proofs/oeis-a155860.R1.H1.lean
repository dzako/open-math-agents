import OMAReductions.R_oeis_a155860_R1

namespace OMA.A155860Certificate

private def Claim (n : ℕ) : Prop :=
  ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ p + 2 ^ x + 3 * 2 ^ y = n

private theorem block11 (n : ℕ) (hl : 11 ≤ n) (hu : n ≤ 26) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨3, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 12) odd).elim
  · exact ⟨5, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 14) odd).elim
  · exact ⟨7, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 16) odd).elim
  · exact ⟨3, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 18) odd).elim
  · exact ⟨11, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 20) odd).elim
  · exact ⟨13, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 22) odd).elim
  · exact ⟨13, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 24) odd).elim
  · exact ⟨17, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 26) odd).elim

private theorem block27 (n : ℕ) (hl : 27 ≤ n) (hu : n ≤ 42) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨19, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 28) odd).elim
  · exact ⟨3, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 30) odd).elim
  · exact ⟨23, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 32) odd).elim
  · exact ⟨19, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 34) odd).elim
  · exact ⟨19, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 36) odd).elim
  · exact ⟨29, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 38) odd).elim
  · exact ⟨31, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 40) odd).elim
  · exact ⟨31, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 42) odd).elim

private theorem block43 (n : ℕ) (hl : 43 ≤ n) (hu : n ≤ 58) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨29, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 44) odd).elim
  · exact ⟨37, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 46) odd).elim
  · exact ⟨37, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 48) odd).elim
  · exact ⟨41, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 50) odd).elim
  · exact ⟨43, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 52) odd).elim
  · exact ⟨3, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 54) odd).elim
  · exact ⟨47, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 56) odd).elim
  · exact ⟨43, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 58) odd).elim

private theorem block59 (n : ℕ) (hl : 59 ≤ n) (hu : n ≤ 74) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨43, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 60) odd).elim
  · exact ⟨53, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 62) odd).elim
  · exact ⟨37, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 64) odd).elim
  · exact ⟨37, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 66) odd).elim
  · exact ⟨59, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 68) odd).elim
  · exact ⟨61, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 70) odd).elim
  · exact ⟨61, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 72) odd).elim
  · exact ⟨59, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 74) odd).elim

private theorem block75 (n : ℕ) (hl : 75 ≤ n) (hu : n ≤ 90) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨67, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 76) odd).elim
  · exact ⟨67, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 78) odd).elim
  · exact ⟨71, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 80) odd).elim
  · exact ⟨73, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 82) odd).elim
  · exact ⟨73, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 84) odd).elim
  · exact ⟨71, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 86) odd).elim
  · exact ⟨79, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 88) odd).elim
  · exact ⟨79, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 90) odd).elim

private theorem block91 (n : ℕ) (hl : 91 ≤ n) (hu : n ≤ 106) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨83, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 92) odd).elim
  · exact ⟨79, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 94) odd).elim
  · exact ⟨79, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 96) odd).elim
  · exact ⟨89, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 98) odd).elim
  · exact ⟨73, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 100) odd).elim
  · exact ⟨3, 1, 5, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 102) odd).elim
  · exact ⟨89, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 104) odd).elim
  · exact ⟨97, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 106) odd).elim

private theorem block107 (n : ℕ) (hl : 107 ≤ n) (hu : n ≤ 122) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨97, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 108) odd).elim
  · exact ⟨101, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 110) odd).elim
  · exact ⟨103, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 112) odd).elim
  · exact ⟨103, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 114) odd).elim
  · exact ⟨107, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 116) odd).elim
  · exact ⟨109, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 118) odd).elim
  · exact ⟨109, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 120) odd).elim
  · exact ⟨113, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 122) odd).elim

private theorem block123 (n : ℕ) (hl : 123 ≤ n) (hu : n ≤ 138) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨109, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 124) odd).elim
  · exact ⟨109, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 126) odd).elim
  · exact ⟨113, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 128) odd).elim
  · exact ⟨103, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 130) odd).elim
  · exact ⟨103, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 132) odd).elim
  · exact ⟨107, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 134) odd).elim
  · exact ⟨127, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 136) odd).elim
  · exact ⟨127, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 138) odd).elim

private theorem block139 (n : ℕ) (hl : 139 ≤ n) (hu : n ≤ 154) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨131, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 140) odd).elim
  · exact ⟨127, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 142) odd).elim
  · exact ⟨127, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 144) odd).elim
  · exact ⟨137, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 146) odd).elim
  · exact ⟨139, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 148) odd).elim
  · exact ⟨139, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 150) odd).elim
  · exact ⟨137, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 152) odd).elim
  · exact ⟨139, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 154) odd).elim

private theorem block155 (n : ℕ) (hl : 155 ≤ n) (hu : n ≤ 170) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨139, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 156) odd).elim
  · exact ⟨149, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 158) odd).elim
  · exact ⟨151, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 160) odd).elim
  · exact ⟨151, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 162) odd).elim
  · exact ⟨149, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 164) odd).elim
  · exact ⟨157, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 166) odd).elim
  · exact ⟨157, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 168) odd).elim
  · exact ⟨71, 1, 5, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 170) odd).elim

private theorem block171 (n : ℕ) (hl : 171 ≤ n) (hu : n ≤ 186) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨163, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 172) odd).elim
  · exact ⟨163, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 174) odd).elim
  · exact ⟨167, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 176) odd).elim
  · exact ⟨163, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 178) odd).elim
  · exact ⟨163, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 180) odd).elim
  · exact ⟨173, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 182) odd).elim
  · exact ⟨157, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 184) odd).elim
  · exact ⟨157, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 186) odd).elim

private theorem block187 (n : ℕ) (hl : 187 ≤ n) (hu : n ≤ 202) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨179, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 188) odd).elim
  · exact ⟨181, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 190) odd).elim
  · exact ⟨181, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 192) odd).elim
  · exact ⟨179, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 194) odd).elim
  · exact ⟨181, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 196) odd).elim
  · exact ⟨3, 1, 6, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 198) odd).elim
  · exact ⟨191, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 200) odd).elim
  · exact ⟨193, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 202) odd).elim

private theorem block203 (n : ℕ) (hl : 203 ≤ n) (hu : n ≤ 218) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨193, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 204) odd).elim
  · exact ⟨197, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 206) odd).elim
  · exact ⟨199, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 208) odd).elim
  · exact ⟨199, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 210) odd).elim
  · exact ⟨197, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 212) odd).elim
  · exact ⟨199, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 214) odd).elim
  · exact ⟨199, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 216) odd).elim
  · exact ⟨191, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 218) odd).elim

private theorem block219 (n : ℕ) (hl : 219 ≤ n) (hu : n ≤ 234) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨211, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 220) odd).elim
  · exact ⟨211, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 222) odd).elim
  · exact ⟨197, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 224) odd).elim
  · exact ⟨211, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 226) odd).elim
  · exact ⟨211, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 228) odd).elim
  · exact ⟨179, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 230) odd).elim
  · exact ⟨223, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 232) odd).elim
  · exact ⟨223, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 234) odd).elim

private theorem block235 (n : ℕ) (hl : 235 ≤ n) (hu : n ≤ 250) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨227, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 236) odd).elim
  · exact ⟨229, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 238) odd).elim
  · exact ⟨229, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 240) odd).elim
  · exact ⟨233, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 242) odd).elim
  · exact ⟨229, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 244) odd).elim
  · exact ⟨229, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 246) odd).elim
  · exact ⟨239, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 248) odd).elim
  · exact ⟨241, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 250) odd).elim

private theorem block251 (n : ℕ) (hl : 251 ≤ n) (hu : n ≤ 266) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨241, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 252) odd).elim
  · exact ⟨239, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 254) odd).elim
  · exact ⟨241, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 256) odd).elim
  · exact ⟨241, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 258) odd).elim
  · exact ⟨251, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 260) odd).elim
  · exact ⟨211, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 262) odd).elim
  · exact ⟨211, 2, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 264) odd).elim
  · exact ⟨257, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 266) odd).elim

private theorem block267 (n : ℕ) (hl : 267 ≤ n) (hu : n ≤ 282) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨241, 1, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 268) odd).elim
  · exact ⟨241, 2, 3, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 270) odd).elim
  · exact ⟨263, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 272) odd).elim
  · exact ⟨223, 1, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 274) odd).elim
  · exact ⟨223, 2, 4, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 276) odd).elim
  · exact ⟨269, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 278) odd).elim
  · exact ⟨271, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 280) odd).elim
  · exact ⟨271, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 282) odd).elim

private theorem block283 (n : ℕ) (hl : 283 ≤ n) (hu : n ≤ 298) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨269, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 284) odd).elim
  · exact ⟨277, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 286) odd).elim
  · exact ⟨277, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 288) odd).elim
  · exact ⟨281, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 290) odd).elim
  · exact ⟨283, 1, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 292) odd).elim
  · exact ⟨283, 2, 1, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 294) odd).elim
  · exact ⟨281, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 296) odd).elim
  · exact ⟨283, 1, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 298) odd).elim

private theorem block299 (n : ℕ) (hl : 299 ≤ n) (hu : n ≤ 300) (odd : Odd n) : Claim n := by
  interval_cases n
  · exact ⟨283, 2, 2, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩
  · exact ((by decide : ¬ Odd 300) odd).elim

theorem bounded : OMA.R_oeis_a155860_R1.H1 := by
  intro n hi odd lo
  obtain h11 | h27 | h43 | h59 | h75 | h91 | h107 | h123 | h139 | h155 | h171 | h187 | h203 | h219 | h235 | h251 | h267 | h283 | h299 :
    (11 ≤ n ∧ n ≤ 26) ∨ (27 ≤ n ∧ n ≤ 42) ∨ (43 ≤ n ∧ n ≤ 58) ∨ (59 ≤ n ∧ n ≤ 74) ∨ (75 ≤ n ∧ n ≤ 90) ∨ (91 ≤ n ∧ n ≤ 106) ∨ (107 ≤ n ∧ n ≤ 122) ∨ (123 ≤ n ∧ n ≤ 138) ∨ (139 ≤ n ∧ n ≤ 154) ∨ (155 ≤ n ∧ n ≤ 170) ∨ (171 ≤ n ∧ n ≤ 186) ∨ (187 ≤ n ∧ n ≤ 202) ∨ (203 ≤ n ∧ n ≤ 218) ∨ (219 ≤ n ∧ n ≤ 234) ∨ (235 ≤ n ∧ n ≤ 250) ∨ (251 ≤ n ∧ n ≤ 266) ∨ (267 ≤ n ∧ n ≤ 282) ∨ (283 ≤ n ∧ n ≤ 298) ∨ (299 ≤ n ∧ n ≤ 300) := by omega
  · exact block11 n h11.1 h11.2 odd
  · exact block27 n h27.1 h27.2 odd
  · exact block43 n h43.1 h43.2 odd
  · exact block59 n h59.1 h59.2 odd
  · exact block75 n h75.1 h75.2 odd
  · exact block91 n h91.1 h91.2 odd
  · exact block107 n h107.1 h107.2 odd
  · exact block123 n h123.1 h123.2 odd
  · exact block139 n h139.1 h139.2 odd
  · exact block155 n h155.1 h155.2 odd
  · exact block171 n h171.1 h171.2 odd
  · exact block187 n h187.1 h187.2 odd
  · exact block203 n h203.1 h203.2 odd
  · exact block219 n h219.1 h219.2 odd
  · exact block235 n h235.1 h235.2 odd
  · exact block251 n h251.1 h251.2 odd
  · exact block267 n h267.1 h267.2 odd
  · exact block283 n h283.1 h283.2 odd
  · exact block299 n h299.1 h299.2 odd

end OMA.A155860Certificate

theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := OMA.A155860Certificate.bounded
