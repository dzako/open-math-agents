import OMAReductions.R_oeis_a131629_R2

namespace OMA.P_oeis_a131629_R2_H1

private def M120 : ℕ := 10 ^ 120

private def hasThree : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x => if x = 0 then false else decide (x % 10 = 3) || hasThree fuel (x / 10)

private lemma hasThree_sound : ∀ fuel m, hasThree fuel (m % 10 ^ fuel) = true → 3 ∈ Nat.digits 10 m
  | 0, _, h => by simp [hasThree] at h
  | fuel + 1, m, h => by
    unfold hasThree at h
    by_cases hx : m % 10 ^ (fuel + 1) = 0
    · rw [if_pos hx] at h; exact absurd h (by decide)
    · rw [if_neg hx, Bool.or_eq_true, decide_eq_true_eq] at h
      have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hx
      rw [Nat.digits_def' (by omega) (by omega)]
      have hpow : 10 ^ (fuel + 1) = 10 * 10 ^ fuel := by rw [pow_succ']
      rcases h with h3 | hrest
      · have hmod10 : m % 10 = 3 := by
          have : (m % (10 * 10 ^ fuel)) % 10 = m % 10 := Nat.mod_mod_of_dvd m (dvd_mul_right 10 (10 ^ fuel))
          rw [← hpow] at this
          omega
        rw [hmod10]; exact List.mem_cons_self
      · apply List.mem_cons_of_mem
        apply hasThree_sound fuel (m / 10)
        have hdiv : (m % 10 ^ (fuel + 1)) / 10 = (m / 10) % 10 ^ fuel := by
          rw [hpow, Nat.mod_mul_right_div_self]
        rw [← hdiv]
        exact hrest

private def pow3ModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % M120 else acc
      pow3ModAux fuel ((b * b) % M120) (e / 2) acc'

private def pow3Mod (e : ℕ) : ℕ :=
  pow3ModAux 16 3 e 1

private lemma pow3ModAux_eq : ∀ fuel b e acc, e < 2 ^ fuel →
    pow3ModAux fuel b e acc % M120 = (acc * b ^ e) % M120
  | 0, _, e, acc, hlt => by simp at hlt; simp [pow3ModAux, hlt]
  | fuel + 1, b, e, acc, hlt => by
    unfold pow3ModAux
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [pow3ModAux_eq fuel ((b * b) % M120) (e / 2) _ hdiv_lt]
      have hsq : ((b * b) % M120) ^ (e / 2) % M120 = b ^ (2 * (e / 2)) % M120 := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd]
        have heq : 1 + 2 * (e / 2) = e := by omega
        calc (((acc * b) % M120) * ((b * b) % M120) ^ (e / 2)) % M120
            = ((((acc * b) % M120) % M120) * (((b * b) % M120) ^ (e / 2) % M120)) % M120 := Nat.mul_mod _ _ _
          _ = (((acc * b) % M120) * (b ^ (2 * (e / 2)) % M120)) % M120 := by rw [Nat.mod_mod, hsq]
          _ = (acc * b * b ^ (2 * (e / 2))) % M120 := (Nat.mul_mod _ _ _).symm
          _ = (acc * b ^ e) % M120 := by
              congr 1
              calc acc * b * b ^ (2 * (e / 2)) = acc * (b ^ 1 * b ^ (2 * (e / 2))) := by ring
                _ = acc * b ^ (1 + 2 * (e / 2)) := by rw [pow_add]
                _ = acc * b ^ e := by rw [heq]
      · rw [if_neg hodd]
        have heq : 2 * (e / 2) = e := by omega
        calc (acc * ((b * b) % M120) ^ (e / 2)) % M120
            = ((acc % M120) * (((b * b) % M120) ^ (e / 2) % M120)) % M120 := Nat.mul_mod _ _ _
          _ = ((acc % M120) * (b ^ (2 * (e / 2)) % M120)) % M120 := by rw [hsq]
          _ = (acc * b ^ (2 * (e / 2))) % M120 := (Nat.mul_mod _ _ _).symm
          _ = (acc * b ^ e) % M120 := by rw [heq]

private lemma pow3Mod_lt : ∀ fuel b e acc, acc < M120 → pow3ModAux fuel b e acc < M120
  | 0, _, _, _, hacc => hacc
  | fuel + 1, b, e, acc, hacc => by
    unfold pow3ModAux
    split_ifs with he hodd
    · exact hacc
    · exact pow3Mod_lt fuel _ _ _ (Nat.mod_lt _ (by unfold M120; positivity))
    · exact pow3Mod_lt fuel _ _ _ hacc

private lemma pow3Mod_eq {e : ℕ} (he : e < 2 ^ 16) : 3 ^ e % M120 = pow3Mod e := by
  have h1 := pow3ModAux_eq 16 3 e 1 he
  have h2 : pow3ModAux 16 3 e 1 < M120 := pow3Mod_lt 16 3 e 1 (by unfold M120; decide)
  rw [Nat.mod_eq_of_lt h2, one_mul] at h1
  exact h1.symm

private def checkSteps : ℕ → ℕ → Bool
  | _, 0 => true
  | r, steps + 1 => hasThree 120 r && checkSteps ((3 * r) % M120) steps

private lemma checkSteps_sound : ∀ steps lo k,
    lo ≤ k → k < lo + steps → checkSteps (3 ^ lo % M120) steps = true →
    3 ∈ Nat.digits 10 (3 ^ k)
  | 0, _, _, h1, h2, _ => by omega
  | steps + 1, lo, k, h1, h2, hchk => by
    unfold checkSteps at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hkl : k = lo
    · subst hkl
      exact hasThree_sound 120 (3 ^ k) hchk.1
    · have hmul : (3 * (3 ^ lo % M120)) % M120 = 3 ^ (lo + 1) % M120 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
      rw [hmul] at hchk
      exact checkSteps_sound steps (lo + 1) k (by omega) (by omega) hchk.2

private lemma solve_block {lo steps k : ℕ}
    (h1 : lo ≤ k) (h2 : k < lo + steps)
    (hchk : checkSteps (3 ^ lo % M120) steps = true) :
    3 ∈ Nat.digits 10 (3 ^ k) :=
  checkSteps_sound steps lo k h1 h2 hchk

set_option maxRecDepth 8000 in
private lemma r_eq_85 : pow3Mod 85 = 35917545547686059365808220080151141317043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_85 : checkSteps 35917545547686059365808220080151141317043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_1085 : pow3Mod 1085 = 512227027281946652065197349495753005169212334709519540911580526882026394233146553237230991965085654393422154098655777043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_1085 : checkSteps 512227027281946652065197349495753005169212334709519540911580526882026394233146553237230991965085654393422154098655777043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_2085 : pow3Mod 2085 = 634007978399833106536573118324173757304104414823658416410654780028095356046848110137250246544378907343340464527370237043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_2085 : checkSteps 634007978399833106536573118324173757304104414823658416410654780028095356046848110137250246544378907343340464527370237043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_3085 : pow3Mod 3085 = 251308960037945657332915994945383266868460925335648450196186899176944890660492045745276269500277012063826875437284697043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_3085 : checkSteps 251308960037945657332915994945383266868460925335648450196186899176944890660492045745276269500277012063826875437284697043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_4085 : pow3Mod 4085 = 826412814276012065885615392509491395689284911978591582398367457171688758336649815147147203414283815090813250828399157043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_4085 : checkSteps 826412814276012065885615392509491395689284911978591582398367457171688758336649815147147203414283815090813250828399157043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_5085 : pow3Mod 5085 = 461876963282223847935158453037730176079276360823226667048705365515448816988087717490789603712456139690311454700713617043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_5085 : checkSteps 461876963282223847935158453037730176079276360823226667048705365515448816988087717490789603712456139690311454700713617043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_6085 : pow3Mod 6085 = 71451712793417511553393751542171048952593363372612610225140260314895568384426179382358907396662803458413351054228077043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_6085 : checkSteps 71451712793417511553393751542171048952593363372612610225140260314895568384426179382358907396662803458413351054228077043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_7085 : pow3Mod 7085 = 967579596180718740473497917513407094213981967143223536498407723649603267253856357067077914007715635921290803888942537043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_7085 : checkSteps 967579596180718740473497917513407094213981967143223536498407723649603267253856357067077914007715635921290803888942537043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_8085 : pow3Mod 8085 = 322362369373206912557085072900707353375177562559696215367551988181541777787471546260258850660372496135195677204856997043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_8085 : checkSteps 322362369373206912557085072900707353375177562559696215367551988181541777787471546260258850660372496135195677204856997043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_9085 : pow3Mod 9085 = 557852250977031300987910819224777012958877252948879436807811532164090663916150378922999392990212290286459835001971457043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_9085 : checkSteps 557852250977031300987910819224777012958877252948879436807811532164090663916150378922999392990212290286459835001971457043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_10085 : pow3Mod 10085 = 264448063567558430320868325679362162420518149347469805987761493363907221645731361762047813852381989291495141280285917043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_10085 : checkSteps 264448063567558430320868325679362162420518149347469805987761493363907221645731361762047813852381989291495141280285917043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_11085 : pow3Mod 11085 = 898239173961184870248350370589798265091339438697350466814181143140555523019036291774337231612215646396793460039800377043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_11085 : checkSteps 898239173961184870248350370589798265091339438697350466814181143140555523019036291774337231612215646396793460039800377043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_12085 : pow3Mod 12085 = 714601819187265666996856108267482358283552373681788530712182373490157325147125789753693729867725414778926655280514837043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_12085 : checkSteps 714601819187265666996856108267482358283552373681788530712182373490157325147125789753693729867725414778926655280514837043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_13085 : pow3Mod 13085 = 779832868810423794495130321533492921893193596130272339703399048484262539351395943330227920443964565144546591002429297043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_13085 : checkSteps 779832868810423794495130321533492921893193596130272339703399048484262539351395943330227920443964565144546591002429297043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_14085 : pow3Mod 14085 = 933401387278166877100294453091354567104719978333444649709907826680729129827543166821924321499262503330385131205543757043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_14085 : checkSteps 933401387278166877100294453091354567104719978333444649709907826680729129827543166821924321499262503330385131205543757043 1000 = true := by rfl
set_option maxRecDepth 8000 in
private lemma r_eq_15085 : pow3Mod 15085 = 254350077556077468133843776038421084244417217930294990418823360814962021337227185942947722583331787903254139889858217043 := by rfl
set_option maxRecDepth 8000 in
private lemma chk_15085 : checkSteps 254350077556077468133843776038421084244417217930294990418823360814962021337227185942947722583331787903254139889858217043 916 = true := by rfl

private lemma not_three_84 : ¬ 3 ∈ Nat.digits 10 (3 ^ 84) := by decide

end OMA.P_oeis_a131629_R2_H1

theorem OMA.solution : OMA.R_oeis_a131629_R2.H1 := by
  refine ⟨OMA.P_oeis_a131629_R2_H1.not_three_84, fun k h84 hle => ?_⟩
  by_cases h_8085 : k < 8085
  ·
    by_cases h_4085 : k < 4085
    ·
      by_cases h_2085 : k < 2085
      ·
        by_cases h_1085 : k < 1085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 85) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_85]; exact OMA.P_oeis_a131629_R2_H1.chk_85)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 1085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_1085]; exact OMA.P_oeis_a131629_R2_H1.chk_1085)
      ·
        by_cases h_3085 : k < 3085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 2085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_2085]; exact OMA.P_oeis_a131629_R2_H1.chk_2085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 3085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_3085]; exact OMA.P_oeis_a131629_R2_H1.chk_3085)
    ·
      by_cases h_6085 : k < 6085
      ·
        by_cases h_5085 : k < 5085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 4085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_4085]; exact OMA.P_oeis_a131629_R2_H1.chk_4085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 5085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_5085]; exact OMA.P_oeis_a131629_R2_H1.chk_5085)
      ·
        by_cases h_7085 : k < 7085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 6085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_6085]; exact OMA.P_oeis_a131629_R2_H1.chk_6085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 7085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_7085]; exact OMA.P_oeis_a131629_R2_H1.chk_7085)
  ·
    by_cases h_12085 : k < 12085
    ·
      by_cases h_10085 : k < 10085
      ·
        by_cases h_9085 : k < 9085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 8085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_8085]; exact OMA.P_oeis_a131629_R2_H1.chk_8085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 9085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_9085]; exact OMA.P_oeis_a131629_R2_H1.chk_9085)
      ·
        by_cases h_11085 : k < 11085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 10085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_10085]; exact OMA.P_oeis_a131629_R2_H1.chk_10085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 11085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_11085]; exact OMA.P_oeis_a131629_R2_H1.chk_11085)
    ·
      by_cases h_14085 : k < 14085
      ·
        by_cases h_13085 : k < 13085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 12085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_12085]; exact OMA.P_oeis_a131629_R2_H1.chk_12085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 13085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_13085]; exact OMA.P_oeis_a131629_R2_H1.chk_13085)
      ·
        by_cases h_15085 : k < 15085
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 14085) (steps := 1000) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_14085]; exact OMA.P_oeis_a131629_R2_H1.chk_14085)
        ·
          exact OMA.P_oeis_a131629_R2_H1.solve_block (lo := 15085) (steps := 916) (by omega) (by omega) (by rw [OMA.P_oeis_a131629_R2_H1.pow3Mod_eq (by decide), OMA.P_oeis_a131629_R2_H1.r_eq_15085]; exact OMA.P_oeis_a131629_R2_H1.chk_15085)
