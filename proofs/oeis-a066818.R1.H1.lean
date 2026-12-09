import OMAReductions.R_oeis_a066818_R1

open OMA.S_oeis_a066818
private def trial (p d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if p < d*d then true else decide (p % d ≠ 0) && trial p (d+1) k

private theorem trial_ok (p d k : ℕ) : trial p d k = true ↔
    ∀ m : ℕ, d ≤ m → m < d+k → m*m ≤ p → p % m ≠ 0 := by
  induction k generalizing d with
  | zero =>
    simp only [trial, Nat.add_zero, true_iff]
    intro m hm hn
    omega
  | succ k ih =>
    simp only [trial]
    split
    · rename_i h
      constructor
      · intro _ m hm _ hs
        exact False.elim ((not_le_of_gt h) (le_trans (Nat.mul_le_mul hm hm) hs))
      · intro _
        rfl
    · rename_i h
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hd, hr⟩ m hm hk hs
        by_cases he : m = d
        · simpa only [he] using hd
        · exact hr m (by omega) (by omega) hs
      · intro ha
        exact ⟨ha d (by omega) (by omega) (by omega),
          fun m hm hk hs => ha m (by omega) (by omega) hs⟩

private def fp (p : ℕ) : Prop := 2 ≤ p ∧ trial p 2 178 = true
private instance (p : ℕ) : Decidable (fp p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ trial p 2 178 = true))

private theorem fp_ok {p : ℕ} (h : p < 32400) : fp p ↔ p.Prime := by
  unfold fp
  rw [Nat.prime_def_le_sqrt, trial_ok]
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨hp, fun m hm hs hd => ?_⟩
    have he : m*m ≤ p := Nat.le_sqrt.mp hs
    have hb : m < 2+178 := by
      by_contra hn
      have hh := Nat.mul_le_mul (show 180 ≤ m by omega) (show 180 ≤ m by omega)
      omega
    exact ht m hm hb he (Nat.dvd_iff_mod_eq_zero.mp hd)
  · rintro ⟨hp, ht⟩
    exact ⟨hp, fun m hm _ hs hd => ht m hm (Nat.le_sqrt.mpr hs) (Nat.dvd_iff_mod_eq_zero.mpr hd)⟩

private def primeProd : ℕ := 5258917280066577037394514088408720125757346494218539473917810774946593226890546681526700894629830225792616766155699755460633001852290830648292452381963392715685195021057841830631840931602082297771652765150467404672385681034027244032454342569820809264625449482662516836642611844147661670962560926707855607993709274824271486980397841333096463150063796843001874574838365073376066456175817718534230552802333575606394737035877814747607166293253421454473129545823789924299579399266316799021308814243228136971878411948323211381743918162992450469666600816271569169489372030891207118001102762440973844805363336887781240359692341625375793363982862072064961267893511836036419866830889039527775702871986960192641134658241743580712148001503345483729127724514372311449878980052046205293826823202294422645715801872473926749996511094687647231261168469831937623383437575905077872921690136869547809547290016406309639166698921805471702777183772154670585710078898639906246997309552618564293020858407152192265297614814310785792080967793402853370911000878564203083641693937206194247730247885616607488013731026816207664479797486420746070349848935495570061247690238906308132046998665285969177296380070481921644951637298472620079795552627620563153309420538821291684379019018863672277563785393227884922391561951907578756074826588618382243244832419111027426430050471524273214820825137649
private def prodInv : ℕ := 395637233800015250275397055625805732779839307309586686808601164340910401861294033877062590359760590174465507467007741212717459286627664069530444052941403424000871283894154170152806218670051236584557253778062601473729737983728612632923099809163362591230366410514111807497258994371204274523536159635325027360621791885291061464849

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8000 in
private theorem inverse_ok : (prodInv * primeProd) % Nat.factorial 179 = 1 := by
  decide +kernel

private def wGood (p : ℕ) : Prop := p < 32400 ∧
  ((179 < p ∧ primeProd % p = 0) ∨ (p ≤ 179 ∧ fp p))
private instance (p : ℕ) : Decidable (wGood p) :=
  inferInstanceAs (Decidable (p < 32400 ∧ ((179 < p ∧ primeProd % p = 0) ∨ (p ≤ 179 ∧ fp p))))

private theorem wGood_prime {p : ℕ} (h : wGood p) : p.Prime := by
  rcases h with ⟨hb, ⟨h0, hp⟩ | ⟨_, hp⟩⟩
  · apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, fun m hm hs hn => ?_⟩
    have he : m*m ≤ p := Nat.le_sqrt.mp hs
    have hb' : m ≤ 179 := by
      by_contra ht
      have hh := Nat.mul_le_mul (show 180 ≤ m by omega) (show 180 ≤ m by omega)
      omega
    have hf : m ∣ Nat.factorial 179 := Nat.dvd_factorial (by omega) hb'
    have hp' : p ∣ primeProd := Nat.dvd_iff_mod_eq_zero.mpr hp
    have hd : m ∣ prodInv * primeProd := Nat.dvd_mul_left_of_dvd (hn.trans hp') _
    have h1 := (Nat.dvd_mod_iff hf).mpr hd
    rw [inverse_ok, Nat.dvd_one] at h1
    omega
  · exact (fp_ok hb).mp hp


private def cand (p : ℕ) : Prop := p.Prime ∧ (2*p+1).Prime
private instance (p : ℕ) : Decidable (cand p) := inferInstanceAs (Decidable (p.Prime ∧ (2*p+1).Prime))

private def fastCand (p : ℕ) : Prop := fp p ∧ fp (2*p+1)
private instance (p : ℕ) : Decidable (fastCand p) :=
  inferInstanceAs (Decidable (fp p ∧ fp (2*p+1)))
private theorem fastCand_ok {p : ℕ} (h : p < 16000) : fastCand p ↔ cand p := by
  unfold fastCand cand
  rw [fp_ok (by omega : p < 32400), fp_ok (by omega : 2*p+1 < 32400)]

private def pr (i : ℕ) := (#[2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511] : Array ℕ).getD i 0
private def sums (k : ℕ) := (#[0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946] : Array ℕ).getD k 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem headOk : cand (pr 0) ∧ Nat.count cand (pr 0) = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem stepOk : ∀ i : Fin 50,
    pr i.val < pr (i.val+1) ∧ pr (i.val+1) < 16000 ∧ fastCand (pr (i.val+1)) ∧
      (∀ j : Fin (pr (i.val+1)-(pr i.val+1)), ¬ fastCand (pr i.val+1+j.val)) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem sumOk : ∀ i : Fin 51, sums (i.val+1) = sums i.val + pr i.val := by
  decide +kernel

private theorem rank (i : ℕ) (hi : i < 51) : cand (pr i) ∧ Nat.count cand (pr i) = i := by
  induction i with
  | zero => exact headOk
  | succ i ih =>
    obtain ⟨hp, hc⟩ := ih (by omega)
    obtain ⟨hle, hbound, hq, hz⟩ := stepOk ⟨i, by omega⟩
    change pr i < pr (i+1) at hle
    change pr (i+1) < 16000 at hbound
    have e : pr i + 1 + (pr (i+1) - (pr i + 1)) = pr (i+1) := by omega
    have hg : Nat.count (fun j => cand (pr i+1+j)) (pr (i+1) - (pr i+1)) = 0 := by
      apply Nat.count_of_forall_not
      intro j hj hjc
      exact hz ⟨j,hj⟩ ((fastCand_ok (by omega : pr i + 1 + j < 16000)).2 hjc)
    have hs : Nat.count cand (pr i + 1) = i + 1 := by
      rw [Nat.count_succ, if_pos hp, hc]
    refine ⟨(fastCand_ok hbound).1 hq, ?_⟩
    calc
      Nat.count cand (pr (i+1)) =
          Nat.count cand (pr i + 1 + (pr (i+1) - (pr i + 1))) := congrArg _ e.symm
      _ = i+1 := by rw [Nat.count_add, hs, hg, Nat.add_zero]

private theorem sum_eq (k : ℕ) (hk : k ≤ 51) : (∑ i ∈ Finset.range k, sg i) = sums k := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; decide +kernel
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), sumOk ⟨k,by omega⟩]
    congr 1
    obtain ⟨hp, hc⟩ := rank k (by omega)
    change Nat.nth cand k = pr k
    simpa only [hc] using (Nat.nth_count hp)

private def wit_1 (i : ℕ) := (#[1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2, 3, 6, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1 : ∀ i : Fin 36,
    0 < wit_1 i.val ∧ wit_1 i.val ≤ 51 ∧
      wGood (i.val + 1 + sums (wit_1 i.val)) := by
  decide +kernel
private theorem check_1 (i : Fin 36) :
    0 < wit_1 i.val ∧ wit_1 i.val ≤ 51 ∧ (i.val + 1 + sums (wit_1 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_37 (i : ℕ) := (#[3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 10, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_37 : ∀ i : Fin 36,
    0 < wit_37 i.val ∧ wit_37 i.val ≤ 51 ∧
      wGood (i.val + 37 + sums (wit_37 i.val)) := by
  decide +kernel
private theorem check_37 (i : Fin 36) :
    0 < wit_37 i.val ∧ wit_37 i.val ≤ 51 ∧ (i.val + 37 + sums (wit_37 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_37 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_73 (i : ℕ) := (#[3, 2, 15, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 4, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_73 : ∀ i : Fin 36,
    0 < wit_73 i.val ∧ wit_73 i.val ≤ 51 ∧
      wGood (i.val + 73 + sums (wit_73 i.val)) := by
  decide +kernel
private theorem check_73 (i : Fin 36) :
    0 < wit_73 i.val ∧ wit_73 i.val ≤ 51 ∧ (i.val + 73 + sums (wit_73 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_73 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_109 (i : ℕ) := (#[7, 4, 1, 16, 5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_109 : ∀ i : Fin 36,
    0 < wit_109 i.val ∧ wit_109 i.val ≤ 51 ∧
      wGood (i.val + 109 + sums (wit_109 i.val)) := by
  decide +kernel
private theorem check_109 (i : Fin 36) :
    0 < wit_109 i.val ∧ wit_109 i.val ≤ 51 ∧ (i.val + 109 + sums (wit_109 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_109 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_145 (i : ℕ) := (#[21, 2, 1, 10, 1, 6, 9, 2, 3, 6, 1, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2, 1, 4, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_145 : ∀ i : Fin 36,
    0 < wit_145 i.val ∧ wit_145 i.val ≤ 51 ∧
      wGood (i.val + 145 + sums (wit_145 i.val)) := by
  decide +kernel
private theorem check_145 (i : Fin 36) :
    0 < wit_145 i.val ∧ wit_145 i.val ≤ 51 ∧ (i.val + 145 + sums (wit_145 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_145 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_181 (i : ℕ) := (#[3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2, 7, 2, 1, 6, 1, 6, 7, 8, 3, 4, 7, 6, 43, 2, 5, 4, 1, 6, 9, 4, 3, 12, 13, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_181 : ∀ i : Fin 36,
    0 < wit_181 i.val ∧ wit_181 i.val ≤ 51 ∧
      wGood (i.val + 181 + sums (wit_181 i.val)) := by
  decide +kernel
private theorem check_181 (i : Fin 36) :
    0 < wit_181 i.val ∧ wit_181 i.val ≤ 51 ∧ (i.val + 181 + sums (wit_181 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_181 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_217 (i : ℕ) := (#[3, 2, 3, 4, 1, 2, 3, 2, 1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6, 3, 4, 33, 6, 7, 2, 3, 4, 1, 4, 19, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_217 : ∀ i : Fin 36,
    0 < wit_217 i.val ∧ wit_217 i.val ≤ 51 ∧
      wGood (i.val + 217 + sums (wit_217 i.val)) := by
  decide +kernel
private theorem check_217 (i : Fin 36) :
    0 < wit_217 i.val ∧ wit_217 i.val ≤ 51 ∧ (i.val + 217 + sums (wit_217 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_217 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_253 (i : ℕ) := (#[3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2, 3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_253 : ∀ i : Fin 36,
    0 < wit_253 i.val ∧ wit_253 i.val ≤ 51 ∧
      wGood (i.val + 253 + sums (wit_253 i.val)) := by
  decide +kernel
private theorem check_253 (i : Fin 36) :
    0 < wit_253 i.val ∧ wit_253 i.val ≤ 51 ∧ (i.val + 253 + sums (wit_253 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_253 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_289 (i : ℕ) := (#[43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8, 3, 10, 5, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_289 : ∀ i : Fin 36,
    0 < wit_289 i.val ∧ wit_289 i.val ≤ 51 ∧
      wGood (i.val + 289 + sums (wit_289 i.val)) := by
  decide +kernel
private theorem check_289 (i : Fin 36) :
    0 < wit_289 i.val ∧ wit_289 i.val ≤ 51 ∧ (i.val + 289 + sums (wit_289 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_289 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_325 (i : ℕ) := (#[7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6, 3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16, 1, 4, 5, 2, 15, 8, 1, 4, 11, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_325 : ∀ i : Fin 36,
    0 < wit_325 i.val ∧ wit_325 i.val ≤ 51 ∧
      wGood (i.val + 325 + sums (wit_325 i.val)) := by
  decide +kernel
private theorem check_325 (i : Fin 36) :
    0 < wit_325 i.val ∧ wit_325 i.val ≤ 51 ∧ (i.val + 325 + sums (wit_325 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_325 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_361 (i : ℕ) := (#[13, 2, 3, 12, 1, 6, 9, 2, 3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2, 7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_361 : ∀ i : Fin 36,
    0 < wit_361 i.val ∧ wit_361 i.val ≤ 51 ∧
      wGood (i.val + 361 + sums (wit_361 i.val)) := by
  decide +kernel
private theorem check_361 (i : Fin 36) :
    0 < wit_361 i.val ∧ wit_361 i.val ≤ 51 ∧ (i.val + 361 + sums (wit_361 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_361 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_397 (i : ℕ) := (#[9, 4, 1, 4, 11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_397 : ∀ i : Fin 36,
    0 < wit_397 i.val ∧ wit_397 i.val ≤ 51 ∧
      wGood (i.val + 397 + sums (wit_397 i.val)) := by
  decide +kernel
private theorem check_397 (i : Fin 36) :
    0 < wit_397 i.val ∧ wit_397 i.val ≤ 51 ∧ (i.val + 397 + sums (wit_397 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_397 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_433 (i : ℕ) := (#[3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6, 7, 6, 3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8, 1, 4, 11, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_433 : ∀ i : Fin 36,
    0 < wit_433 i.val ∧ wit_433 i.val ≤ 51 ∧
      wGood (i.val + 433 + sums (wit_433 i.val)) := by
  decide +kernel
private theorem check_433 (i : Fin 36) :
    0 < wit_433 i.val ∧ wit_433 i.val ≤ 51 ∧ (i.val + 433 + sums (wit_433 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_433 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_469 (i : ℕ) := (#[3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8, 3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6, 1, 2, 3, 4, 1, 4, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_469 : ∀ i : Fin 36,
    0 < wit_469 i.val ∧ wit_469 i.val ≤ 51 ∧
      wGood (i.val + 469 + sums (wit_469 i.val)) := by
  decide +kernel
private theorem check_469 (i : Fin 36) :
    0 < wit_469 i.val ∧ wit_469 i.val ≤ 51 ∧ (i.val + 469 + sums (wit_469 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_469 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_505 (i : ℕ) := (#[7, 8, 1, 12, 37, 8, 3, 14, 3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6, 7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_505 : ∀ i : Fin 36,
    0 < wit_505 i.val ∧ wit_505 i.val ≤ 51 ∧
      wGood (i.val + 505 + sums (wit_505 i.val)) := by
  decide +kernel
private theorem check_505 (i : Fin 36) :
    0 < wit_505 i.val ∧ wit_505 i.val ≤ 51 ∧ (i.val + 505 + sums (wit_505 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_505 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_541 (i : ℕ) := (#[13, 2, 5, 6, 1, 6, 3, 4, 5, 4, 13, 2, 3, 14, 1, 4, 5, 2, 3, 8, 1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_541 : ∀ i : Fin 36,
    0 < wit_541 i.val ∧ wit_541 i.val ≤ 51 ∧
      wGood (i.val + 541 + sums (wit_541 i.val)) := by
  decide +kernel
private theorem check_541 (i : Fin 36) :
    0 < wit_541 i.val ∧ wit_541 i.val ≤ 51 ∧ (i.val + 541 + sums (wit_541 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_541 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_577 (i : ℕ) := (#[3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4, 43, 2, 7, 2, 1, 4, 1, 6, 19, 2, 3, 6, 1, 8, 3, 2, 3, 4, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_577 : ∀ i : Fin 36,
    0 < wit_577 i.val ∧ wit_577 i.val ≤ 51 ∧
      wGood (i.val + 577 + sums (wit_577 i.val)) := by
  decide +kernel
private theorem check_577 (i : Fin 36) :
    0 < wit_577 i.val ∧ wit_577 i.val ≤ 51 ∧ (i.val + 577 + sums (wit_577 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_577 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_613 (i : ℕ) := (#[7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14, 7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 6, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_613 : ∀ i : Fin 36,
    0 < wit_613 i.val ∧ wit_613 i.val ≤ 51 ∧
      wGood (i.val + 613 + sums (wit_613 i.val)) := by
  decide +kernel
private theorem check_613 (i : Fin 36) :
    0 < wit_613 i.val ∧ wit_613 i.val ≤ 51 ∧ (i.val + 613 + sums (wit_613 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_613 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_649 (i : ℕ) := (#[3, 22, 1, 4, 13, 2, 7, 2, 1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2, 3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_649 : ∀ i : Fin 36,
    0 < wit_649 i.val ∧ wit_649 i.val ≤ 51 ∧
      wGood (i.val + 649 + sums (wit_649 i.val)) := by
  decide +kernel
private theorem check_649 (i : Fin 36) :
    0 < wit_649 i.val ∧ wit_649 i.val ≤ 51 ∧ (i.val + 649 + sums (wit_649 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_649 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_685 (i : ℕ) := (#[15, 2, 9, 4, 1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6, 11, 14, 9, 2, 15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_685 : ∀ i : Fin 36,
    0 < wit_685 i.val ∧ wit_685 i.val ≤ 51 ∧
      wGood (i.val + 685 + sums (wit_685 i.val)) := by
  decide +kernel
private theorem check_685 (i : Fin 36) :
    0 < wit_685 i.val ∧ wit_685 i.val ≤ 51 ∧ (i.val + 685 + sums (wit_685 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_685 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_721 (i : ℕ) := (#[9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4, 1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6, 3, 2, 5, 6, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_721 : ∀ i : Fin 36,
    0 < wit_721 i.val ∧ wit_721 i.val ≤ 51 ∧
      wGood (i.val + 721 + sums (wit_721 i.val)) := by
  decide +kernel
private theorem check_721 (i : Fin 36) :
    0 < wit_721 i.val ∧ wit_721 i.val ≤ 51 ∧ (i.val + 721 + sums (wit_721 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_721 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_757 (i : ℕ) := (#[19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2, 7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6, 1, 6, 3, 4, 9, 4, 17, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_757 : ∀ i : Fin 36,
    0 < wit_757 i.val ∧ wit_757 i.val ≤ 51 ∧
      wGood (i.val + 757 + sums (wit_757 i.val)) := by
  decide +kernel
private theorem check_757 (i : Fin 36) :
    0 < wit_757 i.val ∧ wit_757 i.val ≤ 51 ∧ (i.val + 757 + sums (wit_757 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_757 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_793 (i : ℕ) := (#[7, 16, 1, 24, 7, 12, 3, 4, 3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_793 : ∀ i : Fin 36,
    0 < wit_793 i.val ∧ wit_793 i.val ≤ 51 ∧
      wGood (i.val + 793 + sums (wit_793 i.val)) := by
  decide +kernel
private theorem check_793 (i : Fin 36) :
    0 < wit_793 i.val ∧ wit_793 i.val ≤ 51 ∧ (i.val + 793 + sums (wit_793 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_793 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_829 (i : ℕ) := (#[3, 8, 11, 4, 5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2, 3, 12, 1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_829 : ∀ i : Fin 36,
    0 < wit_829 i.val ∧ wit_829 i.val ≤ 51 ∧
      wGood (i.val + 829 + sums (wit_829 i.val)) := by
  decide +kernel
private theorem check_829 (i : Fin 36) :
    0 < wit_829 i.val ∧ wit_829 i.val ≤ 51 ∧ (i.val + 829 + sums (wit_829 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_829 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_865 (i : ℕ) := (#[13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8, 3, 4, 7, 12] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_865 : ∀ i : Fin 36,
    0 < wit_865 i.val ∧ wit_865 i.val ≤ 51 ∧
      wGood (i.val + 865 + sums (wit_865 i.val)) := by
  decide +kernel
private theorem check_865 (i : Fin 36) :
    0 < wit_865 i.val ∧ wit_865 i.val ≤ 51 ∧ (i.val + 865 + sums (wit_865 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_865 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_901 (i : ℕ) := (#[3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14, 9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12, 11, 8, 3, 2, 5, 16, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_901 : ∀ i : Fin 36,
    0 < wit_901 i.val ∧ wit_901 i.val ≤ 51 ∧
      wGood (i.val + 901 + sums (wit_901 i.val)) := by
  decide +kernel
private theorem check_901 (i : Fin 36) :
    0 < wit_901 i.val ∧ wit_901 i.val ≤ 51 ∧ (i.val + 901 + sums (wit_901 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_901 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_937 (i : ℕ) := (#[3, 10, 1, 6, 13, 2, 3, 10, 1, 4, 5, 2, 7, 4, 1, 10, 5, 14, 7, 4, 3, 6, 17, 6, 3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_937 : ∀ i : Fin 36,
    0 < wit_937 i.val ∧ wit_937 i.val ≤ 51 ∧
      wGood (i.val + 937 + sums (wit_937 i.val)) := by
  decide +kernel
private theorem check_937 (i : Fin 36) :
    0 < wit_937 i.val ∧ wit_937 i.val ≤ 51 ∧ (i.val + 937 + sums (wit_937 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_937 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_973 (i : ℕ) := (#[3, 16, 1, 4, 5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2, 17, 18, 1, 6, 13, 4, 3, 4, 11, 18, 3, 2, 5, 24, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_973 : ∀ i : Fin 36,
    0 < wit_973 i.val ∧ wit_973 i.val ≤ 51 ∧
      wGood (i.val + 973 + sums (wit_973 i.val)) := by
  decide +kernel
private theorem check_973 (i : Fin 36) :
    0 < wit_973 i.val ∧ wit_973 i.val ≤ 51 ∧ (i.val + 973 + sums (wit_973 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_973 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1009 (i : ℕ) := (#[3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4, 3, 4, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1009 : ∀ i : Fin 36,
    0 < wit_1009 i.val ∧ wit_1009 i.val ≤ 51 ∧
      wGood (i.val + 1009 + sums (wit_1009 i.val)) := by
  decide +kernel
private theorem check_1009 (i : Fin 36) :
    0 < wit_1009 i.val ∧ wit_1009 i.val ≤ 51 ∧ (i.val + 1009 + sums (wit_1009 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1009 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1045 (i : ℕ) := (#[13, 2, 1, 4, 1, 6, 3, 14, 3, 12, 13, 2, 7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4, 5, 12, 13, 4, 3, 6, 5, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1045 : ∀ i : Fin 36,
    0 < wit_1045 i.val ∧ wit_1045 i.val ≤ 51 ∧
      wGood (i.val + 1045 + sums (wit_1045 i.val)) := by
  decide +kernel
private theorem check_1045 (i : Fin 36) :
    0 < wit_1045 i.val ∧ wit_1045 i.val ≤ 51 ∧ (i.val + 1045 + sums (wit_1045 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1045 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1081 (i : ℕ) := (#[3, 2, 3, 10, 1, 2, 3, 2, 1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10, 1, 4, 7, 2, 13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1081 : ∀ i : Fin 36,
    0 < wit_1081 i.val ∧ wit_1081 i.val ≤ 51 ∧
      wGood (i.val + 1081 + sums (wit_1081 i.val)) := by
  decide +kernel
private theorem check_1081 (i : Fin 36) :
    0 < wit_1081 i.val ∧ wit_1081 i.val ≤ 51 ∧ (i.val + 1081 + sums (wit_1081 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1081 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1117 (i : ℕ) := (#[7, 2, 3, 6, 1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8, 5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1117 : ∀ i : Fin 36,
    0 < wit_1117 i.val ∧ wit_1117 i.val ≤ 51 ∧
      wGood (i.val + 1117 + sums (wit_1117 i.val)) := by
  decide +kernel
private theorem check_1117 (i : Fin 36) :
    0 < wit_1117 i.val ∧ wit_1117 i.val ≤ 51 ∧ (i.val + 1117 + sums (wit_1117 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1117 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1153 (i : ℕ) := (#[3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28, 1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10, 1, 6, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1153 : ∀ i : Fin 36,
    0 < wit_1153 i.val ∧ wit_1153 i.val ≤ 51 ∧
      wGood (i.val + 1153 + sums (wit_1153 i.val)) := by
  decide +kernel
private theorem check_1153 (i : Fin 36) :
    0 < wit_1153 i.val ∧ wit_1153 i.val ≤ 51 ∧ (i.val + 1153 + sums (wit_1153 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1153 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1189 (i : ℕ) := (#[7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8, 9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 10, 1, 22, 13, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1189 : ∀ i : Fin 36,
    0 < wit_1189 i.val ∧ wit_1189 i.val ≤ 51 ∧
      wGood (i.val + 1189 + sums (wit_1189 i.val)) := by
  decide +kernel
private theorem check_1189 (i : Fin 36) :
    0 < wit_1189 i.val ∧ wit_1189 i.val ≤ 51 ∧ (i.val + 1189 + sums (wit_1189 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1189 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1225 (i : ℕ) := (#[15, 2, 1, 4, 1, 6, 9, 2, 5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6, 3, 16, 15, 28, 5, 2, 13, 4, 1, 4, 5, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1225 : ∀ i : Fin 36,
    0 < wit_1225 i.val ∧ wit_1225 i.val ≤ 51 ∧
      wGood (i.val + 1225 + sums (wit_1225 i.val)) := by
  decide +kernel
private theorem check_1225 (i : Fin 36) :
    0 < wit_1225 i.val ∧ wit_1225 i.val ≤ 51 ∧ (i.val + 1225 + sums (wit_1225 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1225 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1261 (i : ℕ) := (#[9, 4, 5, 12, 35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1261 : ∀ i : Fin 36,
    0 < wit_1261 i.val ∧ wit_1261 i.val ≤ 51 ∧
      wGood (i.val + 1261 + sums (wit_1261 i.val)) := by
  decide +kernel
private theorem check_1261 (i : Fin 36) :
    0 < wit_1261 i.val ∧ wit_1261 i.val ≤ 51 ∧ (i.val + 1261 + sums (wit_1261 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1261 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1297 (i : ℕ) := (#[3, 2, 1, 4, 1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16, 7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10, 5, 10, 11, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1297 : ∀ i : Fin 36,
    0 < wit_1297 i.val ∧ wit_1297 i.val ≤ 51 ∧
      wGood (i.val + 1297 + sums (wit_1297 i.val)) := by
  decide +kernel
private theorem check_1297 (i : Fin 36) :
    0 < wit_1297 i.val ∧ wit_1297 i.val ≤ 51 ∧ (i.val + 1297 + sums (wit_1297 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1297 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1333 (i : ℕ) := (#[7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8, 7, 4, 9, 12, 11, 6, 3, 4, 33, 6, 5, 2, 3, 10, 1, 4, 19, 2, 3, 8, 1, 6, 7, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1333 : ∀ i : Fin 36,
    0 < wit_1333 i.val ∧ wit_1333 i.val ≤ 51 ∧
      wGood (i.val + 1333 + sums (wit_1333 i.val)) := by
  decide +kernel
private theorem check_1333 (i : Fin 36) :
    0 < wit_1333 i.val ∧ wit_1333 i.val ≤ 51 ∧ (i.val + 1333 + sums (wit_1333 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1333 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1369 (i : ℕ) := (#[7, 10, 1, 16, 7, 6, 7, 2, 9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8, 31, 2, 5, 12, 1, 6, 3, 8, 17, 4, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1369 : ∀ i : Fin 36,
    0 < wit_1369 i.val ∧ wit_1369 i.val ≤ 51 ∧
      wGood (i.val + 1369 + sums (wit_1369 i.val)) := by
  decide +kernel
private theorem check_1369 (i : Fin 36) :
    0 < wit_1369 i.val ∧ wit_1369 i.val ≤ 51 ∧ (i.val + 1369 + sums (wit_1369 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1369 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1405 (i : ℕ) := (#[13, 4, 1, 4, 5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1405 : ∀ i : Fin 36,
    0 < wit_1405 i.val ∧ wit_1405 i.val ≤ 51 ∧
      wGood (i.val + 1405 + sums (wit_1405 i.val)) := by
  decide +kernel
private theorem check_1405 (i : Fin 36) :
    0 < wit_1405 i.val ∧ wit_1405 i.val ≤ 51 ∧ (i.val + 1405 + sums (wit_1405 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1405 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1441 (i : ℕ) := (#[3, 2, 3, 10, 1, 2, 9, 2, 1, 4, 1, 8, 7, 2, 5, 12, 1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4, 3, 16, 23, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1441 : ∀ i : Fin 36,
    0 < wit_1441 i.val ∧ wit_1441 i.val ≤ 51 ∧
      wGood (i.val + 1441 + sums (wit_1441 i.val)) := by
  decide +kernel
private theorem check_1441 (i : Fin 36) :
    0 < wit_1441 i.val ∧ wit_1441 i.val ≤ 51 ∧ (i.val + 1441 + sums (wit_1441 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1441 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1477 (i : ℕ) := (#[3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8, 3, 4, 9, 12, 5, 2, 7, 10, 1, 4, 13, 14] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1477 : ∀ i : Fin 36,
    0 < wit_1477 i.val ∧ wit_1477 i.val ≤ 51 ∧
      wGood (i.val + 1477 + sums (wit_1477 i.val)) := by
  decide +kernel
private theorem check_1477 (i : Fin 36) :
    0 < wit_1477 i.val ∧ wit_1477 i.val ≤ 51 ∧ (i.val + 1477 + sums (wit_1477 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1477 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1513 (i : ℕ) := (#[3, 28, 5, 12, 13, 2, 27, 16, 1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6, 9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1513 : ∀ i : Fin 36,
    0 < wit_1513 i.val ∧ wit_1513 i.val ≤ 51 ∧
      wGood (i.val + 1513 + sums (wit_1513 i.val)) := by
  decide +kernel
private theorem check_1513 (i : Fin 36) :
    0 < wit_1513 i.val ∧ wit_1513 i.val ≤ 51 ∧ (i.val + 1513 + sums (wit_1513 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1513 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1549 (i : ℕ) := (#[3, 4, 1, 30, 5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10, 1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1549 : ∀ i : Fin 36,
    0 < wit_1549 i.val ∧ wit_1549 i.val ≤ 51 ∧
      wGood (i.val + 1549 + sums (wit_1549 i.val)) := by
  decide +kernel
private theorem check_1549 (i : Fin 36) :
    0 < wit_1549 i.val ∧ wit_1549 i.val ≤ 51 ∧ (i.val + 1549 + sums (wit_1549 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1549 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1585 (i : ℕ) := (#[7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2, 1, 18, 1, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1585 : ∀ i : Fin 36,
    0 < wit_1585 i.val ∧ wit_1585 i.val ≤ 51 ∧
      wGood (i.val + 1585 + sums (wit_1585 i.val)) := by
  decide +kernel
private theorem check_1585 (i : Fin 36) :
    0 < wit_1585 i.val ∧ wit_1585 i.val ≤ 51 ∧ (i.val + 1585 + sums (wit_1585 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1585 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1621 (i : ℕ) := (#[9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2, 7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4, 5, 6, 9, 2, 3, 10, 1, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1621 : ∀ i : Fin 36,
    0 < wit_1621 i.val ∧ wit_1621 i.val ≤ 51 ∧
      wGood (i.val + 1621 + sums (wit_1621 i.val)) := by
  decide +kernel
private theorem check_1621 (i : Fin 36) :
    0 < wit_1621 i.val ∧ wit_1621 i.val ≤ 51 ∧ (i.val + 1621 + sums (wit_1621 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1621 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1657 (i : ℕ) := (#[3, 2, 3, 6, 1, 2, 7, 2, 1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6, 9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1657 : ∀ i : Fin 36,
    0 < wit_1657 i.val ∧ wit_1657 i.val ≤ 51 ∧
      wGood (i.val + 1657 + sums (wit_1657 i.val)) := by
  decide +kernel
private theorem check_1657 (i : Fin 36) :
    0 < wit_1657 i.val ∧ wit_1657 i.val ≤ 51 ∧ (i.val + 1657 + sums (wit_1657 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1657 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1693 (i : ℕ) := (#[15, 2, 1, 40, 1, 12, 3, 4, 9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4, 3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1693 : ∀ i : Fin 36,
    0 < wit_1693 i.val ∧ wit_1693 i.val ≤ 51 ∧
      wGood (i.val + 1693 + sums (wit_1693 i.val)) := by
  decide +kernel
private theorem check_1693 (i : Fin 36) :
    0 < wit_1693 i.val ∧ wit_1693 i.val ≤ 51 ∧ (i.val + 1693 + sums (wit_1693 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1693 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1729 (i : ℕ) := (#[9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10, 1, 8, 7, 2, 3, 6, 1, 14, 7, 2, 11, 4, 1, 6, 7, 10, 9, 4, 7, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1729 : ∀ i : Fin 36,
    0 < wit_1729 i.val ∧ wit_1729 i.val ≤ 51 ∧
      wGood (i.val + 1729 + sums (wit_1729 i.val)) := by
  decide +kernel
private theorem check_1729 (i : Fin 36) :
    0 < wit_1729 i.val ∧ wit_1729 i.val ≤ 51 ∧ (i.val + 1729 + sums (wit_1729 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1729 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1765 (i : ℕ) := (#[7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14, 3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10, 7, 6, 13, 2, 39, 6, 1, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1765 : ∀ i : Fin 36,
    0 < wit_1765 i.val ∧ wit_1765 i.val ≤ 51 ∧
      wGood (i.val + 1765 + sums (wit_1765 i.val)) := by
  decide +kernel
private theorem check_1765 (i : Fin 36) :
    0 < wit_1765 i.val ∧ wit_1765 i.val ≤ 51 ∧ (i.val + 1765 + sums (wit_1765 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1765 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1801 (i : ℕ) := (#[3, 4, 5, 6, 23, 2, 25, 16, 1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18, 45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1801 : ∀ i : Fin 36,
    0 < wit_1801 i.val ∧ wit_1801 i.val ≤ 51 ∧
      wGood (i.val + 1801 + sums (wit_1801 i.val)) := by
  decide +kernel
private theorem check_1801 (i : Fin 36) :
    0 < wit_1801 i.val ∧ wit_1801 i.val ≤ 51 ∧ (i.val + 1801 + sums (wit_1801 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1801 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1837 (i : ℕ) := (#[3, 20, 9, 4, 11, 2, 15, 8, 1, 4, 23, 18, 9, 4, 3, 4, 13, 12, 21, 2, 3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1837 : ∀ i : Fin 36,
    0 < wit_1837 i.val ∧ wit_1837 i.val ≤ 51 ∧
      wGood (i.val + 1837 + sums (wit_1837 i.val)) := by
  decide +kernel
private theorem check_1837 (i : Fin 36) :
    0 < wit_1837 i.val ∧ wit_1837 i.val ≤ 51 ∧ (i.val + 1837 + sums (wit_1837 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1837 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1873 (i : ℕ) := (#[7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46, 5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 6, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1873 : ∀ i : Fin 36,
    0 < wit_1873 i.val ∧ wit_1873 i.val ≤ 51 ∧
      wGood (i.val + 1873 + sums (wit_1873 i.val)) := by
  decide +kernel
private theorem check_1873 (i : Fin 36) :
    0 < wit_1873 i.val ∧ wit_1873 i.val ≤ 51 ∧ (i.val + 1873 + sums (wit_1873 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1873 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1909 (i : ℕ) := (#[21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6, 3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24, 11, 6, 3, 16, 3, 10, 5, 2] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1909 : ∀ i : Fin 36,
    0 < wit_1909 i.val ∧ wit_1909 i.val ≤ 51 ∧
      wGood (i.val + 1909 + sums (wit_1909 i.val)) := by
  decide +kernel
private theorem check_1909 (i : Fin 36) :
    0 < wit_1909 i.val ∧ wit_1909 i.val ≤ 51 ∧ (i.val + 1909 + sums (wit_1909 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1909 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1945 (i : ℕ) := (#[49, 2, 1, 10, 1, 20, 13, 4, 5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2, 3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1945 : ∀ i : Fin 36,
    0 < wit_1945 i.val ∧ wit_1945 i.val ≤ 51 ∧
      wGood (i.val + 1945 + sums (wit_1945 i.val)) := by
  decide +kernel
private theorem check_1945 (i : Fin 36) :
    0 < wit_1945 i.val ∧ wit_1945 i.val ≤ 51 ∧ (i.val + 1945 + sums (wit_1945 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1945 i
  exact ⟨h0, h1, wGood_prime hp⟩
private def wit_1981 (i : ℕ) := (#[19, 2, 3, 16, 1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10] : Array ℕ).getD i 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem quick_1981 : ∀ i : Fin 20,
    0 < wit_1981 i.val ∧ wit_1981 i.val ≤ 51 ∧
      wGood (i.val + 1981 + sums (wit_1981 i.val)) := by
  decide +kernel
private theorem check_1981 (i : Fin 20) :
    0 < wit_1981 i.val ∧ wit_1981 i.val ≤ 51 ∧ (i.val + 1981 + sums (wit_1981 i.val)).Prime := by
  obtain ⟨h0, h1, hp⟩ := quick_1981 i
  exact ⟨h0, h1, wGood_prime hp⟩

private theorem found (n : ℕ) (hlo : 0 < n) (hhi : n ≤ 2000) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 51 ∧ (n + sums k).Prime := by
  by_cases cut1009 : n < 1009
  ·
    by_cases cut505 : n < 505
    ·
      by_cases cut253 : n < 253
      ·
        by_cases cut109 : n < 109
        ·
          by_cases cut37 : n < 37
          ·
            let i : Fin 36 := ⟨n-1, by omega⟩
            have e : i.val + 1 = n := by dsimp [i]; omega
            exact ⟨wit_1 i.val, by simpa only [e] using check_1 i⟩
          ·
            by_cases cut73 : n < 73
            ·
              let i : Fin 36 := ⟨n-37, by omega⟩
              have e : i.val + 37 = n := by dsimp [i]; omega
              exact ⟨wit_37 i.val, by simpa only [e] using check_37 i⟩
            ·
              let i : Fin 36 := ⟨n-73, by omega⟩
              have e : i.val + 73 = n := by dsimp [i]; omega
              exact ⟨wit_73 i.val, by simpa only [e] using check_73 i⟩
        ·
          by_cases cut181 : n < 181
          ·
            by_cases cut145 : n < 145
            ·
              let i : Fin 36 := ⟨n-109, by omega⟩
              have e : i.val + 109 = n := by dsimp [i]; omega
              exact ⟨wit_109 i.val, by simpa only [e] using check_109 i⟩
            ·
              let i : Fin 36 := ⟨n-145, by omega⟩
              have e : i.val + 145 = n := by dsimp [i]; omega
              exact ⟨wit_145 i.val, by simpa only [e] using check_145 i⟩
          ·
            by_cases cut217 : n < 217
            ·
              let i : Fin 36 := ⟨n-181, by omega⟩
              have e : i.val + 181 = n := by dsimp [i]; omega
              exact ⟨wit_181 i.val, by simpa only [e] using check_181 i⟩
            ·
              let i : Fin 36 := ⟨n-217, by omega⟩
              have e : i.val + 217 = n := by dsimp [i]; omega
              exact ⟨wit_217 i.val, by simpa only [e] using check_217 i⟩
      ·
        by_cases cut361 : n < 361
        ·
          by_cases cut289 : n < 289
          ·
            let i : Fin 36 := ⟨n-253, by omega⟩
            have e : i.val + 253 = n := by dsimp [i]; omega
            exact ⟨wit_253 i.val, by simpa only [e] using check_253 i⟩
          ·
            by_cases cut325 : n < 325
            ·
              let i : Fin 36 := ⟨n-289, by omega⟩
              have e : i.val + 289 = n := by dsimp [i]; omega
              exact ⟨wit_289 i.val, by simpa only [e] using check_289 i⟩
            ·
              let i : Fin 36 := ⟨n-325, by omega⟩
              have e : i.val + 325 = n := by dsimp [i]; omega
              exact ⟨wit_325 i.val, by simpa only [e] using check_325 i⟩
        ·
          by_cases cut433 : n < 433
          ·
            by_cases cut397 : n < 397
            ·
              let i : Fin 36 := ⟨n-361, by omega⟩
              have e : i.val + 361 = n := by dsimp [i]; omega
              exact ⟨wit_361 i.val, by simpa only [e] using check_361 i⟩
            ·
              let i : Fin 36 := ⟨n-397, by omega⟩
              have e : i.val + 397 = n := by dsimp [i]; omega
              exact ⟨wit_397 i.val, by simpa only [e] using check_397 i⟩
          ·
            by_cases cut469 : n < 469
            ·
              let i : Fin 36 := ⟨n-433, by omega⟩
              have e : i.val + 433 = n := by dsimp [i]; omega
              exact ⟨wit_433 i.val, by simpa only [e] using check_433 i⟩
            ·
              let i : Fin 36 := ⟨n-469, by omega⟩
              have e : i.val + 469 = n := by dsimp [i]; omega
              exact ⟨wit_469 i.val, by simpa only [e] using check_469 i⟩
    ·
      by_cases cut757 : n < 757
      ·
        by_cases cut613 : n < 613
        ·
          by_cases cut541 : n < 541
          ·
            let i : Fin 36 := ⟨n-505, by omega⟩
            have e : i.val + 505 = n := by dsimp [i]; omega
            exact ⟨wit_505 i.val, by simpa only [e] using check_505 i⟩
          ·
            by_cases cut577 : n < 577
            ·
              let i : Fin 36 := ⟨n-541, by omega⟩
              have e : i.val + 541 = n := by dsimp [i]; omega
              exact ⟨wit_541 i.val, by simpa only [e] using check_541 i⟩
            ·
              let i : Fin 36 := ⟨n-577, by omega⟩
              have e : i.val + 577 = n := by dsimp [i]; omega
              exact ⟨wit_577 i.val, by simpa only [e] using check_577 i⟩
        ·
          by_cases cut685 : n < 685
          ·
            by_cases cut649 : n < 649
            ·
              let i : Fin 36 := ⟨n-613, by omega⟩
              have e : i.val + 613 = n := by dsimp [i]; omega
              exact ⟨wit_613 i.val, by simpa only [e] using check_613 i⟩
            ·
              let i : Fin 36 := ⟨n-649, by omega⟩
              have e : i.val + 649 = n := by dsimp [i]; omega
              exact ⟨wit_649 i.val, by simpa only [e] using check_649 i⟩
          ·
            by_cases cut721 : n < 721
            ·
              let i : Fin 36 := ⟨n-685, by omega⟩
              have e : i.val + 685 = n := by dsimp [i]; omega
              exact ⟨wit_685 i.val, by simpa only [e] using check_685 i⟩
            ·
              let i : Fin 36 := ⟨n-721, by omega⟩
              have e : i.val + 721 = n := by dsimp [i]; omega
              exact ⟨wit_721 i.val, by simpa only [e] using check_721 i⟩
      ·
        by_cases cut865 : n < 865
        ·
          by_cases cut793 : n < 793
          ·
            let i : Fin 36 := ⟨n-757, by omega⟩
            have e : i.val + 757 = n := by dsimp [i]; omega
            exact ⟨wit_757 i.val, by simpa only [e] using check_757 i⟩
          ·
            by_cases cut829 : n < 829
            ·
              let i : Fin 36 := ⟨n-793, by omega⟩
              have e : i.val + 793 = n := by dsimp [i]; omega
              exact ⟨wit_793 i.val, by simpa only [e] using check_793 i⟩
            ·
              let i : Fin 36 := ⟨n-829, by omega⟩
              have e : i.val + 829 = n := by dsimp [i]; omega
              exact ⟨wit_829 i.val, by simpa only [e] using check_829 i⟩
        ·
          by_cases cut937 : n < 937
          ·
            by_cases cut901 : n < 901
            ·
              let i : Fin 36 := ⟨n-865, by omega⟩
              have e : i.val + 865 = n := by dsimp [i]; omega
              exact ⟨wit_865 i.val, by simpa only [e] using check_865 i⟩
            ·
              let i : Fin 36 := ⟨n-901, by omega⟩
              have e : i.val + 901 = n := by dsimp [i]; omega
              exact ⟨wit_901 i.val, by simpa only [e] using check_901 i⟩
          ·
            by_cases cut973 : n < 973
            ·
              let i : Fin 36 := ⟨n-937, by omega⟩
              have e : i.val + 937 = n := by dsimp [i]; omega
              exact ⟨wit_937 i.val, by simpa only [e] using check_937 i⟩
            ·
              let i : Fin 36 := ⟨n-973, by omega⟩
              have e : i.val + 973 = n := by dsimp [i]; omega
              exact ⟨wit_973 i.val, by simpa only [e] using check_973 i⟩
  ·
    by_cases cut1513 : n < 1513
    ·
      by_cases cut1261 : n < 1261
      ·
        by_cases cut1117 : n < 1117
        ·
          by_cases cut1045 : n < 1045
          ·
            let i : Fin 36 := ⟨n-1009, by omega⟩
            have e : i.val + 1009 = n := by dsimp [i]; omega
            exact ⟨wit_1009 i.val, by simpa only [e] using check_1009 i⟩
          ·
            by_cases cut1081 : n < 1081
            ·
              let i : Fin 36 := ⟨n-1045, by omega⟩
              have e : i.val + 1045 = n := by dsimp [i]; omega
              exact ⟨wit_1045 i.val, by simpa only [e] using check_1045 i⟩
            ·
              let i : Fin 36 := ⟨n-1081, by omega⟩
              have e : i.val + 1081 = n := by dsimp [i]; omega
              exact ⟨wit_1081 i.val, by simpa only [e] using check_1081 i⟩
        ·
          by_cases cut1189 : n < 1189
          ·
            by_cases cut1153 : n < 1153
            ·
              let i : Fin 36 := ⟨n-1117, by omega⟩
              have e : i.val + 1117 = n := by dsimp [i]; omega
              exact ⟨wit_1117 i.val, by simpa only [e] using check_1117 i⟩
            ·
              let i : Fin 36 := ⟨n-1153, by omega⟩
              have e : i.val + 1153 = n := by dsimp [i]; omega
              exact ⟨wit_1153 i.val, by simpa only [e] using check_1153 i⟩
          ·
            by_cases cut1225 : n < 1225
            ·
              let i : Fin 36 := ⟨n-1189, by omega⟩
              have e : i.val + 1189 = n := by dsimp [i]; omega
              exact ⟨wit_1189 i.val, by simpa only [e] using check_1189 i⟩
            ·
              let i : Fin 36 := ⟨n-1225, by omega⟩
              have e : i.val + 1225 = n := by dsimp [i]; omega
              exact ⟨wit_1225 i.val, by simpa only [e] using check_1225 i⟩
      ·
        by_cases cut1369 : n < 1369
        ·
          by_cases cut1297 : n < 1297
          ·
            let i : Fin 36 := ⟨n-1261, by omega⟩
            have e : i.val + 1261 = n := by dsimp [i]; omega
            exact ⟨wit_1261 i.val, by simpa only [e] using check_1261 i⟩
          ·
            by_cases cut1333 : n < 1333
            ·
              let i : Fin 36 := ⟨n-1297, by omega⟩
              have e : i.val + 1297 = n := by dsimp [i]; omega
              exact ⟨wit_1297 i.val, by simpa only [e] using check_1297 i⟩
            ·
              let i : Fin 36 := ⟨n-1333, by omega⟩
              have e : i.val + 1333 = n := by dsimp [i]; omega
              exact ⟨wit_1333 i.val, by simpa only [e] using check_1333 i⟩
        ·
          by_cases cut1441 : n < 1441
          ·
            by_cases cut1405 : n < 1405
            ·
              let i : Fin 36 := ⟨n-1369, by omega⟩
              have e : i.val + 1369 = n := by dsimp [i]; omega
              exact ⟨wit_1369 i.val, by simpa only [e] using check_1369 i⟩
            ·
              let i : Fin 36 := ⟨n-1405, by omega⟩
              have e : i.val + 1405 = n := by dsimp [i]; omega
              exact ⟨wit_1405 i.val, by simpa only [e] using check_1405 i⟩
          ·
            by_cases cut1477 : n < 1477
            ·
              let i : Fin 36 := ⟨n-1441, by omega⟩
              have e : i.val + 1441 = n := by dsimp [i]; omega
              exact ⟨wit_1441 i.val, by simpa only [e] using check_1441 i⟩
            ·
              let i : Fin 36 := ⟨n-1477, by omega⟩
              have e : i.val + 1477 = n := by dsimp [i]; omega
              exact ⟨wit_1477 i.val, by simpa only [e] using check_1477 i⟩
    ·
      by_cases cut1765 : n < 1765
      ·
        by_cases cut1621 : n < 1621
        ·
          by_cases cut1549 : n < 1549
          ·
            let i : Fin 36 := ⟨n-1513, by omega⟩
            have e : i.val + 1513 = n := by dsimp [i]; omega
            exact ⟨wit_1513 i.val, by simpa only [e] using check_1513 i⟩
          ·
            by_cases cut1585 : n < 1585
            ·
              let i : Fin 36 := ⟨n-1549, by omega⟩
              have e : i.val + 1549 = n := by dsimp [i]; omega
              exact ⟨wit_1549 i.val, by simpa only [e] using check_1549 i⟩
            ·
              let i : Fin 36 := ⟨n-1585, by omega⟩
              have e : i.val + 1585 = n := by dsimp [i]; omega
              exact ⟨wit_1585 i.val, by simpa only [e] using check_1585 i⟩
        ·
          by_cases cut1693 : n < 1693
          ·
            by_cases cut1657 : n < 1657
            ·
              let i : Fin 36 := ⟨n-1621, by omega⟩
              have e : i.val + 1621 = n := by dsimp [i]; omega
              exact ⟨wit_1621 i.val, by simpa only [e] using check_1621 i⟩
            ·
              let i : Fin 36 := ⟨n-1657, by omega⟩
              have e : i.val + 1657 = n := by dsimp [i]; omega
              exact ⟨wit_1657 i.val, by simpa only [e] using check_1657 i⟩
          ·
            by_cases cut1729 : n < 1729
            ·
              let i : Fin 36 := ⟨n-1693, by omega⟩
              have e : i.val + 1693 = n := by dsimp [i]; omega
              exact ⟨wit_1693 i.val, by simpa only [e] using check_1693 i⟩
            ·
              let i : Fin 36 := ⟨n-1729, by omega⟩
              have e : i.val + 1729 = n := by dsimp [i]; omega
              exact ⟨wit_1729 i.val, by simpa only [e] using check_1729 i⟩
      ·
        by_cases cut1873 : n < 1873
        ·
          by_cases cut1801 : n < 1801
          ·
            let i : Fin 36 := ⟨n-1765, by omega⟩
            have e : i.val + 1765 = n := by dsimp [i]; omega
            exact ⟨wit_1765 i.val, by simpa only [e] using check_1765 i⟩
          ·
            by_cases cut1837 : n < 1837
            ·
              let i : Fin 36 := ⟨n-1801, by omega⟩
              have e : i.val + 1801 = n := by dsimp [i]; omega
              exact ⟨wit_1801 i.val, by simpa only [e] using check_1801 i⟩
            ·
              let i : Fin 36 := ⟨n-1837, by omega⟩
              have e : i.val + 1837 = n := by dsimp [i]; omega
              exact ⟨wit_1837 i.val, by simpa only [e] using check_1837 i⟩
        ·
          by_cases cut1945 : n < 1945
          ·
            by_cases cut1909 : n < 1909
            ·
              let i : Fin 36 := ⟨n-1873, by omega⟩
              have e : i.val + 1873 = n := by dsimp [i]; omega
              exact ⟨wit_1873 i.val, by simpa only [e] using check_1873 i⟩
            ·
              let i : Fin 36 := ⟨n-1909, by omega⟩
              have e : i.val + 1909 = n := by dsimp [i]; omega
              exact ⟨wit_1909 i.val, by simpa only [e] using check_1909 i⟩
          ·
            by_cases cut1981 : n < 1981
            ·
              let i : Fin 36 := ⟨n-1945, by omega⟩
              have e : i.val + 1945 = n := by dsimp [i]; omega
              exact ⟨wit_1945 i.val, by simpa only [e] using check_1945 i⟩
            ·
              let i : Fin 20 := ⟨n-1981, by omega⟩
              have e : i.val + 1981 = n := by dsimp [i]; omega
              exact ⟨wit_1981 i.val, by simpa only [e] using check_1981 i⟩

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n hn hu
  obtain ⟨k, hk, hbound, hp⟩ := found n hn hu
  exact ⟨k, hk, by rw [sum_eq k hbound]; exact hp⟩
