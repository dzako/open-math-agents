import OMAReductions.R_oeis_a074766_R1
import Mathlib

/-!
# Prime gap inequality p(2n) - 2*p(n) < 2n for 1 <= n < 19509 (oeis-a074766.R1.H1)

Proves `OMA.R_oeis_a074766_R1.H1` by certifying the first `39,016` primes via gap
reconstruction and three-stage primorial GCD trial division up to `691` across `320` blocks,
then checking `p(2n) < 2 * p(n) + 2 * n` across `160` two-pointer block checks.

Source: https://lefttosolve.com/p/oeis-a074766.R1.H1
-/

private def primL1 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private def primL2 : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private def primL3 : List ℕ := [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691]

private def M1 : ℕ := 223092870
private def M2 : ℕ := 141690116050851861774628683971583952877
private def M3 : ℕ := 878563204937856123724699687417119414250881756386004101306975153786934459908466197343987996192036373271953178983632658270447677926213907678866006880641561194060652606939238809741695795670800220503339364049467252334559282566218579897540397068657

private def isPrimeTinyAux (n d rem : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    if d * d > n then true
    else !(n % d == 0) && isPrimeTinyAux n (d + 1) rem'

private lemma isPrimeTinyAux_sound (n : ℕ) :
    ∀ d rem, isPrimeTinyAux n d rem = true → ∀ k, d ≤ k → k < d + rem → k * k ≤ n → ¬ (k ∣ n)
  | _, 0, _, _, h1, h2, _, _ => by omega
  | d, rem + 1, h, k, hk1, hk2, hksq, hdvd => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1; omega
    · rw [if_neg hgt, Bool.and_eq_true] at h
      rcases h with ⟨hnd, hrest⟩
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at hnd
      · exact isPrimeTinyAux_sound n (d + 1) rem hrest k hlt (by omega) hksq hdvd

private def isPrimeTiny (n : ℕ) : Bool :=
  decide (2 ≤ n) && isPrimeTinyAux n 2 28

private lemma isPrimeTiny_complete (n : ℕ) (hn : 2 ≤ n) :
    ∀ d rem, 2 ≤ d → isPrimeTinyAux n d rem = false → ¬ n.Prime
  | _, 0, _, h => by simp [isPrimeTinyAux] at h
  | d, rem + 1, hd2, h => by
    dsimp [isPrimeTinyAux] at h
    by_cases hgt : d * d > n
    · rw [if_pos hgt] at h; contradiction
    · rw [if_neg hgt, Bool.and_eq_false_iff] at h
      rcases h with hdiv | hrest
      · have hmod : n % d = 0 := by simpa using hdiv
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        have hd_lt : d < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      · exact isPrimeTiny_complete n hn (d + 1) rem (by omega) hrest

private lemma isPrimeTiny_false {n : ℕ} (h : isPrimeTiny n = false) : ¬ n.Prime := by
  dsimp [isPrimeTiny] at h
  cases hb : decide (2 ≤ n)
  · intro hp; have := hp.two_le; simp only [decide_eq_false_iff_not] at hb; omega
  · rw [hb, Bool.true_and] at h
    rw [decide_eq_true_eq] at hb
    exact isPrimeTiny_complete n hb 2 28 (by decide) h

private lemma isPrimeTiny_sound {n : ℕ} (hn : n ≤ 691) (h : isPrimeTiny n = true) : n.Prime := by
  dsimp [isPrimeTiny] at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn2 : 2 ≤ n := h.1
  by_contra hnp
  have hm_pr := Nat.minFac_prime (n := n) (by omega)
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
  have hm_dvd := Nat.minFac_dvd n
  have hm2 : 2 ≤ n.minFac := hm_pr.two_le
  have hm_lt : n.minFac < 2 + 28 := by nlinarith
  exact isPrimeTinyAux_sound n 2 28 h.2 n.minFac hm2 hm_lt hm_sq hm_dvd

private lemma M1_eq : M1 = primL1.prod := by decide +kernel
private lemma M2_eq : M2 = primL2.prod := by decide +kernel
private lemma M3_eq : M3 = primL3.prod := by decide +kernel

private lemma primL1_bnd : ∀ q ∈ primL1, 1 ≤ q ∧ q ≤ 691 := by decide +kernel
private lemma primL2_bnd : ∀ q ∈ primL2, 1 ≤ q ∧ q ≤ 691 := by decide +kernel
private lemma primL3_bnd : ∀ q ∈ primL3, 1 ≤ q ∧ q ≤ 691 := by decide +kernel

private lemma small_prime_dvd_M :
    (List.range 692).all (fun p => !isPrimeTiny p || (M1 % p == 0) || (M2 % p == 0) || (M3 % p == 0)) = true := by
  decide +kernel

private lemma prime_dvd_M123 {p : ℕ} (hp : p.Prime) (hle : p ≤ 691) :
    p ∣ M1 ∨ p ∣ M2 ∨ p ∣ M3 := by
  have h := List.all_eq_true.mp small_prime_dvd_M p (List.mem_range.mpr (by omega))
  have ht : isPrimeTiny p = true := by
    cases hb : isPrimeTiny p
    · exact absurd hp (isPrimeTiny_false hb)
    · rfl
  simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h2))
  · exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h3))

private lemma prime_not_dvd_prod {p : ℕ} (hp : p.Prime) (hgt : 691 < p) :
    ∀ L : List ℕ, (∀ q ∈ L, 1 ≤ q ∧ q ≤ 691) → ¬ (p ∣ L.prod)
  | [], _ => by simp [hp.ne_one]
  | q :: qs, hq => by
    rw [List.prod_cons, hp.dvd_mul]
    rintro (hdvd | hdvd)
    · have hq_b := hq q (by simp)
      have hle : p ≤ q := Nat.le_of_dvd hq_b.1 hdvd
      omega
    · exact prime_not_dvd_prod hp hgt qs (fun x hx => hq x (by simp [hx])) hdvd

private def isPrimeFast (n : ℕ) : Bool :=
  match Nat.blt 691 n with
  | false => isPrimeTiny n
  | true =>
    Nat.blt 0 (Nat.mod n 2) &&
    Nat.beq (Nat.gcd n M1) 1 &&
    Nat.beq (Nat.gcd n M2) 1 &&
    Nat.beq (Nat.gcd n M3) 1

private lemma isPrimeFast_sound {n : ℕ} (hn : n ≤ 477481) (h : isPrimeFast n = true) : n.Prime := by
  dsimp [isPrimeFast] at h
  cases hgt : Nat.blt 691 n
  · rw [hgt] at h
    have hle : n ≤ 691 := by
      by_contra hlt
      have ht : Nat.blt 691 n = true := Nat.blt_eq.mpr (by omega)
      rw [ht] at hgt; contradiction
    exact isPrimeTiny_sound hle h
  · rw [hgt] at h
    have h691 : 691 < n := Nat.blt_eq.mp hgt
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨_, h1⟩, h2⟩, h3⟩
    by_contra hnp
    have hm_pr := Nat.minFac_prime (n := n) (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (n := n) (by omega) hnp
    have hm_dvd := Nat.minFac_dvd n
    have hm_le : n.minFac ≤ 691 := by nlinarith [hm_pr.two_le]
    rcases prime_dvd_M123 hm_pr hm_le with hd | hd | hd
    · have hgd : n.minFac ∣ Nat.gcd n M1 := Nat.dvd_gcd hm_dvd hd
      rw [Nat.eq_of_beq_eq_true h1] at hgd
      have := Nat.le_of_dvd Nat.zero_lt_one hgd
      have := hm_pr.two_le
      omega
    · have hgd : n.minFac ∣ Nat.gcd n M2 := Nat.dvd_gcd hm_dvd hd
      rw [Nat.eq_of_beq_eq_true h2] at hgd
      have := Nat.le_of_dvd Nat.zero_lt_one hgd
      have := hm_pr.two_le
      omega
    · have hgd : n.minFac ∣ Nat.gcd n M3 := Nat.dvd_gcd hm_dvd hd
      rw [Nat.eq_of_beq_eq_true h3] at hgd
      have := Nat.le_of_dvd Nat.zero_lt_one hgd
      have := hm_pr.two_le
      omega

private lemma isPrimeFast_complete {n : ℕ} (h : isPrimeFast n = false) : ¬ n.Prime := by
  dsimp [isPrimeFast] at h
  cases hgt : Nat.blt 691 n
  · rw [hgt] at h
    exact isPrimeTiny_false h
  · rw [hgt] at h
    have h691 : 691 < n := Nat.blt_eq.mp hgt
    intro hp
    have h2 : Nat.blt 0 (Nat.mod n 2) = true := by
      apply Nat.blt_eq.mpr
      by_contra hzero
      have hzero' : ¬ (0 < n % 2) := hzero
      have hmod0 : n % 2 = 0 := by omega
      have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | hself <;> omega
    have hg1 : Nat.gcd n M1 = 1 := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n M1) with hg | hg
      · exact hg
      · exfalso
        have hdM : n ∣ M1 := hg ▸ Nat.gcd_dvd_right n M1
        rw [M1_eq] at hdM
        exact prime_not_dvd_prod hp h691 primL1 primL1_bnd hdM
    have hg2 : Nat.gcd n M2 = 1 := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n M2) with hg | hg
      · exact hg
      · exfalso
        have hdM : n ∣ M2 := hg ▸ Nat.gcd_dvd_right n M2
        rw [M2_eq] at hdM
        exact prime_not_dvd_prod hp h691 primL2 primL2_bnd hdM
    have hg3 : Nat.gcd n M3 = 1 := by
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n M3) with hg | hg
      · exact hg
      · exfalso
        have hdM : n ∣ M3 := hg ▸ Nat.gcd_dvd_right n M3
        rw [M3_eq] at hdM
        exact prime_not_dvd_prod hp h691 primL3 primL3_bnd hdM
    simp [h2, hg1, hg2, hg3] at h

private def allComposite : ℕ → ℕ → Bool
  | _, 0 => true
  | m, rem + 1 =>
    match isPrimeFast m with
    | true => false
    | false => allComposite (m + 1) rem

private lemma allComposite_sound :
    ∀ m rem, allComposite m rem = true → ∀ x, m ≤ x → x < m + rem → ¬ x.Prime
  | _, 0, _, _, hx1, hx2 => by omega
  | m, rem + 1, h, x, hx1, hx2 => by
    dsimp [allComposite] at h
    cases hb : isPrimeFast m with
    | true => rw [hb] at h; contradiction
    | false =>
      rw [hb] at h
      rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
      · exact isPrimeFast_complete hb
      · exact allComposite_sound (m + 1) rem h x hlt (by omega)

private def scanGaps : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, g :: gs => (prev + g) :: scanGaps (prev + g) gs

private lemma scanGaps_len (prev : ℕ) (gs : List ℕ) : (scanGaps prev gs).length = gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih => simp [scanGaps, ih]

private def scanEnd (prev : ℕ) (gs : List ℕ) : ℕ := prev + gs.sum

private lemma scanGaps_append (prev : ℕ) (a b : List ℕ) :
    scanGaps prev (a ++ b) = scanGaps prev a ++ scanGaps (scanEnd prev a) b := by
  induction a generalizing prev with
  | nil => simp [scanGaps, scanEnd]
  | cons g as ih => simp [scanGaps, scanEnd, ih, Nat.add_assoc]

private def checkGaps : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, g :: gs =>
    let p := prev + g
    Nat.blt 0 g && Nat.ble p 477481 && isPrimeFast p &&
      allComposite (prev + 1) (g - 1) && checkGaps p gs

private lemma checkGaps_append :
    ∀ prev (a b : List ℕ), checkGaps prev a = true →
      checkGaps (scanEnd prev a) b = true →
      checkGaps prev (a ++ b) = true
  | _, [], _, _, hb => by simpa [scanEnd] using hb
  | prev, g :: as, b, ha, hb => by
    dsimp [checkGaps] at ha ⊢
    simp only [Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1, checkGaps_append (prev + g) as b ha.2 ?_⟩
    simpa [scanEnd, Nat.add_assoc] using hb

private lemma count_const_of_not_prime :
    ∀ d a, (∀ x, a ≤ x → x < a + d → ¬ x.Prime) → Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a
  | 0, _, _ => rfl
  | d + 1, a, h => by
    have hd := count_const_of_not_prime d a (fun x hx1 hx2 => h x hx1 (by omega))
    rw [Nat.add_succ, Nat.count_succ, if_neg (h (a + d) (by omega) (by omega)), Nat.add_zero, hd]

private lemma checkGaps_nth :
    ∀ (gs : List ℕ) (prev cnt : ℕ), checkGaps prev gs = true →
      Nat.count Nat.Prime (prev + 1) = cnt →
      ∀ i (hi : i < gs.length), Nat.nth Nat.Prime (cnt + i) = (scanGaps prev gs)[i]'(by rw [scanGaps_len]; exact hi)
  | [], _, _, _, _, i, hi => by simp at hi
  | g :: rest, prev, cnt, h, hcnt, i, hi => by
    dsimp [checkGaps] at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨hg_pos, hle⟩, hp_b⟩, hcomp⟩, hrest⟩
    have hp_pr : (prev + g).Prime := isPrimeFast_sound hle hp_b
    have hcnt_p : Nat.count Nat.Prime (prev + g) = cnt := by
      have hdiff := count_const_of_not_prime (g - 1) (prev + 1)
        (fun x hx1 hx2 => allComposite_sound (prev + 1) (g - 1) hcomp x hx1 hx2)
      rw [show prev + 1 + (g - 1) = prev + g by omega] at hdiff
      rw [hdiff, hcnt]
    have hnth_p : Nat.nth Nat.Prime cnt = prev + g := by
      rw [← hcnt_p]; exact Nat.nth_count hp_pr
    cases i with
    | zero => simpa [scanGaps] using hnth_p
    | succ j =>
      have hcnt_next : Nat.count Nat.Prime (prev + g + 1) = cnt + 1 := by
        rw [Nat.count_succ, if_pos hp_pr, hcnt_p]
      have hrec := checkGaps_nth rest (prev + g) (cnt + 1) hrest hcnt_next j (by simpa using hi)
      simpa [scanGaps, Nat.add_assoc, Nat.add_comm 1 j] using hrec

private def gBlk0 : List ℕ := [1, 1, 2, 2, 4, 2, 4, 2, 4, 6, 2, 6, 4, 2, 4, 6, 6, 2, 6, 4, 2, 6, 4, 6, 8, 4, 2, 4, 2, 4, 14, 4, 6, 2, 10, 2, 6, 6, 4, 6, 6, 2, 10, 2, 4, 2, 12, 12, 4, 2, 4, 6, 2, 10, 6, 6, 6, 2, 6, 4, 2, 10, 14, 4, 2, 4, 14, 6, 10, 2, 4, 6, 8, 6, 6, 4, 6, 8, 4, 8, 10, 2, 10, 2, 6, 4, 6, 8, 4, 2, 4, 12, 8, 4, 8, 4, 6, 12, 2, 18, 6, 10, 6, 6, 2, 6, 10, 6, 6, 2, 6, 6, 4, 2, 12, 10, 2, 4, 6, 6, 2, 12]
private lemma gBlk0_ok : checkGaps 1 gBlk0 = true := by decide +kernel

private def gBlk1 : List ℕ := [4, 6, 8, 10, 8, 10, 8, 6, 6, 4, 8, 6, 4, 8, 4, 14, 10, 12, 2, 10, 2, 4, 2, 10, 14, 4, 2, 4, 14, 4, 2, 4, 20, 4, 8, 10, 8, 4, 6, 6, 14, 4, 6, 6, 8, 6, 12, 4, 6, 2, 10, 2, 6, 10, 2, 10, 2, 6, 18, 4, 2, 4, 6, 6, 8, 6, 6, 22, 2, 10, 8, 10, 6, 6, 8, 12, 4, 6, 6, 2, 6, 12, 10, 18, 2, 4, 6, 2, 6, 4, 2, 4, 12, 2, 6, 34, 6, 6, 8, 18, 10, 14, 4, 2, 4, 6, 8, 4, 2, 6, 12, 10, 2, 4, 2, 4, 6, 12, 12, 8, 12, 6]
private lemma gBlk1_ok : checkGaps 673 gBlk1 = true := by decide +kernel

private def gBlk2 : List ℕ := [4, 6, 8, 4, 8, 4, 14, 4, 6, 2, 4, 6, 2, 6, 10, 20, 6, 4, 2, 24, 4, 2, 10, 12, 2, 10, 8, 6, 6, 6, 18, 6, 4, 2, 12, 10, 12, 8, 16, 14, 6, 4, 2, 4, 2, 10, 12, 6, 6, 18, 2, 16, 2, 22, 6, 8, 6, 4, 2, 4, 8, 6, 10, 2, 10, 14, 10, 6, 12, 2, 4, 2, 10, 12, 2, 16, 2, 6, 4, 2, 10, 8, 18, 24, 4, 6, 8, 16, 2, 4, 8, 16, 2, 4, 8, 6, 6, 4, 12, 2, 22, 6, 2, 6, 4, 6, 14, 6, 4, 2, 6, 4, 6, 12, 6, 6, 14, 4, 6, 12, 8, 6]
private lemma gBlk2_ok : checkGaps 1549 gBlk2 = true := by decide +kernel

private def gBlk3 : List ℕ := [4, 26, 18, 10, 8, 4, 6, 2, 6, 22, 12, 2, 16, 8, 4, 12, 14, 10, 2, 4, 8, 6, 6, 4, 2, 4, 6, 8, 4, 2, 6, 10, 2, 10, 8, 4, 14, 10, 12, 2, 6, 4, 2, 16, 14, 4, 6, 8, 6, 4, 18, 8, 10, 6, 6, 8, 10, 12, 14, 4, 6, 6, 2, 28, 2, 10, 8, 4, 14, 4, 8, 12, 6, 12, 4, 6, 20, 10, 2, 16, 26, 4, 2, 12, 6, 4, 12, 6, 8, 4, 8, 22, 2, 4, 2, 12, 28, 2, 6, 6, 6, 4, 6, 2, 12, 4, 12, 2, 10, 2, 16, 2, 16, 6, 20, 16, 8, 4, 2, 4, 2, 22]
private lemma gBlk3_ok : checkGaps 2473 gBlk3 = true := by decide +kernel

private def gBlk4 : List ℕ := [8, 12, 6, 10, 2, 4, 6, 2, 6, 10, 2, 12, 10, 2, 10, 14, 6, 4, 6, 8, 6, 6, 16, 12, 2, 4, 14, 6, 4, 8, 10, 8, 6, 6, 22, 6, 2, 10, 14, 4, 6, 18, 2, 10, 14, 4, 2, 10, 14, 4, 8, 18, 4, 6, 2, 4, 6, 2, 12, 4, 20, 22, 12, 2, 4, 6, 6, 2, 6, 22, 2, 6, 16, 6, 12, 2, 6, 12, 16, 2, 4, 6, 14, 4, 2, 18, 24, 10, 6, 2, 10, 2, 10, 2, 10, 6, 2, 10, 2, 10, 6, 8, 30, 10, 2, 10, 8, 6, 10, 18, 6, 12, 12, 2, 18, 6, 4, 6, 6, 18, 2, 10]
private lemma gBlk4_ok : checkGaps 3491 gBlk4 = true := by decide +kernel

private def gBlk5 : List ℕ := [14, 6, 4, 2, 4, 24, 2, 12, 6, 16, 8, 6, 6, 18, 16, 2, 4, 6, 2, 6, 6, 10, 6, 12, 12, 18, 2, 6, 4, 18, 8, 24, 4, 2, 4, 6, 2, 12, 4, 14, 30, 10, 6, 12, 14, 6, 10, 12, 2, 4, 6, 8, 6, 10, 2, 4, 14, 6, 6, 4, 6, 2, 10, 2, 16, 12, 8, 18, 4, 6, 12, 2, 6, 6, 6, 28, 6, 14, 4, 8, 10, 8, 12, 18, 4, 2, 4, 24, 12, 6, 2, 16, 6, 6, 14, 10, 14, 4, 30, 6, 6, 6, 8, 6, 4, 2, 12, 6, 4, 2, 6, 22, 6, 2, 4, 18, 2, 4, 12, 2, 6, 4]
private lemma gBlk5_ok : checkGaps 4493 gBlk5 = true := by decide +kernel

private def gBlk6 : List ℕ := [26, 6, 6, 4, 8, 10, 32, 16, 2, 6, 4, 2, 4, 2, 10, 14, 6, 4, 8, 10, 6, 20, 4, 2, 6, 30, 4, 8, 10, 6, 6, 8, 6, 12, 4, 6, 2, 6, 4, 6, 2, 10, 2, 16, 6, 20, 4, 12, 14, 28, 6, 20, 4, 18, 8, 6, 4, 6, 14, 6, 6, 10, 2, 10, 12, 8, 10, 2, 10, 8, 12, 10, 24, 2, 4, 8, 6, 4, 8, 18, 10, 6, 6, 2, 6, 10, 12, 2, 10, 6, 6, 6, 8, 6, 10, 6, 2, 6, 6, 6, 10, 8, 24, 6, 22, 2, 18, 4, 8, 10, 30, 8, 18, 4, 2, 10, 6, 2, 6, 4, 18, 8]
private lemma gBlk6_ok : checkGaps 5531 gBlk6 = true := by decide +kernel

private def gBlk7 : List ℕ := [12, 18, 16, 6, 2, 12, 6, 10, 2, 10, 2, 6, 10, 14, 4, 24, 2, 16, 2, 10, 2, 10, 20, 4, 2, 4, 8, 16, 6, 6, 2, 12, 16, 8, 4, 6, 30, 2, 10, 2, 6, 4, 6, 6, 8, 6, 4, 12, 6, 8, 12, 4, 14, 12, 10, 24, 6, 12, 6, 2, 22, 8, 18, 10, 6, 14, 4, 2, 6, 10, 8, 6, 4, 6, 30, 14, 10, 2, 12, 10, 2, 16, 2, 18, 24, 18, 6, 16, 18, 6, 2, 18, 4, 6, 2, 10, 8, 10, 6, 6, 8, 4, 6, 2, 10, 2, 12, 4, 6, 6, 2, 12, 4, 14, 18, 4, 6, 20, 4, 8, 6, 4]
private lemma gBlk7_ok : checkGaps 6607 gBlk7 = true := by decide +kernel

private def gBlk8 : List ℕ := [8, 4, 14, 6, 4, 14, 12, 4, 2, 30, 4, 24, 6, 6, 12, 12, 14, 6, 4, 2, 4, 18, 6, 12, 8, 6, 4, 12, 2, 12, 30, 16, 2, 6, 22, 14, 6, 10, 12, 6, 2, 4, 8, 10, 6, 6, 24, 14, 6, 4, 8, 12, 18, 10, 2, 10, 2, 4, 6, 20, 6, 4, 14, 4, 2, 4, 14, 6, 12, 24, 10, 6, 8, 10, 2, 30, 4, 6, 2, 12, 4, 14, 6, 34, 12, 8, 6, 10, 2, 4, 20, 10, 8, 16, 2, 10, 14, 4, 2, 12, 6, 16, 6, 8, 4, 8, 4, 6, 8, 6, 6, 12, 6, 4, 6, 6, 8, 18, 4, 20, 4, 12]
private lemma gBlk8_ok : checkGaps 7691 gBlk8 = true := by decide +kernel

private def gBlk9 : List ℕ := [2, 10, 6, 2, 10, 12, 2, 4, 20, 6, 30, 6, 4, 8, 10, 12, 6, 2, 28, 2, 6, 4, 2, 16, 12, 2, 6, 10, 8, 24, 12, 6, 18, 6, 4, 14, 6, 4, 12, 8, 6, 12, 4, 6, 12, 6, 12, 2, 16, 20, 4, 2, 10, 18, 8, 4, 14, 4, 2, 6, 22, 6, 14, 6, 6, 10, 6, 2, 10, 2, 4, 2, 22, 2, 4, 6, 6, 12, 6, 14, 10, 12, 6, 8, 4, 36, 14, 12, 6, 4, 6, 2, 12, 6, 12, 16, 2, 10, 8, 22, 2, 12, 6, 4, 6, 18, 2, 12, 6, 4, 12, 8, 6, 12, 4, 6, 12, 6, 2, 12, 12, 4]
private lemma gBlk9_ok : checkGaps 8819 gBlk9 = true := by decide +kernel

private def gBlk10 : List ℕ := [14, 6, 16, 6, 2, 10, 8, 18, 6, 34, 2, 28, 2, 22, 6, 2, 10, 12, 2, 6, 4, 8, 22, 6, 2, 10, 8, 4, 6, 8, 4, 12, 18, 12, 20, 4, 6, 6, 8, 4, 2, 16, 12, 2, 10, 8, 10, 2, 4, 6, 14, 12, 22, 8, 28, 2, 4, 20, 4, 2, 4, 14, 10, 12, 2, 12, 16, 2, 28, 8, 22, 8, 4, 6, 6, 14, 4, 8, 12, 6, 6, 4, 20, 4, 18, 2, 12, 6, 4, 6, 14, 18, 10, 8, 10, 32, 6, 10, 6, 6, 2, 6, 16, 6, 2, 12, 6, 28, 2, 10, 8, 16, 6, 8, 6, 10, 24, 20, 10, 2, 10, 2]
private lemma gBlk10_ok : checkGaps 9887 gBlk10 = true := by decide +kernel

private def gBlk11 : List ℕ := [12, 4, 6, 20, 4, 2, 12, 18, 10, 2, 10, 2, 4, 20, 16, 26, 4, 8, 6, 4, 12, 6, 8, 12, 12, 6, 4, 8, 22, 2, 16, 14, 10, 6, 12, 12, 14, 6, 4, 20, 4, 12, 6, 2, 6, 6, 16, 8, 22, 2, 28, 8, 6, 4, 20, 4, 12, 24, 20, 4, 8, 10, 2, 16, 2, 12, 12, 34, 2, 4, 6, 12, 6, 6, 8, 6, 4, 2, 6, 24, 4, 20, 10, 6, 6, 14, 4, 6, 6, 2, 12, 6, 10, 2, 10, 6, 20, 4, 26, 4, 2, 6, 22, 2, 24, 4, 6, 2, 4, 6, 24, 6, 8, 4, 2, 34, 6, 8, 16, 12, 2, 10]
private lemma gBlk11_ok : checkGaps 11071 gBlk11 = true := by decide +kernel

private def gBlk12 : List ℕ := [2, 10, 6, 8, 4, 8, 12, 22, 6, 14, 4, 26, 4, 2, 12, 10, 8, 4, 8, 12, 4, 14, 6, 16, 6, 8, 4, 6, 6, 8, 6, 10, 12, 2, 6, 6, 16, 8, 6, 6, 12, 10, 2, 6, 18, 4, 6, 6, 6, 12, 18, 8, 6, 10, 8, 18, 4, 14, 6, 18, 10, 8, 10, 12, 2, 6, 12, 12, 36, 4, 6, 8, 4, 6, 2, 4, 18, 12, 6, 8, 6, 6, 4, 18, 2, 4, 2, 24, 4, 6, 6, 14, 30, 6, 4, 6, 12, 6, 20, 4, 8, 4, 8, 6, 6, 4, 30, 2, 10, 12, 8, 10, 8, 24, 6, 12, 4, 14, 4, 6, 2, 28]
private lemma gBlk12_ok : checkGaps 12251 gBlk12 = true := by decide +kernel

private def gBlk13 : List ℕ := [14, 16, 2, 12, 6, 4, 20, 10, 6, 6, 6, 8, 10, 12, 14, 10, 14, 16, 14, 10, 14, 6, 16, 6, 8, 6, 16, 20, 10, 2, 6, 4, 2, 4, 12, 2, 10, 2, 6, 22, 6, 2, 4, 18, 8, 10, 8, 22, 2, 10, 18, 14, 4, 2, 4, 18, 2, 4, 6, 8, 10, 2, 30, 4, 30, 2, 10, 2, 18, 4, 18, 6, 14, 10, 2, 4, 20, 36, 6, 4, 6, 14, 4, 20, 10, 14, 22, 6, 2, 30, 12, 10, 18, 2, 4, 14, 6, 22, 18, 2, 12, 6, 4, 8, 4, 8, 6, 10, 2, 12, 18, 10, 14, 16, 14, 4, 6, 6, 2, 6, 4, 2]
private lemma gBlk13_ok : checkGaps 13367 gBlk13 = true := by decide +kernel

private def gBlk14 : List ℕ := [28, 2, 28, 6, 2, 4, 6, 14, 4, 12, 14, 16, 14, 4, 6, 8, 6, 4, 6, 6, 6, 8, 4, 8, 4, 14, 16, 8, 6, 4, 12, 8, 16, 2, 10, 8, 4, 6, 26, 6, 10, 8, 4, 6, 12, 14, 30, 4, 14, 22, 8, 12, 4, 6, 8, 10, 6, 14, 10, 6, 2, 10, 12, 12, 14, 6, 6, 18, 10, 6, 8, 18, 4, 6, 2, 6, 10, 2, 10, 8, 6, 6, 10, 2, 18, 10, 2, 12, 4, 6, 8, 10, 12, 14, 12, 4, 8, 10, 6, 6, 20, 4, 14, 16, 14, 10, 8, 10, 12, 2, 18, 6, 12, 10, 12, 2, 4, 2, 12, 6, 4, 8]
private lemma gBlk14_ok : checkGaps 14563 gBlk14 = true := by decide +kernel

private def gBlk15 : List ℕ := [4, 44, 4, 2, 4, 2, 10, 12, 6, 6, 14, 4, 6, 6, 6, 8, 6, 36, 18, 4, 6, 2, 12, 6, 6, 6, 4, 14, 22, 12, 2, 18, 10, 6, 26, 24, 4, 2, 4, 2, 4, 14, 4, 6, 6, 8, 16, 12, 2, 42, 4, 2, 4, 24, 6, 6, 2, 18, 4, 14, 6, 28, 18, 14, 6, 10, 12, 2, 6, 12, 30, 6, 4, 6, 6, 14, 4, 2, 24, 4, 6, 6, 26, 10, 18, 6, 8, 6, 6, 30, 4, 12, 12, 2, 16, 2, 6, 4, 12, 18, 2, 6, 4, 26, 12, 6, 12, 4, 24, 24, 12, 6, 2, 12, 28, 8, 4, 6, 12, 2, 18, 6]
private lemma gBlk15_ok : checkGaps 15679 gBlk15 = true := by decide +kernel

private def gBlk16 : List ℕ := [4, 6, 6, 20, 16, 2, 6, 6, 18, 10, 6, 2, 4, 8, 6, 6, 24, 16, 6, 8, 10, 6, 14, 22, 8, 16, 6, 2, 12, 4, 2, 22, 8, 18, 34, 2, 6, 18, 4, 6, 6, 8, 10, 8, 18, 6, 4, 2, 4, 8, 16, 2, 12, 12, 6, 18, 4, 6, 6, 6, 2, 6, 12, 10, 20, 12, 18, 4, 6, 2, 16, 2, 10, 14, 4, 30, 2, 10, 12, 2, 24, 6, 16, 8, 10, 2, 12, 22, 6, 2, 16, 20, 10, 2, 12, 12, 18, 10, 12, 6, 2, 10, 2, 6, 10, 18, 2, 12, 6, 4, 6, 2, 24, 28, 2, 4, 2, 10, 2, 16, 12, 8]
private lemma gBlk16_ok : checkGaps 16927 gBlk16 = true := by decide +kernel

private def gBlk17 : List ℕ := [22, 2, 6, 4, 2, 10, 6, 20, 12, 10, 8, 12, 6, 6, 6, 4, 18, 2, 4, 12, 18, 2, 12, 6, 4, 2, 16, 12, 12, 14, 4, 8, 18, 4, 12, 14, 6, 6, 4, 8, 6, 4, 20, 12, 10, 14, 4, 2, 16, 2, 12, 30, 4, 6, 24, 20, 24, 10, 8, 12, 10, 12, 6, 12, 12, 6, 8, 16, 14, 6, 4, 6, 36, 20, 10, 30, 12, 2, 4, 2, 28, 12, 14, 6, 22, 8, 4, 18, 6, 14, 18, 4, 6, 2, 6, 34, 18, 2, 16, 6, 18, 2, 24, 4, 2, 6, 12, 6, 12, 10, 8, 6, 16, 12, 8, 10, 14, 40, 6, 2, 6, 4]
private lemma gBlk17_ok : checkGaps 18097 gBlk17 = true := by decide +kernel

private def gBlk18 : List ℕ := [12, 14, 4, 2, 4, 2, 4, 8, 6, 10, 6, 6, 2, 6, 6, 6, 12, 6, 24, 10, 2, 10, 6, 12, 6, 6, 14, 6, 6, 52, 20, 6, 10, 2, 10, 8, 10, 12, 12, 2, 6, 4, 14, 16, 8, 12, 6, 22, 2, 10, 8, 6, 22, 2, 22, 6, 8, 10, 12, 12, 2, 10, 6, 12, 2, 4, 14, 10, 2, 6, 18, 4, 12, 8, 18, 12, 6, 6, 4, 6, 6, 14, 4, 2, 12, 12, 4, 6, 18, 18, 12, 2, 16, 12, 8, 18, 10, 26, 4, 6, 8, 6, 6, 4, 2, 10, 20, 4, 6, 8, 4, 20, 10, 2, 34, 2, 4, 24, 2, 12, 12, 10]
private lemma gBlk18_ok : checkGaps 19391 gBlk18 = true := by decide +kernel

private def gBlk19 : List ℕ := [6, 2, 12, 30, 6, 12, 16, 12, 2, 22, 18, 12, 14, 10, 2, 12, 12, 4, 2, 4, 6, 12, 2, 16, 18, 2, 40, 8, 16, 6, 8, 10, 2, 4, 18, 8, 10, 8, 12, 4, 18, 2, 18, 10, 2, 4, 2, 4, 8, 28, 2, 6, 22, 12, 6, 14, 18, 4, 6, 8, 6, 6, 10, 8, 4, 2, 18, 10, 6, 20, 22, 8, 6, 30, 4, 2, 4, 18, 6, 30, 2, 4, 8, 6, 4, 6, 12, 14, 34, 14, 6, 4, 2, 6, 4, 14, 4, 2, 6, 28, 2, 4, 6, 8, 10, 2, 10, 2, 10, 2, 4, 30, 2, 12, 12, 10, 18, 12, 14, 10, 2, 12]
private lemma gBlk19_ok : checkGaps 20543 gBlk19 = true := by decide +kernel

private def gBlk20 : List ℕ := [6, 10, 6, 14, 12, 4, 14, 4, 18, 2, 10, 8, 4, 8, 10, 12, 18, 18, 8, 6, 18, 16, 14, 6, 6, 10, 14, 4, 6, 2, 12, 12, 4, 6, 6, 12, 2, 16, 2, 12, 6, 4, 14, 6, 4, 2, 12, 18, 4, 36, 18, 12, 12, 2, 4, 2, 4, 8, 12, 4, 36, 6, 18, 2, 12, 10, 6, 12, 24, 8, 6, 6, 16, 12, 2, 18, 10, 20, 10, 2, 6, 18, 4, 2, 40, 6, 2, 16, 2, 4, 8, 18, 10, 12, 6, 2, 10, 8, 4, 6, 12, 2, 10, 18, 8, 6, 4, 20, 4, 6, 36, 6, 2, 10, 6, 24, 6, 14, 16, 6, 18, 2]
private lemma gBlk20_ok : checkGaps 21751 gBlk20 = true := by decide +kernel

private def gBlk21 : List ℕ := [10, 20, 10, 8, 6, 4, 6, 2, 10, 2, 12, 4, 2, 4, 8, 10, 6, 12, 18, 14, 12, 16, 8, 6, 16, 8, 4, 2, 6, 18, 24, 18, 10, 12, 2, 4, 14, 10, 6, 6, 6, 18, 12, 2, 28, 18, 14, 16, 12, 14, 24, 12, 22, 6, 2, 10, 8, 4, 2, 4, 14, 12, 6, 4, 6, 14, 4, 2, 4, 30, 6, 2, 6, 10, 2, 30, 22, 2, 4, 6, 8, 6, 6, 16, 12, 12, 6, 8, 4, 2, 24, 12, 4, 6, 8, 6, 6, 10, 2, 6, 12, 28, 14, 6, 4, 12, 8, 6, 12, 4, 6, 14, 6, 12, 10, 6, 6, 8, 6, 6, 4, 2]
private lemma gBlk21_ok : checkGaps 22963 gBlk21 = true := by decide +kernel

private def gBlk22 : List ℕ := [4, 8, 12, 4, 14, 18, 10, 2, 16, 6, 20, 6, 10, 8, 4, 30, 36, 12, 8, 22, 12, 2, 6, 12, 16, 6, 6, 2, 18, 4, 26, 4, 8, 18, 10, 8, 10, 6, 14, 4, 20, 22, 18, 12, 8, 28, 12, 6, 6, 8, 6, 12, 24, 16, 14, 4, 14, 12, 6, 10, 12, 20, 6, 4, 8, 18, 12, 18, 10, 2, 4, 20, 10, 14, 4, 6, 2, 10, 24, 18, 2, 4, 20, 16, 14, 10, 14, 6, 4, 6, 20, 6, 10, 6, 2, 12, 6, 30, 10, 8, 6, 4, 6, 8, 40, 2, 4, 2, 12, 18, 4, 6, 8, 10, 6, 18, 18, 2, 12, 16, 8, 6]
private lemma gBlk22_ok : checkGaps 24109 gBlk22 = true := by decide +kernel

private def gBlk23 : List ℕ := [4, 6, 6, 2, 52, 14, 4, 20, 16, 2, 4, 6, 12, 2, 6, 12, 12, 6, 4, 14, 10, 6, 6, 14, 10, 14, 16, 8, 6, 12, 4, 8, 22, 6, 2, 18, 22, 6, 2, 18, 6, 16, 14, 10, 6, 12, 2, 6, 4, 8, 18, 12, 16, 2, 4, 14, 4, 8, 12, 12, 30, 16, 8, 4, 2, 6, 22, 12, 8, 10, 6, 6, 6, 14, 6, 18, 10, 12, 2, 10, 2, 4, 26, 4, 12, 8, 4, 18, 8, 10, 14, 16, 6, 6, 8, 10, 6, 8, 6, 12, 10, 20, 10, 8, 4, 12, 26, 18, 4, 12, 18, 6, 30, 6, 8, 6, 22, 12, 2, 4, 6, 6]
private lemma gBlk23_ok : checkGaps 25453 gBlk23 = true := by decide +kernel

private def gBlk24 : List ℕ := [2, 10, 2, 4, 6, 6, 2, 6, 22, 18, 6, 18, 12, 8, 12, 6, 10, 12, 2, 16, 2, 10, 2, 10, 18, 6, 20, 4, 2, 6, 22, 6, 6, 18, 6, 14, 12, 16, 2, 6, 6, 4, 14, 12, 4, 2, 18, 16, 36, 12, 6, 14, 28, 2, 12, 6, 12, 6, 4, 2, 16, 30, 8, 24, 6, 30, 10, 2, 18, 4, 6, 12, 8, 22, 2, 6, 22, 18, 2, 10, 2, 10, 30, 2, 28, 6, 14, 16, 6, 20, 16, 2, 6, 4, 32, 4, 2, 4, 6, 2, 12, 4, 6, 6, 12, 2, 6, 4, 6, 8, 6, 4, 20, 4, 32, 10, 8, 16, 2, 22, 2, 4]
private lemma gBlk24_ok : checkGaps 26699 gBlk24 = true := by decide +kernel

private def gBlk25 : List ℕ := [6, 8, 6, 16, 14, 4, 18, 8, 4, 20, 6, 12, 12, 6, 10, 2, 10, 2, 12, 28, 12, 18, 2, 18, 10, 8, 10, 48, 2, 4, 6, 8, 10, 2, 10, 30, 2, 36, 6, 10, 6, 2, 18, 4, 6, 8, 16, 14, 16, 6, 14, 4, 20, 4, 6, 2, 10, 12, 2, 6, 12, 6, 6, 4, 12, 2, 6, 4, 12, 6, 8, 4, 2, 6, 18, 10, 6, 8, 12, 6, 22, 2, 6, 12, 18, 4, 14, 6, 4, 20, 6, 16, 8, 4, 8, 22, 8, 12, 6, 6, 16, 12, 18, 30, 8, 4, 2, 4, 6, 26, 4, 14, 24, 22, 6, 2, 6, 10, 6, 14, 6, 6]
private lemma gBlk25_ok : checkGaps 27947 gBlk25 = true := by decide +kernel

private def gBlk26 : List ℕ := [12, 10, 6, 2, 12, 10, 12, 8, 18, 18, 10, 6, 8, 16, 6, 6, 8, 16, 20, 4, 2, 10, 2, 10, 12, 6, 8, 6, 10, 20, 10, 18, 26, 4, 6, 30, 2, 4, 8, 6, 12, 12, 18, 4, 8, 22, 6, 2, 12, 34, 6, 18, 12, 6, 2, 28, 14, 16, 14, 4, 14, 12, 4, 6, 6, 2, 36, 4, 6, 20, 12, 24, 6, 22, 2, 16, 18, 12, 12, 18, 2, 6, 6, 6, 4, 6, 14, 4, 2, 22, 8, 12, 6, 10, 6, 8, 12, 18, 12, 6, 10, 2, 22, 14, 6, 6, 4, 18, 6, 20, 22, 2, 12, 24, 4, 18, 18, 2, 22, 2, 4, 12]
private lemma gBlk26_ok : checkGaps 29179 gBlk26 = true := by decide +kernel

private def gBlk27 : List ℕ := [8, 12, 10, 14, 4, 2, 18, 16, 38, 6, 6, 6, 12, 10, 6, 12, 8, 6, 4, 6, 14, 30, 6, 10, 8, 22, 6, 8, 12, 10, 2, 10, 2, 6, 10, 2, 10, 12, 18, 20, 6, 4, 8, 22, 6, 6, 30, 6, 14, 6, 12, 12, 6, 10, 2, 10, 30, 2, 16, 8, 4, 2, 6, 18, 4, 2, 6, 4, 26, 4, 8, 6, 10, 2, 4, 6, 8, 4, 6, 30, 12, 2, 6, 6, 4, 20, 22, 8, 4, 2, 4, 72, 8, 4, 8, 22, 2, 4, 14, 10, 2, 4, 20, 6, 10, 18, 6, 20, 16, 6, 8, 6, 4, 20, 12, 22, 2, 4, 2, 12, 10, 18]
private lemma gBlk27_ok : checkGaps 30509 gBlk27 = true := by decide +kernel

private def gBlk28 : List ℕ := [2, 22, 6, 18, 30, 2, 10, 14, 10, 8, 16, 50, 6, 10, 8, 10, 12, 6, 18, 2, 22, 6, 2, 4, 6, 8, 6, 6, 10, 18, 2, 22, 2, 16, 14, 10, 6, 2, 12, 10, 20, 4, 14, 6, 4, 36, 2, 4, 6, 12, 2, 4, 14, 12, 6, 4, 6, 2, 6, 4, 20, 10, 2, 10, 6, 12, 2, 24, 12, 12, 6, 6, 4, 24, 2, 4, 24, 2, 6, 4, 6, 8, 16, 6, 2, 10, 12, 14, 6, 34, 6, 14, 6, 4, 2, 30, 22, 8, 4, 6, 8, 4, 2, 28, 2, 6, 4, 26, 18, 22, 2, 6, 16, 6, 2, 16, 12, 2, 12, 4, 6, 6]
private lemma gBlk28_ok : checkGaps 31769 gBlk28 = true := by decide +kernel

private def gBlk29 : List ℕ := [14, 10, 6, 8, 12, 4, 18, 2, 10, 8, 16, 6, 6, 30, 2, 10, 18, 2, 10, 8, 4, 8, 12, 24, 40, 2, 12, 10, 6, 12, 2, 12, 4, 2, 4, 6, 18, 14, 12, 6, 4, 14, 30, 4, 8, 10, 8, 6, 10, 18, 8, 4, 14, 16, 6, 8, 4, 6, 2, 10, 2, 12, 4, 2, 4, 6, 8, 4, 6, 32, 24, 10, 8, 18, 10, 2, 6, 10, 2, 4, 18, 6, 12, 2, 16, 2, 22, 6, 6, 8, 18, 4, 18, 12, 8, 6, 4, 20, 6, 30, 22, 12, 2, 6, 18, 4, 62, 4, 2, 12, 6, 10, 2, 12, 12, 28, 2, 4, 14, 22, 6, 2]
private lemma gBlk29_ok : checkGaps 32999 gBlk29 = true := by decide +kernel

private def gBlk30 : List ℕ := [6, 6, 10, 14, 4, 2, 10, 6, 8, 10, 14, 10, 6, 2, 12, 22, 18, 8, 10, 18, 12, 2, 12, 4, 12, 2, 10, 2, 6, 18, 6, 6, 34, 6, 2, 12, 4, 6, 18, 18, 2, 16, 6, 6, 8, 6, 10, 18, 8, 10, 8, 10, 2, 4, 18, 26, 12, 22, 2, 4, 2, 22, 6, 6, 14, 16, 6, 20, 10, 12, 2, 18, 42, 4, 24, 2, 6, 10, 12, 2, 6, 10, 8, 4, 6, 12, 12, 8, 4, 6, 12, 30, 20, 6, 24, 6, 10, 12, 2, 10, 20, 6, 6, 4, 12, 14, 10, 18, 12, 8, 6, 12, 4, 14, 10, 2, 12, 30, 16, 2, 12, 6]
private lemma gBlk30_ok : checkGaps 34261 gBlk30 = true := by decide +kernel

private def gBlk31 : List ℕ := [4, 2, 4, 6, 26, 4, 18, 2, 4, 6, 14, 54, 6, 52, 2, 16, 6, 6, 12, 26, 4, 2, 6, 22, 6, 2, 12, 12, 6, 10, 18, 2, 12, 12, 10, 18, 12, 6, 8, 6, 10, 6, 8, 4, 2, 4, 20, 24, 6, 6, 10, 14, 10, 2, 22, 6, 14, 10, 26, 4, 18, 8, 12, 12, 10, 12, 6, 8, 16, 6, 8, 6, 6, 22, 2, 10, 20, 10, 6, 44, 18, 6, 10, 2, 4, 6, 14, 4, 26, 4, 2, 12, 10, 8, 4, 8, 12, 4, 12, 8, 22, 8, 6, 10, 18, 6, 6, 8, 6, 12, 4, 8, 18, 10, 12, 6, 12, 2, 6, 4, 2, 16]
private lemma gBlk31_ok : checkGaps 35527 gBlk31 = true := by decide +kernel

private def gBlk32 : List ℕ := [12, 12, 14, 10, 14, 6, 10, 12, 2, 12, 6, 4, 6, 2, 12, 4, 26, 6, 18, 6, 10, 6, 2, 18, 10, 8, 4, 26, 10, 20, 6, 16, 20, 12, 10, 8, 10, 2, 16, 6, 20, 10, 20, 4, 30, 2, 4, 8, 16, 2, 18, 4, 2, 6, 10, 18, 12, 14, 18, 6, 16, 20, 6, 4, 8, 6, 4, 6, 12, 8, 10, 2, 12, 6, 4, 2, 6, 10, 2, 16, 12, 14, 10, 6, 8, 6, 28, 2, 6, 18, 30, 34, 2, 16, 12, 2, 18, 16, 6, 8, 10, 8, 10, 8, 10, 44, 6, 6, 4, 20, 4, 2, 4, 14, 28, 8, 6, 16, 14, 30, 6, 30]
private lemma gBlk32_ok : checkGaps 36809 gBlk32 = true := by decide +kernel

private def gBlk33 : List ℕ := [4, 14, 10, 6, 6, 8, 4, 18, 12, 6, 2, 22, 12, 8, 6, 12, 4, 14, 4, 6, 2, 4, 18, 20, 6, 16, 38, 16, 2, 4, 6, 2, 40, 42, 14, 4, 6, 2, 24, 10, 6, 2, 18, 10, 12, 2, 16, 2, 6, 16, 6, 8, 4, 2, 10, 6, 8, 10, 2, 18, 16, 8, 12, 18, 12, 6, 12, 10, 6, 6, 18, 12, 14, 4, 2, 10, 20, 6, 12, 6, 16, 26, 4, 18, 2, 4, 32, 10, 8, 6, 4, 6, 6, 14, 6, 18, 4, 2, 18, 10, 8, 10, 8, 10, 2, 4, 6, 2, 10, 42, 8, 12, 4, 6, 18, 2, 16, 8, 4, 2, 10, 14]
private lemma gBlk33_ok : checkGaps 38149 gBlk33 = true := by decide +kernel

private def gBlk34 : List ℕ := [12, 10, 20, 4, 8, 10, 38, 4, 6, 2, 10, 20, 10, 12, 6, 12, 26, 12, 4, 8, 28, 8, 4, 8, 24, 6, 10, 8, 6, 16, 12, 8, 10, 12, 8, 22, 6, 2, 10, 2, 6, 10, 6, 6, 8, 6, 4, 14, 28, 8, 16, 18, 8, 4, 6, 20, 4, 18, 6, 2, 24, 24, 6, 6, 12, 12, 4, 2, 22, 2, 10, 6, 8, 12, 4, 20, 18, 6, 4, 12, 24, 6, 6, 54, 8, 6, 4, 26, 36, 4, 2, 4, 26, 12, 12, 4, 6, 6, 8, 12, 10, 2, 12, 16, 18, 6, 8, 6, 12, 18, 10, 2, 54, 4, 2, 10, 30, 12, 8, 4, 8, 16]
private lemma gBlk34_ok : checkGaps 39397 gBlk34 = true := by decide +kernel

private def gBlk35 : List ℕ := [14, 12, 6, 4, 6, 12, 6, 2, 4, 14, 12, 4, 14, 6, 24, 6, 6, 10, 12, 12, 20, 18, 6, 6, 16, 8, 4, 6, 20, 4, 32, 4, 14, 10, 2, 6, 12, 16, 2, 4, 6, 12, 2, 10, 8, 6, 4, 2, 10, 14, 6, 6, 12, 18, 34, 8, 10, 6, 24, 6, 2, 10, 12, 2, 30, 10, 14, 12, 12, 16, 6, 6, 2, 18, 4, 6, 30, 14, 4, 6, 6, 2, 6, 4, 6, 14, 6, 4, 8, 10, 12, 6, 32, 10, 8, 22, 2, 10, 6, 24, 8, 4, 30, 6, 2, 12, 16, 8, 6, 4, 6, 8, 16, 14, 6, 6, 4, 2, 10, 12, 2, 16]
private lemma gBlk35_ok : checkGaps 40787 gBlk35 = true := by decide +kernel

private def gBlk36 : List ℕ := [14, 4, 2, 4, 20, 18, 10, 2, 10, 6, 12, 30, 8, 18, 12, 10, 2, 6, 6, 4, 12, 12, 2, 4, 12, 18, 24, 2, 10, 6, 8, 16, 8, 6, 12, 10, 14, 6, 12, 6, 6, 4, 2, 24, 4, 6, 8, 6, 4, 2, 4, 6, 14, 4, 8, 10, 24, 24, 12, 2, 6, 12, 22, 30, 2, 6, 18, 10, 6, 6, 8, 4, 2, 6, 10, 8, 10, 6, 8, 16, 6, 14, 6, 4, 24, 8, 10, 2, 12, 6, 4, 36, 2, 22, 6, 8, 6, 10, 8, 6, 12, 10, 14, 10, 6, 18, 12, 2, 12, 4, 26, 10, 14, 16, 18, 8, 18, 12, 12, 6, 16, 14]
private lemma gBlk36_ok : checkGaps 41999 gBlk36 = true := by decide +kernel

private def gBlk37 : List ℕ := [24, 10, 12, 8, 22, 6, 2, 10, 60, 6, 2, 4, 8, 16, 14, 10, 6, 24, 6, 12, 18, 24, 2, 30, 4, 2, 12, 6, 10, 2, 4, 14, 6, 16, 2, 10, 8, 22, 20, 6, 4, 32, 6, 18, 4, 2, 4, 2, 4, 8, 52, 14, 22, 2, 22, 20, 10, 8, 10, 2, 6, 4, 14, 4, 6, 20, 4, 6, 2, 12, 12, 6, 12, 16, 2, 12, 10, 8, 4, 6, 2, 28, 12, 8, 10, 12, 2, 4, 14, 28, 8, 6, 4, 2, 4, 6, 2, 12, 58, 6, 14, 10, 2, 6, 28, 32, 4, 30, 8, 6, 4, 6, 12, 12, 2, 4, 6, 6, 14, 16, 8, 30]
private lemma gBlk37_ok : checkGaps 43237 gBlk37 = true := by decide +kernel

private def gBlk38 : List ℕ := [4, 2, 10, 8, 6, 4, 6, 26, 4, 12, 2, 10, 18, 12, 12, 18, 2, 4, 12, 8, 12, 10, 20, 4, 8, 16, 12, 8, 6, 16, 8, 10, 12, 14, 6, 4, 8, 12, 4, 20, 6, 40, 8, 16, 6, 36, 2, 6, 4, 6, 2, 22, 18, 2, 10, 6, 36, 14, 12, 4, 18, 8, 4, 14, 10, 2, 10, 8, 4, 2, 18, 16, 12, 14, 10, 14, 6, 6, 42, 10, 6, 6, 20, 10, 8, 12, 4, 12, 18, 2, 10, 14, 18, 10, 18, 8, 6, 4, 14, 6, 10, 30, 14, 6, 6, 4, 12, 38, 4, 2, 4, 6, 8, 12, 10, 6, 18, 6, 50, 6, 4, 6]
private lemma gBlk38_ok : checkGaps 44617 gBlk38 = true := by decide +kernel

private def gBlk39 : List ℕ := [12, 8, 10, 32, 6, 22, 2, 10, 12, 18, 2, 6, 4, 30, 8, 6, 6, 18, 10, 2, 4, 12, 20, 10, 8, 24, 10, 2, 6, 22, 6, 2, 18, 10, 12, 2, 30, 18, 12, 28, 2, 6, 4, 6, 14, 6, 12, 10, 8, 4, 12, 26, 10, 8, 6, 16, 2, 10, 18, 14, 6, 4, 6, 14, 16, 2, 6, 4, 12, 20, 4, 20, 4, 6, 12, 2, 36, 4, 6, 2, 10, 2, 22, 8, 6, 10, 12, 12, 18, 14, 24, 36, 4, 20, 24, 10, 6, 2, 28, 6, 18, 8, 4, 6, 8, 6, 4, 2, 12, 28, 18, 14, 16, 14, 18, 10, 8, 6, 4, 6, 6, 8]
private lemma gBlk39_ok : checkGaps 45959 gBlk39 = true := by decide +kernel

private def gBlk40 : List ℕ := [22, 12, 2, 10, 18, 6, 2, 18, 10, 2, 12, 10, 18, 32, 6, 4, 6, 6, 8, 6, 6, 10, 20, 6, 12, 10, 8, 10, 14, 6, 10, 14, 4, 2, 22, 18, 2, 10, 2, 4, 20, 4, 2, 34, 2, 12, 6, 10, 2, 10, 18, 6, 14, 12, 12, 22, 8, 6, 16, 6, 8, 4, 12, 6, 8, 4, 36, 6, 6, 20, 24, 6, 12, 18, 10, 2, 10, 26, 6, 16, 8, 6, 4, 24, 18, 8, 12, 12, 10, 18, 12, 2, 24, 4, 12, 18, 12, 14, 10, 2, 4, 24, 12, 14, 10, 6, 2, 6, 4, 6, 26, 4, 6, 6, 2, 22, 8, 18, 4, 18, 8, 4]
private lemma gBlk40_ok : checkGaps 47317 gBlk40 = true := by decide +kernel

private def gBlk41 : List ℕ := [24, 2, 12, 12, 4, 2, 52, 2, 18, 6, 4, 6, 12, 2, 6, 12, 10, 8, 4, 2, 24, 10, 2, 10, 2, 12, 6, 18, 40, 6, 20, 16, 2, 12, 6, 10, 12, 2, 4, 6, 14, 12, 12, 22, 6, 8, 4, 2, 16, 18, 12, 2, 6, 16, 6, 2, 6, 4, 12, 30, 8, 16, 2, 18, 10, 24, 2, 6, 24, 4, 2, 22, 2, 16, 2, 6, 12, 4, 18, 8, 4, 14, 4, 18, 24, 6, 2, 6, 10, 2, 10, 38, 6, 10, 14, 6, 6, 24, 4, 2, 12, 16, 14, 16, 12, 2, 6, 10, 26, 4, 2, 12, 6, 4, 12, 8, 12, 10, 18, 6, 14, 28]
private lemma gBlk41_ok : checkGaps 48623 gBlk41 = true := by decide +kernel

private def gBlk42 : List ℕ := [2, 6, 10, 2, 4, 14, 34, 2, 6, 22, 2, 10, 14, 4, 2, 16, 8, 10, 6, 8, 10, 8, 4, 6, 2, 16, 6, 6, 18, 30, 14, 6, 4, 30, 2, 10, 14, 4, 20, 10, 8, 4, 8, 18, 4, 14, 6, 4, 24, 6, 6, 18, 18, 2, 36, 6, 10, 14, 12, 4, 6, 2, 30, 6, 4, 2, 6, 28, 20, 4, 20, 12, 24, 16, 18, 12, 14, 6, 4, 12, 32, 12, 6, 10, 8, 10, 6, 18, 2, 16, 14, 6, 22, 6, 12, 2, 18, 4, 8, 30, 12, 4, 12, 2, 10, 38, 22, 2, 4, 14, 6, 12, 24, 4, 2, 4, 14, 12, 10, 2, 16, 6]
private lemma gBlk42_ok : checkGaps 49919 gBlk42 = true := by decide +kernel

private def gBlk43 : List ℕ := [20, 4, 20, 22, 12, 2, 4, 2, 12, 22, 24, 6, 6, 2, 6, 4, 6, 2, 10, 12, 12, 6, 2, 6, 16, 8, 6, 4, 18, 12, 12, 14, 4, 12, 6, 8, 6, 18, 6, 10, 12, 14, 6, 4, 8, 22, 6, 2, 28, 18, 2, 18, 10, 6, 14, 10, 2, 10, 14, 6, 10, 2, 22, 6, 8, 6, 16, 12, 8, 22, 2, 4, 14, 18, 12, 6, 24, 6, 10, 2, 12, 22, 18, 6, 20, 6, 10, 14, 4, 2, 6, 12, 22, 14, 12, 4, 6, 8, 22, 2, 10, 12, 8, 40, 2, 6, 10, 8, 4, 42, 20, 4, 32, 12, 10, 6, 12, 12, 2, 10, 8, 6]
private lemma gBlk43_ok : checkGaps 51263 gBlk43 = true := by decide +kernel

private def gBlk44 : List ℕ := [4, 8, 4, 26, 18, 4, 8, 28, 6, 18, 6, 12, 2, 10, 6, 6, 14, 10, 12, 14, 24, 6, 4, 20, 22, 2, 18, 4, 6, 12, 2, 16, 18, 14, 6, 6, 4, 6, 8, 18, 4, 14, 30, 4, 18, 8, 10, 2, 4, 8, 12, 4, 12, 18, 2, 12, 10, 2, 16, 8, 4, 30, 2, 6, 28, 2, 10, 2, 18, 10, 14, 4, 26, 6, 18, 4, 20, 6, 4, 8, 18, 4, 12, 26, 24, 4, 20, 22, 2, 18, 22, 2, 4, 12, 2, 6, 6, 6, 4, 6, 14, 4, 24, 12, 6, 18, 2, 12, 28, 14, 4, 6, 8, 22, 6, 12, 18, 8, 4, 20, 6, 4]
private lemma gBlk44_ok : checkGaps 52567 gBlk44 = true := by decide +kernel

private def gBlk45 : List ℕ := [6, 2, 18, 6, 4, 12, 12, 8, 28, 6, 8, 10, 2, 24, 12, 10, 24, 8, 10, 20, 12, 6, 12, 12, 4, 14, 12, 24, 34, 18, 8, 10, 6, 18, 8, 4, 8, 16, 14, 6, 4, 6, 24, 2, 6, 4, 6, 2, 16, 6, 6, 20, 24, 4, 2, 4, 14, 4, 18, 2, 6, 12, 4, 14, 4, 2, 18, 16, 6, 6, 2, 16, 20, 6, 6, 30, 4, 8, 6, 24, 16, 6, 6, 8, 12, 30, 4, 18, 18, 8, 4, 26, 10, 2, 22, 8, 10, 14, 6, 4, 18, 8, 12, 28, 2, 6, 4, 12, 6, 24, 6, 8, 10, 20, 16, 8, 30, 6, 6, 4, 2, 10]
private lemma gBlk45_ok : checkGaps 53891 gBlk45 = true := by decide +kernel

private def gBlk46 : List ℕ := [14, 6, 10, 32, 22, 18, 2, 4, 2, 4, 8, 22, 8, 18, 12, 28, 2, 16, 12, 18, 14, 10, 18, 12, 6, 32, 10, 14, 6, 10, 2, 10, 2, 6, 22, 2, 4, 6, 8, 10, 6, 14, 6, 4, 12, 30, 24, 6, 6, 8, 6, 4, 2, 4, 6, 8, 6, 6, 22, 18, 8, 4, 2, 18, 6, 4, 2, 16, 18, 20, 10, 6, 6, 30, 2, 12, 28, 6, 6, 6, 2, 12, 10, 8, 18, 18, 4, 8, 18, 10, 2, 28, 2, 10, 14, 4, 2, 30, 12, 22, 26, 10, 8, 6, 10, 8, 16, 14, 6, 6, 10, 14, 6, 4, 2, 10, 12, 2, 6, 10, 8, 4]
private lemma gBlk46_ok : checkGaps 55229 gBlk46 = true := by decide +kernel

private def gBlk47 : List ℕ := [2, 10, 26, 22, 6, 2, 12, 18, 4, 26, 4, 8, 10, 6, 14, 10, 2, 18, 6, 10, 20, 6, 6, 4, 24, 2, 4, 8, 6, 16, 14, 16, 18, 2, 4, 12, 2, 10, 2, 6, 12, 10, 6, 6, 20, 6, 4, 6, 38, 4, 6, 12, 14, 4, 12, 8, 10, 12, 12, 8, 4, 6, 14, 10, 6, 12, 2, 10, 18, 2, 18, 10, 8, 10, 2, 12, 4, 14, 28, 2, 16, 2, 18, 6, 10, 6, 8, 16, 14, 30, 10, 20, 6, 10, 24, 2, 28, 2, 12, 16, 6, 8, 36, 4, 8, 4, 14, 12, 10, 8, 12, 4, 6, 8, 4, 6, 14, 22, 8, 6, 4, 2]
private lemma gBlk47_ok : checkGaps 56531 gBlk47 = true := by decide +kernel

private def gBlk48 : List ℕ := [10, 6, 20, 10, 8, 6, 6, 22, 18, 2, 16, 6, 20, 4, 26, 4, 14, 22, 14, 4, 12, 6, 8, 4, 6, 6, 26, 10, 2, 18, 18, 4, 2, 16, 2, 18, 4, 6, 8, 4, 6, 12, 2, 6, 6, 28, 38, 4, 8, 16, 26, 4, 2, 10, 12, 2, 10, 8, 6, 10, 12, 2, 10, 2, 24, 4, 30, 26, 6, 6, 18, 6, 6, 22, 2, 10, 18, 26, 4, 18, 8, 6, 6, 12, 16, 6, 8, 16, 6, 8, 16, 2, 42, 58, 8, 4, 6, 2, 4, 8, 16, 6, 20, 4, 12, 12, 6, 12, 2, 10, 2, 6, 22, 2, 10, 6, 8, 6, 10, 14, 6, 6]
private lemma gBlk48_ok : checkGaps 57793 gBlk48 = true := by decide +kernel

private def gBlk49 : List ℕ := [4, 18, 8, 10, 8, 16, 14, 10, 2, 10, 2, 12, 6, 4, 20, 10, 8, 52, 8, 10, 6, 2, 10, 8, 10, 6, 6, 8, 10, 2, 22, 2, 4, 6, 14, 4, 2, 24, 12, 4, 26, 18, 4, 6, 14, 30, 6, 4, 6, 2, 22, 8, 4, 6, 2, 22, 6, 8, 16, 6, 14, 4, 6, 18, 8, 12, 6, 12, 24, 30, 16, 8, 34, 8, 22, 6, 14, 10, 18, 14, 4, 12, 8, 4, 36, 6, 6, 2, 10, 2, 4, 20, 6, 6, 10, 12, 6, 2, 40, 8, 6, 28, 6, 2, 12, 18, 4, 24, 14, 6, 6, 10, 20, 10, 14, 16, 14, 16, 6, 8, 36, 4]
private lemma gBlk49_ok : checkGaps 59119 gBlk49 = true := by decide +kernel

private def gBlk50 : List ℕ := [12, 12, 6, 12, 50, 12, 6, 4, 6, 6, 8, 6, 10, 2, 10, 2, 18, 10, 14, 16, 8, 6, 4, 20, 4, 2, 10, 6, 14, 18, 10, 38, 10, 18, 2, 10, 2, 12, 4, 2, 4, 14, 6, 10, 8, 40, 6, 20, 4, 12, 8, 6, 34, 8, 22, 8, 12, 10, 2, 16, 42, 12, 8, 22, 8, 22, 8, 6, 34, 2, 6, 4, 14, 6, 16, 2, 22, 6, 8, 24, 22, 6, 2, 12, 4, 6, 14, 4, 8, 24, 4, 6, 6, 2, 22, 20, 6, 4, 14, 4, 6, 6, 8, 6, 10, 6, 8, 6, 16, 14, 6, 6, 22, 6, 24, 32, 6, 18, 6, 18, 10, 8]
private lemma gBlk50_ok : checkGaps 60497 gBlk50 = true := by decide +kernel

private def gBlk51 : List ℕ := [30, 18, 6, 16, 12, 6, 12, 2, 6, 4, 12, 8, 6, 22, 8, 6, 4, 14, 10, 18, 20, 10, 2, 6, 4, 2, 28, 18, 2, 10, 6, 6, 6, 14, 40, 24, 2, 4, 8, 12, 4, 20, 4, 32, 18, 16, 6, 36, 8, 6, 4, 6, 14, 4, 6, 26, 6, 10, 14, 18, 10, 6, 6, 14, 10, 6, 6, 14, 6, 24, 4, 14, 22, 8, 12, 10, 8, 12, 18, 10, 18, 8, 24, 10, 8, 4, 24, 6, 18, 6, 2, 10, 30, 2, 10, 2, 4, 2, 40, 2, 28, 8, 6, 6, 18, 6, 10, 14, 4, 18, 30, 18, 2, 12, 30, 6, 30, 4, 18, 12, 2, 4]
private lemma gBlk51_ok : checkGaps 61879 gBlk51 = true := by decide +kernel

private def gBlk52 : List ℕ := [14, 6, 10, 6, 8, 6, 10, 12, 2, 6, 12, 10, 2, 18, 4, 20, 4, 6, 14, 6, 6, 22, 6, 6, 8, 18, 18, 10, 2, 10, 2, 6, 4, 6, 12, 18, 2, 10, 8, 4, 18, 2, 6, 6, 6, 10, 8, 10, 6, 18, 12, 8, 12, 6, 4, 6, 14, 16, 2, 12, 4, 6, 38, 6, 6, 16, 20, 28, 20, 10, 6, 6, 14, 4, 26, 4, 14, 10, 18, 14, 28, 2, 4, 14, 16, 2, 28, 6, 8, 6, 34, 8, 4, 18, 2, 16, 8, 6, 40, 8, 18, 4, 30, 6, 12, 2, 30, 6, 10, 14, 40, 14, 10, 2, 12, 10, 8, 4, 8, 6, 6, 28]
private lemma gBlk52_ok : checkGaps 63317 gBlk52 = true := by decide +kernel

private def gBlk53 : List ℕ := [2, 4, 12, 14, 16, 8, 30, 16, 18, 2, 10, 18, 6, 32, 4, 18, 6, 2, 12, 10, 18, 2, 6, 10, 14, 18, 28, 6, 8, 16, 2, 4, 20, 10, 8, 18, 10, 2, 10, 8, 4, 6, 12, 6, 20, 4, 2, 6, 4, 20, 10, 26, 18, 10, 2, 18, 6, 16, 14, 4, 26, 4, 14, 10, 12, 14, 6, 6, 4, 14, 10, 2, 30, 18, 22, 2, 16, 2, 4, 8, 6, 6, 16, 2, 6, 12, 10, 8, 12, 4, 14, 4, 6, 20, 10, 12, 2, 6, 6, 4, 2, 10, 2, 30, 16, 12, 20, 18, 4, 6, 2, 4, 8, 16, 14, 18, 22, 6, 2, 22, 6, 6]
private lemma gBlk53_ok : checkGaps 64661 gBlk53 = true := by decide +kernel

private def gBlk54 : List ℕ := [18, 2, 10, 36, 8, 4, 6, 20, 4, 12, 6, 14, 4, 2, 28, 24, 8, 4, 6, 12, 30, 18, 32, 22, 8, 36, 6, 4, 12, 2, 12, 4, 6, 20, 10, 18, 18, 8, 6, 4, 24, 8, 10, 14, 6, 4, 8, 12, 16, 2, 16, 6, 8, 16, 12, 14, 10, 30, 14, 4, 12, 8, 12, 6, 10, 2, 12, 28, 6, 12, 12, 20, 10, 2, 10, 14, 6, 6, 30, 4, 8, 12, 4, 2, 10, 14, 4, 26, 18, 12, 10, 6, 8, 4, 12, 6, 24, 18, 8, 10, 2, 12, 4, 12, 12, 6, 2, 22, 2, 4, 2, 12, 16, 14, 10, 2, 16, 18, 32, 4, 6, 20]
private lemma gBlk54_ok : checkGaps 65963 gBlk54 = true := by decide +kernel

private def gBlk55 : List ℕ := [22, 8, 10, 2, 10, 6, 2, 4, 14, 6, 24, 4, 8, 4, 6, 12, 12, 8, 6, 10, 12, 8, 10, 2, 10, 12, 6, 12, 12, 20, 28, 20, 10, 14, 10, 8, 10, 6, 2, 4, 14, 6, 6, 12, 6, 12, 10, 14, 10, 14, 16, 8, 10, 26, 4, 2, 6, 4, 14, 4, 6, 12, 8, 6, 30, 18, 12, 6, 12, 16, 12, 12, 2, 28, 6, 14, 10, 36, 2, 4, 6, 8, 12, 22, 18, 2, 30, 18, 22, 20, 18, 10, 38, 6, 4, 2, 24, 4, 6, 6, 2, 10, 6, 14, 10, 8, 4, 24, 14, 16, 14, 22, 6, 20, 10, 14, 4, 12, 12, 2, 16, 8]
private lemma gBlk55_ok : checkGaps 67369 gBlk55 = true := by decide +kernel

private def gBlk56 : List ℕ := [6, 6, 18, 4, 6, 14, 22, 6, 2, 42, 16, 2, 10, 6, 2, 4, 6, 8, 10, 20, 16, 30, 8, 10, 8, 10, 2, 30, 6, 6, 36, 10, 8, 16, 6, 2, 12, 28, 2, 4, 6, 18, 12, 6, 8, 10, 2, 4, 50, 4, 20, 4, 30, 8, 4, 6, 12, 2, 24, 4, 8, 18, 6, 4, 6, 8, 10, 2, 4, 2, 40, 18, 36, 30, 30, 8, 16, 14, 6, 12, 28, 2, 22, 2, 4, 12, 30, 12, 6, 2, 4, 14, 10, 2, 18, 22, 12, 18, 2, 10, 18, 32, 6, 4, 2, 6, 10, 20, 12, 10, 6, 12, 20, 12, 6, 4, 2, 16, 2, 16, 6, 14]
private lemma gBlk56_ok : checkGaps 68737 gBlk56 = true := by decide +kernel

private def gBlk57 : List ℕ := [4, 2, 16, 2, 6, 16, 6, 8, 4, 8, 22, 18, 8, 12, 4, 8, 6, 24, 22, 6, 2, 12, 30, 6, 10, 12, 6, 2, 22, 6, 2, 12, 6, 22, 8, 12, 22, 2, 10, 6, 18, 12, 2, 6, 12, 18, 6, 4, 20, 22, 8, 12, 24, 16, 14, 10, 30, 18, 2, 6, 4, 14, 10, 2, 12, 10, 12, 6, 2, 16, 12, 2, 6, 12, 10, 2, 10, 6, 2, 12, 12, 16, 20, 10, 12, 8, 30, 10, 14, 4, 6, 8, 6, 4, 20, 18, 24, 4, 12, 8, 4, 2, 24, 6, 24, 10, 2, 4, 6, 2, 6, 6, 6, 4, 24, 2, 10, 12, 2, 6, 10, 8]
private lemma gBlk57_ok : checkGaps 70177 gBlk57 = true := by decide +kernel

private def gBlk58 : List ℕ := [6, 10, 18, 2, 6, 4, 20, 24, 10, 12, 2, 12, 6, 24, 4, 36, 14, 16, 8, 22, 6, 8, 4, 2, 6, 22, 20, 16, 12, 18, 2, 12, 16, 6, 6, 12, 6, 12, 2, 6, 12, 10, 8, 16, 8, 6, 16, 8, 12, 4, 6, 6, 20, 12, 12, 4, 6, 20, 4, 12, 2, 10, 2, 6, 30, 22, 6, 2, 4, 38, 10, 2, 4, 2, 22, 2, 16, 2, 6, 10, 20, 6, 24, 4, 12, 14, 12, 4, 38, 10, 30, 6, 2, 12, 12, 4, 6, 30, 14, 4, 8, 18, 36, 4, 6, 20, 4, 2, 12, 10, 2, 6, 10, 12, 6, 12, 8, 6, 6, 24, 4, 30]
private lemma gBlk58_ok : checkGaps 71437 gBlk58 = true := by decide +kernel

private def gBlk59 : List ℕ := [20, 6, 36, 10, 2, 12, 6, 4, 8, 6, 4, 12, 8, 6, 12, 4, 6, 14, 4, 20, 12, 4, 6, 18, 2, 4, 18, 2, 16, 12, 30, 6, 6, 8, 40, 8, 48, 6, 16, 18, 14, 12, 6, 18, 4, 20, 10, 2, 6, 10, 8, 30, 4, 12, 20, 6, 12, 6, 6, 34, 6, 6, 18, 6, 8, 10, 12, 6, 8, 10, 2, 4, 24, 6, 8, 22, 6, 2, 12, 6, 10, 12, 6, 24, 6, 14, 12, 36, 4, 24, 2, 10, 8, 10, 6, 14, 10, 32, 4, 8, 10, 12, 26, 18, 4, 6, 20, 4, 20, 6, 16, 6, 2, 30, 12, 6, 10, 2, 6, 10, 12, 8]
private lemma gBlk59_ok : checkGaps 72797 gBlk59 = true := by decide +kernel

private def gBlk60 : List ℕ := [4, 2, 6, 10, 12, 26, 22, 8, 6, 4, 14, 6, 6, 30, 4, 6, 14, 4, 2, 28, 2, 6, 22, 8, 4, 18, 18, 18, 2, 12, 6, 4, 20, 10, 6, 6, 14, 10, 12, 2, 12, 30, 34, 12, 8, 6, 4, 2, 10, 2, 16, 12, 2, 10, 8, 18, 24, 6, 4, 12, 14, 4, 8, 4, 14, 4, 6, 6, 20, 6, 4, 8, 18, 52, 2, 4, 12, 8, 4, 38, 4, 26, 24, 16, 12, 6, 2, 12, 12, 16, 2, 6, 6, 4, 12, 14, 16, 8, 12, 18, 16, 6, 8, 10, 6, 14, 10, 12, 2, 10, 2, 4, 24, 6, 42, 24, 8, 10, 6, 6, 6, 2]
private lemma gBlk60_ok : checkGaps 74197 gBlk60 = true := by decide +kernel

private def gBlk61 : List ℕ := [12, 4, 14, 6, 6, 28, 6, 2, 10, 12, 12, 6, 20, 4, 6, 14, 4, 2, 12, 10, 12, 24, 6, 8, 6, 6, 4, 24, 12, 20, 16, 14, 30, 18, 6, 4, 26, 12, 4, 6, 2, 6, 4, 2, 28, 8, 40, 2, 10, 8, 4, 20, 6, 18, 10, 2, 4, 44, 6, 18, 12, 6, 4, 6, 2, 22, 6, 14, 30, 10, 24, 2, 10, 8, 16, 18, 2, 18, 22, 8, 10, 6, 6, 14, 4, 8, 18, 4, 2, 18, 18, 18, 6, 4, 24, 18, 2, 16, 6, 6, 18, 20, 16, 20, 4, 14, 6, 4, 20, 18, 10, 2, 6, 10, 24, 2, 10, 24, 6, 6, 24, 6]
private lemma gBlk61_ok : checkGaps 75541 gBlk61 = true := by decide +kernel

private def gBlk62 : List ℕ := [12, 2, 28, 12, 14, 6, 6, 12, 6, 22, 12, 12, 8, 36, 4, 12, 14, 4, 20, 10, 12, 24, 2, 4, 6, 12, 2, 4, 2, 10, 12, 26, 6, 16, 8, 4, 8, 10, 8, 6, 34, 2, 12, 16, 24, 6, 2, 10, 2, 18, 4, 8, 6, 16, 6, 2, 6, 6, 6, 4, 14, 4, 20, 6, 4, 20, 6, 12, 22, 6, 2, 10, 12, 2, 6, 4, 8, 12, 4, 14, 12, 10, 14, 4, 12, 26, 10, 14, 4, 26, 6, 30, 4, 18, 18, 8, 6, 16, 8, 10, 14, 10, 8, 10, 20, 22, 20, 16, 2, 18, 6, 4, 6, 6, 12, 2, 10, 26, 4, 8, 18, 18]
private lemma gBlk62_ok : checkGaps 76949 gBlk62 = true := by decide +kernel

private def gBlk63 : List ℕ := [6, 18, 6, 4, 6, 24, 6, 20, 34, 26, 10, 2, 28, 12, 8, 10, 12, 2, 6, 22, 2, 12, 16, 2, 6, 6, 10, 14, 16, 20, 6, 4, 38, 6, 10, 6, 8, 16, 42, 2, 6, 4, 6, 6, 6, 14, 16, 14, 4, 20, 10, 2, 4, 8, 18, 10, 12, 36, 2, 10, 42, 8, 4, 20, 24, 16, 8, 22, 6, 8, 4, 2, 6, 22, 6, 6, 8, 28, 2, 10, 18, 14, 6, 4, 18, 8, 10, 14, 4, 12, 8, 10, 12, 14, 4, 2, 12, 12, 4, 6, 18, 30, 12, 38, 6, 12, 10, 2, 18, 10, 12, 8, 4, 8, 6, 4, 2, 24, 12, 18, 4, 2]
private lemma gBlk63_ok : checkGaps 78277 gBlk63 = true := by decide +kernel

private def gBlk64 : List ℕ := [4, 2, 58, 12, 8, 24, 10, 2, 4, 6, 6, 12, 2, 4, 14, 6, 6, 16, 12, 2, 4, 32, 4, 24, 6, 6, 8, 10, 2, 22, 18, 12, 20, 6, 30, 4, 30, 6, 2, 4, 14, 6, 4, 14, 16, 2, 12, 10, 2, 6, 12, 12, 10, 6, 8, 22, 8, 12, 12, 6, 16, 6, 18, 20, 22, 18, 2, 22, 2, 16, 2, 22, 14, 10, 20, 10, 32, 4, 8, 10, 6, 2, 22, 6, 12, 2, 6, 4, 2, 4, 14, 12, 24, 10, 2, 12, 16, 2, 4, 6, 14, 6, 10, 12, 2, 16, 14, 34, 12, 2, 6, 6, 6, 4, 20, 10, 26, 12, 12, 4, 2, 4]
private lemma gBlk64_ok : checkGaps 79693 gBlk64 = true := by decide +kernel

private def gBlk65 : List ℕ := [8, 10, 2, 4, 2, 22, 6, 6, 14, 4, 18, 12, 26, 6, 10, 8, 16, 2, 4, 20, 10, 6, 42, 2, 10, 6, 8, 24, 12, 6, 4, 6, 12, 2, 28, 8, 12, 18, 18, 6, 46, 8, 10, 6, 14, 4, 2, 6, 4, 6, 42, 8, 10, 8, 10, 2, 18, 4, 6, 12, 12, 2, 4, 20, 10, 12, 12, 8, 4, 26, 18, 22, 8, 6, 16, 14, 16, 2, 18, 10, 2, 6, 6, 10, 14, 4, 2, 30, 4, 2, 4, 8, 10, 6, 2, 12, 16, 6, 56, 10, 2, 12, 10, 8, 12, 6, 4, 14, 10, 2, 4, 8, 6, 4, 20, 6, 12, 22, 6, 32, 10, 2]
private lemma gBlk65_ok : checkGaps 81023 gBlk65 = true := by decide +kernel

private def gBlk66 : List ℕ := [10, 12, 14, 6, 28, 36, 6, 6, 2, 12, 4, 6, 6, 8, 22, 2, 18, 10, 2, 6, 4, 20, 10, 8, 4, 6, 14, 18, 6, 42, 22, 2, 4, 2, 28, 2, 4, 18, 6, 6, 6, 12, 2, 24, 10, 36, 6, 2, 12, 10, 26, 24, 18, 16, 6, 6, 14, 24, 12, 4, 8, 6, 12, 4, 8, 16, 20, 40, 26, 4, 12, 2, 6, 4, 2, 10, 14, 10, 2, 4, 26, 12, 28, 2, 16, 26, 6, 10, 2, 6, 10, 6, 8, 6, 6, 6, 10, 12, 6, 20, 40, 20, 4, 2, 16, 12, 6, 12, 8, 4, 18, 2, 12, 10, 26, 12, 16, 2, 18, 24, 12, 4]
private lemma gBlk66_ok : checkGaps 82351 gBlk66 = true := by decide +kernel

private def gBlk67 : List ℕ := [14, 22, 20, 10, 14, 12, 4, 18, 12, 8, 10, 12, 6, 30, 14, 4, 24, 6, 30, 6, 6, 2, 6, 22, 32, 6, 4, 6, 6, 20, 16, 2, 10, 8, 12, 10, 2, 6, 10, 8, 16, 36, 8, 6, 4, 2, 28, 2, 28, 12, 2, 10, 6, 14, 10, 6, 6, 6, 8, 6, 4, 14, 18, 4, 6, 12, 2, 10, 18, 8, 30, 40, 2, 18, 4, 6, 14, 18, 6, 4, 12, 6, 12, 6, 14, 10, 26, 6, 16, 2, 16, 30, 2, 10, 2, 42, 6, 28, 14, 6, 10, 2, 12, 18, 12, 6, 10, 12, 12, 20, 6, 4, 2, 10, 6, 12, 12, 14, 12, 34, 6, 2]
private lemma gBlk67_ok : checkGaps 83777 gBlk67 = true := by decide +kernel

private def gBlk68 : List ℕ := [12, 10, 6, 8, 6, 4, 12, 38, 6, 10, 18, 2, 28, 2, 6, 12, 30, 16, 2, 10, 8, 4, 2, 16, 18, 26, 4, 6, 8, 18, 22, 6, 20, 4, 6, 12, 2, 6, 12, 4, 18, 6, 2, 22, 12, 8, 6, 16, 18, 30, 12, 24, 2, 10, 2, 6, 6, 4, 6, 36, 14, 6, 22, 2, 58, 8, 12, 6, 10, 2, 40, 8, 6, 28, 2, 4, 14, 6, 6, 18, 10, 8, 4, 14, 4, 8, 30, 4, 6, 8, 6, 6, 18, 4, 2, 4, 14, 12, 18, 10, 2, 4, 12, 2, 10, 8, 10, 14, 10, 18, 12, 8, 6, 10, 14, 10, 8, 22, 2, 6, 22, 12]
private lemma gBlk68_ok : checkGaps 85201 gBlk68 = true := by decide +kernel

private def gBlk69 : List ℕ := [6, 8, 12, 28, 2, 48, 12, 4, 18, 8, 10, 14, 10, 14, 4, 12, 30, 24, 6, 8, 6, 4, 8, 54, 4, 2, 10, 12, 8, 10, 12, 12, 18, 2, 24, 4, 8, 22, 12, 20, 4, 12, 2, 12, 16, 2, 28, 2, 6, 24, 10, 2, 28, 2, 4, 20, 4, 12, 6, 14, 4, 6, 14, 22, 24, 20, 4, 14, 6, 6, 10, 30, 8, 10, 18, 2, 6, 6, 16, 2, 6, 6, 4, 2, 24, 4, 2, 24, 10, 6, 2, 10, 2, 6, 22, 8, 4, 8, 6, 4, 18, 2, 18, 4, 8, 16, 26, 4, 6, 8, 22, 20, 16, 8, 4, 6, 24, 6, 14, 12, 16, 2]
private lemma gBlk69_ok : checkGaps 86573 gBlk69 = true := by decide +kernel

private def gBlk70 : List ℕ := [12, 4, 14, 10, 2, 4, 12, 18, 32, 10, 14, 24, 12, 40, 8, 34, 12, 14, 4, 18, 2, 28, 12, 20, 6, 10, 2, 40, 18, 14, 12, 4, 36, 6, 2, 22, 6, 14, 10, 24, 42, 2, 16, 2, 34, 8, 6, 4, 2, 4, 14, 40, 8, 12, 6, 24, 18, 4, 6, 2, 6, 4, 2, 4, 2, 24, 10, 8, 6, 6, 10, 14, 6, 16, 18, 14, 18, 24, 4, 6, 6, 8, 4, 20, 10, 6, 12, 2, 12, 4, 14, 6, 6, 6, 4, 14, 16, 36, 14, 6, 4, 14, 4, 6, 24, 8, 4, 20, 10, 14, 12, 34, 8, 10, 6, 6, 6, 14, 4, 14, 12, 6]
private lemma gBlk70_ok : checkGaps 87961 gBlk70 = true := by decide +kernel

private def gBlk71 : List ℕ := [10, 18, 14, 10, 12, 6, 2, 6, 6, 28, 2, 4, 24, 6, 2, 4, 8, 16, 6, 20, 4, 2, 10, 2, 10, 8, 64, 6, 8, 12, 4, 14, 12, 10, 2, 12, 6, 10, 18, 24, 6, 2, 10, 8, 6, 16, 20, 4, 14, 6, 6, 12, 6, 4, 6, 2, 4, 8, 22, 6, 8, 4, 2, 16, 18, 14, 6, 22, 14, 10, 14, 4, 6, 2, 4, 14, 10, 12, 8, 16, 8, 10, 8, 24, 40, 6, 12, 2, 6, 18, 4, 2, 4, 30, 2, 30, 4, 8, 18, 12, 12, 4, 2, 4, 14, 36, 16, 18, 2, 12, 10, 6, 12, 18, 2, 18, 6, 6, 22, 18, 38, 6]
private lemma gBlk71_ok : checkGaps 89449 gBlk71 = true := by decide +kernel

private def gBlk72 : List ℕ := [10, 18, 2, 10, 8, 6, 16, 24, 14, 6, 4, 6, 14, 16, 24, 6, 12, 8, 12, 10, 14, 46, 2, 16, 2, 22, 6, 2, 10, 2, 10, 2, 6, 4, 20, 10, 6, 30, 8, 6, 6, 4, 30, 8, 6, 6, 6, 22, 36, 2, 4, 8, 6, 6, 4, 14, 12, 10, 20, 4, 2, 4, 30, 6, 14, 16, 12, 30, 2, 4, 6, 8, 30, 10, 8, 34, 18, 12, 8, 22, 20, 4, 14, 10, 20, 6, 4, 2, 10, 14, 4, 26, 6, 36, 12, 18, 4, 8, 6, 4, 6, 2, 28, 6, 6, 24, 8, 10, 26, 6, 24, 4, 8, 24, 10, 20, 4, 2, 10, 14, 16, 2]
private lemma gBlk72_ok : checkGaps 90793 gBlk72 = true := by decide +kernel

private def gBlk73 : List ℕ := [6, 6, 4, 6, 8, 18, 28, 14, 6, 16, 14, 6, 4, 6, 6, 8, 4, 2, 4, 12, 2, 12, 6, 12, 28, 2, 6, 12, 10, 14, 4, 44, 6, 10, 2, 12, 12, 30, 4, 12, 2, 6, 10, 12, 2, 10, 2, 10, 6, 8, 10, 6, 14, 16, 8, 6, 12, 10, 2, 10, 8, 12, 10, 18, 8, 4, 2, 4, 26, 6, 22, 6, 14, 10, 6, 2, 28, 6, 8, 46, 6, 6, 18, 6, 6, 8, 6, 10, 18, 2, 6, 12, 18, 10, 8, 12, 30, 10, 2, 10, 2, 4, 6, 18, 2, 4, 20, 12, 4, 6, 8, 34, 6, 6, 24, 12, 8, 36, 16, 2, 6, 4]
private lemma gBlk73_ok : checkGaps 92221 gBlk73 = true := by decide +kernel

private def gBlk74 : List ℕ := [2, 4, 6, 20, 6, 24, 4, 2, 4, 18, 20, 6, 22, 8, 46, 18, 2, 16, 20, 22, 2, 24, 22, 2, 16, 24, 20, 16, 2, 4, 8, 10, 2, 10, 14, 4, 8, 18, 4, 8, 4, 14, 10, 2, 24, 16, 8, 6, 16, 20, 10, 2, 6, 4, 30, 2, 16, 32, 6, 12, 10, 24, 8, 12, 18, 16, 2, 12, 6, 4, 12, 6, 2, 28, 18, 2, 22, 6, 6, 6, 2, 6, 16, 14, 6, 30, 16, 2, 10, 2, 4, 12, 2, 12, 10, 14, 6, 10, 8, 28, 2, 36, 6, 16, 14, 4, 20, 24, 6, 4, 8, 4, 18, 8, 4, 14, 4, 6, 2, 24, 16, 14]
private lemma gBlk74_ok : checkGaps 93491 gBlk74 = true := by decide +kernel

private def gBlk75 : List ℕ := [4, 26, 16, 2, 10, 32, 6, 4, 6, 12, 6, 36, 8, 12, 4, 2, 4, 8, 6, 4, 20, 12, 10, 24, 12, 2, 12, 10, 6, 12, 2, 6, 18, 4, 6, 6, 6, 8, 24, 6, 10, 12, 30, 14, 10, 8, 12, 6, 10, 12, 2, 18, 6, 4, 8, 4, 24, 20, 4, 8, 10, 12, 8, 12, 16, 6, 14, 4, 8, 4, 18, 50, 6, 6, 4, 6, 8, 6, 10, 26, 10, 6, 2, 10, 2, 10, 6, 38, 12, 4, 8, 10, 20, 6, 6, 6, 18, 10, 2, 12, 16, 2, 12, 12, 4, 26, 10, 6, 20, 18, 40, 12, 8, 10, 12, 2, 18, 12, 10, 2, 10, 26]
private lemma gBlk75_ok : checkGaps 94903 gBlk75 = true := by decide +kernel

private def gBlk76 : List ℕ := [4, 6, 12, 8, 4, 30, 6, 2, 6, 16, 24, 24, 18, 12, 12, 8, 6, 4, 8, 10, 8, 6, 4, 20, 10, 26, 4, 24, 6, 2, 12, 42, 18, 6, 4, 26, 6, 28, 6, 2, 10, 8, 6, 6, 10, 8, 10, 2, 22, 2, 4, 20, 4, 6, 36, 14, 4, 20, 22, 6, 14, 6, 10, 8, 4, 2, 4, 14, 18, 34, 8, 22, 14, 10, 24, 6, 2, 10, 2, 6, 10, 26, 18, 10, 18, 24, 18, 2, 24, 40, 2, 4, 6, 2, 6, 10, 26, 6, 12, 12, 6, 4, 36, 2, 10, 12, 24, 2, 4, 8, 10, 6, 2, 4, 24, 2, 4, 36, 2, 22, 14, 24]
private lemma gBlk76_ok : checkGaps 96259 gBlk76 = true := by decide +kernel

private def gBlk77 : List ℕ := [18, 42, 6, 10, 2, 24, 16, 12, 2, 4, 2, 10, 2, 10, 8, 4, 36, 8, 4, 12, 18, 6, 6, 14, 22, 2, 6, 24, 6, 10, 24, 20, 22, 6, 14, 36, 28, 6, 8, 6, 24, 6, 12, 28, 2, 18, 4, 2, 4, 20, 22, 8, 10, 2, 18, 4, 8, 10, 14, 10, 6, 8, 6, 6, 12, 16, 12, 14, 10, 18, 2, 10, 24, 24, 6, 12, 2, 22, 6, 20, 22, 2, 4, 12, 2, 6, 36, 6, 22, 6, 2, 28, 12, 18, 2, 4, 14, 6, 4, 2, 10, 2, 16, 2, 10, 8, 6, 10, 18, 12, 6, 14, 4, 6, 18, 12, 26, 4, 6, 14, 6, 10]
private lemma gBlk77_ok : checkGaps 97711 gBlk77 = true := by decide +kernel

private def gBlk78 : List ℕ := [12, 2, 4, 2, 10, 24, 8, 10, 32, 10, 8, 10, 6, 2, 18, 12, 28, 30, 2, 18, 4, 6, 14, 6, 4, 8, 22, 8, 30, 18, 10, 26, 4, 2, 22, 8, 4, 8, 6, 4, 26, 4, 12, 20, 18, 6, 12, 10, 18, 2, 4, 6, 2, 12, 28, 6, 20, 6, 16, 8, 6, 6, 4, 6, 20, 12, 6, 4, 20, 6, 16, 6, 32, 10, 18, 2, 12, 16, 24, 6, 8, 12, 34, 6, 20, 22, 2, 16, 14, 6, 4, 14, 6, 24, 30, 4, 8, 12, 6, 16, 20, 10, 14, 4, 2, 16, 12, 2, 10, 8, 6, 30, 12, 10, 14, 10, 8, 10, 6, 2, 4, 14]
private lemma gBlk78_ok : checkGaps 99119 gBlk78 = true := by decide +kernel

private def gBlk79 : List ℕ := [10, 2, 10, 32, 18, 4, 8, 28, 20, 4, 20, 6, 4, 30, 8, 6, 22, 18, 12, 2, 10, 12, 6, 18, 6, 54, 6, 14, 4, 6, 6, 14, 24, 6, 12, 10, 12, 6, 24, 12, 18, 8, 18, 4, 2, 4, 2, 22, 8, 10, 2, 12, 10, 14, 6, 4, 2, 12, 46, 6, 6, 2, 6, 6, 30, 10, 8, 6, 12, 4, 14, 6, 16, 12, 8, 10, 20, 18, 10, 6, 6, 12, 2, 10, 14, 4, 2, 4, 24, 12, 8, 18, 4, 8, 16, 14, 12, 10, 18, 12, 8, 18, 4, 14, 4, 6, 2, 22, 18, 8, 10, 26, 4, 2, 24, 6, 4, 6, 12, 26, 4, 8]
private lemma gBlk79_ok : checkGaps 100537 gBlk79 = true := by decide +kernel

private def gBlk80 : List ℕ := [10, 18, 6, 14, 10, 12, 2, 12, 6, 4, 8, 12, 16, 2, 10, 6, 2, 22, 2, 4, 14, 18, 10, 12, 20, 10, 6, 2, 4, 14, 12, 4, 8, 10, 2, 6, 34, 6, 2, 16, 12, 8, 22, 8, 30, 10, 2, 24, 4, 14, 10, 20, 16, 2, 4, 20, 10, 6, 8, 4, 8, 4, 24, 6, 14, 4, 32, 4, 6, 14, 6, 4, 2, 22, 60, 2, 6, 24, 4, 14, 18, 12, 18, 12, 6, 4, 30, 2, 16, 2, 22, 14, 16, 18, 6, 36, 6, 18, 2, 10, 8, 4, 2, 6, 24, 18, 30, 6, 6, 34, 14, 6, 52, 2, 16, 12, 14, 16, 8, 30, 4, 2]
private lemma gBlk80_ok : checkGaps 101929 gBlk80 = true := by decide +kernel

private def gBlk81 : List ℕ := [6, 10, 12, 2, 28, 6, 14, 12, 28, 18, 20, 4, 8, 6, 6, 4, 6, 8, 22, 6, 24, 8, 6, 12, 12, 6, 12, 4, 20, 46, 18, 14, 10, 2, 24, 4, 2, 24, 22, 14, 10, 6, 32, 12, 4, 2, 10, 2, 10, 2, 4, 6, 6, 12, 12, 14, 6, 6, 28, 2, 18, 6, 6, 4, 24, 2, 12, 12, 6, 4, 24, 24, 2, 6, 4, 38, 6, 10, 12, 2, 12, 4, 20, 22, 12, 2, 10, 6, 18, 42, 12, 2, 6, 12, 22, 14, 10, 6, 6, 2, 10, 18, 14, 4, 26, 16, 12, 8, 18, 4, 2, 10, 8, 6, 4, 6, 6, 6, 14, 16, 2, 12]
private lemma gBlk81_ok : checkGaps 103393 gBlk81 = true := by decide +kernel

private def gBlk82 : List ℕ := [6, 10, 12, 2, 24, 4, 18, 2, 18, 10, 12, 20, 6, 16, 14, 6, 6, 12, 16, 12, 20, 4, 8, 6, 34, 26, 10, 30, 6, 24, 6, 26, 12, 16, 2, 10, 12, 2, 10, 6, 8, 42, 4, 8, 6, 4, 18, 2, 6, 6, 6, 10, 8, 4, 6, 30, 12, 18, 24, 8, 4, 6, 8, 10, 2, 4, 8, 16, 6, 38, 6, 6, 6, 30, 4, 14, 6, 10, 8, 10, 26, 6, 18, 10, 6, 2, 48, 12, 34, 8, 12, 16, 8, 6, 16, 14, 10, 14, 4, 6, 6, 14, 16, 6, 12, 2, 54, 16, 6, 12, 2, 6, 34, 18, 6, 2, 18, 6, 4, 2, 24, 18]
private lemma gBlk82_ok : checkGaps 104773 gBlk82 = true := by decide +kernel

private def gBlk83 : List ℕ := [12, 4, 2, 12, 6, 6, 4, 12, 2, 10, 18, 8, 6, 4, 6, 18, 6, 14, 6, 10, 6, 8, 10, 2, 34, 14, 30, 6, 4, 2, 48, 28, 2, 6, 10, 12, 8, 4, 2, 6, 12, 12, 6, 4, 18, 6, 12, 8, 4, 2, 6, 22, 2, 4, 14, 22, 30, 6, 2, 6, 4, 6, 26, 4, 14, 16, 12, 8, 4, 2, 16, 14, 28, 12, 20, 4, 12, 2, 6, 12, 10, 2, 18, 4, 14, 34, 12, 14, 4, 8, 18, 16, 8, 18, 4, 6, 30, 14, 16, 8, 4, 6, 20, 64, 8, 4, 14, 6, 34, 2, 54, 18, 18, 4, 6, 12, 20, 6, 24, 16, 6, 6]
private lemma gBlk83_ok : checkGaps 106261 gBlk83 = true := by decide +kernel

private def gBlk84 : List ℕ := [14, 4, 2, 22, 6, 14, 12, 4, 14, 36, 10, 2, 4, 14, 10, 6, 8, 16, 6, 20, 4, 14, 10, 20, 10, 18, 8, 4, 2, 10, 14, 4, 20, 18, 10, 18, 2, 18, 4, 8, 22, 18, 8, 4, 2, 10, 8, 6, 6, 10, 14, 16, 8, 16, 2, 4, 8, 42, 4, 12, 18, 2, 22, 12, 8, 18, 18, 4, 2, 34, 2, 4, 14, 12, 4, 8, 12, 4, 14, 16, 44, 6, 6, 6, 28, 30, 2, 18, 12, 12, 10, 8, 22, 2, 6, 4, 18, 6, 36, 6, 8, 4, 2, 4, 6, 14, 10, 6, 6, 14, 4, 2, 10, 2, 6, 4, 20, 10, 12, 24, 12, 14]
private lemma gBlk84_ok : checkGaps 107699 gBlk84 = true := by decide +kernel

private def gBlk85 : List ℕ := [10, 24, 6, 8, 10, 12, 6, 2, 6, 12, 10, 2, 28, 2, 10, 18, 24, 14, 12, 18, 6, 10, 8, 10, 26, 6, 4, 12, 8, 4, 6, 26, 10, 8, 10, 2, 16, 2, 10, 26, 10, 2, 18, 4, 6, 20, 12, 4, 6, 8, 12, 10, 2, 18, 22, 2, 10, 44, 4, 20, 10, 38, 4, 14, 12, 10, 2, 10, 2, 4, 2, 10, 14, 10, 8, 6, 6, 10, 6, 18, 6, 18, 26, 30, 6, 16, 12, 8, 4, 6, 14, 36, 10, 32, 22, 38, 12, 4, 14, 10, 8, 4, 8, 10, 20, 10, 2, 16, 20, 60, 12, 6, 4, 18, 18, 2, 12, 10, 2, 24, 6, 10]
private lemma gBlk85_ok : checkGaps 109063 gBlk85 = true := by decide +kernel

private def gBlk86 : List ℕ := [14, 6, 4, 2, 4, 8, 6, 10, 6, 6, 14, 6, 12, 6, 4, 30, 30, 18, 2, 18, 4, 18, 6, 30, 6, 6, 2, 28, 14, 16, 2, 18, 10, 8, 4, 2, 4, 6, 6, 8, 4, 18, 8, 12, 40, 2, 12, 6, 4, 38, 12, 6, 10, 2, 6, 16, 6, 38, 4, 20, 6, 10, 2, 24, 10, 6, 2, 30, 16, 6, 14, 4, 6, 26, 36, 18, 4, 8, 4, 24, 20, 4, 2, 4, 12, 12, 12, 6, 38, 4, 12, 6, 12, 12, 14, 4, 12, 6, 8, 30, 24, 10, 2, 18, 16, 6, 6, 2, 10, 8, 22, 6, 2, 4, 14, 10, 6, 6, 2, 22, 20, 6]
private lemma gBlk86_ok : checkGaps 110543 gBlk86 = true := by decide +kernel

private def gBlk87 : List ℕ := [30, 4, 6, 14, 4, 20, 22, 12, 30, 6, 2, 18, 10, 6, 8, 10, 8, 10, 14, 10, 18, 18, 8, 6, 10, 14, 4, 6, 2, 4, 8, 18, 10, 2, 6, 6, 24, 4, 6, 2, 10, 12, 2, 34, 6, 26, 30, 22, 20, 6, 36, 16, 12, 2, 4, 6, 6, 12, 2, 18, 22, 14, 6, 24, 4, 50, 16, 2, 12, 16, 12, 8, 24, 12, 16, 18, 24, 8, 4, 6, 2, 6, 12, 12, 16, 12, 18, 14, 6, 4, 2, 4, 12, 2, 10, 12, 18, 2, 6, 4, 18, 6, 6, 8, 12, 4, 2, 4, 6, 2, 6, 4, 2, 4, 12, 20, 4, 14, 6, 46, 8, 40]
private lemma gBlk87_ok : checkGaps 111919 gBlk87 = true := by decide +kernel

private def gBlk88 : List ℕ := [2, 12, 16, 2, 4, 8, 10, 2, 34, 20, 16, 14, 22, 8, 4, 12, 24, 2, 18, 10, 24, 30, 2, 24, 10, 26, 34, 2, 4, 8, 18, 10, 2, 16, 2, 4, 14, 12, 10, 18, 6, 48, 8, 4, 6, 12, 12, 14, 10, 6, 6, 14, 6, 12, 12, 18, 10, 2, 24, 6, 4, 6, 6, 24, 30, 14, 4, 6, 26, 4, 2, 4, 14, 4, 8, 30, 10, 8, 4, 18, 12, 8, 10, 14, 28, 6, 30, 12, 32, 16, 6, 6, 8, 6, 54, 6, 18, 6, 16, 6, 2, 12, 4, 24, 2, 6, 10, 2, 10, 8, 10, 2, 22, 30, 6, 8, 4, 8, 4, 8, 16, 2]
private lemma gBlk88_ok : checkGaps 113327 gBlk88 = true := by decide +kernel

private def gBlk89 : List ℕ := [10, 18, 6, 14, 12, 24, 6, 12, 12, 28, 26, 6, 24, 4, 12, 6, 2, 36, 4, 6, 12, 20, 18, 6, 4, 6, 18, 2, 10, 20, 18, 10, 12, 14, 12, 10, 20, 22, 2, 6, 10, 2, 6, 4, 6, 6, 18, 2, 36, 22, 8, 30, 10, 2, 28, 14, 10, 24, 6, 8, 10, 18, 8, 4, 2, 10, 18, 6, 20, 6, 16, 14, 34, 6, 8, 10, 6, 6, 6, 2, 6, 4, 2, 10, 14, 4, 12, 8, 6, 12, 4, 6, 2, 12, 4, 2, 4, 8, 10, 2, 28, 2, 30, 16, 2, 6, 22, 18, 14, 6, 42, 10, 2, 6, 6, 18, 10, 18, 8, 10, 12, 2]
private lemma gBlk89_ok : checkGaps 114799 gBlk89 = true := by decide +kernel

private def gBlk90 : List ℕ := [10, 38, 4, 14, 12, 4, 6, 14, 36, 12, 10, 8, 12, 10, 6, 24, 12, 14, 6, 4, 14, 10, 12, 8, 16, 24, 2, 4, 2, 10, 30, 14, 46, 18, 6, 18, 6, 2, 18, 12, 12, 10, 6, 42, 2, 6, 6, 16, 8, 6, 16, 18, 14, 22, 8, 12, 4, 2, 4, 20, 6, 10, 12, 8, 4, 24, 6, 14, 4, 2, 10, 18, 30, 8, 10, 8, 6, 30, 4, 24, 2, 10, 6, 14, 16, 2, 10, 8, 10, 12, 26, 12, 10, 2, 22, 8, 10, 2, 16, 24, 14, 4, 6, 6, 54, 2, 4, 8, 6, 12, 10, 2, 22, 8, 6, 40, 2, 24, 16, 12, 2, 6]
private lemma gBlk90_ok : checkGaps 116191 gBlk90 = true := by decide +kernel

private def gBlk91 : List ℕ := [22, 2, 6, 12, 6, 4, 20, 6, 6, 10, 6, 8, 10, 12, 2, 22, 6, 2, 10, 26, 4, 2, 6, 10, 12, 6, 20, 22, 14, 4, 2, 10, 2, 42, 4, 6, 8, 6, 4, 20, 12, 34, 20, 16, 6, 2, 18, 22, 2, 6, 28, 2, 4, 6, 14, 4, 20, 46, 18, 8, 4, 14, 12, 10, 2, 12, 6, 24, 4, 6, 8, 22, 36, 14, 6, 22, 12, 6, 14, 16, 2, 12, 28, 8, 4, 8, 6, 4, 18, 8, 22, 8, 4, 6, 30, 12, 2, 18, 12, 12, 18, 12, 18, 6, 4, 2, 4, 6, 14, 4, 36, 6, 54, 6, 6, 8, 10, 12, 14, 4, 2, 10]
private lemma gBlk91_ok : checkGaps 117679 gBlk91 = true := by decide +kernel

private def gBlk92 : List ℕ := [2, 6, 22, 2, 28, 14, 6, 4, 8, 36, 6, 4, 6, 24, 24, 2, 4, 2, 12, 10, 38, 4, 26, 28, 2, 10, 18, 42, 14, 10, 20, 16, 2, 6, 6, 6, 22, 20, 6, 10, 6, 20, 4, 2, 12, 6, 10, 2, 10, 2, 22, 14, 10, 12, 12, 2, 10, 14, 12, 4, 14, 4, 8, 10, 2, 18, 12, 10, 30, 2, 6, 24, 10, 8, 10, 2, 10, 18, 6, 24, 6, 2, 18, 10, 2, 12, 6, 6, 18, 36, 6, 4, 14, 12, 6, 10, 14, 10, 14, 30, 6, 10, 6, 20, 12, 18, 22, 12, 8, 6, 4, 12, 14, 4, 42, 30, 8, 28, 12, 6, 6, 6]
private lemma gBlk92_ok : checkGaps 119099 gBlk92 = true := by decide +kernel

private def gBlk93 : List ℕ := [8, 10, 20, 12, 4, 18, 6, 14, 10, 6, 12, 2, 18, 4, 8, 16, 2, 10, 14, 4, 12, 32, 6, 6, 6, 4, 14, 4, 12, 8, 6, 12, 10, 8, 10, 2, 10, 8, 4, 2, 4, 30, 20, 4, 6, 6, 6, 2, 18, 22, 2, 4, 14, 42, 16, 12, 6, 12, 2, 10, 8, 40, 30, 8, 4, 12, 8, 18, 4, 8, 6, 6, 10, 6, 2, 6, 10, 2, 10, 24, 18, 18, 2, 6, 6, 16, 18, 6, 8, 6, 16, 8, 16, 6, 6, 12, 6, 2, 12, 16, 2, 12, 10, 2, 4, 24, 26, 10, 14, 10, 6, 36, 24, 2, 54, 10, 14, 16, 6, 20, 12, 10]
private lemma gBlk93_ok : checkGaps 120569 gBlk93 = true := by decide +kernel

private def gBlk94 : List ℕ := [6, 12, 2, 12, 4, 26, 4, 14, 10, 6, 2, 4, 6, 2, 10, 2, 16, 12, 18, 18, 14, 16, 2, 18, 6, 28, 2, 4, 2, 10, 12, 20, 12, 4, 6, 6, 20, 22, 2, 4, 20, 16, 24, 2, 4, 6, 2, 42, 6, 4, 18, 6, 12, 8, 4, 2, 6, 18, 6, 24, 4, 18, 18, 2, 10, 2, 40, 2, 10, 30, 8, 18, 22, 2, 10, 8, 16, 12, 30, 8, 6, 6, 10, 12, 6, 2, 18, 4, 30, 8, 10, 14, 4, 6, 8, 30, 6, 10, 14, 18, 10, 18, 6, 8, 22, 8, 6, 16, 26, 22, 12, 6, 8, 12, 10, 20, 10, 20, 18, 4, 12, 18]
private lemma gBlk94_ok : checkGaps 121931 gBlk94 = true := by decide +kernel

private def gBlk95 : List ℕ := [32, 4, 2, 18, 4, 6, 12, 8, 6, 6, 10, 8, 22, 12, 2, 6, 4, 14, 10, 20, 4, 2, 28, 2, 10, 8, 18, 12, 6, 16, 8, 6, 10, 24, 6, 12, 8, 4, 2, 4, 20, 30, 4, 12, 14, 4, 8, 4, 20, 10, 24, 24, 12, 8, 10, 12, 20, 6, 4, 6, 8, 4, 20, 46, 20, 10, 24, 2, 10, 6, 8, 6, 18, 10, 2, 10, 6, 14, 18, 16, 2, 28, 14, 6, 4, 2, 6, 28, 2, 4, 6, 2, 12, 4, 60, 2, 4, 14, 12, 12, 6, 12, 4, 20, 16, 12, 2, 18, 6, 10, 24, 32, 10, 26, 4, 6, 14, 6, 4, 14, 4, 18]
private lemma gBlk95_ok : checkGaps 123341 gBlk95 = true := by decide +kernel

private def gBlk96 : List ℕ := [14, 6, 10, 2, 6, 4, 2, 10, 6, 20, 4, 24, 6, 44, 10, 2, 10, 32, 28, 2, 6, 4, 12, 14, 12, 24, 10, 30, 8, 6, 6, 4, 2, 12, 10, 8, 34, 14, 4, 6, 12, 2, 10, 12, 18, 8, 18, 12, 4, 8, 18, 10, 14, 18, 12, 4, 12, 8, 16, 6, 12, 12, 18, 26, 10, 2, 18, 12, 12, 40, 6, 20, 4, 6, 12, 2, 10, 8, 10, 14, 4, 6, 14, 4, 6, 14, 6, 6, 10, 24, 12, 2, 12, 10, 8, 42, 24, 10, 2, 22, 6, 2, 4, 8, 18, 4, 38, 10, 2, 6, 4, 8, 6, 4, 6, 20, 12, 18, 10, 20, 4, 12]
private lemma gBlk96_ok : checkGaps 124739 gBlk96 = true := by decide +kernel

private def gBlk97 : List ℕ := [8, 22, 26, 12, 12, 4, 2, 4, 8, 16, 14, 36, 4, 6, 6, 14, 4, 8, 10, 38, 24, 12, 10, 14, 4, 12, 8, 6, 4, 2, 6, 18, 24, 6, 4, 32, 18, 10, 2, 18, 10, 12, 30, 8, 12, 10, 6, 14, 6, 4, 8, 6, 4, 20, 42, 4, 12, 12, 6, 2, 54, 10, 20, 6, 12, 6, 22, 42, 2, 4, 14, 28, 2, 22, 20, 10, 6, 18, 6, 26, 18, 10, 2, 22, 6, 2, 12, 10, 6, 12, 2, 6, 4, 20, 10, 12, 20, 10, 26, 4, 20, 24, 6, 28, 6, 6, 14, 22, 12, 8, 30, 4, 8, 6, 4, 6, 2, 28, 6, 6, 8, 6]
private lemma gBlk97_ok : checkGaps 126143 gBlk97 = true := by decide +kernel

private def gBlk98 : List ℕ := [6, 10, 2, 10, 12, 6, 2, 6, 10, 6, 6, 8, 16, 18, 26, 10, 2, 18, 6, 6, 10, 8, 6, 4, 36, 8, 10, 20, 22, 6, 18, 24, 12, 14, 6, 46, 12, 2, 6, 28, 6, 6, 14, 16, 12, 2, 10, 8, 16, 2, 18, 16, 14, 4, 20, 10, 6, 12, 2, 6, 4, 26, 12, 4, 6, 12, 2, 18, 6, 12, 12, 6, 6, 4, 6, 6, 20, 10, 2, 28, 2, 12, 28, 8, 4, 18, 8, 28, 2, 4, 6, 8, 6, 10, 24, 30, 2, 12, 6, 46, 6, 12, 2, 4, 20, 4, 12, 6, 24, 20, 16, 2, 10, 8, 10, 2, 10, 2, 4, 6, 8, 10]
private lemma gBlk98_ok : checkGaps 127663 gBlk98 = true := by decide +kernel

private def gBlk99 : List ℕ := [12, 14, 12, 12, 22, 6, 8, 16, 6, 2, 6, 42, 18, 6, 4, 12, 12, 2, 6, 34, 14, 4, 6, 2, 4, 20, 28, 6, 14, 18, 22, 2, 16, 20, 4, 6, 8, 4, 8, 22, 6, 2, 10, 8, 10, 2, 4, 6, 14, 28, 6, 2, 4, 14, 22, 2, 10, 2, 28, 36, 12, 14, 4, 12, 8, 6, 6, 24, 10, 38, 12, 34, 6, 8, 16, 2, 18, 16, 6, 8, 4, 32, 18, 6, 16, 8, 6, 12, 4, 6, 8, 12, 22, 6, 20, 24, 12, 16, 2, 10, 12, 18, 12, 6, 2, 6, 12, 24, 4, 30, 6, 6, 14, 4, 2, 10, 20, 10, 2, 12, 16, 8]
private lemma gBlk99_ok : checkGaps 129011 gBlk99 = true := by decide +kernel

private def gBlk100 : List ℕ := [10, 12, 8, 6, 6, 24, 4, 6, 8, 16, 6, 26, 10, 30, 2, 10, 2, 6, 4, 6, 2, 6, 24, 6, 6, 6, 30, 40, 14, 4, 20, 4, 6, 12, 12, 2, 16, 14, 54, 30, 12, 4, 8, 6, 22, 2, 12, 18, 18, 4, 8, 30, 10, 2, 16, 14, 6, 22, 32, 10, 8, 10, 18, 2, 16, 26, 4, 6, 8, 6, 4, 36, 6, 8, 10, 32, 18, 6, 4, 6, 2, 28, 2, 10, 8, 4, 6, 12, 24, 18, 20, 10, 20, 6, 10, 12, 2, 30, 16, 14, 6, 4, 2, 18, 12, 6, 10, 12, 6, 2, 4, 14, 40, 2, 10, 12, 30, 2, 6, 10, 18, 6]
private lemma gBlk100_ok : checkGaps 130447 gBlk100 = true := by decide +kernel

private def gBlk101 : List ℕ := [6, 2, 6, 12, 10, 32, 18, 28, 2, 10, 12, 32, 6, 4, 24, 14, 6, 12, 4, 26, 30, 4, 8, 6, 10, 6, 20, 4, 12, 14, 16, 2, 16, 14, 6, 4, 12, 20, 6, 12, 16, 2, 30, 22, 8, 12, 12, 4, 2, 4, 8, 6, 42, 18, 4, 8, 4, 8, 6, 10, 14, 6, 12, 10, 8, 4, 6, 2, 12, 18, 10, 2, 6, 4, 2, 54, 16, 18, 6, 2, 4, 24, 6, 18, 18, 18, 2, 4, 8, 6, 4, 18, 24, 20, 6, 12, 18, 4, 14, 10, 6, 6, 8, 4, 32, 4, 12, 14, 4, 14, 12, 28, 12, 8, 10, 6, 2, 4, 20, 16, 2, 6]
private lemma gBlk101_ok : checkGaps 131933 gBlk101 = true := by decide +kernel

private def gBlk102 : List ℕ := [10, 12, 2, 28, 8, 4, 12, 14, 22, 8, 4, 30, 12, 6, 20, 22, 2, 16, 12, 12, 14, 34, 2, 16, 8, 12, 4, 18, 6, 12, 2, 6, 6, 10, 36, 12, 20, 10, 2, 18, 12, 10, 20, 4, 42, 30, 14, 4, 12, 2, 12, 6, 34, 6, 8, 6, 6, 18, 4, 6, 2, 4, 36, 24, 8, 10, 6, 14, 16, 6, 6, 8, 16, 14, 6, 6, 18, 4, 2, 34, 6, 6, 2, 12, 6, 4, 6, 2, 28, 2, 16, 20, 6, 28, 18, 14, 4, 6, 68, 6, 4, 2, 4, 12, 30, 30, 8, 4, 2, 16, 8, 24, 10, 12, 24, 12, 18, 30, 2, 12, 6, 10]
private lemma gBlk102_ok : checkGaps 133327 gBlk102 = true := by decide +kernel

private def gBlk103 : List ℕ := [6, 14, 22, 8, 4, 2, 24, 4, 38, 10, 8, 10, 2, 10, 14, 6, 10, 18, 12, 12, 18, 12, 20, 22, 8, 12, 4, 12, 2, 10, 20, 16, 14, 6, 4, 2, 18, 18, 10, 18, 2, 4, 14, 22, 2, 12, 6, 18, 4, 2, 16, 12, 2, 4, 2, 10, 18, 14, 22, 26, 12, 10, 8, 4, 6, 2, 6, 6, 4, 6, 14, 10, 2, 12, 10, 26, 4, 18, 2, 6, 4, 12, 14, 24, 6, 12, 30, 12, 10, 8, 28, 6, 6, 12, 2, 16, 8, 40, 2, 34, 14, 6, 10, 14, 10, 2, 24, 6, 12, 22, 6, 24, 14, 12, 4, 14, 10, 6, 14, 10, 14, 12]
private lemma gBlk103_ok : checkGaps 134867 gBlk103 = true := by decide +kernel

private def gBlk104 : List ℕ := [4, 26, 6, 10, 8, 6, 4, 6, 8, 10, 12, 6, 14, 4, 2, 4, 14, 4, 8, 18, 6, 10, 8, 10, 2, 18, 10, 8, 4, 8, 6, 4, 6, 12, 14, 28, 2, 4, 14, 28, 2, 6, 34, 2, 16, 2, 16, 6, 6, 12, 2, 16, 8, 34, 2, 28, 8, 10, 2, 18, 4, 6, 8, 46, 6, 2, 12, 10, 6, 8, 4, 2, 6, 30, 48, 10, 2, 28, 2, 12, 12, 4, 6, 24, 6, 8, 6, 4, 8, 10, 20, 12, 22, 6, 24, 18, 18, 2, 12, 6, 4, 6, 14, 4, 6, 6, 14, 24, 6, 4, 6, 24, 6, 8, 16, 12, 18, 30, 6, 14, 6, 4]
private lemma gBlk104_ok : checkGaps 136273 gBlk104 = true := by decide +kernel

private def gBlk105 : List ℕ := [26, 10, 6, 14, 6, 40, 8, 6, 10, 14, 6, 28, 6, 14, 12, 24, 4, 18, 18, 2, 4, 36, 2, 16, 6, 8, 6, 10, 26, 10, 6, 8, 34, 12, 6, 12, 6, 2, 22, 6, 6, 26, 4, 14, 6, 16, 2, 10, 6, 12, 30, 2, 6, 4, 32, 6, 22, 8, 4, 14, 12, 22, 2, 16, 12, 2, 4, 20, 6, 16, 2, 10, 8, 24, 4, 14, 6, 30, 12, 4, 6, 2, 6, 4, 6, 12, 18, 12, 8, 4, 6, 14, 18, 4, 44, 4, 8, 24, 30, 4, 2, 22, 8, 12, 22, 6, 14, 6, 4, 6, 18, 6, 14, 22, 8, 10, 44, 12, 34, 12, 12, 18]
private lemma gBlk105_ok : checkGaps 137597 gBlk105 = true := by decide +kernel

private def gBlk106 : List ℕ := [12, 2, 10, 36, 8, 10, 12, 2, 40, 26, 6, 18, 6, 4, 2, 6, 4, 20, 6, 4, 18, 6, 2, 18, 6, 4, 12, 14, 6, 10, 18, 2, 24, 4, 6, 8, 10, 26, 10, 24, 18, 2, 6, 12, 10, 8, 34, 2, 18, 16, 6, 6, 12, 8, 10, 8, 6, 6, 28, 14, 12, 18, 6, 24, 10, 12, 8, 10, 6, 14, 18, 4, 24, 2, 12, 6, 4, 8, 10, 44, 4, 12, 2, 40, 12, 20, 16, 8, 4, 6, 14, 6, 10, 14, 6, 10, 12, 14, 6, 12, 16, 20, 4, 12, 6, 12, 12, 18, 20, 6, 4, 6, 2, 4, 20, 6, 4, 20, 4, 44, 6, 6]
private lemma gBlk106_ok : checkGaps 139109 gBlk106 = true := by decide +kernel

private def gBlk107 : List ℕ := [16, 2, 6, 30, 6, 10, 8, 6, 10, 2, 10, 20, 4, 14, 4, 2, 6, 28, 12, 2, 10, 18, 2, 12, 6, 18, 16, 14, 4, 6, 2, 24, 4, 2, 22, 2, 4, 12, 20, 10, 38, 6, 6, 34, 18, 20, 6, 6, 6, 22, 6, 14, 10, 26, 4, 18, 2, 18, 10, 12, 2, 10, 8, 16, 6, 6, 8, 6, 18, 6, 4, 8, 34, 6, 12, 26, 6, 10, 26, 4, 18, 20, 16, 2, 10, 2, 18, 10, 12, 36, 14, 12, 6, 4, 6, 8, 12, 4, 14, 4, 6, 2, 10, 8, 10, 2, 10, 12, 30, 6, 2, 4, 20, 10, 8, 18, 4, 18, 2, 10, 8, 36]
private lemma gBlk107_ok : checkGaps 140533 gBlk107 = true := by decide +kernel

private def gBlk108 : List ℕ := [10, 14, 6, 4, 18, 2, 10, 20, 16, 12, 12, 8, 10, 8, 4, 6, 30, 2, 12, 12, 28, 6, 2, 10, 14, 6, 4, 18, 6, 6, 8, 6, 34, 26, 22, 8, 30, 12, 12, 10, 12, 18, 6, 6, 20, 16, 32, 28, 8, 6, 4, 6, 6, 8, 6, 16, 2, 10, 6, 2, 10, 38, 16, 24, 2, 12, 22, 24, 2, 12, 16, 2, 10, 12, 26, 4, 26, 4, 2, 24, 6, 4, 32, 10, 14, 6, 4, 6, 2, 12, 60, 10, 30, 14, 4, 2, 24, 4, 18, 18, 20, 42, 4, 6, 8, 4, 2, 18, 6, 4, 38, 4, 24, 30, 14, 12, 6, 24, 18, 6, 10, 6]
private lemma gBlk108_ok : checkGaps 141907 gBlk108 = true := by decide +kernel

private def gBlk109 : List ℕ := [6, 12, 2, 6, 4, 6, 8, 10, 14, 16, 2, 4, 20, 16, 8, 12, 22, 2, 16, 8, 10, 12, 12, 8, 10, 14, 36, 12, 6, 10, 6, 8, 6, 4, 2, 40, 6, 2, 28, 38, 6, 18, 6, 4, 18, 14, 18, 6, 24, 10, 2, 30, 36, 22, 2, 4, 2, 4, 30, 20, 18, 6, 6, 6, 12, 18, 10, 8, 4, 12, 18, 8, 30, 4, 24, 2, 4, 14, 12, 12, 10, 18, 2, 16, 14, 28, 2, 22, 6, 8, 6, 6, 4, 18, 18, 30, 8, 4, 30, 8, 10, 12, 6, 14, 6, 6, 10, 6, 12, 26, 12, 10, 8, 36, 4, 2, 10, 18, 14, 10, 20, 6]
private lemma gBlk109_ok : checkGaps 143483 gBlk109 = true := by decide +kernel

private def gBlk110 : List ℕ := [6, 10, 24, 2, 12, 10, 6, 6, 20, 6, 22, 18, 12, 12, 6, 38, 16, 14, 6, 6, 34, 6, 8, 16, 6, 14, 4, 42, 12, 20, 10, 8, 18, 6, 10, 8, 10, 8, 4, 8, 6, 10, 14, 10, 2, 4, 14, 12, 4, 2, 28, 12, 12, 2, 30, 4, 6, 18, 18, 2, 6, 16, 6, 12, 2, 30, 4, 2, 12, 6, 22, 8, 12, 4, 6, 32, 18, 18, 6, 28, 2, 16, 14, 4, 2, 18, 4, 18, 2, 10, 2, 10, 18, 6, 2, 4, 14, 16, 6, 18, 24, 20, 12, 18, 6, 6, 10, 8, 18, 10, 24, 18, 6, 2, 10, 8, 6, 24, 12, 10, 12, 2]
private lemma gBlk110_ok : checkGaps 144967 gBlk110 = true := by decide +kernel

private def gBlk111 : List ℕ := [6, 18, 10, 6, 14, 12, 28, 36, 6, 2, 6, 12, 4, 20, 18, 22, 6, 8, 22, 8, 22, 8, 4, 2, 18, 18, 24, 6, 18, 10, 24, 6, 12, 14, 4, 6, 6, 8, 34, 2, 24, 4, 12, 8, 12, 24, 6, 4, 2, 22, 18, 2, 16, 26, 10, 6, 8, 10, 30, 2, 12, 12, 16, 18, 12, 2, 10, 6, 2, 24, 10, 20, 6, 4, 6, 12, 8, 12, 10, 6, 6, 24, 14, 6, 4, 8, 10, 30, 2, 6, 24, 6, 16, 14, 24, 6, 4, 6, 14, 12, 24, 6, 4, 12, 18, 14, 10, 2, 16, 14, 6, 18, 12, 4, 18, 8, 4, 6, 8, 6, 6, 12]
private lemma gBlk111_ok : checkGaps 146383 gBlk111 = true := by decide +kernel

private def gBlk112 : List ℕ := [16, 26, 6, 4, 18, 38, 18, 12, 28, 20, 16, 8, 40, 2, 10, 6, 12, 32, 16, 8, 4, 2, 4, 14, 22, 6, 2, 6, 22, 14, 6, 30, 22, 2, 28, 8, 22, 6, 14, 6, 12, 4, 8, 18, 10, 18, 12, 2, 12, 18, 12, 4, 14, 6, 12, 24, 6, 30, 18, 6, 6, 24, 4, 2, 22, 2, 18, 10, 2, 4, 20, 16, 18, 2, 10, 24, 12, 24, 6, 2, 6, 6, 18, 22, 8, 6, 4, 2, 16, 8, 4, 30, 6, 14, 10, 6, 6, 20, 4, 2, 10, 8, 10, 12, 2, 10, 2, 6, 24, 10, 6, 2, 12, 10, 14, 16, 26, 10, 2, 6, 12, 18]
private lemma gBlk112_ok : checkGaps 147811 gBlk112 = true := by decide +kernel

private def gBlk113 : List ℕ := [10, 12, 14, 10, 8, 10, 20, 6, 4, 12, 6, 12, 6, 2, 4, 18, 18, 30, 2, 6, 6, 16, 2, 10, 2, 10, 8, 10, 2, 16, 24, 20, 4, 2, 60, 22, 2, 4, 12, 2, 18, 10, 8, 4, 20, 12, 24, 10, 2, 22, 6, 6, 20, 6, 10, 2, 10, 18, 14, 16, 2, 22, 8, 10, 30, 12, 8, 6, 10, 6, 6, 2, 6, 10, 24, 20, 18, 24, 4, 6, 6, 2, 6, 4, 2, 16, 8, 40, 12, 2, 22, 6, 14, 30, 4, 2, 4, 18, 6, 6, 14, 4, 8, 34, 24, 6, 14, 6, 10, 18, 8, 12, 12, 4, 2, 18, 4, 6, 32, 10, 38, 10]
private lemma gBlk113_ok : checkGaps 149287 gBlk113 = true := by decide +kernel

private def gBlk114 : List ℕ := [14, 22, 24, 2, 10, 12, 6, 30, 6, 14, 22, 12, 2, 6, 4, 8, 6, 12, 10, 30, 2, 6, 12, 10, 2, 16, 2, 4, 14, 22, 2, 6, 34, 30, 20, 12, 4, 6, 6, 2, 18, 12, 12, 24, 4, 2, 4, 6, 20, 6, 10, 14, 34, 2, 4, 14, 22, 2, 10, 6, 26, 6, 4, 18, 20, 6, 6, 16, 8, 10, 6, 8, 6, 12, 4, 8, 12, 6, 18, 6, 4, 2, 22, 6, 6, 8, 16, 6, 8, 6, 6, 10, 14, 12, 4, 36, 2, 12, 4, 12, 14, 4, 24, 6, 2, 22, 12, 14, 4, 2, 6, 28, 2, 28, 2, 34, 14, 10, 2, 10, 2, 22]
private lemma gBlk114_ok : checkGaps 150707 gBlk114 = true := by decide +kernel

private def gBlk115 : List ℕ := [14, 4, 2, 10, 18, 12, 24, 36, 6, 8, 6, 10, 6, 12, 8, 10, 18, 20, 6, 4, 14, 52, 14, 4, 8, 4, 14, 10, 2, 4, 6, 12, 2, 16, 2, 40, 18, 12, 2, 6, 24, 4, 30, 2, 18, 6, 6, 10, 2, 16, 14, 10, 36, 6, 6, 24, 14, 10, 6, 8, 18, 10, 2, 12, 4, 2, 4, 8, 6, 22, 18, 2, 10, 30, 2, 6, 6, 6, 22, 8, 4, 8, 58, 8, 4, 2, 4, 12, 18, 6, 20, 4, 14, 40, 56, 12, 10, 2, 6, 4, 6, 26, 6, 18, 6, 10, 6, 12, 8, 28, 2, 12, 6, 10, 6, 6, 8, 12, 18, 12, 10, 2]
private lemma gBlk115_ok : checkGaps 152063 gBlk115 = true := by decide +kernel

private def gBlk116 : List ℕ := [10, 2, 6, 4, 24, 6, 26, 18, 4, 12, 18, 8, 40, 12, 18, 14, 6, 4, 6, 8, 6, 54, 24, 30, 6, 10, 2, 22, 2, 16, 12, 6, 2, 4, 38, 6, 4, 26, 16, 14, 4, 6, 6, 6, 2, 6, 10, 14, 16, 26, 4, 2, 22, 2, 28, 2, 16, 14, 4, 20, 10, 2, 12, 12, 10, 8, 12, 6, 12, 18, 4, 14, 22, 8, 6, 16, 20, 28, 6, 8, 22, 20, 28, 2, 6, 10, 2, 22, 6, 2, 22, 24, 2, 12, 10, 8, 24, 4, 6, 14, 6, 16, 18, 2, 10, 8, 16, 18, 8, 22, 2, 4, 6, 14, 30, 6, 4, 6, 38, 10, 12, 6]
private lemma gBlk116_ok : checkGaps 153511 gBlk116 = true := by decide +kernel

private def gBlk117 : List ℕ := [8, 10, 20, 22, 12, 2, 4, 32, 18, 16, 8, 6, 4, 20, 10, 2, 6, 10, 12, 20, 18, 22, 8, 4, 14, 10, 6, 38, 6, 4, 2, 4, 12, 14, 10, 20, 10, 8, 12, 28, 8, 12, 16, 2, 18, 12, 10, 2, 12, 6, 10, 12, 6, 26, 4, 6, 8, 18, 4, 6, 8, 10, 2, 4, 8, 10, 6, 26, 4, 6, 14, 4, 8, 12, 12, 16, 2, 10, 2, 24, 4, 2, 28, 86, 4, 8, 22, 18, 2, 10, 18, 20, 10, 8, 4, 8, 12, 6, 60, 10, 2, 12, 12, 4, 2, 10, 38, 12, 10, 18, 6, 8, 10, 48, 2, 16, 30, 20, 4, 2, 18, 10]
private lemma gBlk117_ok : checkGaps 155009 gBlk117 = true := by decide +kernel

private def gBlk118 : List ℕ := [18, 38, 12, 4, 8, 18, 4, 8, 10, 18, 12, 6, 2, 4, 8, 12, 4, 12, 8, 6, 16, 32, 16, 2, 18, 6, 10, 8, 46, 12, 2, 12, 28, 2, 24, 4, 8, 28, 6, 6, 18, 12, 2, 6, 4, 20, 22, 6, 18, 6, 8, 22, 14, 4, 8, 18, 4, 6, 2, 10, 2, 12, 4, 6, 6, 12, 2, 4, 2, 12, 12, 4, 14, 6, 22, 2, 12, 30, 18, 16, 2, 4, 24, 20, 6, 6, 24, 6, 4, 20, 16, 2, 10, 8, 48, 10, 2, 10, 18, 2, 10, 42, 12, 6, 8, 22, 2, 22, 6, 14, 10, 8, 6, 4, 26, 10, 12, 8, 4, 6, 24, 2]
private lemma gBlk118_ok : checkGaps 156521 gBlk118 = true := by decide +kernel

private def gBlk119 : List ℕ := [18, 40, 8, 4, 6, 8, 12, 18, 24, 6, 36, 16, 12, 2, 18, 28, 12, 8, 18, 4, 2, 10, 18, 8, 24, 10, 26, 12, 10, 6, 2, 4, 8, 22, 14, 12, 10, 14, 6, 40, 18, 12, 8, 10, 14, 12, 4, 6, 8, 10, 6, 14, 6, 4, 12, 14, 10, 6, 36, 32, 16, 2, 10, 2, 10, 6, 14, 12, 40, 6, 14, 4, 14, 28, 14, 4, 14, 18, 22, 12, 20, 4, 6, 36, 14, 6, 18, 16, 6, 38, 4, 6, 2, 10, 12, 2, 6, 10, 14, 4, 6, 54, 6, 18, 8, 18, 10, 2, 12, 28, 14, 4, 14, 10, 6, 20, 6, 6, 4, 18, 8, 4]
private lemma gBlk119_ok : checkGaps 157933 gBlk119 = true := by decide +kernel

private def gBlk120 : List ℕ := [18, 18, 2, 12, 10, 6, 2, 18, 28, 6, 6, 2, 36, 4, 2, 10, 14, 4, 6, 14, 16, 2, 24, 6, 4, 6, 8, 4, 2, 6, 12, 22, 6, 14, 4, 12, 2, 28, 12, 20, 6, 40, 2, 22, 8, 10, 12, 2, 16, 24, 6, 2, 6, 4, 2, 24, 24, 18, 4, 6, 14, 18, 6, 10, 14, 12, 10, 56, 4, 6, 24, 14, 10, 6, 14, 10, 6, 6, 14, 18, 12, 28, 2, 16, 8, 34, 12, 26, 4, 8, 12, 16, 2, 6, 10, 2, 10, 2, 12, 6, 12, 6, 10, 12, 2, 12, 16, 12, 2, 4, 24, 8, 18, 6, 4, 12, 12, 20, 16, 2, 4, 20]
private lemma gBlk120_ok : checkGaps 159503 gBlk120 = true := by decide +kernel

private def gBlk121 : List ℕ := [4, 26, 34, 2, 12, 16, 12, 8, 16, 6, 8, 6, 6, 12, 16, 6, 30, 14, 4, 8, 10, 8, 34, 20, 12, 4, 26, 4, 14, 22, 6, 14, 10, 6, 2, 22, 14, 10, 20, 4, 42, 6, 2, 10, 32, 4, 14, 6, 4, 12, 18, 2, 6, 4, 18, 8, 12, 16, 12, 2, 18, 24, 34, 12, 2, 10, 2, 10, 8, 10, 2, 6, 4, 24, 24, 8, 30, 4, 6, 2, 30, 10, 2, 24, 10, 12, 2, 6, 6, 16, 8, 4, 6, 36, 6, 20, 12, 18, 10, 24, 66, 12, 8, 22, 6, 6, 6, 8, 10, 2, 4, 50, 16, 30, 2, 22, 6, 20, 12, 6, 16, 20]
private lemma gBlk121_ok : checkGaps 160903 gBlk121 = true := by decide +kernel

private def gBlk122 : List ℕ := [6, 18, 6, 4, 2, 24, 4, 6, 14, 16, 8, 10, 12, 6, 12, 8, 22, 6, 6, 8, 12, 6, 4, 14, 4, 8, 10, 2, 28, 8, 4, 30, 2, 6, 10, 8, 6, 6, 22, 8, 12, 6, 10, 20, 10, 24, 2, 16, 8, 6, 16, 2, 6, 34, 2, 46, 8, 10, 2, 18, 4, 18, 2, 10, 12, 6, 12, 12, 20, 6, 10, 48, 2, 12, 6, 10, 14, 12, 4, 26, 10, 6, 2, 6, 16, 36, 8, 4, 2, 4, 30, 26, 18, 6, 6, 28, 12, 8, 6, 6, 4, 6, 18, 12, 6, 18, 32, 4, 8, 12, 18, 10, 8, 22, 8, 22, 6, 6, 6, 2, 10, 12]
private lemma gBlk122_ok : checkGaps 162493 gBlk122 = true := by decide +kernel

private def gBlk123 : List ℕ := [18, 8, 18, 46, 6, 2, 6, 4, 2, 4, 14, 12, 16, 12, 6, 14, 18, 4, 20, 4, 30, 2, 24, 10, 8, 10, 8, 22, 2, 6, 10, 2, 16, 12, 12, 8, 10, 12, 20, 16, 6, 8, 6, 10, 26, 6, 10, 2, 12, 4, 2, 22, 6, 26, 10, 18, 38, 12, 6, 12, 18, 4, 2, 4, 26, 10, 14, 6, 18, 6, 22, 14, 24, 4, 18, 20, 12, 10, 6, 2, 42, 12, 18, 42, 10, 24, 12, 2, 36, 4, 6, 2, 10, 20, 4, 6, 14, 30, 28, 12, 8, 22, 8, 18, 4, 14, 40, 6, 18, 2, 4, 14, 12, 6, 18, 12, 4, 8, 6, 40, 6, 6]
private lemma gBlk123_ok : checkGaps 163883 gBlk123 = true := by decide +kernel

private def gBlk124 : List ℕ := [8, 6, 6, 10, 32, 12, 4, 6, 8, 10, 2, 6, 10, 18, 2, 12, 10, 6, 36, 14, 6, 28, 2, 4, 2, 4, 6, 2, 28, 30, 20, 12, 6, 12, 4, 24, 20, 6, 4, 14, 30, 10, 6, 14, 22, 30, 8, 6, 4, 12, 20, 18, 18, 48, 4, 6, 12, 14, 6, 18, 12, 18, 10, 12, 14, 16, 8, 4, 2, 16, 30, 2, 6, 6, 30, 6, 4, 6, 8, 12, 28, 14, 16, 54, 20, 6, 4, 26, 4, 2, 6, 4, 6, 8, 4, 12, 14, 10, 2, 10, 14, 10, 20, 16, 2, 40, 2, 16, 8, 16, 18, 2, 4, 2, 4, 8, 6, 4, 38, 10, 12, 18]
private lemma gBlk124_ok : checkGaps 165449 gBlk124 = true := by decide +kernel

private def gBlk125 : List ℕ := [18, 6, 6, 8, 22, 8, 4, 2, 10, 6, 8, 4, 20, 6, 4, 6, 12, 8, 6, 4, 2, 30, 10, 14, 4, 14, 6, 16, 8, 28, 12, 6, 2, 40, 2, 6, 12, 10, 2, 40, 12, 14, 6, 10, 6, 8, 4, 2, 6, 22, 12, 8, 30, 16, 6, 50, 4, 14, 10, 2, 4, 6, 8, 22, 14, 6, 28, 18, 18, 12, 12, 6, 2, 22, 8, 52, 2, 10, 6, 8, 4, 8, 12, 6, 36, 18, 16, 26, 10, 6, 8, 6, 24, 4, 12, 6, 20, 18, 16, 8, 42, 4, 14, 16, 20, 6, 10, 6, 8, 4, 12, 30, 8, 16, 6, 38, 18, 24, 16, 2, 6, 6]
private lemma gBlk125_ok : checkGaps 166949 gBlk125 = true := by decide +kernel

private def gBlk126 : List ℕ := [18, 10, 8, 24, 4, 6, 8, 18, 40, 2, 16, 12, 2, 12, 30, 4, 20, 16, 6, 12, 6, 6, 18, 8, 12, 22, 48, 12, 6, 18, 6, 6, 2, 12, 24, 6, 34, 14, 12, 4, 2, 10, 30, 14, 4, 2, 10, 14, 4, 14, 18, 22, 8, 18, 4, 18, 18, 2, 22, 2, 6, 10, 24, 24, 6, 6, 2, 6, 12, 4, 18, 8, 4, 26, 10, 18, 30, 14, 12, 6, 4, 8, 22, 8, 22, 14, 16, 8, 16, 20, 6, 6, 10, 8, 4, 6, 14, 10, 2, 16, 24, 18, 2, 16, 8, 6, 6, 28, 6, 8, 6, 6, 16, 30, 2, 18, 4, 6, 14, 4, 6, 8]
private lemma gBlk126_ok : checkGaps 168463 gBlk126 = true := by decide +kernel

private def gBlk127 : List ℕ := [6, 30, 4, 12, 18, 8, 18, 10, 6, 18, 18, 2, 10, 12, 18, 26, 12, 10, 8, 10, 6, 14, 4, 8, 4, 6, 14, 4, 12, 14, 6, 28, 14, 6, 4, 2, 10, 6, 2, 12, 6, 4, 20, 28, 6, 26, 10, 14, 6, 6, 28, 2, 12, 6, 22, 24, 6, 18, 6, 8, 6, 22, 20, 12, 6, 4, 30, 8, 10, 2, 6, 6, 4, 24, 8, 4, 14, 10, 6, 8, 6, 16, 8, 6, 12, 22, 6, 26, 4, 14, 36, 16, 6, 14, 4, 2, 4, 24, 2, 12, 12, 28, 30, 2, 4, 2, 10, 24, 30, 18, 2, 10, 8, 22, 6, 18, 12, 12, 42, 18, 2, 24]
private lemma gBlk127_ok : checkGaps 169951 gBlk127 = true := by decide +kernel

private def gBlk128 : List ℕ := [12, 10, 18, 2, 4, 8, 10, 26, 12, 10, 2, 12, 6, 12, 12, 34, 12, 8, 4, 12, 6, 12, 2, 6, 18, 10, 6, 6, 14, 24, 4, 2, 30, 6, 4, 8, 12, 4, 24, 12, 6, 8, 4, 8, 28, 6, 6, 8, 10, 54, 8, 12, 6, 4, 18, 20, 10, 14, 4, 30, 20, 6, 4, 12, 2, 10, 18, 14, 4, 2, 4, 20, 16, 20, 4, 14, 10, 6, 8, 10, 12, 8, 6, 16, 26, 12, 10, 2, 4, 6, 6, 2, 48, 18, 10, 2, 22, 12, 8, 12, 10, 6, 8, 6, 4, 12, 14, 10, 6, 8, 6, 10, 8, 6, 22, 8, 4, 20, 10, 8, 28, 14]
private lemma gBlk128_ok : checkGaps 171427 gBlk128 = true := by decide +kernel

private def gBlk129 : List ℕ := [6, 22, 20, 4, 6, 8, 4, 6, 6, 50, 36, 4, 8, 6, 6, 6, 22, 2, 16, 14, 6, 22, 6, 12, 38, 4, 8, 28, 6, 6, 2, 16, 2, 10, 30, 14, 4, 6, 18, 2, 4, 12, 38, 10, 2, 70, 2, 42, 10, 8, 6, 4, 30, 8, 4, 6, 12, 12, 26, 18, 12, 18, 4, 8, 10, 2, 12, 4, 12, 8, 6, 16, 12, 2, 30, 4, 2, 4, 24, 12, 8, 12, 12, 10, 6, 24, 6, 12, 8, 6, 10, 36, 8, 4, 12, 14, 10, 2, 28, 2, 12, 6, 4, 6, 2, 12, 10, 20, 16, 6, 6, 8, 12, 28, 24, 20, 16, 2, 4, 18, 8, 10]
private lemma gBlk129_ok : checkGaps 172801 gBlk129 = true := by decide +kernel

private def gBlk130 : List ℕ := [12, 18, 2, 6, 10, 20, 22, 18, 6, 18, 12, 14, 10, 2, 12, 6, 4, 36, 6, 36, 2, 12, 16, 14, 4, 14, 6, 12, 4, 6, 14, 6, 24, 18, 16, 12, 12, 2, 4, 6, 26, 22, 8, 22, 8, 18, 16, 8, 6, 10, 12, 2, 12, 16, 30, 2, 12, 10, 26, 22, 6, 2, 10, 2, 22, 26, 12, 70, 18, 32, 6, 10, 14, 12, 6, 18, 6, 16, 12, 30, 2, 10, 8, 22, 14, 6, 10, 18, 12, 6, 20, 4, 20, 30, 28, 20, 10, 2, 16, 14, 10, 14, 4, 8, 10, 14, 4, 26, 4, 2, 22, 2, 28, 18, 8, 6, 10, 6, 14, 18, 6, 12]
private lemma gBlk130_ok : checkGaps 174299 gBlk130 = true := by decide +kernel

private def gBlk131 : List ℕ := [10, 18, 2, 10, 12, 2, 16, 12, 2, 24, 4, 2, 18, 6, 4, 2, 10, 18, 6, 2, 34, 6, 24, 6, 2, 18, 12, 10, 6, 6, 8, 6, 10, 6, 18, 38, 4, 14, 4, 6, 2, 4, 14, 6, 4, 12, 14, 6, 12, 12, 4, 2, 12, 28, 2, 6, 22, 8, 6, 4, 2, 12, 10, 6, 12, 2, 6, 16, 18, 6, 2, 10, 2, 18, 12, 10, 26, 22, 12, 2, 28, 6, 6, 24, 2, 10, 2, 6, 10, 2, 10, 30, 8, 30, 12, 4, 18, 2, 4, 6, 18, 26, 6, 6, 18, 4, 2, 6, 24, 48, 10, 8, 4, 14, 4, 36, 6, 36, 2, 6, 6, 16]
private lemma gBlk131_ok : checkGaps 175909 gBlk131 = true := by decide +kernel

private def gBlk132 : List ℕ := [18, 12, 14, 18, 18, 4, 14, 10, 32, 4, 26, 12, 6, 4, 2, 34, 6, 8, 6, 6, 18, 22, 6, 14, 36, 12, 22, 24, 30, 2, 12, 48, 4, 18, 2, 24, 4, 6, 14, 12, 16, 2, 42, 4, 2, 4, 14, 6, 4, 12, 14, 6, 4, 14, 12, 22, 20, 16, 2, 28, 2, 22, 2, 10, 14, 10, 14, 10, 18, 14, 4, 20, 16, 8, 16, 2, 10, 2, 28, 12, 6, 20, 6, 16, 2, 10, 32, 4, 6, 14, 22, 2, 6, 22, 12, 6, 2, 12, 12, 18, 6, 22, 2, 6, 4, 26, 4, 2, 6, 4, 8, 6, 12, 4, 38, 10, 2, 4, 56, 4, 24, 12]
private lemma gBlk132_ok : checkGaps 177239 gBlk132 = true := by decide +kernel

private def gBlk133 : List ℕ := [6, 8, 6, 4, 2, 12, 22, 6, 14, 4, 12, 8, 6, 4, 2, 12, 10, 2, 6, 12, 22, 14, 34, 8, 4, 8, 10, 6, 26, 6, 10, 8, 4, 8, 24, 18, 6, 6, 30, 6, 4, 20, 10, 18, 8, 12, 6, 30, 4, 6, 24, 6, 12, 12, 2, 10, 14, 4, 18, 8, 4, 12, 8, 10, 8, 4, 14, 22, 8, 6, 16, 14, 10, 6, 2, 10, 2, 10, 20, 10, 18, 6, 2, 12, 16, 2, 4, 24, 2, 18, 6, 6, 30, 22, 6, 6, 6, 2, 6, 6, 16, 48, 2, 4, 6, 8, 6, 16, 8, 4, 2, 4, 12, 12, 8, 10, 2, 6, 16, 20, 10, 18]
private lemma gBlk133_ok : checkGaps 178793 gBlk133 = true := by decide +kernel

private def gBlk134 : List ℕ := [2, 4, 20, 40, 24, 18, 2, 30, 10, 12, 6, 2, 6, 12, 4, 18, 6, 2, 18, 4, 6, 14, 6, 10, 14, 10, 8, 12, 22, 6, 18, 26, 10, 18, 6, 6, 8, 22, 6, 2, 6, 16, 6, 48, 6, 6, 18, 20, 12, 22, 30, 18, 2, 22, 6, 14, 4, 2, 12, 36, 24, 12, 24, 42, 10, 42, 2, 16, 12, 8, 22, 2, 18, 6, 36, 18, 16, 26, 10, 6, 2, 10, 2, 6, 24, 10, 20, 4, 6, 14, 4, 2, 58, 26, 10, 2, 10, 12, 18, 18, 2, 40, 2, 12, 10, 14, 12, 4, 50, 4, 2, 10, 20, 28, 2, 24, 18, 6, 4, 8, 10, 12]
private lemma gBlk134_ok : checkGaps 180071 gBlk134 = true := by decide +kernel

private def gBlk135 : List ℕ := [6, 2, 4, 14, 10, 2, 24, 24, 34, 2, 16, 2, 12, 10, 6, 8, 4, 12, 14, 10, 14, 16, 12, 2, 16, 2, 12, 6, 10, 2, 30, 10, 2, 6, 4, 12, 6, 2, 10, 18, 8, 10, 2, 22, 8, 24, 6, 4, 18, 18, 18, 12, 24, 6, 2, 12, 34, 2, 28, 6, 8, 12, 10, 14, 4, 2, 16, 14, 6, 10, 18, 12, 12, 18, 8, 6, 6, 4, 14, 10, 12, 2, 12, 4, 2, 22, 6, 14, 10, 2, 34, 26, 6, 10, 14, 10, 8, 18, 12, 6, 10, 20, 6, 6, 22, 6, 2, 4, 20, 4, 12, 12, 18, 24, 14, 4, 6, 12, 8, 22, 2, 28]
private lemma gBlk135_ok : checkGaps 181751 gBlk135 = true := by decide +kernel

private def gBlk136 : List ℕ := [32, 16, 24, 12, 44, 12, 4, 20, 6, 10, 2, 6, 10, 2, 10, 14, 6, 12, 12, 4, 6, 6, 8, 40, 2, 12, 10, 12, 6, 8, 10, 2, 4, 6, 2, 12, 4, 42, 2, 6, 4, 6, 6, 18, 26, 24, 22, 8, 6, 10, 2, 4, 48, 2, 34, 12, 14, 6, 42, 6, 4, 26, 10, 2, 24, 6, 10, 12, 2, 6, 24, 4, 6, 18, 8, 4, 14, 16, 8, 6, 24, 6, 16, 20, 4, 24, 6, 2, 10, 12, 20, 10, 18, 12, 2, 6, 12, 18, 12, 12, 4, 14, 18, 40, 8, 24, 6, 16, 14, 10, 2, 22, 6, 6, 30, 6, 8, 4, 6, 30, 2, 18]
private lemma gBlk136_ok : checkGaps 183119 gBlk136 = true := by decide +kernel

private def gBlk137 : List ℕ := [4, 2, 16, 2, 18, 18, 6, 10, 8, 10, 6, 6, 20, 24, 46, 6, 2, 6, 6, 16, 20, 22, 2, 10, 36, 8, 10, 2, 24, 4, 2, 22, 6, 24, 6, 6, 6, 2, 6, 12, 10, 24, 8, 6, 12, 4, 8, 6, 10, 6, 6, 32, 12, 10, 24, 24, 8, 4, 6, 14, 4, 32, 4, 6, 2, 30, 28, 12, 26, 10, 6, 8, 28, 8, 4, 2, 6, 4, 8, 6, 10, 2, 24, 6, 22, 20, 10, 26, 4, 2, 10, 6, 8, 4, 12, 14, 10, 2, 4, 14, 22, 8, 16, 6, 2, 10, 2, 16, 20, 4, 20, 4, 6, 14, 6, 24, 4, 6, 2, 12, 16, 6]
private lemma gBlk137_ok : checkGaps 184627 gBlk137 = true := by decide +kernel

private def gBlk138 : List ℕ := [14, 6, 6, 4, 14, 4, 8, 22, 26, 6, 4, 6, 6, 30, 8, 4, 2, 24, 4, 20, 16, 2, 10, 8, 6, 6, 12, 12, 16, 2, 10, 6, 26, 34, 2, 12, 6, 22, 18, 14, 18, 10, 2, 70, 18, 12, 2, 4, 14, 18, 10, 18, 2, 4, 18, 8, 10, 12, 6, 2, 18, 6, 10, 14, 4, 2, 10, 20, 6, 42, 18, 10, 2, 6, 6, 6, 28, 30, 12, 44, 6, 18, 16, 6, 18, 2, 4, 8, 10, 20, 12, 4, 2, 4, 6, 2, 22, 8, 6, 4, 8, 4, 18, 6, 2, 4, 14, 36, 4, 26, 34, 2, 10, 12, 6, 6, 6, 8, 6, 16, 8, 6]
private lemma gBlk138_ok : checkGaps 185993 gBlk138 = true := by decide +kernel

private def gBlk139 : List ℕ := [10, 8, 22, 6, 2, 6, 30, 6, 18, 16, 12, 14, 24, 34, 2, 4, 2, 12, 10, 8, 18, 12, 12, 10, 30, 12, 24, 6, 30, 20, 18, 10, 6, 6, 14, 10, 2, 12, 6, 4, 20, 12, 10, 14, 24, 6, 4, 8, 78, 30, 6, 4, 12, 12, 8, 10, 8, 52, 12, 12, 8, 10, 8, 4, 8, 6, 6, 10, 18, 8, 10, 20, 12, 6, 10, 14, 6, 6, 16, 14, 10, 8, 28, 8, 6, 30, 16, 24, 6, 12, 12, 20, 24, 4, 6, 6, 8, 6, 4, 8, 10, 24, 14, 12, 12, 10, 26, 4, 2, 10, 14, 4, 2, 6, 22, 20, 16, 6, 6, 2, 12, 4]
private lemma gBlk139_ok : checkGaps 187423 gBlk139 = true := by decide +kernel

private def gBlk140 : List ℕ := [26, 16, 12, 6, 2, 22, 2, 18, 6, 60, 12, 10, 2, 18, 18, 12, 24, 6, 10, 12, 2, 4, 14, 36, 4, 26, 10, 2, 4, 8, 16, 12, 2, 10, 6, 14, 12, 4, 2, 24, 4, 6, 6, 12, 2, 16, 8, 6, 6, 18, 12, 24, 10, 6, 14, 4, 2, 24, 10, 8, 10, 20, 6, 4, 12, 20, 10, 14, 10, 30, 2, 18, 6, 28, 2, 6, 18, 4, 6, 14, 12, 16, 18, 2, 12, 6, 10, 6, 6, 8, 30, 4, 20, 12, 30, 4, 24, 8, 18, 12, 22, 26, 36, 6, 12, 10, 12, 14, 4, 12, 8, 10, 8, 18, 10, 2, 18, 4, 12, 6, 62, 36]
private lemma gBlk140_ok : checkGaps 188957 gBlk140 = true := by decide +kernel

private def gBlk141 : List ℕ := [16, 6, 8, 6, 30, 4, 2, 4, 8, 16, 6, 20, 6, 10, 8, 10, 2, 30, 10, 2, 6, 36, 6, 4, 6, 14, 4, 6, 14, 4, 12, 6, 8, 6, 28, 18, 2, 10, 8, 4, 8, 58, 18, 24, 6, 6, 6, 8, 10, 14, 18, 10, 20, 4, 14, 4, 2, 18, 12, 16, 38, 4, 6, 12, 2, 30, 16, 2, 40, 2, 12, 60, 28, 6, 2, 4, 6, 2, 6, 6, 18, 6, 10, 2, 10, 12, 2, 4, 14, 10, 2, 16, 20, 22, 6, 30, 12, 2, 6, 12, 4, 6, 8, 10, 30, 2, 24, 10, 8, 10, 2, 24, 4, 2, 4, 24, 38, 4, 8, 18, 24, 16]
private lemma gBlk141_ok : checkGaps 190507 gBlk141 = true := by decide +kernel

private def gBlk142 : List ℕ := [8, 22, 8, 6, 16, 8, 6, 4, 6, 38, 6, 6, 10, 8, 12, 16, 12, 12, 14, 4, 2, 36, 4, 6, 12, 8, 4, 8, 36, 10, 2, 4, 18, 2, 4, 26, 4, 6, 8, 16, 24, 30, 2, 34, 2, 30, 10, 8, 6, 4, 14, 10, 2, 4, 14, 10, 2, 4, 12, 2, 6, 30, 10, 20, 40, 6, 6, 8, 10, 14, 10, 8, 12, 6, 16, 14, 6, 6, 18, 6, 4, 2, 28, 6, 8, 18, 12, 10, 6, 2, 12, 12, 6, 4, 18, 12, 8, 6, 16, 20, 40, 6, 8, 6, 10, 18, 2, 6, 12, 42, 4, 14, 22, 18, 26, 10, 20, 10, 6, 6, 2, 6]
private lemma gBlk142_ok : checkGaps 191969 gBlk142 = true := by decide +kernel

private def gBlk143 : List ℕ := [6, 30, 10, 8, 6, 4, 12, 6, 24, 14, 6, 28, 8, 10, 14, 4, 20, 4, 2, 4, 12, 30, 14, 16, 24, 20, 4, 14, 10, 6, 6, 8, 18, 4, 6, 12, 2, 28, 6, 12, 2, 10, 2, 4, 6, 8, 46, 2, 4, 8, 6, 22, 14, 10, 14, 10, 30, 12, 2, 12, 4, 6, 8, 12, 6, 22, 8, 18, 12, 18, 6, 36, 24, 4, 2, 40, 14, 30, 18, 6, 36, 18, 12, 28, 8, 4, 24, 14, 6, 16, 26, 12, 10, 18, 38, 6, 6, 12, 10, 2, 4, 20, 6, 4, 6, 6, 20, 18, 4, 38, 4, 6, 8, 12, 22, 2, 4, 2, 22, 8, 12, 6]
private lemma gBlk143_ok : checkGaps 193387 gBlk143 = true := by decide +kernel

private def gBlk144 : List ℕ := [16, 30, 14, 4, 8, 34, 6, 14, 4, 2, 4, 18, 6, 12, 14, 18, 6, 4, 6, 20, 4, 2, 30, 4, 6, 26, 12, 12, 6, 12, 6, 4, 30, 8, 10, 12, 2, 10, 6, 30, 12, 6, 6, 14, 16, 14, 12, 10, 14, 4, 14, 16, 12, 2, 40, 12, 6, 60, 18, 14, 6, 12, 22, 2, 4, 2, 4, 8, 10, 20, 6, 4, 18, 8, 46, 6, 14, 4, 6, 14, 6, 6, 10, 2, 36, 4, 2, 4, 14, 6, 6, 30, 6, 4, 8, 22, 8, 6, 24, 6, 22, 20, 10, 2, 6, 4, 6, 6, 8, 46, 24, 6, 2, 12, 12, 4, 24, 6, 42, 8, 42, 10]
private lemma gBlk144_ok : checkGaps 194917 gBlk144 = true := by decide +kernel

private def gBlk145 : List ℕ := [14, 6, 18, 22, 2, 18, 4, 18, 2, 6, 12, 18, 4, 14, 16, 30, 14, 4, 2, 18, 6, 12, 10, 8, 10, 12, 12, 18, 2, 28, 18, 14, 6, 16, 18, 2, 6, 22, 6, 12, 8, 34, 30, 2, 10, 6, 14, 10, 26, 4, 14, 6, 6, 12, 16, 6, 14, 10, 12, 2, 42, 4, 14, 12, 10, 14, 4, 8, 4, 6, 14, 4, 2, 12, 28, 2, 6, 12, 10, 2, 10, 2, 6, 30, 4, 18, 12, 26, 28, 14, 18, 12, 16, 2, 4, 24, 2, 10, 12, 20, 6, 4, 26, 6, 6, 10, 12, 2, 28, 12, 6, 8, 6, 6, 24, 4, 24, 6, 50, 4, 2, 16]
private lemma gBlk145_ok : checkGaps 196439 gBlk145 = true := by decide +kernel

private def gBlk146 : List ℕ := [12, 6, 6, 14, 10, 2, 4, 6, 2, 42, 4, 14, 12, 4, 26, 10, 8, 6, 12, 18, 12, 34, 6, 14, 4, 24, 2, 18, 10, 6, 2, 18, 4, 20, 12, 10, 14, 10, 2, 28, 14, 6, 12, 4, 14, 10, 2, 22, 2, 6, 10, 12, 12, 26, 4, 20, 18, 18, 4, 6, 14, 10, 14, 4, 6, 12, 14, 16, 12, 18, 14, 28, 8, 42, 6, 6, 4, 2, 4, 6, 2, 10, 8, 40, 2, 28, 8, 4, 2, 10, 6, 8, 4, 6, 20, 24, 12, 4, 2, 10, 32, 22, 6, 42, 2, 28, 12, 14, 4, 36, 14, 6, 22, 24, 8, 16, 6, 14, 16, 6, 20, 4]
private lemma gBlk146_ok : checkGaps 197909 gBlk146 = true := by decide +kernel

private def gBlk147 : List ℕ := [8, 6, 12, 18, 6, 4, 26, 4, 2, 10, 2, 22, 36, 8, 16, 18, 2, 18, 16, 20, 12, 4, 6, 8, 10, 24, 8, 10, 2, 10, 2, 24, 6, 16, 8, 4, 2, 6, 12, 22, 20, 4, 12, 20, 12, 10, 2, 28, 6, 32, 4, 6, 8, 6, 6, 4, 8, 22, 24, 30, 14, 22, 6, 12, 6, 6, 8, 10, 26, 4, 6, 20, 16, 20, 4, 26, 6, 12, 10, 6, 6, 8, 10, 2, 18, 6, 30, 6, 18, 6, 16, 30, 56, 4, 6, 8, 4, 6, 12, 30, 18, 14, 18, 10, 14, 10, 8, 40, 8, 10, 8, 10, 36, 18, 6, 2, 12, 10, 8, 4, 6, 18]
private lemma gBlk147_ok : checkGaps 199403 gBlk147 = true := by decide +kernel

private def gBlk148 : List ℕ := [2, 42, 12, 4, 2, 18, 4, 20, 6, 12, 24, 28, 6, 12, 2, 18, 12, 12, 4, 26, 10, 6, 2, 22, 14, 4, 30, 6, 20, 22, 8, 22, 30, 12, 2, 10, 24, 12, 2, 22, 18, 2, 4, 2, 12, 6, 30, 10, 20, 4, 8, 10, 12, 12, 6, 24, 8, 6, 6, 10, 18, 8, 22, 12, 14, 10, 2, 12, 6, 4, 6, 12, 12, 2, 4, 2, 4, 14, 34, 8, 4, 14, 4, 8, 4, 14, 10, 6, 8, 12, 6, 18, 4, 20, 10, 18, 12, 2, 4, 20, 12, 10, 12, 6, 2, 54, 4, 14, 18, 12, 12, 34, 12, 2, 18, 18, 12, 4, 14, 4, 20, 6]
private lemma gBlk148_ok : checkGaps 200927 gBlk148 = true := by decide +kernel

private def gBlk149 : List ℕ := [6, 10, 6, 32, 30, 10, 12, 26, 10, 20, 18, 10, 14, 22, 8, 6, 10, 2, 22, 6, 12, 14, 24, 12, 4, 14, 4, 2, 4, 20, 22, 18, 6, 18, 18, 18, 2, 10, 18, 14, 10, 2, 16, 18, 6, 8, 6, 12, 12, 6, 6, 16, 12, 6, 60, 24, 32, 10, 24, 2, 4, 8, 6, 6, 16, 30, 14, 16, 2, 6, 4, 2, 16, 2, 10, 2, 10, 18, 2, 4, 6, 24, 2, 10, 2, 18, 10, 2, 70, 18, 14, 6, 10, 12, 26, 10, 14, 12, 4, 2, 4, 6, 44, 48, 6, 4, 2, 16, 18, 2, 12, 22, 14, 12, 4, 24, 12, 2, 10, 26, 6, 16]
private lemma gBlk149_ok : checkGaps 202387 gBlk149 = true := by decide +kernel

private def gBlk150 : List ℕ := [2, 6, 12, 10, 8, 6, 6, 4, 24, 12, 8, 34, 6, 26, 4, 6, 8, 10, 2, 10, 60, 18, 48, 2, 10, 8, 10, 2, 22, 6, 2, 6, 4, 6, 20, 30, 4, 6, 2, 4, 18, 20, 6, 22, 2, 6, 4, 36, 6, 20, 4, 12, 2, 12, 10, 18, 26, 12, 28, 12, 14, 16, 2, 30, 10, 2, 4, 6, 18, 36, 2, 12, 16, 26, 4, 6, 8, 16, 26, 6, 4, 36, 12, 2, 10, 20, 6, 12, 16, 6, 8, 18, 4, 8, 10, 6, 14, 16, 14, 10, 2, 10, 14, 16, 14, 30, 10, 12, 8, 12, 18, 34, 6, 2, 18, 4, 2, 4, 6, 8, 12, 10]
private lemma gBlk150_ok : checkGaps 203969 gBlk150 = true := by decide +kernel

private def gBlk151 : List ℕ := [14, 6, 4, 6, 14, 12, 10, 8, 12, 4, 6, 30, 14, 4, 12, 8, 6, 18, 6, 4, 2, 40, 18, 38, 4, 20, 34, 6, 14, 10, 32, 4, 30, 24, 12, 2, 6, 6, 4, 14, 10, 2, 16, 12, 6, 6, 6, 8, 4, 18, 8, 4, 2, 40, 30, 24, 2, 4, 8, 6, 6, 6, 12, 12, 4, 12, 2, 12, 10, 6, 2, 10, 8, 4, 38, 6, 4, 18, 14, 16, 8, 4, 2, 6, 28, 14, 6, 10, 6, 6, 12, 18, 8, 16, 8, 42, 4, 6, 20, 4, 12, 2, 10, 48, 50, 30, 4, 20, 4, 6, 6, 2, 6, 52, 8, 10, 12, 2, 6, 6, 10, 6]
private lemma gBlk151_ok : checkGaps 205463 gBlk151 = true := by decide +kernel

private def gBlk152 : List ℕ := [12, 2, 40, 20, 4, 12, 8, 4, 20, 12, 6, 34, 8, 6, 12, 30, 18, 4, 6, 2, 28, 12, 2, 16, 12, 18, 6, 8, 6, 22, 2, 10, 2, 24, 4, 6, 24, 8, 24, 10, 14, 6, 6, 10, 2, 10, 6, 12, 2, 6, 4, 2, 18, 6, 4, 12, 6, 20, 4, 26, 10, 14, 10, 8, 10, 2, 6, 30, 10, 2, 22, 20, 6, 28, 2, 12, 10, 12, 14, 22, 8, 46, 8, 10, 6, 6, 14, 4, 2, 24, 4, 2, 6, 28, 12, 8, 10, 6, 26, 12, 10, 8, 10, 2, 6, 42, 18, 6, 4, 6, 8, 22, 8, 16, 2, 4, 8, 18, 10, 14, 4, 30]
private lemma gBlk152_ok : checkGaps 206939 gBlk152 = true := by decide +kernel

private def gBlk153 : List ℕ := [12, 8, 4, 2, 16, 24, 8, 16, 2, 4, 6, 20, 4, 6, 2, 10, 2, 6, 10, 24, 24, 12, 2, 18, 18, 4, 26, 10, 6, 14, 10, 2, 22, 8, 10, 20, 28, 12, 8, 30, 6, 34, 12, 2, 16, 20, 4, 2, 28, 2, 28, 2, 4, 24, 8, 10, 24, 8, 18, 34, 24, 12, 14, 6, 10, 12, 2, 10, 8, 6, 6, 16, 8, 6, 4, 2, 30, 12, 6, 10, 6, 14, 6, 4, 2, 12, 10, 12, 8, 30, 10, 8, 10, 12, 6, 20, 22, 14, 10, 6, 14, 4, 2, 10, 2, 16, 24, 2, 16, 8, 12, 10, 18, 14, 6, 10, 2, 24, 24, 4, 18, 12]
private lemma gBlk153_ok : checkGaps 208367 gBlk153 = true := by decide +kernel

private def gBlk154 : List ℕ := [8, 4, 6, 2, 16, 14, 6, 4, 26, 30, 10, 2, 10, 14, 6, 12, 6, 6, 4, 24, 8, 12, 6, 16, 18, 26, 4, 8, 4, 14, 4, 8, 4, 14, 12, 4, 14, 4, 2, 16, 20, 4, 8, 6, 10, 6, 14, 6, 16, 18, 2, 4, 24, 12, 2, 30, 10, 2, 4, 14, 16, 24, 6, 14, 6, 4, 8, 24, 4, 6, 24, 42, 2, 18, 12, 12, 16, 12, 38, 4, 6, 12, 8, 22, 12, 30, 6, 2, 12, 4, 12, 14, 4, 12, 32, 6, 4, 2, 10, 6, 14, 18, 6, 40, 32, 10, 2, 10, 2, 4, 6, 20, 4, 32, 22, 2, 24, 10, 6, 6, 14, 4]
private lemma gBlk154_ok : checkGaps 209801 gBlk154 = true := by decide +kernel

private def gBlk155 : List ℕ := [2, 10, 2, 10, 6, 24, 12, 8, 6, 16, 6, 14, 6, 10, 20, 4, 30, 24, 6, 8, 16, 12, 24, 6, 2, 6, 36, 16, 12, 2, 10, 14, 22, 20, 4, 14, 4, 2, 18, 10, 2, 18, 12, 4, 14, 6, 30, 4, 8, 12, 10, 6, 42, 8, 6, 4, 2, 10, 2, 36, 4, 2, 10, 6, 20, 10, 18, 32, 10, 18, 24, 18, 18, 6, 8, 10, 20, 6, 16, 20, 4, 2, 18, 12, 4, 38, 12, 4, 56, 16, 14, 28, 8, 4, 14, 10, 6, 8, 6, 12, 22, 6, 50, 4, 12, 6, 8, 6, 34, 6, 18, 18, 2, 6, 6, 18, 76, 14, 10, 26, 10, 6]
private lemma gBlk155_ok : checkGaps 211217 gBlk155 = true := by decide +kernel

private def gBlk156 : List ℕ := [8, 16, 2, 4, 8, 16, 6, 6, 8, 6, 46, 12, 6, 12, 20, 4, 6, 14, 24, 12, 12, 6, 22, 12, 2, 6, 10, 24, 8, 12, 10, 6, 8, 6, 6, 18, 6, 10, 18, 6, 2, 18, 12, 10, 8, 12, 10, 2, 22, 8, 6, 10, 42, 12, 6, 14, 10, 32, 10, 6, 14, 4, 32, 10, 12, 2, 10, 14, 4, 8, 10, 54, 8, 6, 10, 14, 40, 8, 22, 6, 6, 14, 12, 22, 6, 14, 18, 10, 14, 4, 2, 4, 20, 4, 12, 14, 4, 2, 12, 10, 2, 10, 8, 12, 6, 18, 4, 38, 4, 8, 6, 16, 14, 12, 22, 2, 6, 18, 6, 16, 24, 14]
private lemma gBlk156_ok : checkGaps 212843 gBlk156 = true := by decide +kernel

private def gBlk157 : List ℕ := [12, 42, 12, 10, 8, 10, 8, 34, 6, 12, 6, 6, 6, 12, 2, 16, 8, 10, 2, 12, 10, 18, 2, 28, 14, 4, 24, 8, 12, 6, 6, 4, 6, 18, 32, 6, 4, 8, 18, 4, 8, 12, 4, 2, 18, 4, 6, 14, 18, 4, 14, 16, 8, 22, 26, 4, 24, 20, 6, 58, 12, 14, 10, 36, 18, 2, 10, 8, 18, 4, 8, 6, 42, 10, 12, 12, 6, 18, 12, 8, 12, 22, 2, 6, 22, 8, 4, 6, 18, 26, 4, 12, 2, 10, 12, 14, 6, 4, 14, 10, 32, 10, 14, 30, 36, 6, 22, 6, 2, 4, 30, 14, 16, 14, 4, 26, 4, 26, 6, 10, 8, 6]
private lemma gBlk157_ok : checkGaps 214297 gBlk157 = true := by decide +kernel

private def gBlk158 : List ℕ := [6, 30, 6, 10, 12, 6, 12, 14, 6, 22, 2, 40, 14, 24, 10, 20, 12, 4, 6, 6, 8, 6, 16, 8, 16, 6, 32, 6, 16, 26, 4, 26, 28, 2, 10, 18, 24, 2, 6, 18, 4, 20, 10, 20, 30, 12, 16, 14, 28, 2, 16, 2, 6, 30, 10, 24, 6, 2, 4, 8, 18, 24, 16, 12, 12, 8, 6, 4, 18, 2, 6, 4, 12, 26, 12, 10, 8, 18, 22, 2, 10, 6, 2, 28, 20, 6, 18, 10, 2, 24, 6, 24, 12, 12, 30, 6, 4, 36, 6, 6, 30, 2, 6, 12, 4, 6, 12, 12, 18, 36, 2, 4, 6, 14, 4, 2, 12, 10, 2, 4, 2, 18]
private lemma gBlk158_ok : checkGaps 215857 gBlk158 = true := by decide +kernel

private def gBlk159 : List ℕ := [10, 12, 2, 10, 8, 10, 18, 6, 26, 10, 18, 2, 40, 2, 12, 4, 2, 40, 24, 18, 6, 14, 6, 4, 6, 20, 10, 6, 6, 8, 24, 10, 12, 30, 6, 20, 10, 42, 6, 2, 24, 4, 32, 10, 2, 22, 18, 26, 22, 8, 4, 2, 4, 20, 4, 6, 14, 6, 6, 6, 22, 20, 22, 14, 6, 16, 30, 8, 70, 6, 8, 10, 8, 12, 16, 2, 4, 14, 10, 6, 6, 2, 18, 30, 4, 8, 6, 4, 18, 2, 28, 12, 8, 12, 12, 4, 2, 12, 10, 6, 20, 4, 30, 6, 2, 4, 14, 12, 12, 22, 14, 12, 10, 14, 6, 4, 6, 8, 16, 14, 36, 18]
private lemma gBlk159_ok : checkGaps 217387 gBlk159 = true := by decide +kernel

private def gBlk160 : List ℕ := [6, 16, 6, 2, 16, 2, 4, 8, 16, 2, 12, 10, 12, 6, 12, 12, 8, 6, 6, 16, 14, 10, 26, 18, 30, 6, 28, 26, 4, 12, 8, 10, 2, 40, 8, 10, 6, 12, 18, 2, 24, 4, 14, 12, 4, 24, 12, 14, 6, 6, 4, 14, 30, 10, 12, 8, 6, 6, 10, 18, 2, 28, 2, 4, 6, 18, 14, 6, 4, 18, 8, 4, 2, 4, 20, 10, 2, 10, 14, 6, 10, 8, 4, 20, 10, 8, 22, 6, 14, 6, 4, 2, 10, 6, 12, 6, 2, 4, 26, 4, 6, 2, 36, 6, 60, 18, 6, 4, 12, 6, 8, 12, 28, 26, 36, 12, 10, 6, 20, 6, 18, 6]
private lemma gBlk160_ok : checkGaps 218941 gBlk160 = true := by decide +kernel

private def gBlk161 : List ℕ := [4, 8, 4, 18, 8, 4, 8, 10, 26, 22, 2, 40, 2, 16, 8, 6, 10, 6, 14, 6, 10, 24, 50, 4, 6, 8, 6, 12, 10, 12, 26, 10, 14, 12, 6, 4, 14, 4, 30, 18, 2, 12, 4, 2, 10, 8, 4, 2, 4, 12, 12, 2, 6, 34, 48, 26, 12, 10, 2, 6, 6, 4, 6, 8, 58, 12, 2, 24, 4, 2, 6, 10, 8, 6, 6, 12, 10, 20, 22, 8, 6, 10, 66, 6, 2, 10, 2, 34, 6, 8, 10, 6, 12, 8, 12, 28, 2, 10, 18, 14, 6, 16, 18, 2, 30, 4, 2, 12, 6, 30, 6, 4, 2, 4, 6, 8, 10, 26, 24, 10, 6, 14]
private lemma gBlk161_ok : checkGaps 220357 gBlk161 = true := by decide +kernel

private def gBlk162 : List ℕ := [4, 18, 24, 18, 18, 32, 10, 2, 4, 30, 2, 10, 8, 4, 12, 6, 12, 2, 16, 8, 6, 34, 2, 4, 14, 10, 12, 2, 10, 2, 30, 4, 2, 48, 22, 20, 4, 18, 6, 6, 6, 8, 10, 2, 12, 6, 12, 10, 14, 16, 18, 24, 32, 6, 12, 16, 6, 20, 4, 30, 14, 12, 6, 24, 4, 12, 20, 28, 6, 18, 42, 6, 8, 4, 2, 6, 24, 16, 2, 16, 6, 14, 6, 30, 6, 12, 10, 6, 6, 14, 10, 2, 12, 16, 2, 10, 18, 12, 2, 10, 2, 24, 12, 4, 26, 4, 18, 56, 4, 6, 2, 10, 12, 2, 4, 6, 6, 14, 4, 6, 8, 12]
private lemma gBlk162_ok : checkGaps 221827 gBlk162 = true := by decide +kernel

private def gBlk163 : List ℕ := [10, 6, 12, 6, 2, 22, 6, 14, 22, 20, 6, 10, 2, 22, 6, 12, 12, 14, 22, 14, 4, 2, 28, 12, 32, 12, 4, 30, 12, 2, 16, 14, 36, 6, 4, 2, 22, 42, 6, 2, 6, 4, 2, 6, 54, 16, 2, 18, 24, 6, 30, 12, 16, 6, 8, 6, 10, 12, 2, 30, 12, 16, 2, 18, 4, 18, 6, 20, 4, 8, 12, 12, 6, 12, 10, 6, 24, 8, 4, 6, 8, 10, 24, 8, 4, 38, 22, 6, 14, 6, 12, 6, 6, 18, 10, 12, 14, 36, 6, 10, 12, 12, 8, 6, 12, 4, 36, 8, 6, 16, 12, 6, 12, 8, 6, 16, 12, 26, 16, 18, 32, 6]
private lemma gBlk163_ok : checkGaps 223303 gBlk163 = true := by decide +kernel

private def gBlk164 : List ℕ := [12, 10, 6, 12, 2, 10, 8, 18, 4, 18, 8, 16, 30, 14, 24, 6, 10, 2, 10, 20, 10, 14, 10, 6, 8, 4, 2, 4, 50, 4, 2, 4, 14, 16, 6, 24, 2, 10, 8, 34, 2, 4, 2, 4, 18, 2, 10, 44, 4, 26, 4, 18, 14, 6, 4, 6, 14, 4, 2, 40, 12, 2, 18, 10, 2, 6, 10, 8, 34, 12, 6, 8, 24, 12, 16, 2, 16, 2, 10, 2, 28, 12, 8, 10, 20, 12, 18, 30, 12, 10, 2, 6, 12, 16, 6, 6, 12, 6, 6, 14, 36, 24, 12, 4, 20, 6, 4, 8, 28, 14, 6, 10, 2, 16, 14, 10, 26, 16, 24, 6, 24, 20]
private lemma gBlk164_ok : checkGaps 224869 gBlk164 = true := by decide +kernel

private def gBlk165 : List ℕ := [10, 12, 2, 16, 12, 18, 6, 18, 2, 10, 20, 4, 24, 20, 16, 2, 4, 18, 30, 8, 12, 10, 6, 6, 6, 8, 6, 6, 22, 6, 44, 12, 16, 8, 6, 6, 10, 14, 4, 2, 4, 20, 28, 30, 2, 4, 6, 24, 6, 48, 20, 16, 26, 28, 8, 4, 18, 2, 18, 16, 6, 6, 8, 10, 12, 2, 16, 12, 12, 2, 18, 6, 10, 14, 18, 4, 60, 8, 6, 10, 6, 6, 8, 12, 12, 22, 6, 8, 4, 2, 16, 8, 4, 18, 12, 2, 4, 24, 6, 2, 12, 12, 4, 6, 6, 2, 16, 2, 22, 2, 10, 8, 22, 6, 8, 12, 10, 14, 46, 8, 30, 22]
private lemma gBlk165_ok : checkGaps 226357 gBlk165 = true := by decide +kernel

private def gBlk166 : List ℕ := [20, 4, 20, 54, 4, 26, 12, 4, 20, 10, 26, 12, 16, 20, 6, 10, 14, 4, 8, 42, 16, 2, 4, 8, 12, 10, 18, 6, 24, 18, 2, 6, 4, 20, 6, 4, 12, 6, 24, 26, 10, 2, 6, 16, 8, 6, 4, 8, 10, 30, 2, 6, 4, 2, 16, 20, 18, 4, 6, 6, 8, 10, 6, 2, 18, 10, 30, 30, 6, 18, 2, 4, 14, 6, 16, 20, 4, 2, 30, 12, 6, 6, 6, 10, 12, 2, 4, 14, 10, 2, 10, 6, 24, 6, 2, 22, 6, 14, 24, 10, 44, 12, 30, 4, 6, 6, 14, 4, 14, 10, 8, 10, 14, 4, 6, 14, 10, 2, 4, 8, 6, 16]
private lemma gBlk166_ok : checkGaps 227849 gBlk166 = true := by decide +kernel

private def gBlk167 : List ℕ := [26, 12, 22, 8, 22, 20, 6, 4, 6, 14, 10, 26, 10, 18, 12, 8, 12, 10, 18, 2, 4, 8, 22, 6, 2, 10, 12, 14, 4, 6, 2, 42, 12, 6, 4, 8, 6, 10, 12, 12, 2, 6, 4, 6, 2, 6, 4, 18, 14, 6, 18, 4, 6, 2, 48, 6, 34, 2, 10, 12, 2, 16, 2, 22, 14, 30, 12, 4, 14, 4, 8, 12, 6, 10, 6, 14, 6, 6, 40, 14, 10, 8, 6, 6, 6, 18, 16, 8, 10, 12, 6, 2, 16, 12, 2, 12, 4, 12, 14, 4, 2, 4, 38, 18, 4, 14, 4, 8, 22, 6, 32, 12, 10, 2, 4, 30, 14, 36, 6, 10, 20, 10]
private lemma gBlk167_ok : checkGaps 229283 gBlk167 = true := by decide +kernel

private def gBlk168 : List ℕ := [26, 10, 14, 18, 6, 4, 2, 6, 28, 12, 8, 6, 16, 12, 2, 10, 18, 38, 4, 6, 2, 18, 10, 8, 22, 2, 16, 2, 12, 10, 12, 14, 12, 28, 2, 22, 38, 28, 26, 18, 28, 2, 6, 12, 4, 6, 18, 6, 8, 16, 2, 10, 8, 12, 30, 10, 12, 2, 10, 18, 2, 16, 2, 12, 10, 26, 4, 14, 4, 8, 4, 8, 18, 10, 8, 4, 2, 18, 12, 18, 16, 24, 8, 10, 60, 20, 10, 12, 2, 4, 12, 2, 18, 12, 6, 16, 8, 18, 4, 20, 4, 14, 6, 36, 4, 6, 36, 2, 22, 6, 2, 10, 12, 6, 8, 12, 24, 18, 16, 2, 18, 10]
private lemma gBlk168_ok : checkGaps 230693 gBlk168 = true := by decide +kernel

private def gBlk169 : List ℕ := [42, 44, 4, 26, 24, 6, 4, 14, 10, 18, 2, 6, 16, 6, 12, 6, 2, 28, 12, 14, 10, 26, 18, 4, 20, 6, 10, 14, 12, 10, 20, 6, 12, 18, 10, 2, 30, 10, 2, 24, 24, 10, 8, 4, 24, 6, 8, 10, 6, 14, 10, 6, 12, 18, 24, 2, 24, 34, 48, 2, 12, 30, 4, 24, 2, 16, 2, 12, 10, 18, 20, 10, 8, 12, 16, 12, 14, 4, 26, 4, 2, 12, 6, 6, 4, 14, 36, 10, 2, 4, 14, 40, 12, 20, 40, 2, 6, 34, 8, 10, 8, 4, 20, 22, 6, 14, 4, 2, 4, 20, 30, 4, 12, 18, 60, 14, 10, 18, 2, 30, 6, 4]
private lemma gBlk169_ok : checkGaps 232217 gBlk169 = true := by decide +kernel

private def gBlk170 : List ℕ := [2, 16, 2, 28, 14, 10, 14, 22, 14, 24, 16, 6, 14, 18, 10, 8, 10, 12, 6, 14, 6, 4, 2, 4, 6, 8, 6, 22, 20, 12, 10, 6, 6, 24, 2, 4, 8, 10, 2, 18, 22, 48, 26, 4, 2, 4, 6, 26, 12, 16, 2, 10, 2, 6, 24, 16, 2, 10, 14, 16, 24, 6, 14, 10, 30, 8, 6, 6, 10, 6, 20, 12, 10, 8, 4, 6, 2, 22, 14, 4, 12, 6, 24, 14, 10, 14, 16, 12, 2, 6, 10, 2, 10, 14, 4, 2, 4, 30, 8, 6, 12, 22, 8, 12, 6, 42, 12, 6, 4, 18, 12, 20, 10, 2, 30, 16, 18, 2, 28, 12, 20, 28]
private lemma gBlk170_ok : checkGaps 233921 gBlk170 = true := by decide +kernel

private def gBlk171 : List ℕ := [42, 2, 6, 36, 6, 4, 20, 6, 4, 14, 4, 12, 6, 18, 14, 10, 6, 14, 40, 2, 10, 6, 20, 24, 24, 4, 32, 4, 2, 4, 18, 2, 36, 22, 6, 12, 2, 10, 18, 8, 24, 16, 12, 18, 20, 4, 32, 10, 6, 8, 10, 20, 4, 18, 14, 10, 14, 40, 2, 10, 12, 30, 26, 6, 4, 26, 6, 4, 6, 38, 4, 6, 12, 8, 22, 20, 12, 10, 6, 2, 24, 4, 12, 8, 22, 14, 10, 36, 18, 14, 12, 6, 22, 18, 2, 6, 6, 10, 6, 8, 12, 22, 2, 6, 4, 24, 6, 54, 2, 10, 2, 10, 2, 4, 12, 8, 30, 34, 2, 10, 18, 8]
private lemma gBlk171_ok : checkGaps 235397 gBlk171 = true := by decide +kernel

private def gBlk172 : List ℕ := [24, 10, 14, 4, 2, 16, 2, 46, 6, 8, 6, 4, 2, 10, 6, 24, 14, 16, 24, 14, 6, 6, 4, 14, 12, 6, 12, 12, 18, 12, 6, 22, 8, 58, 20, 22, 38, 16, 8, 10, 26, 12, 12, 42, 10, 6, 2, 10, 6, 26, 4, 12, 14, 4, 14, 10, 30, 30, 6, 2, 18, 6, 18, 10, 18, 30, 8, 4, 2, 4, 20, 4, 8, 10, 12, 6, 2, 40, 2, 12, 6, 4, 6, 32, 10, 6, 2, 4, 8, 10, 20, 6, 6, 10, 6, 8, 10, 14, 6, 24, 16, 6, 8, 10, 8, 22, 2, 6, 4, 24, 20, 6, 16, 12, 12, 8, 6, 4, 18, 20, 10, 2]
private lemma gBlk172_ok : checkGaps 237019 gBlk172 = true := by decide +kernel

private def gBlk173 : List ℕ := [16, 26, 18, 36, 12, 10, 8, 16, 8, 10, 12, 6, 14, 4, 2, 18, 12, 22, 8, 12, 28, 8, 4, 12, 6, 18, 2, 4, 14, 22, 2, 18, 4, 6, 18, 24, 26, 6, 4, 26, 16, 12, 6, 32, 18, 10, 20, 4, 8, 22, 30, 2, 4, 6, 8, 12, 10, 14, 10, 32, 4, 14, 10, 26, 4, 2, 28, 6, 6, 2, 10, 20, 28, 20, 12, 6, 4, 8, 4, 14, 10, 12, 8, 10, 14, 12, 10, 8, 30, 18, 10, 12, 2, 18, 6, 16, 26, 4, 20, 4, 24, 12, 6, 2, 6, 16, 6, 14, 36, 4, 14, 10, 6, 14, 22, 8, 4, 6, 24, 2, 4, 2]
private lemma gBlk173_ok : checkGaps 238531 gBlk173 = true := by decide +kernel

private def gBlk174 : List ℕ := [10, 14, 16, 12, 8, 4, 18, 8, 12, 18, 4, 24, 6, 6, 48, 2, 4, 8, 12, 4, 32, 22, 6, 2, 4, 18, 8, 42, 12, 4, 36, 6, 12, 12, 6, 8, 34, 20, 16, 2, 10, 8, 16, 8, 10, 18, 18, 24, 6, 12, 8, 6, 6, 4, 20, 6, 28, 14, 18, 12, 12, 6, 10, 12, 2, 10, 6, 14, 30, 10, 6, 8, 30, 16, 14, 10, 12, 2, 10, 6, 2, 10, 14, 24, 10, 14, 28, 8, 6, 24, 22, 20, 4, 6, 2, 10, 20, 12, 10, 8, 6, 6, 4, 6, 18, 2, 28, 2, 28, 8, 12, 12, 10, 6, 20, 22, 2, 4, 20, 6, 16, 2]
private lemma gBlk174_ok : checkGaps 240049 gBlk174 = true := by decide +kernel

private def gBlk175 : List ℕ := [6, 22, 8, 4, 2, 36, 4, 8, 12, 4, 12, 8, 4, 20, 16, 12, 32, 10, 2, 10, 14, 4, 6, 6, 24, 14, 6, 6, 4, 6, 20, 4, 12, 2, 10, 8, 12, 12, 10, 6, 2, 12, 16, 48, 2, 10, 14, 10, 8, 18, 10, 18, 14, 10, 2, 24, 4, 26, 16, 14, 4, 12, 6, 30, 20, 28, 14, 6, 16, 6, 14, 6, 22, 6, 2, 4, 14, 12, 4, 8, 18, 10, 2, 12, 18, 40, 12, 14, 4, 8, 4, 6, 8, 12, 18, 4, 8, 24, 16, 2, 16, 26, 6, 10, 8, 10, 6, 6, 44, 4, 6, 14, 24, 12, 4, 44, 18, 10, 12, 20, 42, 4]
private lemma gBlk175_ok : checkGaps 241561 gBlk175 = true := by decide +kernel

private def gBlk176 : List ℕ := [14, 10, 8, 10, 2, 16, 12, 8, 4, 6, 30, 6, 6, 18, 6, 6, 20, 4, 38, 10, 32, 24, 24, 10, 2, 18, 10, 2, 4, 24, 8, 4, 6, 8, 30, 4, 6, 6, 6, 14, 24, 6, 4, 2, 24, 10, 8, 12, 4, 24, 2, 28, 2, 4, 2, 60, 12, 6, 12, 10, 20, 10, 12, 6, 6, 8, 18, 22, 6, 14, 22, 20, 16, 14, 6, 12, 12, 10, 44, 4, 18, 12, 8, 12, 6, 10, 2, 18, 22, 18, 2, 24, 4, 6, 8, 30, 6, 4, 2, 10, 20, 6, 12, 6, 10, 12, 2, 12, 6, 4, 8, 12, 6, 22, 6, 6, 8, 10, 12, 14, 22, 18]
private lemma gBlk176_ok : checkGaps 243077 gBlk176 = true := by decide +kernel

private def gBlk177 : List ℕ := [6, 8, 6, 16, 6, 8, 6, 16, 14, 4, 2, 28, 2, 18, 4, 12, 8, 10, 12, 14, 6, 6, 22, 6, 26, 24, 4, 2, 16, 2, 12, 4, 12, 8, 4, 38, 4, 14, 40, 26, 6, 4, 6, 32, 12, 4, 20, 22, 2, 18, 22, 2, 4, 6, 26, 42, 6, 4, 8, 10, 12, 8, 18, 4, 18, 44, 6, 18, 4, 6, 2, 18, 34, 2, 4, 24, 12, 6, 2, 6, 6, 28, 2, 24, 4, 2, 28, 6, 2, 10, 14, 18, 10, 2, 28, 8, 4, 18, 6, 6, 6, 12, 12, 6, 32, 28, 2, 12, 18, 16, 2, 10, 2, 30, 22, 14, 4, 2, 6, 22, 6, 32]
private lemma gBlk177_ok : checkGaps 244547 gBlk177 = true := by decide +kernel

private def gBlk178 : List ℕ := [24, 24, 22, 2, 10, 2, 18, 16, 6, 14, 6, 10, 6, 8, 6, 18, 6, 4, 20, 6, 12, 28, 2, 10, 14, 6, 12, 10, 20, 12, 36, 30, 4, 24, 12, 2, 12, 4, 12, 18, 12, 8, 22, 8, 4, 2, 24, 4, 2, 18, 22, 6, 18, 2, 4, 18, 8, 30, 4, 8, 6, 6, 10, 6, 2, 6, 16, 6, 50, 10, 8, 6, 6, 4, 6, 2, 6, 4, 6, 24, 8, 22, 6, 24, 36, 2, 4, 14, 12, 42, 42, 10, 8, 22, 6, 12, 8, 10, 20, 22, 8, 28, 2, 4, 20, 6, 12, 10, 2, 16, 12, 12, 6, 12, 12, 38, 18, 10, 2, 16, 6, 26]
private lemma gBlk178_ok : checkGaps 246049 gBlk178 = true := by decide +kernel

private def gBlk179 : List ℕ := [12, 10, 2, 4, 2, 4, 20, 16, 2, 40, 2, 4, 14, 6, 12, 10, 20, 10, 2, 10, 18, 12, 2, 16, 18, 6, 20, 6, 10, 12, 12, 26, 4, 14, 34, 2, 4, 2, 22, 12, 8, 10, 6, 6, 8, 6, 12, 10, 18, 2, 18, 4, 20, 6, 10, 2, 10, 12, 2, 28, 12, 14, 10, 24, 2, 6, 10, 8, 6, 28, 6, 14, 18, 12, 6, 24, 10, 6, 14, 12, 4, 6, 26, 24, 4, 6, 26, 10, 8, 6, 4, 12, 12, 6, 12, 2, 16, 26, 18, 6, 12, 4, 14, 12, 4, 26, 4, 6, 8, 16, 8, 6, 12, 12, 10, 6, 2, 10, 8, 4, 2, 10]
private lemma gBlk179_ok : checkGaps 247579 gBlk179 = true := by decide +kernel

private def gBlk180 : List ℕ := [6, 62, 10, 6, 30, 20, 22, 20, 10, 8, 6, 4, 20, 4, 2, 10, 38, 6, 12, 12, 6, 12, 4, 20, 4, 30, 24, 6, 12, 12, 26, 10, 6, 14, 22, 2, 6, 6, 4, 2, 10, 14, 34, 2, 4, 14, 4, 12, 6, 2, 22, 20, 6, 4, 14, 40, 12, 12, 6, 26, 18, 6, 10, 12, 14, 16, 18, 14, 16, 6, 20, 4, 2, 4, 8, 10, 30, 12, 20, 4, 20, 4, 2, 16, 18, 6, 14, 4, 6, 6, 6, 2, 6, 16, 18, 18, 14, 24, 6, 16, 30, 54, 6, 8, 12, 22, 6, 36, 18, 42, 6, 14, 10, 8, 10, 38, 10, 2, 42, 40, 36, 24]
private lemma gBlk180_ok : checkGaps 248903 gBlk180 = true := by decide +kernel

private def gBlk181 : List ℕ := [30, 8, 6, 6, 10, 6, 12, 6, 12, 2, 10, 2, 24, 10, 6, 6, 8, 6, 16, 8, 4, 12, 14, 4, 18, 30, 30, 2, 12, 4, 2, 10, 14, 10, 30, 18, 6, 2, 4, 8, 10, 6, 12, 18, 26, 6, 10, 12, 6, 2, 12, 6, 4, 2, 16, 2, 10, 2, 24, 4, 2, 24, 4, 6, 26, 24, 6, 6, 28, 6, 24, 12, 2, 6, 6, 24, 6, 4, 6, 8, 10, 12, 6, 8, 6, 6, 4, 18, 6, 42, 2, 10, 2, 16, 14, 10, 14, 24, 6, 30, 24, 28, 2, 18, 22, 2, 10, 14, 4, 18, 8, 6, 4, 6, 14, 22, 2, 6, 22, 2, 12, 18]
private lemma gBlk181_ok : checkGaps 250643 gBlk181 = true := by decide +kernel

private def gBlk182 : List ℕ := [12, 4, 12, 8, 42, 22, 38, 4, 8, 6, 6, 6, 4, 8, 12, 16, 14, 10, 20, 24, 6, 6, 4, 20, 6, 4, 18, 18, 24, 8, 10, 8, 10, 12, 12, 6, 8, 6, 18, 28, 24, 8, 18, 24, 6, 18, 4, 6, 24, 26, 24, 18, 4, 14, 4, 6, 24, 6, 12, 38, 6, 4, 2, 40, 8, 4, 6, 6, 6, 12, 2, 6, 18, 12, 22, 8, 4, 20, 10, 36, 14, 18, 22, 6, 24, 20, 4, 2, 70, 14, 4, 26, 34, 14, 22, 6, 12, 6, 2, 12, 6, 30, 6, 4, 6, 6, 8, 22, 12, 12, 8, 6, 24, 6, 6, 10, 14, 6, 28, 6, 2, 4]
private lemma gBlk182_ok : checkGaps 252001 gBlk182 = true := by decide +kernel

private def gBlk183 : List ℕ := [20, 4, 2, 12, 10, 18, 2, 22, 14, 16, 8, 10, 12, 6, 8, 10, 2, 12, 10, 8, 4, 30, 14, 4, 8, 22, 6, 2, 10, 18, 12, 2, 18, 18, 6, 6, 4, 18, 6, 12, 2, 6, 6, 18, 12, 36, 22, 6, 14, 18, 18, 10, 2, 4, 36, 8, 22, 2, 10, 8, 30, 40, 8, 6, 6, 18, 6, 24, 10, 14, 28, 2, 28, 18, 20, 36, 30, 4, 20, 12, 4, 36, 14, 16, 2, 10, 6, 6, 20, 4, 6, 8, 12, 24, 4, 2, 24, 12, 4, 6, 8, 12, 12, 16, 2, 12, 18, 4, 8, 6, 10, 6, 14, 12, 4, 20, 6, 4, 18, 6, 6, 14]
private lemma gBlk183_ok : checkGaps 253613 gBlk183 = true := by decide +kernel

private def gBlk184 : List ℕ := [10, 14, 6, 6, 4, 12, 24, 6, 2, 10, 2, 4, 12, 8, 22, 8, 4, 2, 6, 54, 16, 20, 12, 10, 12, 30, 6, 24, 14, 10, 2, 4, 14, 12, 4, 8, 6, 6, 28, 20, 16, 2, 24, 4, 20, 4, 8, 4, 6, 8, 12, 30, 4, 20, 10, 14, 6, 4, 36, 36, 2, 6, 4, 8, 10, 8, 10, 20, 10, 2, 4, 24, 14, 10, 2, 4, 12, 30, 2, 10, 2, 16, 8, 22, 14, 24, 4, 8, 4, 14, 16, 6, 12, 6, 2, 10, 12, 8, 60, 22, 6, 6, 24, 12, 14, 6, 22, 2, 30, 18, 28, 2, 12, 6, 4, 6, 18, 24, 20, 6, 10, 2]
private lemma gBlk184_ok : checkGaps 255097 gBlk184 = true := by decide +kernel

private def gBlk185 : List ℕ := [10, 14, 6, 30, 4, 8, 10, 26, 12, 22, 2, 34, 14, 28, 2, 12, 18, 42, 4, 12, 12, 2, 28, 8, 18, 10, 14, 22, 14, 36, 16, 8, 16, 6, 8, 16, 18, 20, 10, 6, 12, 30, 2, 18, 10, 14, 10, 8, 6, 6, 4, 14, 10, 18, 12, 2, 18, 10, 18, 2, 6, 30, 6, 4, 12, 14, 16, 8, 4, 2, 16, 20, 22, 30, 20, 16, 12, 18, 14, 16, 2, 18, 4, 2, 4, 14, 52, 8, 6, 40, 20, 4, 2, 4, 2, 10, 14, 10, 18, 26, 6, 28, 6, 2, 4, 26, 4, 8, 30, 6, 34, 6, 2, 4, 6, 8, 4, 12, 14, 4, 12, 24]
private lemma gBlk185_ok : checkGaps 256579 gBlk185 = true := by decide +kernel

private def gBlk186 : List ℕ := [14, 22, 8, 12, 24, 6, 16, 18, 2, 10, 2, 6, 16, 20, 16, 14, 4, 6, 8, 16, 6, 6, 20, 18, 4, 8, 22, 6, 12, 12, 12, 6, 12, 26, 4, 2, 4, 6, 8, 6, 22, 14, 4, 14, 6, 6, 4, 14, 12, 4, 6, 20, 16, 8, 16, 6, 18, 20, 24, 16, 30, 2, 30, 10, 8, 4, 6, 6, 8, 10, 8, 10, 14, 66, 22, 2, 28, 6, 2, 4, 6, 8, 6, 18, 10, 2, 6, 10, 42, 6, 32, 12, 18, 40, 2, 6, 10, 14, 10, 8, 22, 2, 6, 40, 8, 10, 14, 6, 10, 30, 6, 20, 16, 2, 6, 4, 8, 4, 14, 10, 14, 10]
private lemma gBlk186_ok : checkGaps 258197 gBlk186 = true := by decide +kernel

private def gBlk187 : List ℕ := [6, 20, 6, 10, 18, 20, 10, 2, 18, 12, 10, 6, 8, 4, 26, 40, 26, 4, 6, 6, 18, 24, 2, 10, 6, 2, 6, 6, 24, 34, 8, 22, 26, 34, 8, 10, 2, 10, 6, 2, 4, 18, 32, 6, 48, 12, 10, 24, 24, 12, 12, 2, 4, 2, 22, 12, 8, 6, 16, 6, 38, 12, 4, 6, 2, 18, 4, 8, 6, 22, 20, 18, 4, 20, 6, 36, 4, 6, 24, 6, 8, 12, 18, 16, 2, 40, 8, 4, 2, 10, 6, 14, 28, 20, 10, 8, 10, 14, 4, 12, 12, 2, 4, 14, 12, 16, 2, 10, 6, 12, 12, 26, 40, 2, 54, 6, 12, 10, 20, 10, 20, 22]
private lemma gBlk187_ok : checkGaps 259691 gBlk187 = true := by decide +kernel

private def gBlk188 : List ℕ := [6, 8, 10, 6, 26, 10, 18, 20, 4, 2, 6, 12, 12, 4, 42, 14, 6, 28, 6, 14, 4, 6, 6, 8, 18, 12, 6, 4, 2, 30, 24, 10, 6, 8, 18, 18, 4, 12, 14, 4, 8, 24, 24, 34, 6, 30, 42, 12, 2, 4, 6, 24, 20, 22, 2, 18, 10, 24, 6, 2, 10, 6, 6, 6, 8, 4, 2, 34, 6, 24, 14, 6, 16, 8, 10, 32, 10, 8, 10, 6, 12, 2, 18, 18, 4, 8, 12, 22, 26, 10, 20, 12, 10, 2, 6, 22, 2, 10, 14, 16, 14, 24, 6, 16, 6, 2, 6, 24, 12, 4, 12, 14, 10, 6, 2, 6, 34, 2, 24, 12, 34, 24]
private lemma gBlk188_ok : checkGaps 261323 gBlk188 = true := by decide +kernel

private def gBlk189 : List ℕ := [6, 14, 4, 8, 28, 12, 8, 24, 28, 14, 24, 16, 8, 6, 6, 6, 12, 10, 8, 10, 38, 4, 12, 8, 10, 8, 4, 14, 12, 18, 10, 2, 4, 14, 6, 10, 20, 46, 14, 4, 12, 2, 10, 12, 6, 8, 6, 46, 2, 12, 10, 6, 2, 12, 4, 24, 6, 6, 18, 6, 12, 2, 10, 26, 4, 6, 20, 46, 6, 8, 22, 2, 42, 16, 2, 6, 16, 6, 14, 4, 2, 12, 18, 10, 2, 16, 6, 8, 10, 2, 4, 26, 24, 6, 16, 2, 22, 6, 12, 12, 8, 10, 12, 14, 6, 4, 2, 28, 2, 10, 32, 10, 42, 6, 14, 6, 12, 22, 8, 12, 6, 4]
private lemma gBlk189_ok : checkGaps 262877 gBlk189 = true := by decide +kernel

private def gBlk190 : List ℕ := [6, 12, 20, 12, 34, 6, 20, 24, 40, 2, 24, 6, 18, 4, 18, 2, 18, 12, 6, 6, 16, 38, 34, 8, 4, 6, 8, 6, 6, 10, 8, 4, 2, 18, 16, 2, 10, 32, 10, 8, 4, 6, 20, 12, 18, 10, 2, 16, 14, 6, 6, 4, 14, 16, 42, 12, 2, 24, 6, 6, 12, 10, 6, 6, 6, 24, 14, 24, 10, 6, 2, 12, 10, 2, 4, 36, 20, 4, 2, 42, 18, 4, 14, 6, 4, 24, 8, 12, 12, 10, 18, 2, 28, 2, 4, 14, 6, 4, 8, 28, 6, 6, 2, 82, 6, 2, 6, 12, 10, 8, 10, 24, 6, 20, 6, 6, 12, 10, 6, 14, 10, 2]
private lemma gBlk190_ok : checkGaps 264353 gBlk190 = true := by decide +kernel

private def gBlk191 : List ℕ := [10, 8, 30, 36, 4, 26, 16, 6, 14, 4, 2, 18, 4, 2, 6, 22, 2, 6, 4, 6, 12, 6, 12, 8, 16, 6, 18, 6, 38, 18, 22, 8, 12, 10, 2, 4, 36, 18, 2, 6, 10, 12, 20, 10, 6, 30, 2, 28, 2, 10, 2, 30, 28, 38, 12, 4, 30, 8, 6, 16, 8, 6, 4, 2, 4, 2, 12, 10, 8, 40, 8, 30, 4, 20, 16, 2, 24, 4, 24, 6, 2, 10, 12, 6, 6, 14, 6, 4, 14, 6, 6, 10, 6, 18, 20, 12, 48, 34, 2, 6, 4, 24, 20, 6, 6, 4, 14, 10, 2, 4, 26, 12, 6, 22, 2, 6, 10, 24, 12, 20, 16, 2]
private lemma gBlk191_ok : checkGaps 265873 gBlk191 = true := by decide +kernel

private def gBlk192 : List ℕ := [10, 2, 10, 6, 12, 2, 6, 12, 18, 10, 2, 12, 4, 14, 6, 4, 2, 18, 10, 6, 12, 12, 6, 6, 8, 10, 2, 16, 8, 6, 4, 2, 12, 6, 4, 6, 2, 34, 6, 2, 6, 10, 2, 10, 14, 18, 10, 6, 6, 8, 18, 4, 24, 6, 14, 10, 6, 6, 2, 6, 6, 16, 12, 18, 2, 42, 10, 30, 6, 14, 6, 22, 32, 10, 20, 18, 18, 10, 8, 4, 26, 16, 14, 4, 12, 8, 6, 46, 60, 36, 20, 28, 6, 8, 6, 10, 2, 10, 2, 6, 10, 26, 34, 6, 24, 6, 18, 32, 28, 8, 4, 14, 10, 2, 12, 6, 4, 2, 6, 22, 2, 4]
private lemma gBlk192_ok : checkGaps 267391 gBlk192 = true := by decide +kernel

private def gBlk193 : List ℕ := [2, 4, 18, 2, 18, 22, 14, 12, 4, 8, 6, 10, 32, 4, 6, 14, 4, 2, 24, 6, 10, 2, 16, 6, 6, 20, 28, 14, 10, 26, 10, 2, 4, 6, 12, 8, 10, 2, 10, 6, 14, 6, 24, 36, 10, 6, 8, 10, 26, 6, 4, 2, 4, 20, 6, 10, 2, 10, 20, 12, 40, 6, 8, 12, 4, 18, 12, 6, 18, 20, 6, 18, 10, 12, 20, 18, 12, 6, 4, 18, 8, 12, 18, 4, 8, 60, 28, 8, 4, 6, 26, 16, 8, 6, 28, 6, 14, 28, 2, 6, 22, 12, 2, 24, 24, 10, 2, 10, 14, 6, 4, 24, 18, 8, 6, 6, 10, 2, 28, 2, 16, 12]
private lemma gBlk193_ok : checkGaps 268817 gBlk193 = true := by decide +kernel

private def gBlk194 : List ℕ := [8, 4, 12, 6, 8, 6, 28, 8, 28, 14, 16, 6, 8, 10, 2, 30, 16, 18, 12, 8, 4, 2, 10, 14, 6, 4, 6, 8, 18, 12, 22, 6, 8, 12, 10, 12, 8, 10, 18, 12, 12, 2, 28, 6, 2, 22, 12, 8, 18, 40, 14, 10, 8, 6, 16, 8, 6, 6, 30, 10, 8, 6, 16, 14, 10, 12, 18, 12, 18, 2, 34, 6, 8, 4, 30, 6, 14, 10, 12, 8, 12, 4, 2, 10, 44, 18, 6, 6, 4, 26, 16, 20, 22, 12, 8, 12, 6, 10, 2, 16, 32, 4, 18, 2, 24, 6, 16, 18, 2, 12, 6, 36, 10, 20, 6, 24, 16, 2, 16, 20, 4, 18]
private lemma gBlk194_ok : checkGaps 270299 gBlk194 = true := by decide +kernel

private def gBlk195 : List ℕ := [12, 8, 4, 8, 6, 12, 18, 6, 16, 8, 12, 28, 2, 12, 22, 6, 2, 18, 10, 14, 6, 34, 38, 10, 30, 8, 4, 6, 2, 10, 2, 24, 4, 18, 8, 6, 4, 2, 18, 12, 18, 12, 4, 8, 6, 4, 2, 6, 10, 12, 2, 16, 8, 4, 6, 6, 26, 4, 24, 30, 26, 4, 2, 10, 14, 4, 14, 22, 18, 30, 8, 24, 10, 24, 2, 18, 22, 2, 10, 6, 30, 2, 4, 50, 16, 8, 16, 8, 6, 10, 6, 26, 12, 10, 2, 6, 10, 2, 28, 14, 4, 12, 2, 6, 6, 10, 24, 6, 14, 4, 18, 8, 24, 6, 6, 40, 20, 16, 2, 10, 2, 6]
private lemma gBlk195_ok : checkGaps 271829 gBlk195 = true := by decide +kernel

private def gBlk196 : List ℕ := [22, 2, 10, 26, 10, 8, 66, 24, 16, 30, 14, 4, 6, 24, 18, 32, 12, 4, 12, 12, 2, 10, 44, 12, 10, 8, 12, 34, 14, 10, 6, 18, 6, 30, 24, 18, 2, 12, 6, 10, 12, 2, 24, 4, 8, 18, 10, 12, 14, 28, 8, 12, 12, 10, 14, 4, 2, 16, 8, 16, 8, 6, 10, 12, 2, 12, 10, 14, 6, 16, 12, 6, 6, 18, 32, 16, 8, 4, 42, 20, 18, 10, 2, 4, 14, 18, 28, 12, 50, 4, 8, 18, 18, 34, 6, 12, 14, 4, 12, 2, 12, 16, 12, 26, 6, 4, 24, 6, 12, 2, 6, 6, 4, 6, 8, 6, 4, 18, 20, 22, 12, 8]
private lemma gBlk196_ok : checkGaps 273289 gBlk196 = true := by decide +kernel

private def gBlk197 : List ℕ := [6, 4, 12, 20, 10, 24, 12, 8, 6, 6, 24, 4, 42, 2, 16, 6, 6, 2, 6, 16, 18, 6, 20, 24, 12, 6, 30, 10, 12, 2, 16, 18, 14, 18, 4, 6, 20, 4, 24, 2, 4, 6, 2, 28, 2, 12, 18, 10, 12, 6, 24, 6, 2, 10, 2, 6, 24, 18, 10, 6, 12, 8, 22, 12, 8, 10, 12, 26, 6, 10, 30, 14, 10, 44, 16, 14, 6, 4, 2, 6, 10, 2, 22, 6, 12, 6, 12, 8, 4, 8, 18, 4, 2, 4, 2, 30, 4, 8, 22, 24, 14, 22, 8, 6, 4, 18, 20, 10, 8, 4, 6, 20, 16, 26, 4, 14, 6, 4, 12, 12, 2, 16]
private lemma gBlk197_ok : checkGaps 274951 gBlk197 = true := by decide +kernel

private def gBlk198 : List ℕ := [12, 38, 4, 6, 12, 6, 20, 12, 4, 14, 10, 26, 4, 24, 6, 2, 4, 6, 24, 6, 8, 34, 2, 34, 14, 18, 24, 4, 12, 2, 36, 4, 2, 4, 6, 6, 8, 22, 14, 18, 6, 10, 2, 10, 20, 4, 8, 16, 26, 4, 14, 30, 12, 10, 14, 10, 2, 58, 6, 6, 8, 6, 30, 4, 6, 8, 16, 12, 2, 12, 6, 18, 4, 8, 22, 32, 10, 38, 10, 6, 2, 54, 10, 6, 14, 18, 16, 2, 18, 10, 2, 18, 4, 2, 34, 2, 4, 14, 6, 24, 4, 12, 38, 6, 4, 6, 30, 2, 4, 20, 16, 18, 12, 24, 6, 2, 6, 6, 16, 42, 32, 6]
private lemma gBlk198_ok : checkGaps 276389 gBlk198 = true := by decide +kernel

private def gBlk199 : List ℕ := [18, 12, 12, 10, 12, 8, 16, 24, 8, 4, 20, 4, 2, 28, 14, 16, 2, 10, 8, 6, 4, 24, 8, 10, 42, 8, 18, 6, 10, 24, 6, 20, 24, 22, 20, 10, 2, 6, 4, 2, 40, 6, 8, 4, 2, 18, 10, 18, 2, 6, 6, 4, 12, 12, 20, 16, 2, 12, 16, 24, 2, 10, 14, 34, 6, 2, 4, 6, 8, 16, 6, 18, 12, 2, 10, 12, 6, 2, 6, 30, 34, 20, 6, 16, 6, 18, 26, 36, 10, 2, 6, 4, 6, 6, 30, 6, 8, 16, 8, 10, 48, 42, 6, 12, 8, 16, 44, 10, 6, 8, 10, 12, 8, 28, 2, 30, 12, 18, 10, 2, 4, 14]
private lemma gBlk199_ok : checkGaps 277999 gBlk199 = true := by decide +kernel

private def gBlk200 : List ℕ := [6, 6, 10, 14, 6, 6, 18, 4, 8, 10, 20, 10, 18, 2, 22, 20, 10, 6, 12, 38, 6, 24, 10, 6, 20, 30, 6, 22, 8, 18, 10, 14, 10, 8, 4, 18, 6, 24, 8, 28, 2, 4, 18, 8, 10, 44, 4, 12, 8, 12, 4, 6, 14, 6, 4, 24, 20, 6, 18, 6, 10, 2, 12, 22, 36, 2, 40, 12, 24, 12, 8, 6, 24, 4, 6, 2, 12, 22, 6, 2, 6, 6, 4, 6, 14, 12, 34, 8, 16, 2, 4, 8, 6, 12, 22, 8, 10, 2, 40, 6, 20, 6, 16, 12, 8, 4, 14, 12, 4, 8, 6, 6, 6, 10, 8, 6, 4, 12, 18, 26, 10, 20]
private lemma gBlk200_ok : checkGaps 279571 gBlk200 = true := by decide +kernel

private def gBlk201 : List ℕ := [10, 6, 12, 36, 14, 22, 6, 8, 22, 2, 16, 20, 6, 10, 6, 2, 22, 6, 12, 6, 20, 4, 6, 12, 14, 4, 6, 18, 38, 4, 6, 2, 78, 18, 4, 8, 10, 2, 6, 6, 16, 2, 28, 12, 2, 4, 14, 6, 4, 2, 10, 6, 14, 34, 2, 18, 10, 14, 6, 10, 6, 8, 6, 6, 4, 26, 4, 2, 10, 8, 10, 20, 6, 28, 2, 4, 6, 14, 12, 12, 18, 4, 8, 10, 8, 34, 6, 12, 18, 2, 6, 4, 2, 24, 16, 14, 10, 54, 8, 10, 2, 12, 28, 6, 12, 8, 4, 2, 36, 28, 6, 6, 2, 16, 2, 4, 14, 12, 22, 20, 6, 6]
private lemma gBlk201_ok : checkGaps 281053 gBlk201 = true := by decide +kernel

private def gBlk202 : List ℕ := [66, 4, 8, 6, 12, 10, 18, 44, 10, 6, 2, 4, 8, 6, 6, 4, 6, 54, 2, 4, 24, 12, 18, 6, 14, 4, 18, 12, 8, 18, 4, 2, 4, 42, 14, 4, 14, 10, 6, 2, 18, 24, 28, 14, 4, 2, 12, 6, 4, 12, 6, 20, 4, 18, 2, 10, 14, 4, 56, 10, 12, 14, 66, 28, 6, 8, 36, 16, 24, 2, 12, 10, 8, 22, 12, 18, 2, 6, 4, 18, 6, 2, 22, 6, 2, 30, 18, 10, 24, 20, 22, 6, 2, 22, 6, 8, 6, 4, 14, 6, 22, 2, 12, 36, 28, 12, 8, 4, 18, 24, 20, 18, 10, 6, 2, 24, 10, 18, 6, 12, 2, 18]
private lemma gBlk202_ok : checkGaps 282493 gBlk202 = true := by decide +kernel

private def gBlk203 : List ℕ := [4, 6, 2, 12, 18, 10, 26, 4, 2, 4, 6, 18, 6, 2, 24, 18, 30, 16, 12, 8, 10, 20, 6, 10, 6, 18, 20, 10, 6, 6, 18, 2, 12, 6, 12, 12, 10, 12, 14, 4, 2, 30, 10, 18, 6, 2, 22, 8, 12, 6, 16, 6, 2, 6, 4, 2, 4, 2, 10, 18, 6, 20, 4, 6, 6, 12, 2, 6, 18, 24, 16, 2, 18, 10, 30, 12, 20, 18, 16, 8, 18, 22, 8, 12, 10, 12, 6, 2, 18, 12, 10, 18, 12, 8, 22, 6, 24, 30, 2, 4, 2, 12, 16, 26, 34, 44, 12, 18, 6, 6, 6, 4, 24, 20, 4, 12, 6, 14, 4, 2, 10, 30]
private lemma gBlk203_ok : checkGaps 284149 gBlk203 = true := by decide +kernel

private def gBlk204 : List ℕ := [12, 2, 16, 2, 10, 2, 18, 6, 6, 24, 10, 2, 12, 10, 18, 8, 6, 4, 6, 8, 42, 4, 12, 2, 30, 66, 12, 4, 24, 2, 4, 14, 4, 8, 10, 24, 6, 12, 2, 10, 30, 26, 34, 8, 28, 44, 6, 40, 12, 32, 34, 2, 12, 12, 4, 14, 10, 6, 26, 4, 2, 10, 8, 6, 4, 6, 6, 14, 6, 22, 2, 4, 6, 36, 2, 18, 4, 6, 14, 18, 22, 14, 10, 6, 8, 10, 12, 18, 2, 10, 8, 6, 12, 12, 12, 18, 28, 14, 54, 46, 8, 6, 12, 4, 44, 10, 2, 28, 6, 6, 8, 10, 20, 4, 8, 10, 8, 6, 6, 12, 28, 14]
private lemma gBlk204_ok : checkGaps 285599 gBlk204 = true := by decide +kernel

private def gBlk205 : List ℕ := [4, 2, 12, 6, 12, 10, 2, 10, 6, 24, 6, 6, 8, 6, 36, 4, 6, 44, 12, 42, 10, 2, 34, 12, 8, 22, 18, 14, 18, 40, 2, 10, 8, 12, 30, 16, 36, 6, 12, 12, 8, 28, 2, 6, 6, 4, 6, 14, 34, 12, 6, 38, 30, 16, 26, 4, 8, 16, 12, 20, 28, 42, 2, 10, 8, 4, 6, 18, 14, 6, 10, 26, 10, 14, 6, 4, 32, 10, 2, 22, 6, 14, 10, 14, 6, 28, 6, 14, 12, 6, 28, 2, 10, 12, 8, 12, 6, 6, 64, 2, 4, 8, 18, 4, 6, 8, 34, 2, 18, 16, 6, 30, 14, 6, 10, 6, 12, 2, 24, 30, 6, 16]
private lemma gBlk205_ok : checkGaps 287233 gBlk205 = true := by decide +kernel

private def gBlk206 : List ℕ := [2, 16, 26, 6, 10, 2, 6, 4, 18, 2, 10, 2, 6, 10, 14, 4, 32, 4, 6, 2, 16, 2, 10, 2, 10, 18, 2, 10, 8, 4, 20, 28, 2, 6, 4, 20, 10, 8, 6, 12, 10, 24, 6, 12, 8, 12, 16, 20, 6, 16, 14, 10, 6, 8, 12, 22, 32, 16, 14, 4, 12, 14, 4, 30, 6, 14, 12, 48, 4, 6, 6, 8, 18, 4, 8, 18, 48, 4, 2, 4, 6, 6, 12, 18, 8, 40, 14, 6, 10, 6, 14, 12, 12, 10, 2, 4, 6, 6, 2, 6, 10, 26, 24, 6, 6, 18, 4, 20, 22, 6, 12, 8, 10, 14, 10, 6, 68, 10, 20, 4, 8, 10]
private lemma gBlk206_ok : checkGaps 288929 gBlk206 = true := by decide +kernel

private def gBlk207 : List ℕ := [14, 10, 6, 20, 10, 12, 2, 4, 24, 2, 16, 8, 12, 18, 4, 2, 6, 18, 36, 4, 14, 6, 4, 2, 4, 30, 2, 4, 6, 2, 6, 24, 6, 4, 26, 24, 6, 24, 12, 18, 6, 10, 2, 22, 8, 10, 18, 26, 36, 4, 8, 16, 6, 6, 8, 6, 24, 4, 2, 34, 12, 12, 2, 4, 6, 30, 24, 2, 4, 18, 8, 10, 8, 36, 4, 14, 16, 6, 6, 32, 6, 12, 10, 8, 4, 2, 4, 42, 18, 2, 4, 14, 24, 10, 12, 6, 12, 18, 8, 12, 4, 6, 50, 28, 2, 12, 16, 12, 2, 10, 20, 6, 16, 8, 28, 12, 26, 12, 4, 20, 4, 12]
private lemma gBlk207_ok : checkGaps 290369 gBlk207 = true := by decide +kernel

private def gBlk208 : List ℕ := [8, 10, 12, 2, 22, 48, 8, 4, 14, 24, 6, 10, 20, 12, 10, 2, 10, 2, 40, 8, 6, 10, 24, 2, 40, 8, 10, 8, 18, 16, 18, 8, 10, 24, 8, 12, 4, 14, 12, 34, 14, 18, 10, 2, 6, 6, 6, 4, 24, 14, 10, 8, 12, 12, 4, 24, 26, 4, 30, 6, 6, 6, 14, 10, 6, 2, 6, 10, 26, 6, 18, 16, 8, 6, 12, 18, 4, 8, 18, 12, 30, 12, 12, 36, 4, 6, 14, 28, 50, 10, 6, 6, 6, 8, 16, 6, 18, 2, 24, 4, 2, 22, 6, 6, 8, 36, 4, 2, 6, 42, 18, 10, 12, 6, 42, 14, 18, 10, 12, 6, 8, 6]
private lemma gBlk208_ok : checkGaps 291869 gBlk208 = true := by decide +kernel

private def gBlk209 : List ℕ := [10, 24, 36, 56, 4, 14, 4, 12, 6, 12, 8, 18, 4, 20, 16, 6, 6, 20, 18, 6, 18, 12, 24, 4, 30, 2, 30, 6, 42, 16, 26, 6, 10, 2, 12, 10, 6, 14, 10, 6, 8, 36, 24, 4, 18, 8, 10, 2, 10, 2, 18, 12, 12, 4, 14, 6, 4, 18, 8, 12, 4, 18, 2, 4, 2, 18, 4, 6, 6, 30, 8, 6, 6, 28, 8, 22, 6, 12, 20, 10, 14, 6, 22, 12, 66, 12, 6, 2, 10, 14, 30, 28, 20, 6, 4, 12, 8, 6, 6, 6, 4, 6, 12, 8, 30, 10, 18, 6, 18, 8, 4, 24, 2, 4, 26, 10, 2, 6, 10, 26, 4, 2]
private lemma gBlk209_ok : checkGaps 293473 gBlk209 = true := by decide +kernel

private def gBlk210 : List ℕ := [10, 24, 6, 2, 30, 12, 6, 24, 34, 12, 2, 18, 18, 10, 12, 12, 6, 6, 8, 22, 6, 14, 24, 6, 24, 24, 6, 12, 4, 6, 2, 18, 54, 4, 24, 12, 14, 4, 20, 10, 62, 30, 6, 4, 24, 24, 8, 10, 8, 10, 32, 12, 6, 6, 4, 6, 8, 10, 2, 4, 2, 22, 2, 6, 28, 6, 6, 2, 10, 12, 20, 18, 6, 10, 14, 6, 24, 12, 16, 18, 12, 8, 22, 24, 18, 12, 8, 16, 6, 6, 2, 18, 4, 6, 8, 12, 48, 6, 10, 6, 8, 60, 4, 32, 4, 2, 10, 14, 4, 2, 10, 32, 6, 4, 2, 16, 2, 6, 4, 36, 24, 12]
private lemma gBlk210_ok : checkGaps 295039 gBlk210 = true := by decide +kernel

private def gBlk211 : List ℕ := [6, 14, 4, 6, 20, 6, 10, 2, 10, 8, 4, 14, 4, 2, 24, 4, 18, 8, 4, 2, 10, 66, 2, 10, 8, 12, 28, 2, 10, 2, 4, 32, 4, 26, 12, 6, 12, 4, 14, 16, 20, 18, 10, 8, 22, 42, 14, 4, 6, 6, 26, 28, 42, 12, 6, 14, 6, 6, 18, 18, 18, 10, 2, 12, 6, 16, 6, 14, 10, 48, 8, 12, 6, 6, 4, 6, 6, 12, 18, 24, 8, 16, 12, 8, 30, 22, 14, 4, 12, 2, 22, 8, 12, 28, 8, 4, 14, 4, 20, 22, 14, 4, 18, 2, 22, 8, 10, 12, 6, 14, 24, 6, 6, 54, 4, 2, 10, 2, 16, 14, 10, 2]
private lemma gBlk211_ok : checkGaps 296663 gBlk211 = true := by decide +kernel

private def gBlk212 : List ℕ := [10, 14, 10, 14, 22, 20, 4, 20, 12, 4, 6, 20, 4, 26, 10, 2, 16, 24, 26, 6, 30, 46, 20, 4, 6, 12, 6, 14, 10, 20, 16, 12, 2, 6, 4, 2, 16, 14, 10, 24, 2, 18, 22, 2, 16, 2, 22, 6, 6, 8, 36, 40, 6, 50, 6, 12, 6, 10, 2, 24, 6, 4, 24, 12, 8, 6, 24, 10, 24, 8, 12, 6, 16, 26, 22, 20, 6, 24, 6, 12, 4, 24, 2, 4, 8, 18, 4, 8, 16, 2, 28, 24, 2, 4, 2, 22, 12, 8, 6, 12, 28, 2, 34, 14, 6, 30, 18, 10, 2, 16, 2, 10, 12, 8, 12, 6, 22, 6, 30, 36, 14, 4]
private lemma gBlk212_ok : checkGaps 298213 gBlk212 = true := by decide +kernel

private def gBlk213 : List ℕ := [20, 10, 12, 6, 24, 8, 10, 18, 8, 6, 10, 14, 10, 6, 20, 30, 16, 20, 10, 18, 12, 2, 12, 24, 4, 2, 28, 8, 4, 6, 8, 30, 22, 2, 16, 2, 4, 8, 12, 4, 20, 30, 16, 14, 4, 8, 24, 18, 10, 2, 4, 2, 12, 46, 12, 12, 2, 6, 4, 30, 8, 16, 2, 12, 6, 6, 10, 8, 28, 2, 12, 6, 4, 6, 8, 4, 18, 8, 12, 10, 12, 2, 28, 6, 12, 8, 12, 4, 36, 2, 22, 8, 6, 6, 4, 20, 16, 14, 12, 12, 6, 16, 6, 44, 4, 14, 12, 6, 18, 4, 2, 28, 8, 18, 4, 2, 4, 20, 36, 16, 12, 2]
private lemma gBlk213_ok : checkGaps 299861 gBlk213 = true := by decide +kernel

private def gBlk214 : List ℕ := [16, 12, 2, 18, 22, 6, 14, 6, 18, 12, 4, 8, 16, 2, 4, 8, 30, 46, 2, 4, 8, 10, 18, 8, 16, 6, 8, 12, 4, 8, 22, 8, 36, 4, 2, 6, 30, 4, 20, 18, 10, 2, 24, 10, 20, 4, 6, 6, 14, 6, 10, 6, 30, 12, 2, 4, 2, 10, 44, 58, 12, 20, 24, 4, 2, 16, 2, 22, 8, 6, 34, 12, 6, 8, 10, 2, 18, 12, 70, 12, 6, 12, 14, 16, 24, 24, 6, 38, 12, 4, 6, 6, 2, 6, 6, 4, 12, 20, 18, 16, 18, 30, 12, 24, 12, 8, 12, 12, 10, 30, 2, 4, 6, 8, 6, 16, 18, 12, 6, 12, 6, 14]
private lemma gBlk214_ok : checkGaps 301333 gBlk214 = true := by decide +kernel

private def gBlk215 : List ℕ := [18, 10, 2, 6, 6, 6, 10, 8, 4, 2, 6, 10, 20, 4, 20, 16, 2, 6, 22, 20, 4, 8, 6, 30, 30, 40, 14, 12, 4, 6, 6, 8, 6, 10, 14, 4, 20, 6, 4, 6, 2, 10, 20, 12, 10, 32, 6, 4, 18, 2, 4, 32, 10, 8, 4, 2, 18, 10, 6, 6, 20, 4, 2, 24, 4, 2, 30, 4, 6, 2, 12, 10, 14, 4, 18, 18, 14, 22, 14, 10, 12, 20, 12, 18, 18, 10, 14, 6, 22, 24, 14, 12, 4, 8, 12, 6, 10, 14, 4, 2, 12, 10, 8, 28, 24, 2, 10, 6, 24, 18, 6, 6, 30, 6, 20, 22, 2, 28, 18, 8, 6, 10]
private lemma gBlk215_ok : checkGaps 302941 gBlk215 = true := by decide +kernel

private def gBlk216 : List ℕ := [18, 2, 18, 6, 12, 4, 6, 18, 2, 18, 4, 8, 12, 10, 6, 6, 14, 4, 12, 6, 2, 36, 12, 22, 12, 8, 12, 24, 22, 14, 6, 10, 12, 6, 6, 8, 10, 8, 18, 6, 18, 16, 2, 18, 12, 4, 14, 4, 2, 4, 26, 4, 6, 6, 12, 18, 2, 36, 4, 2, 6, 4, 14, 22, 24, 8, 10, 2, 6, 12, 12, 4, 62, 10, 12, 6, 6, 24, 14, 16, 32, 10, 12, 2, 10, 6, 8, 24, 6, 4, 2, 6, 4, 18, 8, 22, 6, 2, 4, 6, 8, 24, 12, 18, 12, 18, 12, 4, 6, 8, 10, 12, 6, 24, 54, 2, 22, 2, 6, 10, 2, 10]
private lemma gBlk216_ok : checkGaps 304373 gBlk216 = true := by decide +kernel

private def gBlk217 : List ℕ := [12, 20, 18, 18, 10, 8, 4, 6, 6, 44, 10, 6, 14, 24, 28, 12, 12, 6, 12, 8, 34, 8, 30, 12, 6, 10, 8, 10, 2, 22, 2, 16, 30, 8, 6, 6, 4, 38, 28, 2, 16, 2, 10, 8, 10, 12, 18, 12, 2, 10, 6, 20, 6, 10, 6, 12, 12, 8, 6, 12, 4, 8, 22, 14, 10, 2, 54, 10, 8, 28, 12, 2, 4, 20, 12, 10, 14, 18, 28, 12, 6, 2, 18, 6, 4, 14, 6, 6, 10, 6, 14, 6, 22, 6, 2, 4, 38, 18, 10, 12, 2, 34, 12, 12, 2, 10, 18, 8, 18, 16, 6, 2, 16, 2, 12, 42, 10, 6, 2, 6, 6, 4]
private lemma gBlk217_ok : checkGaps 305771 gBlk217 = true := by decide +kernel

private def gBlk218 : List ℕ := [6, 6, 12, 36, 2, 22, 6, 14, 16, 2, 10, 14, 28, 20, 10, 30, 12, 6, 8, 6, 34, 6, 6, 20, 18, 4, 2, 6, 12, 18, 18, 4, 2, 18, 22, 26, 58, 6, 8, 12, 16, 12, 2, 18, 12, 16, 20, 30, 34, 14, 10, 14, 10, 30, 12, 8, 6, 10, 12, 8, 4, 8, 4, 60, 6, 30, 14, 28, 2, 10, 6, 2, 6, 6, 4, 6, 26, 24, 28, 12, 14, 10, 20, 22, 2, 10, 6, 2, 10, 2, 6, 10, 14, 18, 4, 14, 10, 24, 18, 2, 22, 18, 20, 12, 10, 38, 12, 28, 8, 4, 14, 22, 2, 6, 30, 12, 24, 4, 2, 4, 6, 12]
private lemma gBlk218_ok : checkGaps 307277 gBlk218 = true := by decide +kernel

private def gBlk219 : List ℕ := [38, 10, 8, 4, 2, 6, 12, 6, 22, 20, 4, 8, 16, 2, 12, 10, 6, 20, 10, 6, 20, 30, 18, 10, 8, 10, 2, 6, 12, 4, 18, 2, 4, 42, 8, 4, 20, 12, 30, 4, 20, 4, 8, 10, 2, 12, 10, 18, 2, 16, 2, 18, 12, 6, 6, 16, 24, 6, 8, 30, 4, 6, 30, 6, 18, 6, 32, 10, 2, 16, 14, 12, 28, 2, 4, 20, 22, 30, 2, 6, 40, 12, 30, 2, 6, 16, 6, 32, 6, 4, 20, 6, 10, 2, 40, 12, 6, 36, 6, 2, 6, 6, 30, 10, 8, 22, 20, 24, 4, 2, 16, 18, 26, 10, 6, 8, 12, 4, 18, 8, 12, 6]
private lemma gBlk219_ok : checkGaps 308951 gBlk219 = true := by decide +kernel

private def gBlk220 : List ℕ := [4, 36, 6, 6, 8, 4, 6, 14, 36, 16, 20, 30, 4, 14, 10, 6, 2, 4, 8, 6, 24, 10, 8, 12, 18, 4, 6, 2, 30, 6, 16, 6, 12, 26, 4, 18, 20, 18, 10, 12, 12, 6, 6, 8, 58, 12, 12, 14, 16, 20, 4, 6, 6, 8, 6, 34, 42, 12, 2, 6, 4, 20, 6, 12, 6, 12, 12, 22, 14, 12, 28, 6, 20, 60, 4, 2, 12, 6, 4, 6, 2, 34, 6, 44, 6, 18, 4, 2, 4, 24, 2, 24, 6, 4, 2, 42, 12, 4, 14, 6, 40, 2, 12, 16, 54, 6, 6, 18, 26, 16, 6, 2, 12, 4, 24, 2, 10, 6, 12, 6, 14, 40]
private lemma gBlk220_ok : checkGaps 310507 gBlk220 = true := by decide +kernel

private def gBlk221 : List ℕ := [36, 2, 4, 6, 2, 6, 12, 4, 8, 10, 2, 16, 12, 2, 6, 22, 2, 18, 12, 6, 4, 18, 12, 14, 4, 6, 6, 14, 24, 18, 40, 8, 10, 24, 2, 10, 18, 2, 6, 12, 16, 2, 4, 20, 30, 4, 2, 22, 2, 6, 18, 10, 6, 14, 16, 6, 20, 40, 2, 16, 6, 24, 12, 30, 2, 6, 4, 2, 24, 4, 8, 10, 14, 6, 22, 6, 44, 6, 22, 18, 2, 4, 14, 4, 2, 10, 44, 4, 8, 22, 8, 18, 6, 16, 8, 4, 6, 14, 10, 2, 10, 8, 22, 8, 6, 12, 10, 62, 6, 30, 10, 26, 6, 4, 8, 6, 4, 12, 6, 8, 6, 10]
private lemma gBlk221_ok : checkGaps 312161 gBlk221 = true := by decide +kernel

private def gBlk222 : List ℕ := [6, 18, 2, 22, 8, 10, 20, 12, 6, 4, 6, 12, 2, 22, 14, 6, 46, 20, 4, 26, 4, 6, 8, 12, 12, 10, 2, 16, 12, 8, 10, 2, 6, 4, 2, 4, 6, 18, 38, 4, 14, 30, 6, 4, 12, 8, 22, 2, 12, 16, 24, 6, 8, 6, 6, 4, 14, 4, 2, 4, 32, 30, 10, 12, 6, 2, 40, 2, 6, 16, 18, 12, 14, 24, 6, 16, 14, 16, 6, 20, 12, 10, 6, 2, 4, 20, 4, 14, 10, 42, 14, 4, 8, 4, 24, 14, 10, 6, 2, 28, 6, 14, 24, 28, 24, 14, 10, 6, 20, 4, 26, 6, 22, 2, 24, 10, 12, 8, 16, 14, 6, 6]
private lemma gBlk222_ok : checkGaps 313613 gBlk222 = true := by decide +kernel

private def gBlk223 : List ℕ := [18, 52, 2, 12, 6, 24, 24, 4, 6, 12, 12, 32, 36, 12, 12, 4, 12, 18, 2, 12, 16, 12, 2, 10, 6, 14, 12, 24, 4, 6, 2, 18, 4, 8, 10, 20, 4, 6, 14, 4, 14, 12, 28, 6, 14, 6, 4, 2, 36, 4, 8, 28, 24, 8, 18, 22, 6, 24, 2, 10, 6, 8, 30, 12, 12, 6, 10, 26, 28, 2, 4, 14, 16, 6, 14, 10, 12, 24, 6, 14, 24, 12, 4, 8, 12, 6, 4, 18, 2, 16, 12, 20, 6, 4, 20, 18, 4, 20, 10, 18, 12, 20, 6, 10, 14, 16, 2, 22, 6, 2, 6, 24, 36, 4, 6, 6, 38, 12, 4, 12, 12, 2]
private lemma gBlk223_ok : checkGaps 315109 gBlk223 = true := by decide +kernel

private def gBlk224 : List ℕ := [18, 10, 6, 2, 4, 14, 36, 6, 10, 8, 6, 10, 8, 16, 2, 28, 6, 6, 2, 18, 12, 12, 4, 12, 18, 14, 6, 4, 30, 12, 8, 10, 8, 18, 16, 8, 6, 10, 2, 34, 36, 12, 8, 10, 8, 12, 18, 30, 6, 4, 2, 10, 42, 2, 4, 6, 18, 2, 10, 8, 28, 12, 8, 12, 6, 16, 6, 24, 6, 2, 12, 36, 18, 6, 24, 4, 2, 6, 10, 8, 4, 30, 12, 8, 22, 8, 10, 6, 12, 2, 10, 2, 28, 2, 4, 6, 6, 8, 30, 4, 8, 18, 30, 16, 18, 2, 34, 2, 4, 6, 2, 12, 4, 14, 6, 16, 54, 26, 4, 20, 10, 24]
private lemma gBlk224_ok : checkGaps 316663 gBlk224 = true := by decide +kernel

private def gBlk225 : List ℕ := [12, 6, 2, 10, 12, 6, 2, 18, 4, 14, 12, 12, 10, 6, 2, 10, 2, 12, 6, 4, 14, 10, 2, 28, 26, 4, 12, 12, 12, 14, 10, 6, 30, 20, 34, 2, 10, 12, 8, 12, 28, 12, 12, 18, 6, 2, 4, 8, 10, 12, 24, 6, 6, 2, 30, 12, 16, 2, 6, 6, 10, 8, 22, 18, 2, 6, 18, 4, 6, 2, 30, 30, 22, 26, 4, 6, 12, 8, 4, 8, 24, 4, 20, 10, 2, 4, 14, 12, 10, 14, 18, 10, 12, 14, 22, 20, 10, 24, 8, 6, 12, 4, 8, 6, 30, 4, 8, 12, 16, 6, 6, 2, 12, 16, 8, 6, 6, 10, 12, 8, 22, 6]
private lemma gBlk225_ok : checkGaps 318161 gBlk225 = true := by decide +kernel

private def gBlk226 : List ℕ := [20, 10, 12, 2, 10, 6, 32, 34, 6, 2, 6, 4, 8, 28, 2, 4, 14, 10, 6, 48, 6, 2, 10, 2, 18, 34, 14, 4, 18, 8, 4, 6, 30, 6, 8, 12, 16, 2, 16, 12, 2, 12, 4, 6, 18, 2, 18, 6, 6, 6, 22, 2, 6, 4, 26, 30, 4, 6, 18, 2, 28, 2, 4, 18, 2, 10, 14, 12, 10, 38, 10, 2, 12, 16, 14, 18, 22, 6, 6, 30, 8, 12, 6, 22, 2, 28, 18, 2, 16, 20, 10, 2, 10, 18, 6, 6, 14, 28, 18, 8, 24, 30, 12, 6, 4, 8, 10, 6, 32, 12, 12, 4, 12, 2, 12, 54, 10, 14, 6, 10, 6, 20]
private lemma gBlk226_ok : checkGaps 319547 gBlk226 = true := by decide +kernel

private def gBlk227 : List ℕ := [4, 14, 18, 34, 20, 6, 18, 6, 6, 4, 18, 6, 12, 8, 42, 12, 10, 2, 6, 4, 6, 2, 10, 18, 8, 4, 12, 14, 6, 10, 14, 16, 6, 18, 2, 40, 38, 6, 16, 2, 6, 16, 18, 6, 2, 12, 16, 14, 18, 28, 2, 12, 12, 10, 8, 6, 22, 20, 18, 4, 2, 6, 4, 14, 4, 38, 12, 10, 36, 2, 12, 22, 8, 10, 8, 4, 24, 2, 12, 6, 10, 6, 6, 14, 4, 12, 2, 28, 30, 2, 22, 20, 16, 8, 6, 4, 2, 12, 10, 48, 8, 12, 10, 2, 46, 6, 6, 8, 12, 4, 26, 4, 38, 12, 6, 4, 14, 12, 10, 12, 2, 10]
private lemma gBlk227_ok : checkGaps 321073 gBlk227 = true := by decide +kernel

private def gBlk228 : List ℕ := [6, 2, 16, 6, 14, 4, 2, 16, 20, 40, 18, 20, 10, 12, 2, 10, 2, 24, 42, 10, 12, 6, 14, 10, 18, 2, 18, 12, 12, 6, 28, 2, 4, 6, 18, 26, 24, 6, 4, 6, 8, 22, 8, 6, 12, 52, 6, 26, 10, 6, 2, 22, 60, 6, 2, 18, 10, 2, 6, 4, 2, 30, 6, 22, 2, 24, 4, 2, 34, 2, 28, 12, 18, 12, 2, 10, 6, 2, 24, 18, 6, 4, 48, 8, 4, 6, 42, 8, 22, 8, 4, 2, 16, 18, 42, 20, 4, 20, 4, 6, 18, 6, 30, 24, 20, 22, 14, 6, 16, 8, 4, 12, 6, 12, 12, 8, 10, 18, 20, 10, 2, 6]
private lemma gBlk228_ok : checkGaps 322583 gBlk228 = true := by decide +kernel

private def gBlk229 : List ℕ := [6, 16, 12, 42, 6, 2, 18, 10, 12, 20, 30, 6, 6, 16, 8, 4, 6, 2, 10, 2, 18, 4, 18, 6, 6, 14, 6, 6, 28, 30, 2, 4, 24, 2, 18, 4, 6, 14, 12, 16, 8, 10, 26, 10, 14, 6, 10, 8, 10, 8, 10, 2, 28, 8, 22, 2, 18, 4, 8, 30, 10, 8, 4, 24, 2, 4, 8, 6, 4, 8, 10, 2, 6, 16, 8, 12, 16, 2, 12, 40, 20, 10, 18, 6, 2, 12, 16, 2, 10, 2, 18, 22, 30, 6, 2, 10, 14, 10, 6, 30, 32, 10, 18, 8, 6, 6, 4, 14, 10, 26, 4, 20, 4, 2, 28, 26, 10, 20, 4, 12, 24, 6]
private lemma gBlk229_ok : checkGaps 324217 gBlk229 = true := by decide +kernel

private def gBlk230 : List ℕ := [8, 10, 2, 4, 12, 14, 6, 18, 4, 2, 16, 8, 4, 2, 24, 6, 36, 12, 16, 6, 6, 2, 10, 20, 18, 4, 8, 6, 30, 6, 6, 24, 34, 6, 20, 4, 12, 2, 12, 6, 22, 2, 4, 2, 4, 6, 12, 18, 14, 16, 32, 6, 52, 14, 28, 2, 16, 68, 4, 8, 18, 12, 18, 6, 34, 2, 10, 12, 2, 4, 14, 12, 4, 12, 2, 6, 16, 24, 2, 4, 18, 6, 6, 8, 6, 30, 4, 32, 6, 52, 32, 4, 2, 4, 8, 22, 20, 16, 2, 6, 4, 32, 10, 6, 2, 6, 4, 6, 6, 36, 12, 8, 48, 6, 30, 16, 14, 10, 6, 2, 36, 4]
private lemma gBlk230_ok : checkGaps 325673 gBlk230 = true := by decide +kernel

private def gBlk231 : List ℕ := [12, 14, 12, 18, 4, 6, 2, 12, 6, 6, 4, 54, 6, 2, 10, 2, 12, 10, 20, 6, 4, 6, 12, 2, 6, 12, 6, 12, 24, 4, 2, 12, 10, 2, 16, 20, 10, 18, 14, 6, 6, 16, 18, 14, 16, 2, 18, 22, 18, 2, 10, 14, 4, 2, 10, 12, 2, 16, 2, 10, 8, 28, 6, 18, 12, 14, 12, 4, 24, 30, 6, 8, 10, 2, 4, 26, 10, 6, 12, 6, 2, 42, 6, 36, 30, 6, 22, 6, 6, 8, 12, 24, 4, 2, 10, 14, 16, 6, 2, 16, 14, 10, 8, 10, 42, 30, 2, 6, 24, 36, 10, 2, 28, 2, 12, 4, 2, 12, 16, 20, 22, 12]
private lemma gBlk231_ok : checkGaps 327251 gBlk231 = true := by decide +kernel

private def gBlk232 : List ℕ := [32, 24, 4, 6, 2, 24, 16, 8, 10, 2, 34, 8, 6, 4, 18, 2, 10, 30, 20, 28, 18, 26, 6, 22, 2, 6, 12, 10, 12, 20, 24, 10, 14, 10, 6, 2, 24, 10, 14, 10, 2, 12, 12, 4, 2, 10, 8, 4, 12, 14, 40, 6, 8, 18, 12, 40, 2, 16, 14, 16, 14, 18, 6, 30, 4, 6, 6, 14, 10, 2, 10, 18, 6, 8, 6, 6, 4, 24, 6, 6, 6, 32, 12, 6, 10, 12, 2, 60, 4, 6, 18, 8, 42, 6, 4, 6, 12, 8, 16, 6, 18, 2, 18, 4, 6, 6, 8, 6, 30, 6, 28, 2, 6, 10, 18, 32, 4, 14, 10, 2, 4, 8]
private lemma gBlk232_ok : checkGaps 328721 gBlk232 = true := by decide +kernel

private def gBlk233 : List ℕ := [6, 24, 16, 2, 22, 2, 16, 2, 16, 12, 24, 6, 20, 4, 14, 4, 2, 6, 30, 40, 48, 6, 6, 18, 20, 4, 12, 18, 2, 10, 8, 18, 4, 6, 8, 6, 16, 2, 10, 18, 18, 20, 4, 2, 28, 2, 16, 14, 4, 2, 18, 10, 12, 8, 10, 26, 40, 14, 16, 14, 4, 12, 20, 18, 18, 28, 14, 6, 6, 6, 12, 12, 24, 6, 4, 14, 10, 8, 10, 18, 6, 18, 6, 12, 14, 4, 2, 10, 18, 2, 22, 8, 24, 24, 4, 38, 12, 10, 8, 4, 14, 6, 4, 2, 4, 24, 2, 10, 14, 6, 4, 38, 12, 28, 2, 4, 14, 28, 14, 16, 8, 4]
private lemma gBlk233_ok : checkGaps 330241 gBlk233 = true := by decide +kernel

private def gBlk234 : List ℕ := [20, 18, 22, 2, 28, 12, 6, 8, 10, 2, 12, 16, 6, 14, 10, 6, 24, 2, 10, 2, 28, 14, 16, 12, 18, 14, 4, 30, 12, 2, 18, 4, 8, 10, 2, 4, 12, 2, 30, 12, 10, 14, 16, 6, 8, 76, 6, 12, 6, 24, 6, 14, 6, 4, 2, 4, 12, 20, 4, 48, 6, 2, 4, 38, 6, 6, 18, 46, 12, 12, 18, 14, 6, 18, 12, 12, 12, 34, 14, 22, 8, 6, 16, 18, 12, 14, 4, 36, 2, 4, 26, 4, 6, 2, 10, 8, 22, 26, 4, 2, 4, 24, 8, 22, 26, 10, 12, 18, 6, 20, 16, 2, 12, 4, 12, 24, 8, 6, 4, 8, 18, 16]
private lemma gBlk234_ok : checkGaps 331781 gBlk234 = true := by decide +kernel

private def gBlk235 : List ℕ := [14, 22, 8, 6, 6, 10, 2, 6, 22, 12, 2, 4, 6, 14, 16, 6, 24, 18, 8, 34, 8, 16, 20, 6, 6, 12, 10, 12, 6, 2, 16, 20, 12, 10, 8, 4, 2, 10, 18, 36, 14, 40, 12, 6, 12, 18, 14, 16, 8, 24, 10, 12, 6, 8, 12, 24, 6, 28, 6, 24, 14, 6, 6, 6, 10, 32, 16, 14, 28, 8, 22, 12, 2, 16, 14, 16, 8, 6, 10, 18, 2, 4, 2, 18, 40, 6, 14, 4, 2, 28, 6, 2, 12, 42, 16, 18, 6, 8, 10, 6, 14, 12, 6, 18, 4, 6, 24, 2, 6, 12, 6, 6, 4, 6, 50, 18, 16, 12, 2, 6, 34, 32]
private lemma gBlk235_ok : checkGaps 333383 gBlk235 = true := by decide +kernel

private def gBlk236 : List ℕ := [10, 14, 4, 2, 16, 12, 8, 4, 14, 4, 6, 20, 4, 8, 18, 6, 4, 6, 8, 18, 12, 10, 2, 34, 6, 8, 28, 12, 12, 8, 18, 24, 18, 6, 34, 2, 28, 6, 12, 20, 4, 6, 14, 4, 30, 12, 8, 12, 18, 10, 12, 12, 18, 24, 8, 12, 10, 6, 12, 8, 4, 26, 10, 14, 4, 24, 36, 2, 4, 8, 12, 10, 14, 22, 14, 4, 20, 24, 12, 4, 42, 30, 2, 10, 18, 20, 22, 2, 6, 4, 8, 22, 8, 6, 6, 18, 18, 12, 10, 2, 4, 12, 8, 4, 2, 10, 44, 10, 36, 8, 12, 24, 6, 16, 18, 26, 28, 8, 4, 18, 6, 2]
private lemma gBlk236_ok : checkGaps 334963 gBlk236 = true := by decide +kernel

private def gBlk237 : List ℕ := [4, 18, 12, 8, 6, 10, 6, 6, 14, 18, 12, 6, 4, 14, 4, 12, 6, 14, 24, 30, 4, 6, 2, 4, 20, 6, 4, 20, 4, 2, 28, 6, 8, 16, 12, 2, 10, 18, 32, 16, 6, 6, 8, 16, 8, 10, 8, 10, 20, 12, 10, 6, 24, 32, 36, 12, 12, 4, 2, 4, 38, 16, 2, 4, 8, 10, 12, 14, 12, 4, 6, 12, 6, 2, 28, 14, 16, 26, 4, 30, 2, 22, 6, 12, 8, 4, 2, 40, 24, 2, 18, 6, 6, 12, 10, 8, 12, 10, 6, 24, 20, 10, 8, 22, 12, 24, 20, 16, 6, 2, 6, 4, 2, 18, 10, 2, 4, 12, 30, 8, 12, 4]
private lemma gBlk237_ok : checkGaps 336529 gBlk237 = true := by decide +kernel

private def gBlk238 : List ℕ := [26, 18, 10, 6, 86, 18, 4, 12, 6, 2, 6, 4, 12, 14, 6, 4, 6, 18, 6, 14, 12, 4, 2, 10, 8, 6, 4, 12, 12, 2, 16, 2, 6, 22, 14, 6, 18, 4, 2, 10, 8, 18, 12, 12, 4, 20, 34, 12, 20, 4, 6, 6, 2, 28, 50, 10, 14, 4, 20, 10, 14, 16, 6, 8, 12, 4, 14, 12, 36, 12, 6, 10, 26, 16, 18, 32, 34, 6, 24, 26, 18, 4, 20, 12, 4, 14, 6, 10, 2, 12, 10, 12, 14, 24, 12, 16, 8, 10, 6, 26, 18, 16, 8, 10, 32, 16, 24, 20, 34, 24, 26, 10, 12, 18, 26, 6, 12, 12, 4, 14, 6, 12]
private lemma gBlk238_ok : checkGaps 337973 gBlk238 = true := by decide +kernel

private def gBlk239 : List ℕ := [4, 6, 12, 2, 6, 28, 20, 22, 2, 10, 8, 30, 12, 6, 4, 6, 12, 2, 22, 24, 20, 36, 16, 32, 16, 20, 4, 6, 12, 8, 4, 2, 10, 6, 24, 8, 6, 4, 6, 2, 40, 14, 18, 10, 26, 24, 6, 16, 14, 24, 16, 2, 30, 12, 6, 6, 4, 12, 20, 18, 4, 2, 24, 4, 38, 22, 18, 14, 4, 2, 4, 8, 10, 18, 14, 10, 6, 8, 4, 26, 6, 16, 14, 34, 20, 10, 2, 4, 8, 10, 8, 30, 10, 18, 12, 8, 6, 6, 4, 6, 8, 4, 2, 4, 2, 18, 22, 20, 18, 10, 14, 16, 2, 4, 20, 4, 36, 18, 30, 8, 12, 12]
private lemma gBlk239_ok : checkGaps 339649 gBlk239 = true := by decide +kernel

private def gBlk240 : List ℕ := [16, 8, 6, 36, 4, 8, 6, 6, 10, 8, 10, 2, 10, 6, 8, 10, 66, 20, 4, 12, 2, 16, 14, 10, 6, 14, 22, 14, 12, 18, 10, 6, 14, 6, 6, 12, 6, 12, 22, 6, 14, 28, 14, 6, 22, 2, 4, 36, 8, 6, 12, 12, 12, 16, 32, 16, 20, 4, 2, 6, 4, 20, 10, 44, 10, 2, 10, 2, 10, 2, 4, 24, 6, 24, 12, 36, 8, 4, 6, 6, 8, 22, 6, 2, 16, 24, 2, 16, 20, 18, 4, 2, 4, 12, 12, 2, 6, 10, 24, 8, 28, 2, 16, 2, 12, 16, 24, 6, 20, 6, 16, 24, 6, 8, 40, 6, 6, 14, 6, 12, 6, 36]
private lemma gBlk240_ok : checkGaps 341203 gBlk240 = true := by decide +kernel

private def gBlk241 : List ℕ := [24, 4, 30, 8, 4, 18, 12, 8, 6, 16, 6, 2, 18, 10, 30, 20, 22, 18, 30, 18, 14, 10, 12, 8, 6, 40, 14, 12, 10, 6, 8, 16, 6, 20, 18, 6, 10, 8, 6, 22, 14, 4, 2, 4, 14, 6, 4, 36, 6, 2, 10, 2, 18, 12, 10, 48, 8, 28, 12, 2, 12, 4, 12, 2, 18, 4, 6, 2, 10, 26, 4, 8, 10, 12, 6, 20, 22, 18, 42, 2, 16, 12, 2, 12, 4, 6, 6, 2, 60, 6, 4, 12, 20, 6, 4, 8, 12, 34, 20, 4, 18, 14, 30, 28, 6, 36, 8, 6, 4, 2, 4, 12, 18, 2, 4, 8, 10, 6, 6, 6, 2, 6]
private lemma gBlk241_ok : checkGaps 342733 gBlk241 = true := by decide +kernel

private def gBlk242 : List ℕ := [6, 6, 4, 18, 2, 28, 6, 20, 6, 10, 8, 46, 6, 6, 24, 26, 4, 14, 46, 24, 20, 12, 12, 10, 8, 10, 14, 18, 10, 2, 10, 26, 30, 4, 6, 32, 6, 4, 6, 12, 2, 22, 14, 6, 10, 14, 6, 16, 8, 4, 20, 16, 2, 4, 6, 18, 14, 10, 6, 2, 22, 6, 20, 22, 20, 24, 6, 4, 38, 12, 28, 6, 2, 30, 4, 8, 36, 4, 18, 50, 34, 18, 20, 10, 2, 10, 6, 8, 24, 6, 16, 14, 4, 20, 6, 4, 18, 2, 6, 30, 6, 4, 12, 14, 6, 10, 12, 6, 20, 4, 2, 6, 10, 8, 12, 4, 18, 12, 8, 6, 6, 30]
private lemma gBlk242_ok : checkGaps 344257 gBlk242 = true := by decide +kernel

private def gBlk243 : List ℕ := [16, 12, 6, 2, 18, 16, 14, 16, 26, 18, 16, 26, 4, 8, 28, 12, 6, 14, 6, 16, 6, 2, 6, 22, 18, 14, 6, 10, 6, 36, 2, 16, 26, 6, 12, 10, 6, 12, 12, 8, 4, 18, 2, 4, 2, 18, 4, 8, 4, 6, 2, 6, 6, 16, 32, 28, 14, 4, 6, 6, 2, 28, 12, 6, 20, 12, 10, 2, 6, 10, 2, 30, 12, 10, 18, 12, 12, 30, 38, 18, 18, 6, 4, 14, 12, 30, 6, 4, 18, 2, 40, 30, 8, 10, 6, 2, 4, 6, 2, 28, 30, 2, 10, 2, 18, 6, 6, 4, 6, 14, 4, 8, 18, 6, 6, 12, 6, 30, 10, 2, 18, 12]
private lemma gBlk243_ok : checkGaps 345853 gBlk243 = true := by decide +kernel

private def gBlk244 : List ℕ := [12, 18, 42, 10, 26, 6, 46, 20, 4, 6, 14, 6, 22, 2, 16, 8, 4, 18, 12, 8, 22, 20, 36, 10, 12, 2, 16, 12, 12, 2, 6, 22, 12, 8, 28, 24, 14, 4, 8, 30, 4, 18, 6, 2, 10, 12, 2, 4, 2, 4, 8, 10, 6, 14, 12, 10, 24, 6, 14, 52, 14, 18, 10, 18, 8, 4, 18, 2, 6, 6, 6, 10, 18, 20, 16, 30, 14, 22, 12, 6, 12, 2, 10, 2, 4, 6, 8, 6, 4, 2, 24, 40, 20, 6, 6, 4, 8, 12, 4, 30, 12, 8, 6, 18, 10, 38, 22, 8, 18, 6, 6, 10, 32, 16, 6, 6, 12, 32, 6, 22, 6, 2]
private lemma gBlk244_ok : checkGaps 347329 gBlk244 = true := by decide +kernel

private def gBlk245 : List ℕ := [4, 14, 12, 40, 2, 16, 32, 4, 8, 28, 2, 12, 6, 10, 12, 12, 38, 6, 6, 4, 12, 8, 4, 30, 50, 12, 10, 18, 6, 6, 14, 12, 4, 6, 2, 6, 10, 2, 4, 6, 2, 12, 48, 6, 6, 10, 6, 8, 12, 10, 24, 14, 12, 10, 14, 34, 26, 4, 30, 12, 8, 12, 24, 6, 28, 6, 8, 12, 6, 10, 2, 6, 4, 8, 22, 32, 4, 6, 6, 8, 4, 2, 6, 10, 14, 4, 14, 22, 26, 4, 6, 48, 2, 4, 14, 4, 26, 22, 20, 12, 22, 6, 18, 12, 8, 24, 12, 54, 4, 26, 4, 30, 12, 6, 2, 6, 6, 4, 6, 6, 44, 18]
private lemma gBlk245_ok : checkGaps 348919 gBlk245 = true := by decide +kernel

private def gBlk246 : List ℕ := [28, 12, 2, 24, 6, 24, 4, 8, 28, 6, 14, 22, 12, 8, 10, 2, 6, 4, 6, 20, 4, 12, 6, 14, 6, 34, 8, 18, 12, 6, 4, 8, 42, 6, 16, 8, 10, 2, 6, 22, 12, 8, 6, 4, 6, 6, 6, 2, 16, 2, 18, 24, 12, 18, 6, 22, 38, 6, 6, 28, 2, 10, 18, 2, 4, 8, 10, 30, 2, 4, 12, 2, 22, 8, 6, 4, 12, 14, 10, 20, 12, 10, 18, 6, 14, 12, 22, 12, 24, 12, 44, 10, 8, 6, 24, 16, 20, 4, 2, 16, 2, 12, 10, 6, 18, 6, 8, 18, 18, 4, 8, 4, 24, 26, 6, 10, 2, 28, 12, 20, 16, 14]
private lemma gBlk246_ok : checkGaps 350521 gBlk246 = true := by decide +kernel

private def gBlk247 : List ℕ := [22, 6, 8, 12, 4, 8, 16, 12, 2, 12, 10, 48, 12, 8, 16, 12, 8, 12, 18, 4, 2, 28, 8, 18, 6, 16, 8, 4, 6, 2, 12, 18, 4, 6, 2, 10, 2, 18, 18, 4, 18, 2, 6, 4, 18, 12, 20, 6, 30, 10, 12, 6, 12, 14, 4, 24, 30, 20, 28, 2, 12, 4, 14, 42, 4, 2, 12, 6, 4, 12, 14, 16, 24, 2, 22, 8, 10, 2, 22, 18, 20, 10, 26, 6, 4, 12, 12, 18, 18, 6, 14, 10, 2, 12, 12, 6, 22, 2, 34, 26, 30, 24, 4, 8, 4, 8, 18, 30, 12, 10, 18, 14, 10, 6, 12, 2, 16, 12, 26, 4, 26, 10]
private lemma gBlk247_ok : checkGaps 352021 gBlk247 = true := by decide +kernel

private def gBlk248 : List ℕ := [36, 8, 10, 6, 2, 12, 12, 4, 20, 4, 6, 12, 12, 26, 10, 20, 10, 6, 14, 10, 6, 6, 14, 34, 2, 10, 12, 6, 14, 6, 4, 8, 10, 24, 38, 6, 10, 6, 8, 6, 4, 2, 4, 26, 18, 6, 24, 18, 4, 6, 14, 6, 12, 28, 38, 4, 2, 4, 2, 12, 30, 6, 6, 4, 6, 6, 8, 16, 18, 2, 4, 6, 8, 10, 20, 18, 4, 8, 10, 2, 6, 10, 54, 6, 12, 2, 28, 6, 32, 24, 4, 14, 6, 10, 12, 12, 2, 24, 10, 6, 8, 12, 16, 12, 8, 30, 4, 6, 8, 22, 8, 4, 2, 28, 42, 8, 10, 2, 6, 4, 14, 10]
private lemma gBlk248_ok : checkGaps 353567 gBlk248 = true := by decide +kernel

private def gBlk249 : List ℕ := [2, 18, 4, 6, 2, 10, 8, 6, 10, 14, 6, 6, 10, 2, 16, 12, 32, 22, 18, 50, 36, 10, 14, 10, 8, 4, 18, 2, 16, 38, 10, 14, 16, 6, 20, 16, 2, 6, 6, 4, 2, 10, 12, 8, 10, 12, 2, 18, 18, 24, 10, 8, 18, 10, 18, 20, 4, 2, 30, 10, 14, 6, 16, 12, 8, 22, 6, 6, 14, 24, 18, 4, 20, 4, 2, 12, 16, 2, 54, 16, 38, 16, 8, 12, 10, 6, 8, 4, 2, 28, 2, 24, 22, 24, 18, 2, 24, 12, 12, 16, 6, 18, 36, 12, 42, 2, 6, 4, 14, 12, 22, 8, 24, 16, 12, 2, 4, 12, 12, 30, 26, 16]
private lemma gBlk249_ok : checkGaps 355007 gBlk249 = true := by decide +kernel

private def gBlk250 : List ℕ := [30, 8, 30, 6, 12, 12, 42, 16, 2, 10, 38, 18, 6, 34, 2, 4, 14, 12, 10, 8, 4, 8, 10, 32, 16, 26, 6, 4, 20, 4, 2, 22, 8, 30, 10, 18, 2, 12, 18, 10, 2, 22, 8, 10, 2, 10, 26, 28, 2, 4, 6, 18, 12, 32, 10, 6, 36, 30, 6, 8, 34, 8, 4, 6, 2, 12, 4, 6, 18, 2, 6, 30, 4, 6, 2, 6, 4, 6, 6, 6, 14, 24, 6, 4, 2, 28, 12, 2, 6, 6, 16, 8, 6, 6, 10, 20, 24, 30, 54, 10, 6, 6, 8, 34, 20, 18, 4, 6, 24, 6, 44, 4, 2, 22, 20, 12, 6, 4, 6, 14, 30, 4]
private lemma gBlk250_ok : checkGaps 356663 gBlk250 = true := by decide +kernel

private def gBlk251 : List ℕ := [2, 10, 2, 6, 4, 12, 14, 4, 18, 24, 44, 10, 2, 12, 6, 12, 12, 12, 4, 12, 32, 10, 30, 2, 18, 6, 4, 6, 6, 24, 30, 2, 12, 10, 6, 6, 8, 12, 4, 6, 14, 6, 16, 14, 10, 18, 18, 18, 12, 2, 6, 10, 2, 22, 2, 4, 2, 22, 20, 22, 6, 8, 6, 6, 4, 14, 10, 14, 22, 6, 32, 10, 18, 8, 6, 4, 6, 14, 4, 36, 2, 22, 12, 20, 4, 12, 12, 6, 2, 12, 12, 4, 26, 4, 20, 12, 18, 10, 2, 22, 8, 28, 2, 4, 18, 8, 30, 10, 12, 2, 18, 6, 12, 22, 12, 8, 16, 6, 38, 12, 6, 12]
private lemma gBlk251_ok : checkGaps 358277 gBlk251 = true := by decide +kernel

private def gBlk252 : List ℕ := [16, 6, 8, 6, 16, 54, 14, 18, 28, 14, 18, 52, 6, 20, 16, 14, 12, 4, 18, 18, 2, 72, 4, 2, 12, 6, 6, 4, 26, 6, 4, 24, 14, 6, 10, 2, 4, 14, 10, 6, 14, 54, 16, 14, 18, 18, 4, 36, 12, 2, 30, 10, 38, 4, 18, 26, 12, 4, 96, 20, 10, 2, 22, 14, 4, 2, 4, 24, 2, 10, 6, 32, 6, 40, 2, 4, 6, 14, 4, 2, 10, 12, 2, 10, 20, 36, 22, 2, 18, 48, 24, 28, 2, 4, 2, 4, 14, 4, 30, 8, 34, 8, 6, 10, 12, 2, 6, 6, 10, 36, 2, 10, 12, 8, 6, 4, 12, 6, 12, 18, 8, 4]
private lemma gBlk252_ok : checkGaps 359731 gBlk252 = true := by decide +kernel

private def gBlk253 : List ℕ := [12, 8, 10, 8, 12, 16, 60, 6, 6, 2, 12, 16, 8, 36, 4, 20, 16, 6, 18, 2, 4, 6, 8, 36, 28, 2, 4, 24, 2, 6, 10, 8, 16, 18, 6, 6, 6, 14, 10, 24, 24, 2, 6, 10, 12, 12, 6, 8, 30, 6, 4, 14, 16, 14, 12, 10, 8, 12, 4, 44, 10, 2, 10, 6, 24, 6, 8, 6, 4, 6, 8, 6, 4, 12, 14, 12, 10, 2, 12, 6, 10, 14, 48, 40, 8, 12, 18, 30, 4, 24, 36, 14, 10, 6, 18, 2, 6, 4, 6, 42, 50, 12, 4, 30, 6, 8, 16, 14, 10, 2, 16, 8, 6, 4, 30, 2, 18, 6, 4, 12, 2, 6]
private lemma gBlk253_ok : checkGaps 361511 gBlk253 = true := by decide +kernel

private def gBlk254 : List ℕ := [52, 30, 2, 6, 4, 12, 6, 20, 12, 6, 40, 12, 2, 6, 36, 4, 12, 14, 16, 2, 6, 4, 2, 6, 18, 4, 2, 28, 6, 2, 24, 18, 10, 6, 26, 6, 4, 8, 10, 6, 6, 6, 8, 4, 8, 22, 8, 40, 18, 6, 8, 28, 12, 20, 6, 4, 6, 6, 26, 10, 20, 4, 8, 30, 16, 2, 12, 10, 6, 24, 6, 2, 10, 8, 10, 12, 38, 4, 38, 4, 6, 24, 24, 2, 12, 30, 12, 4, 6, 20, 10, 18, 26, 4, 18, 2, 12, 10, 8, 12, 4, 12, 24, 6, 14, 18, 6, 6, 10, 14, 4, 8, 12, 28, 14, 10, 14, 4, 2, 28, 12, 18]
private lemma gBlk254_ok : checkGaps 363067 gBlk254 = true := by decide +kernel

private def gBlk255 : List ℕ := [6, 14, 6, 16, 14, 12, 18, 4, 8, 18, 22, 8, 4, 2, 6, 42, 28, 24, 20, 6, 4, 8, 18, 10, 2, 16, 6, 18, 18, 14, 4, 6, 14, 4, 18, 24, 6, 20, 18, 12, 10, 8, 10, 12, 14, 6, 22, 12, 18, 18, 2, 6, 34, 2, 4, 6, 24, 6, 24, 12, 8, 34, 2, 6, 4, 18, 20, 6, 4, 2, 6, 10, 18, 2, 4, 14, 4, 6, 20, 10, 2, 18, 4, 20, 16, 12, 2, 28, 14, 6, 10, 48, 2, 10, 14, 6, 12, 6, 12, 28, 2, 12, 52, 26, 4, 8, 28, 14, 18, 12, 6, 10, 2, 22, 24, 20, 6, 24, 6, 6, 22, 6]
private lemma gBlk255_ok : checkGaps 364601 gBlk255 = true := by decide +kernel

private def gBlk256 : List ℕ := [2, 4, 8, 12, 6, 12, 6, 4, 6, 12, 20, 10, 8, 10, 6, 14, 6, 16, 12, 2, 4, 36, 14, 12, 10, 14, 4, 2, 22, 2, 4, 12, 18, 14, 6, 4, 26, 46, 6, 8, 24, 46, 6, 14, 4, 2, 10, 8, 6, 6, 54, 4, 20, 18, 12, 10, 2, 6, 10, 12, 8, 12, 6, 10, 6, 18, 12, 14, 6, 10, 14, 4, 6, 12, 2, 6, 6, 16, 20, 28, 24, 2, 4, 12, 24, 18, 8, 12, 6, 12, 10, 2, 12, 16, 2, 12, 4, 30, 2, 4, 8, 36, 12, 22, 6, 30, 26, 4, 12, 32, 18, 12, 10, 6, 12, 2, 12, 24, 6, 10, 8, 16]
private lemma gBlk256_ok : checkGaps 366167 gBlk256 = true := by decide +kernel

private def gBlk257 : List ℕ := [12, 2, 12, 10, 14, 12, 12, 10, 12, 6, 12, 20, 6, 4, 8, 30, 4, 8, 10, 8, 4, 14, 12, 4, 6, 20, 40, 8, 64, 8, 18, 12, 18, 6, 6, 10, 8, 4, 6, 12, 12, 8, 4, 18, 18, 8, 30, 4, 2, 10, 30, 6, 8, 6, 30, 4, 32, 4, 6, 30, 12, 32, 4, 6, 18, 20, 16, 6, 8, 10, 8, 12, 28, 14, 4, 12, 24, 14, 4, 2, 36, 28, 12, 8, 6, 30, 10, 6, 2, 10, 2, 30, 24, 16, 8, 18, 12, 28, 8, 10, 50, 6, 10, 6, 38, 4, 6, 2, 18, 22, 14, 4, 6, 26, 12, 10, 6, 14, 36, 6, 10, 6]
private lemma gBlk257_ok : checkGaps 367637 gBlk257 = true := by decide +kernel

private def gBlk258 : List ℕ := [14, 10, 8, 18, 12, 22, 8, 46, 2, 10, 50, 18, 4, 48, 14, 4, 24, 56, 10, 12, 2, 12, 30, 6, 22, 8, 12, 40, 2, 28, 6, 2, 4, 8, 10, 26, 16, 20, 4, 30, 12, 2, 18, 4, 8, 6, 6, 6, 12, 12, 24, 4, 6, 14, 10, 12, 18, 12, 14, 12, 10, 24, 6, 8, 6, 4, 24, 6, 14, 112, 14, 12, 12, 10, 2, 4, 12, 2, 10, 12, 8, 6, 6, 10, 18, 18, 8, 10, 14, 10, 26, 6, 6, 4, 6, 12, 30, 2, 10, 6, 8, 6, 30, 36, 34, 8, 12, 24, 34, 2, 6, 4, 8, 6, 22, 30, 78, 2, 28, 12, 2, 12]
private lemma gBlk258_ok : checkGaps 369269 gBlk258 = true := by decide +kernel

private def gBlk259 : List ℕ := [4, 12, 32, 10, 2, 10, 24, 2, 12, 22, 14, 6, 4, 12, 2, 6, 24, 10, 8, 4, 8, 10, 12, 6, 2, 12, 6, 24, 4, 2, 28, 30, 6, 18, 8, 12, 18, 4, 36, 12, 12, 14, 30, 10, 6, 6, 24, 6, 30, 20, 18, 42, 18, 34, 6, 6, 8, 6, 12, 4, 24, 30, 2, 10, 2, 10, 6, 14, 10, 18, 14, 10, 14, 12, 10, 2, 6, 40, 14, 10, 6, 12, 18, 6, 6, 44, 18, 22, 6, 2, 6, 12, 4, 6, 12, 2, 40, 14, 4, 6, 20, 4, 8, 4, 30, 8, 10, 12, 8, 16, 14, 12, 16, 68, 4, 2, 16, 8, 16, 8, 6, 10]
private lemma gBlk259_ok : checkGaps 371083 gBlk259 = true := by decide +kernel

private def gBlk260 : List ℕ := [12, 18, 2, 10, 14, 6, 12, 12, 6, 4, 24, 6, 6, 8, 12, 4, 6, 8, 12, 12, 6, 4, 20, 16, 24, 2, 28, 2, 6, 24, 4, 12, 30, 14, 10, 18, 36, 24, 6, 14, 10, 2, 4, 6, 6, 8, 4, 2, 16, 2, 42, 18, 6, 4, 26, 12, 4, 6, 8, 4, 2, 16, 14, 54, 6, 6, 4, 24, 2, 12, 16, 36, 8, 6, 46, 8, 10, 18, 8, 4, 8, 24, 24, 4, 32, 4, 20, 6, 40, 14, 22, 2, 42, 6, 28, 6, 8, 12, 6, 12, 6, 12, 10, 20, 10, 2, 6, 16, 6, 14, 6, 4, 18, 6, 6, 14, 12, 10, 14, 4, 12, 14]
private lemma gBlk260_ok : checkGaps 372677 gBlk260 = true := by decide +kernel

private def gBlk261 : List ℕ := [16, 20, 48, 4, 2, 6, 18, 4, 12, 14, 4, 8, 30, 10, 42, 2, 4, 14, 22, 18, 30, 6, 20, 30, 16, 36, 2, 12, 16, 8, 4, 2, 4, 14, 12, 6, 10, 12, 12, 8, 10, 12, 6, 8, 10, 12, 18, 2, 10, 30, 8, 6, 10, 6, 20, 10, 14, 24, 4, 6, 2, 4, 24, 2, 10, 14, 6, 10, 24, 8, 6, 4, 2, 10, 6, 2, 6, 22, 8, 6, 6, 34, 6, 14, 4, 6, 14, 4, 2, 4, 2, 22, 2, 28, 30, 18, 8, 4, 2, 18, 16, 6, 30, 6, 2, 6, 10, 14, 28, 2, 12, 4, 6, 20, 6, 4, 6, 24, 14, 16, 8, 12]
private lemma gBlk261_ok : checkGaps 374203 gBlk261 = true := by decide +kernel

private def gBlk262 : List ℕ := [4, 20, 6, 30, 4, 2, 34, 14, 4, 12, 6, 8, 12, 34, 8, 16, 42, 2, 22, 8, 36, 4, 8, 4, 14, 4, 2, 6, 12, 18, 10, 14, 18, 16, 2, 28, 6, 14, 6, 18, 12, 16, 32, 6, 4, 42, 8, 6, 10, 44, 22, 20, 6, 18, 46, 6, 2, 6, 6, 18, 10, 18, 2, 16, 26, 4, 6, 6, 14, 6, 18, 4, 2, 6, 18, 22, 8, 12, 10, 12, 8, 28, 2, 10, 18, 6, 8, 6, 4, 8, 4, 14, 4, 6, 6, 36, 2, 6, 24, 6, 4, 2, 16, 14, 6, 42, 10, 30, 8, 12, 28, 24, 6, 8, 10, 24, 2, 10, 14, 22, 12, 26]
private lemma gBlk262_ok : checkGaps 375643 gBlk262 = true := by decide +kernel

private def gBlk263 : List ℕ := [6, 24, 4, 6, 30, 2, 10, 8, 6, 16, 2, 16, 6, 66, 12, 6, 14, 22, 8, 6, 10, 6, 14, 4, 2, 18, 12, 6, 18, 6, 10, 20, 28, 6, 24, 6, 20, 12, 12, 10, 8, 10, 12, 8, 18, 4, 12, 8, 22, 14, 24, 52, 18, 18, 12, 8, 4, 18, 30, 12, 6, 12, 26, 10, 12, 2, 12, 4, 12, 14, 30, 6, 10, 2, 12, 16, 8, 6, 6, 28, 36, 8, 18, 22, 6, 32, 10, 14, 4, 26, 10, 6, 14, 10, 18, 8, 10, 2, 12, 10, 8, 18, 10, 32, 6, 4, 12, 8, 22, 20, 6, 18, 4, 18, 14, 16, 8, 4, 2, 46, 14, 10]
private lemma gBlk263_ok : checkGaps 377257 gBlk263 = true := by decide +kernel

private def gBlk264 : List ℕ := [8, 18, 10, 12, 8, 4, 14, 10, 20, 10, 2, 4, 20, 6, 34, 8, 6, 10, 6, 20, 10, 14, 10, 6, 14, 10, 2, 10, 8, 66, 4, 6, 6, 18, 12, 14, 10, 26, 18, 4, 6, 2, 18, 16, 6, 2, 10, 8, 40, 2, 12, 18, 10, 8, 22, 2, 6, 18, 10, 26, 16, 14, 4, 12, 2, 12, 6, 4, 18, 2, 4, 24, 26, 10, 24, 6, 20, 12, 4, 6, 18, 12, 14, 6, 4, 14, 4, 32, 16, 14, 4, 2, 42, 6, 12, 12, 46, 12, 2, 10, 6, 32, 10, 8, 4, 2, 4, 24, 20, 16, 2, 18, 4, 8, 10, 2, 16, 2, 4, 30, 14, 6]
private lemma gBlk264_ok : checkGaps 378893 gBlk264 = true := by decide +kernel

private def gBlk265 : List ℕ := [34, 6, 18, 6, 6, 6, 2, 22, 20, 30, 24, 6, 28, 30, 2, 6, 12, 10, 6, 50, 6, 16, 24, 24, 20, 6, 16, 18, 2, 4, 24, 2, 10, 2, 28, 8, 12, 22, 6, 14, 6, 6, 18, 10, 8, 18, 10, 14, 10, 6, 20, 6, 64, 2, 12, 28, 12, 2, 10, 6, 14, 34, 2, 12, 18, 4, 20, 4, 24, 2, 4, 6, 6, 12, 12, 6, 20, 4, 18, 6, 14, 6, 22, 14, 4, 2, 4, 8, 18, 10, 38, 22, 2, 6, 22, 14, 24, 10, 6, 24, 2, 10, 8, 4, 30, 2, 24, 24, 12, 6, 52, 6, 20, 6, 6, 28, 12, 2, 10, 2, 18, 16]
private lemma gBlk265_ok : checkGaps 380383 gBlk265 = true := by decide +kernel

private def gBlk266 : List ℕ := [24, 8, 4, 14, 16, 14, 46, 8, 18, 40, 2, 10, 12, 14, 4, 32, 28, 20, 6, 6, 10, 18, 36, 2, 28, 6, 30, 14, 4, 8, 22, 8, 4, 14, 12, 4, 6, 12, 20, 10, 12, 6, 12, 2, 30, 10, 6, 18, 2, 18, 4, 12, 6, 8, 24, 6, 6, 30, 4, 14, 6, 4, 2, 10, 36, 14, 6, 22, 18, 20, 12, 12, 6, 12, 10, 18, 8, 4, 2, 16, 2, 6, 6, 30, 4, 6, 18, 8, 40, 2, 40, 6, 14, 10, 6, 6, 18, 26, 24, 22, 6, 18, 2, 10, 30, 24, 6, 30, 2, 6, 6, 16, 8, 16, 14, 22, 2, 12, 4, 6, 18, 6]
private lemma gBlk266_ok : checkGaps 382037 gBlk266 = true := by decide +kernel

private def gBlk267 : List ℕ := [2, 22, 2, 10, 30, 6, 24, 6, 8, 10, 14, 6, 10, 6, 8, 12, 4, 2, 30, 22, 18, 8, 6, 18, 10, 12, 6, 14, 4, 14, 16, 12, 20, 12, 6, 12, 10, 18, 6, 20, 10, 8, 6, 16, 14, 6, 10, 24, 20, 6, 4, 2, 18, 10, 2, 10, 2, 16, 14, 12, 16, 8, 16, 20, 4, 30, 32, 4, 6, 2, 6, 10, 12, 24, 14, 30, 4, 8, 10, 12, 8, 4, 18, 32, 18, 6, 4, 18, 14, 4, 14, 6, 16, 6, 38, 4, 6, 14, 6, 4, 38, 18, 6, 6, 22, 20, 12, 28, 12, 14, 12, 18, 12, 10, 2, 6, 22, 18, 2, 10, 2, 12]
private lemma gBlk267_ok : checkGaps 383657 gBlk267 = true := by decide +kernel

private def gBlk268 : List ℕ := [6, 12, 22, 6, 24, 26, 12, 6, 12, 10, 2, 30, 6, 4, 20, 28, 12, 2, 4, 6, 14, 16, 38, 10, 12, 8, 18, 12, 6, 22, 12, 2, 6, 10, 2, 6, 10, 14, 10, 8, 18, 4, 2, 46, 30, 2, 30, 12, 10, 18, 6, 14, 6, 6, 16, 18, 20, 4, 6, 20, 12, 4, 24, 24, 6, 20, 22, 2, 6, 4, 32, 10, 24, 2, 10, 2, 12, 6, 4, 6, 2, 12, 46, 8, 6, 4, 12, 14, 16, 18, 2, 4, 26, 4, 6, 24, 6, 2, 10, 2, 18, 10, 2, 16, 2, 6, 34, 18, 12, 20, 16, 6, 6, 20, 18, 22, 2, 10, 8, 12, 6, 4]
private lemma gBlk268_ok : checkGaps 385153 gBlk268 = true := by decide +kernel

private def gBlk269 : List ℕ := [26, 12, 4, 20, 6, 4, 8, 16, 30, 32, 30, 12, 36, 4, 30, 6, 36, 14, 10, 2, 4, 14, 10, 14, 16, 24, 6, 6, 6, 20, 28, 14, 10, 8, 4, 14, 10, 2, 4, 24, 26, 10, 6, 12, 26, 6, 16, 12, 30, 26, 6, 30, 4, 12, 14, 30, 10, 6, 20, 22, 26, 10, 26, 10, 8, 10, 18, 18, 2, 4, 24, 14, 6, 16, 6, 14, 18, 10, 8, 40, 14, 4, 54, 2, 4, 36, 14, 4, 2, 4, 32, 42, 6, 10, 14, 18, 10, 2, 6, 16, 26, 4, 6, 8, 4, 2, 4, 24, 20, 6, 16, 6, 14, 4, 24, 12, 6, 32, 12, 6, 4, 18]
private lemma gBlk269_ok : checkGaps 386651 gBlk269 = true := by decide +kernel

private def gBlk270 : List ℕ := [12, 56, 12, 6, 4, 2, 6, 10, 20, 10, 12, 26, 6, 48, 30, 6, 16, 18, 2, 4, 2, 12, 16, 30, 20, 4, 8, 4, 20, 10, 14, 22, 20, 12, 6, 4, 2, 28, 2, 4, 24, 2, 28, 12, 20, 4, 2, 12, 6, 10, 26, 6, 10, 12, 6, 24, 8, 12, 6, 4, 2, 16, 30, 8, 4, 38, 4, 14, 10, 2, 4, 54, 12, 12, 18, 2, 36, 10, 14, 18, 4, 24, 6, 14, 4, 2, 6, 22, 2, 4, 2, 10, 12, 30, 8, 22, 8, 4, 24, 12, 14, 10, 20, 6, 12, 12, 10, 8, 6, 22, 20, 10, 18, 24, 6, 6, 8, 12, 4, 14, 6, 6]
private lemma gBlk270_ok : checkGaps 388391 gBlk270 = true := by decide +kernel

private def gBlk271 : List ℕ := [4, 14, 10, 8, 10, 2, 42, 24, 10, 6, 14, 4, 6, 2, 4, 6, 32, 6, 4, 30, 2, 6, 10, 2, 12, 40, 18, 8, 18, 16, 20, 4, 6, 6, 8, 6, 16, 2, 16, 6, 6, 2, 12, 4, 12, 14, 16, 8, 4, 2, 6, 4, 24, 12, 14, 28, 66, 6, 18, 2, 30, 4, 14, 6, 10, 2, 4, 8, 12, 18, 10, 18, 12, 8, 22, 18, 8, 6, 6, 4, 60, 6, 2, 6, 22, 2, 18, 10, 2, 10, 18, 8, 6, 4, 6, 30, 14, 16, 18, 8, 4, 14, 22, 18, 2, 12, 16, 2, 24, 10, 8, 10, 30, 6, 14, 16, 6, 6, 8, 6, 4, 2]
private lemma gBlk271_ok : checkGaps 389953 gBlk271 = true := by decide +kernel

private def gBlk272 : List ℕ := [4, 38, 10, 2, 34, 32, 18, 16, 26, 34, 6, 8, 4, 8, 22, 18, 12, 2, 18, 6, 16, 6, 12, 2, 4, 32, 12, 16, 6, 24, 14, 12, 6, 10, 2, 12, 4, 14, 18, 22, 6, 20, 12, 12, 22, 20, 6, 10, 18, 12, 2, 10, 2, 18, 12, 6, 4, 6, 18, 24, 8, 4, 8, 12, 6, 12, 10, 2, 4, 2, 10, 2, 16, 2, 22, 12, 6, 8, 4, 12, 20, 6, 34, 14, 6, 24, 6, 4, 12, 14, 16, 12, 12, 6, 20, 24, 6, 12, 18, 18, 16, 6, 30, 24, 14, 4, 18, 2, 6, 36, 4, 2, 18, 4, 6, 12, 2, 6, 22, 14, 18, 12]
private lemma gBlk272_ok : checkGaps 391399 gBlk272 = true := by decide +kernel

private def gBlk273 : List ℕ := [4, 2, 28, 6, 6, 12, 2, 24, 6, 4, 14, 28, 14, 4, 2, 4, 14, 6, 6, 12, 16, 6, 14, 4, 20, 6, 4, 12, 6, 32, 6, 10, 14, 16, 12, 2, 10, 20, 30, 12, 4, 6, 18, 2, 10, 38, 22, 6, 8, 30, 4, 18, 2, 10, 6, 14, 6, 4, 2, 4, 6, 18, 18, 8, 12, 18, 4, 6, 6, 14, 12, 4, 8, 6, 12, 10, 12, 18, 18, 50, 6, 4, 2, 4, 8, 30, 18, 10, 2, 16, 14, 16, 12, 8, 10, 12, 20, 10, 14, 10, 26, 24, 6, 24, 4, 12, 18, 14, 10, 12, 18, 8, 10, 12, 20, 28, 8, 30, 6, 4, 2, 24]
private lemma gBlk273_ok : checkGaps 392923 gBlk273 = true := by decide +kernel

private def gBlk274 : List ℕ := [16, 2, 42, 28, 8, 12, 6, 16, 6, 20, 22, 6, 2, 22, 18, 12, 2, 4, 6, 30, 26, 18, 4, 6, 2, 4, 6, 8, 12, 28, 24, 2, 4, 2, 10, 8, 24, 18, 18, 34, 12, 20, 4, 2, 12, 6, 6, 30, 4, 12, 8, 22, 20, 4, 14, 4, 2, 6, 18, 4, 6, 12, 14, 16, 2, 10, 30, 12, 8, 10, 12, 14, 6, 10, 6, 12, 2, 54, 6, 24, 22, 2, 12, 6, 4, 6, 32, 18, 4, 20, 4, 6, 38, 16, 14, 10, 6, 30, 14, 6, 10, 14, 18, 18, 4, 8, 18, 36, 46, 2, 22, 14, 4, 6, 12, 12, 32, 6, 12, 30, 28, 2]
private lemma gBlk274_ok : checkGaps 394393 gBlk274 = true := by decide +kernel

private def gBlk275 : List ℕ := [10, 2, 18, 18, 12, 12, 4, 12, 38, 16, 8, 16, 2, 4, 14, 22, 8, 12, 10, 24, 6, 2, 10, 12, 26, 4, 20, 4, 2, 34, 14, 10, 6, 6, 30, 30, 14, 4, 6, 8, 6, 16, 14, 4, 20, 18, 4, 6, 2, 6, 10, 20, 12, 24, 6, 4, 6, 14, 100, 38, 10, 2, 4, 32, 12, 6, 6, 4, 6, 18, 12, 14, 16, 14, 10, 14, 6, 6, 10, 20, 6, 28, 24, 2, 28, 2, 28, 6, 6, 14, 16, 6, 24, 6, 8, 4, 2, 34, 14, 6, 4, 12, 6, 48, 2, 4, 26, 10, 20, 4, 24, 2, 22, 2, 4, 2, 18, 22, 2, 6, 36, 10]
private lemma gBlk275_ok : checkGaps 396031 gBlk275 = true := by decide +kernel

private def gBlk276 : List ℕ := [30, 14, 10, 24, 2, 6, 22, 2, 4, 2, 4, 36, 8, 4, 18, 20, 18, 30, 10, 14, 18, 12, 12, 10, 8, 30, 12, 6, 4, 6, 14, 6, 4, 14, 10, 26, 4, 2, 10, 14, 6, 22, 36, 6, 6, 8, 22, 12, 6, 6, 14, 16, 8, 12, 16, 2, 6, 6, 4, 12, 24, 14, 10, 6, 18, 18, 8, 4, 2, 4, 14, 18, 30, 4, 6, 8, 12, 12, 10, 18, 2, 10, 6, 42, 12, 2, 10, 18, 18, 2, 28, 12, 42, 6, 2, 12, 24, 6, 24, 16, 14, 4, 12, 8, 28, 8, 12, 34, 8, 12, 16, 8, 4, 8, 18, 4, 6, 24, 6, 12, 2, 12]
private lemma gBlk276_ok : checkGaps 397643 gBlk276 = true := by decide +kernel

private def gBlk277 : List ℕ := [10, 8, 16, 24, 6, 12, 2, 22, 8, 6, 4, 2, 70, 26, 10, 2, 10, 2, 6, 24, 6, 34, 8, 10, 2, 6, 24, 4, 14, 16, 14, 6, 6, 4, 14, 12, 4, 26, 4, 20, 10, 12, 2, 28, 8, 4, 8, 18, 4, 8, 12, 6, 6, 58, 2, 18, 16, 12, 12, 2, 24, 4, 12, 26, 4, 6, 20, 22, 2, 18, 16, 2, 18, 6, 16, 14, 28, 6, 30, 12, 8, 10, 20, 6, 4, 2, 12, 16, 14, 6, 10, 6, 8, 10, 8, 42, 10, 18, 8, 12, 12, 16, 14, 10, 42, 36, 20, 18, 4, 6, 12, 24, 8, 6, 22, 2, 22, 8, 10, 2, 16, 14]
private lemma gBlk277_ok : checkGaps 399163 gBlk277 = true := by decide +kernel

private def gBlk278 : List ℕ := [6, 64, 14, 12, 4, 6, 12, 32, 24, 4, 12, 6, 14, 34, 20, 12, 10, 14, 4, 12, 8, 10, 14, 12, 6, 42, 12, 6, 22, 8, 22, 6, 6, 36, 8, 22, 2, 10, 8, 12, 6, 24, 10, 12, 14, 4, 6, 56, 4, 30, 12, 18, 2, 12, 16, 20, 6, 34, 2, 22, 18, 2, 18, 18, 4, 32, 28, 2, 36, 4, 14, 12, 22, 6, 20, 16, 6, 8, 22, 14, 4, 2, 22, 6, 6, 30, 6, 8, 6, 6, 4, 18, 18, 2, 16, 24, 2, 4, 2, 58, 24, 2, 16, 14, 10, 14, 22, 8, 6, 16, 2, 10, 2, 16, 2, 10, 8, 4, 20, 16, 24, 44]
private lemma gBlk278_ok : checkGaps 400753 gBlk278 = true := by decide +kernel

private def gBlk279 : List ℕ := [16, 8, 6, 10, 2, 12, 10, 8, 22, 2, 4, 6, 8, 12, 18, 60, 6, 42, 12, 6, 4, 2, 4, 2, 28, 6, 14, 6, 24, 4, 8, 4, 6, 12, 42, 20, 4, 2, 42, 10, 2, 34, 6, 6, 8, 4, 2, 16, 18, 6, 30, 8, 18, 4, 18, 38, 22, 2, 10, 8, 6, 22, 12, 8, 18, 4, 8, 24, 6, 18, 4, 42, 6, 44, 16, 12, 26, 10, 2, 4, 14, 10, 14, 12, 4, 14, 28, 12, 18, 2, 6, 16, 14, 4, 8, 28, 26, 4, 30, 12, 2, 18, 12, 6, 10, 12, 12, 32, 18, 6, 12, 10, 2, 12, 16, 2, 6, 4, 8, 22, 30, 18]
private lemma gBlk279_ok : checkGaps 402487 gBlk279 = true := by decide +kernel

private def gBlk280 : List ℕ := [14, 6, 4, 38, 6, 10, 12, 2, 6, 16, 8, 28, 2, 16, 2, 4, 18, 18, 12, 2, 34, 24, 6, 2, 10, 20, 4, 6, 2, 18, 12, 22, 6, 8, 10, 6, 14, 4, 2, 6, 18, 40, 74, 22, 6, 14, 60, 6, 4, 36, 8, 10, 6, 6, 2, 90, 10, 8, 10, 8, 4, 2, 18, 10, 18, 8, 10, 2, 22, 2, 16, 2, 52, 14, 22, 20, 12, 10, 6, 12, 2, 6, 6, 16, 8, 10, 12, 24, 18, 2, 4, 26, 28, 6, 6, 24, 2, 34, 14, 4, 6, 2, 22, 6, 2, 12, 12, 24, 22, 8, 4, 30, 18, 8, 10, 2, 4, 6, 12, 2, 6, 10]
private lemma gBlk280_ok : checkGaps 404099 gBlk280 = true := by decide +kernel

private def gBlk281 : List ℕ := [12, 18, 14, 4, 14, 18, 18, 10, 2, 28, 6, 6, 2, 22, 8, 16, 30, 2, 10, 8, 22, 2, 6, 16, 14, 10, 30, 6, 20, 24, 6, 46, 2, 6, 6, 24, 40, 6, 14, 4, 38, 4, 14, 4, 8, 10, 12, 20, 16, 6, 20, 24, 34, 18, 2, 6, 6, 4, 14, 16, 12, 2, 12, 4, 2, 4, 8, 40, 2, 16, 12, 12, 24, 2, 18, 12, 10, 50, 18, 4, 6, 20, 22, 14, 10, 24, 44, 18, 12, 12, 30, 24, 12, 24, 36, 18, 12, 4, 24, 2, 12, 12, 4, 12, 2, 12, 16, 8, 6, 10, 14, 4, 8, 12, 6, 4, 26, 10, 2, 10, 8, 6]
private lemma gBlk281_ok : checkGaps 405719 gBlk281 = true := by decide +kernel

private def gBlk282 : List ℕ := [18, 36, 34, 12, 6, 12, 2, 6, 12, 6, 40, 6, 6, 8, 12, 22, 12, 6, 12, 6, 12, 30, 8, 6, 4, 6, 18, 6, 36, 6, 2, 10, 6, 14, 12, 10, 14, 4, 18, 14, 6, 18, 6, 24, 12, 10, 2, 6, 16, 18, 8, 22, 8, 22, 6, 14, 36, 4, 6, 32, 4, 24, 6, 6, 2, 6, 6, 6, 12, 10, 12, 8, 12, 28, 26, 4, 6, 14, 18, 10, 14, 10, 14, 4, 2, 4, 24, 8, 10, 12, 6, 36, 6, 14, 10, 44, 16, 8, 6, 6, 16, 18, 12, 2, 10, 2, 10, 6, 24, 20, 6, 4, 14, 16, 6, 8, 24, 16, 12, 42, 2, 10]
private lemma gBlk282_ok : checkGaps 407383 gBlk282 = true := by decide +kernel

private def gBlk283 : List ℕ := [20, 10, 6, 12, 8, 18, 10, 14, 6, 6, 10, 20, 6, 12, 18, 22, 32, 10, 14, 10, 30, 20, 22, 2, 6, 4, 18, 2, 36, 6, 4, 12, 2, 18, 10, 12, 6, 32, 4, 8, 22, 8, 6, 6, 16, 18, 6, 6, 14, 30, 6, 10, 8, 12, 30, 18, 34, 2, 16, 2, 12, 6, 4, 20, 16, 8, 4, 32, 4, 6, 8, 10, 20, 6, 12, 10, 2, 6, 4, 8, 24, 10, 8, 10, 6, 20, 6, 6, 10, 20, 34, 24, 6, 24, 2, 22, 2, 6, 22, 2, 30, 28, 2, 6, 4, 14, 22, 2, 18, 18, 6, 16, 2, 12, 6, 24, 4, 6, 8, 10, 2, 40]
private lemma gBlk283_ok : checkGaps 408923 gBlk283 = true := by decide +kernel

private def gBlk284 : List ℕ := [8, 16, 12, 2, 6, 10, 6, 6, 32, 10, 26, 30, 4, 2, 6, 22, 8, 12, 16, 14, 16, 14, 10, 6, 2, 10, 24, 6, 12, 6, 12, 14, 24, 42, 4, 26, 24, 30, 16, 2, 6, 4, 2, 18, 10, 8, 18, 4, 12, 18, 12, 6, 8, 16, 14, 10, 26, 4, 14, 22, 8, 10, 2, 6, 28, 24, 26, 10, 14, 10, 8, 30, 12, 22, 6, 20, 4, 6, 12, 12, 24, 2, 28, 6, 6, 8, 6, 6, 22, 2, 4, 20, 4, 26, 12, 4, 20, 4, 2, 12, 6, 10, 2, 4, 8, 28, 20, 10, 12, 2, 10, 8, 42, 36, 4, 14, 4, 6, 20, 24, 10, 6]
private lemma gBlk284_ok : checkGaps 410453 gBlk284 = true := by decide +kernel

private def gBlk285 : List ℕ := [12, 12, 2, 4, 2, 12, 16, 6, 8, 18, 10, 14, 4, 6, 14, 10, 14, 16, 2, 4, 8, 10, 2, 6, 30, 4, 20, 4, 12, 14, 30, 6, 4, 44, 10, 14, 46, 6, 18, 6, 6, 44, 24, 6, 4, 18, 2, 12, 6, 10, 8, 10, 2, 12, 12, 4, 50, 22, 32, 22, 14, 24, 18, 10, 32, 10, 2, 36, 4, 6, 18, 20, 22, 18, 6, 20, 16, 2, 10, 6, 2, 4, 18, 2, 16, 12, 2, 16, 8, 16, 14, 4, 6, 26, 10, 8, 12, 4, 26, 6, 54, 58, 6, 12, 14, 18, 16, 44, 6, 6, 4, 14, 6, 22, 8, 10, 32, 24, 28, 2, 6, 22]
private lemma gBlk285_ok : checkGaps 412007 gBlk285 = true := by decide +kernel

private def gBlk286 : List ℕ := [2, 6, 18, 16, 6, 20, 4, 24, 20, 22, 14, 4, 2, 10, 8, 24, 12, 28, 30, 32, 4, 2, 12, 18, 4, 8, 16, 6, 14, 4, 6, 2, 22, 26, 22, 20, 4, 6, 8, 4, 20, 18, 10, 8, 6, 28, 2, 16, 2, 16, 14, 6, 16, 6, 8, 16, 18, 2, 18, 6, 4, 6, 20, 16, 18, 18, 14, 6, 12, 6, 30, 4, 18, 12, 2, 10, 24, 2, 4, 8, 6, 6, 4, 2, 12, 10, 6, 26, 4, 2, 4, 6, 14, 10, 6, 24, 24, 14, 18, 4, 6, 14, 10, 6, 20, 10, 12, 6, 14, 22, 18, 8, 22, 8, 4, 14, 10, 12, 2, 22, 8, 6]
private lemma gBlk286_ok : checkGaps 413711 gBlk286 = true := by decide +kernel

private def gBlk287 : List ℕ := [6, 6, 12, 16, 2, 12, 12, 18, 22, 18, 2, 46, 24, 36, 2, 10, 18, 18, 20, 22, 8, 12, 18, 10, 6, 20, 10, 6, 8, 10, 26, 4, 2, 18, 4, 12, 8, 10, 8, 4, 14, 4, 6, 20, 4, 8, 30, 24, 4, 12, 2, 18, 4, 38, 12, 6, 22, 30, 6, 12, 2, 6, 6, 6, 10, 14, 6, 12, 12, 48, 6, 12, 18, 40, 2, 4, 6, 8, 34, 18, 20, 4, 6, 8, 6, 18, 10, 42, 26, 28, 2, 4, 6, 2, 6, 6, 4, 2, 22, 2, 16, 14, 4, 14, 6, 4, 2, 10, 18, 12, 30, 6, 14, 28, 2, 6, 30, 18, 16, 26, 42, 36]
private lemma gBlk287_ok : checkGaps 415147 gBlk287 = true := by decide +kernel

private def gBlk288 : List ℕ := [24, 12, 6, 10, 2, 22, 8, 6, 60, 10, 6, 26, 18, 10, 2, 4, 14, 52, 8, 16, 6, 8, 6, 28, 8, 4, 8, 6, 4, 12, 14, 10, 12, 12, 20, 12, 10, 18, 6, 14, 6, 34, 6, 2, 4, 36, 18, 14, 6, 22, 12, 2, 16, 2, 12, 18, 12, 6, 18, 4, 2, 34, 6, 8, 12, 6, 22, 20, 28, 2, 6, 4, 2, 4, 14, 12, 10, 20, 18, 10, 18, 24, 6, 12, 2, 16, 32, 10, 6, 6, 6, 2, 22, 14, 10, 2, 18, 4, 12, 8, 18, 4, 6, 8, 22, 20, 28, 12, 8, 4, 8, 10, 8, 12, 40, 14, 6, 10, 14, 18, 10, 6]
private lemma gBlk288_ok : checkGaps 416797 gBlk288 = true := by decide +kernel

private def gBlk289 : List ℕ := [2, 4, 6, 2, 6, 16, 8, 10, 32, 4, 20, 12, 12, 22, 18, 42, 6, 38, 4, 2, 28, 2, 4, 20, 10, 32, 10, 12, 18, 12, 12, 8, 12, 4, 6, 6, 12, 2, 6, 18, 6, 6, 12, 6, 4, 12, 6, 20, 12, 6, 6, 6, 22, 20, 6, 6, 4, 50, 4, 2, 4, 2, 28, 54, 6, 14, 10, 12, 6, 2, 10, 30, 18, 12, 20, 10, 6, 6, 14, 12, 22, 32, 18, 16, 6, 6, 14, 6, 10, 8, 6, 4, 6, 8, 22, 14, 10, 20, 4, 2, 4, 12, 12, 6, 2, 4, 6, 14, 28, 36, 6, 8, 10, 32, 10, 24, 12, 2, 10, 2, 18, 6]
private lemma gBlk289_ok : checkGaps 418337 gBlk289 = true := by decide +kernel

private def gBlk290 : List ℕ := [4, 42, 20, 28, 6, 2, 4, 20, 6, 40, 2, 28, 8, 4, 6, 26, 24, 6, 46, 14, 28, 2, 28, 20, 12, 10, 6, 2, 22, 14, 6, 4, 2, 4, 8, 10, 8, 4, 8, 6, 16, 14, 22, 2, 18, 18, 10, 12, 2, 18, 4, 18, 30, 6, 12, 2, 22, 6, 14, 58, 6, 6, 8, 40, 6, 6, 14, 12, 10, 2, 18, 4, 6, 2, 40, 2, 4, 2, 40, 20, 10, 12, 26, 10, 20, 12, 10, 14, 4, 12, 30, 2, 12, 10, 18, 2, 10, 14, 12, 4, 14, 4, 8, 18, 34, 32, 6, 24, 10, 18, 8, 10, 12, 20, 16, 12, 8, 6, 10, 20, 6, 10]
private lemma gBlk290_ok : checkGaps 419827 gBlk290 = true := by decide +kernel

private def gBlk291 : List ℕ := [2, 12, 10, 8, 16, 42, 48, 2, 12, 12, 6, 4, 14, 4, 30, 6, 2, 4, 6, 2, 6, 10, 12, 2, 42, 18, 6, 24, 16, 44, 16, 6, 30, 30, 14, 10, 32, 12, 16, 6, 6, 8, 6, 4, 2, 10, 2, 10, 2, 16, 8, 4, 42, 20, 6, 22, 8, 4, 6, 18, 20, 4, 18, 2, 10, 18, 14, 10, 6, 8, 16, 14, 24, 22, 6, 20, 58, 12, 2, 6, 6, 4, 6, 8, 40, 6, 30, 32, 12, 6, 4, 38, 4, 6, 2, 28, 8, 6, 24, 30, 4, 6, 2, 10, 2, 12, 4, 2, 12, 12, 4, 42, 18, 14, 12, 6, 24, 10, 8, 6, 16, 8]
private lemma gBlk291_ok : checkGaps 421469 gBlk291 = true := by decide +kernel

private def gBlk292 : List ℕ := [6, 6, 6, 12, 6, 6, 40, 6, 12, 18, 12, 8, 4, 18, 6, 2, 18, 4, 6, 2, 10, 8, 16, 18, 6, 42, 14, 10, 14, 4, 8, 18, 4, 2, 6, 12, 16, 6, 6, 32, 6, 10, 2, 22, 6, 14, 16, 32, 18, 30, 10, 6, 14, 22, 2, 12, 6, 10, 2, 10, 12, 20, 24, 6, 6, 10, 14, 4, 44, 18, 12, 16, 12, 2, 10, 2, 4, 12, 8, 10, 42, 12, 2, 10, 14, 4, 8, 10, 8, 10, 6, 6, 18, 12, 24, 8, 12, 4, 14, 6, 4, 2, 40, 18, 8, 4, 8, 46, 26, 6, 4, 18, 20, 10, 12, 26, 18, 10, 2, 10, 14, 4]
private lemma gBlk292_ok : checkGaps 423091 gBlk292 = true := by decide +kernel

private def gBlk293 : List ℕ := [20, 4, 38, 22, 6, 12, 8, 6, 16, 18, 2, 28, 12, 2, 6, 34, 6, 2, 10, 12, 2, 6, 12, 6, 22, 2, 12, 6, 4, 26, 22, 6, 30, 6, 24, 12, 18, 2, 12, 12, 18, 6, 16, 24, 2, 40, 8, 10, 26, 4, 14, 22, 6, 2, 10, 6, 12, 8, 12, 4, 30, 14, 10, 6, 24, 2, 4, 18, 2, 28, 2, 16, 12, 18, 2, 12, 16, 14, 28, 12, 6, 32, 12, 28, 20, 12, 66, 4, 8, 10, 12, 6, 18, 2, 12, 6, 4, 8, 10, 20, 4, 8, 28, 20, 18, 10, 2, 18, 4, 50, 12, 4, 12, 2, 12, 28, 30, 2, 30, 4, 14, 18]
private lemma gBlk293_ok : checkGaps 424577 gBlk293 = true := by decide +kernel

private def gBlk294 : List ℕ := [4, 20, 34, 14, 10, 8, 12, 22, 30, 6, 12, 6, 14, 6, 42, 18, 40, 14, 10, 2, 10, 20, 28, 20, 6, 4, 20, 30, 6, 10, 2, 22, 6, 2, 4, 14, 4, 2, 10, 6, 8, 12, 42, 18, 4, 8, 18, 4, 20, 4, 2, 12, 10, 30, 2, 24, 4, 12, 26, 4, 24, 2, 4, 6, 2, 22, 14, 34, 18, 12, 32, 24, 4, 2, 4, 2, 30, 4, 24, 2, 18, 6, 18, 18, 10, 2, 22, 14, 4, 2, 6, 4, 6, 8, 4, 6, 20, 36, 4, 6, 6, 12, 38, 12, 6, 22, 2, 60, 30, 6, 6, 4, 6, 18, 30, 6, 2, 24, 36, 10, 18, 2]
private lemma gBlk294_ok : checkGaps 426229 gBlk294 = true := by decide +kernel

private def gBlk295 : List ℕ := [4, 30, 6, 20, 10, 2, 6, 10, 2, 22, 2, 4, 6, 20, 4, 6, 6, 2, 6, 36, 10, 44, 6, 4, 2, 12, 6, 6, 4, 44, 6, 4, 18, 2, 22, 24, 2, 4, 36, 14, 16, 32, 10, 18, 42, 2, 16, 14, 6, 22, 8, 12, 6, 6, 4, 2, 10, 50, 4, 6, 18, 6, 8, 6, 6, 10, 38, 10, 18, 18, 20, 4, 6, 2, 24, 10, 8, 12, 10, 26, 52, 6, 20, 30, 10, 26, 40, 18, 8, 10, 8, 10, 2, 22, 20, 16, 14, 6, 6, 4, 14, 18, 12, 6, 4, 2, 46, 18, 2, 12, 6, 22, 8, 12, 4, 14, 4, 18, 14, 4, 2, 18]
private lemma gBlk295_ok : checkGaps 427879 gBlk295 = true := by decide +kernel

private def gBlk296 : List ℕ := [10, 6, 6, 2, 10, 8, 18, 4, 12, 18, 6, 2, 10, 32, 12, 16, 2, 12, 4, 2, 4, 18, 18, 8, 4, 2, 40, 18, 6, 20, 6, 4, 24, 2, 28, 6, 2, 10, 2, 6, 4, 6, 12, 2, 6, 6, 10, 18, 2, 18, 16, 2, 4, 6, 38, 4, 20, 10, 2, 28, 18, 8, 46, 66, 8, 10, 2, 10, 14, 16, 14, 10, 14, 36, 18, 16, 6, 20, 34, 12, 12, 2, 4, 26, 10, 18, 8, 10, 12, 2, 46, 14, 28, 6, 2, 10, 14, 16, 2, 6, 4, 2, 16, 14, 6, 10, 12, 8, 4, 18, 6, 14, 12, 6, 4, 8, 6, 10, 2, 12, 28, 8]
private lemma gBlk296_ok : checkGaps 429487 gBlk296 = true := by decide +kernel

private def gBlk297 : List ℕ := [22, 2, 6, 12, 18, 4, 8, 18, 4, 12, 14, 6, 16, 8, 34, 6, 6, 20, 18, 12, 10, 6, 18, 14, 6, 10, 2, 18, 10, 14, 18, 10, 24, 6, 8, 4, 18, 24, 6, 12, 6, 2, 30, 34, 8, 12, 34, 14, 16, 6, 8, 6, 4, 36, 2, 4, 8, 22, 14, 22, 2, 28, 18, 20, 4, 2, 4, 24, 2, 24, 6, 4, 2, 12, 6, 4, 12, 8, 18, 4, 14, 36, 10, 8, 6, 16, 8, 6, 6, 10, 6, 8, 6, 24, 24, 16, 2, 4, 6, 12, 2, 4, 32, 4, 24, 14, 10, 26, 4, 6, 14, 16, 6, 14, 6, 6, 10, 14, 16, 2, 10, 12]
private lemma gBlk297_ok : checkGaps 430957 gBlk297 = true := by decide +kernel

private def gBlk298 : List ℕ := [20, 4, 12, 8, 22, 12, 8, 4, 8, 16, 12, 18, 2, 10, 8, 10, 2, 24, 18, 6, 22, 2, 52, 8, 6, 10, 6, 6, 32, 12, 4, 2, 34, 14, 10, 12, 24, 14, 16, 8, 28, 2, 18, 4, 6, 14, 30, 16, 2, 10, 12, 6, 8, 6, 6, 18, 6, 18, 10, 36, 6, 8, 6, 22, 12, 8, 4, 6, 2, 6, 4, 20, 18, 10, 18, 14, 6, 4, 8, 4, 20, 6, 22, 8, 10, 14, 16, 2, 30, 6, 6, 36, 22, 6, 30, 20, 6, 6, 12, 10, 2, 10, 6, 2, 22, 20, 6, 18, 12, 18, 4, 6, 26, 4, 30, 12, 2, 16, 6, 6, 42, 12]
private lemma gBlk298_ok : checkGaps 432413 gBlk298 = true := by decide +kernel

private def gBlk299 : List ℕ := [20, 4, 14, 28, 2, 18, 10, 42, 6, 20, 4, 2, 4, 24, 26, 12, 12, 10, 8, 12, 16, 6, 6, 12, 6, 26, 4, 6, 8, 12, 24, 6, 10, 14, 6, 4, 2, 18, 4, 20, 6, 22, 2, 10, 8, 22, 8, 12, 40, 2, 10, 20, 4, 14, 36, 12, 24, 6, 10, 18, 2, 24, 18, 22, 20, 4, 6, 8, 6, 4, 8, 10, 8, 10, 6, 8, 28, 12, 2, 4, 6, 6, 8, 10, 6, 14, 4, 8, 48, 4, 18, 44, 4, 2, 22, 8, 4, 8, 10, 18, 2, 6, 4, 30, 2, 24, 10, 6, 14, 6, 4, 20, 10, 26, 6, 10, 12, 26, 4, 2, 16, 8]
private lemma gBlk299_ok : checkGaps 433943 gBlk299 = true := by decide +kernel

private def gBlk300 : List ℕ := [10, 2, 12, 30, 22, 26, 12, 12, 6, 4, 6, 2, 6, 6, 10, 26, 4, 14, 4, 6, 2, 4, 8, 18, 30, 22, 2, 6, 12, 12, 6, 10, 38, 22, 8, 10, 2, 22, 8, 4, 14, 6, 10, 24, 2, 24, 10, 14, 6, 10, 14, 34, 20, 6, 4, 6, 30, 20, 4, 6, 14, 10, 36, 14, 22, 20, 6, 4, 8, 16, 2, 4, 30, 14, 42, 18, 10, 12, 20, 4, 14, 4, 2, 24, 16, 6, 2, 16, 2, 22, 20, 16, 14, 6, 22, 2, 22, 14, 6, 24, 10, 2, 10, 2, 16, 44, 10, 8, 12, 10, 12, 18, 18, 24, 44, 6, 4, 6, 6, 14, 6, 12]
private lemma gBlk300_ok : checkGaps 435427 gBlk300 = true := by decide +kernel

private def gBlk301 : List ℕ := [22, 38, 6, 6, 10, 18, 2, 24, 4, 8, 4, 6, 32, 10, 18, 18, 6, 20, 10, 6, 8, 6, 28, 30, 6, 6, 24, 2, 12, 12, 54, 4, 2, 24, 4, 8, 10, 8, 6, 6, 4, 14, 30, 42, 12, 10, 2, 24, 4, 6, 6, 26, 10, 14, 10, 18, 38, 10, 18, 12, 12, 6, 14, 28, 14, 24, 6, 6, 18, 24, 16, 12, 18, 2, 42, 40, 2, 10, 26, 34, 8, 12, 10, 8, 12, 6, 12, 10, 6, 14, 12, 16, 12, 36, 14, 10, 8, 10, 20, 4, 24, 12, 20, 18, 4, 2, 4, 6, 18, 18, 20, 12, 10, 12, 8, 6, 24, 6, 4, 30, 6, 14]
private lemma gBlk301_ok : checkGaps 437011 gBlk301 = true := by decide +kernel

private def gBlk302 : List ℕ := [12, 28, 8, 24, 34, 2, 4, 14, 6, 16, 8, 10, 12, 14, 24, 4, 12, 8, 6, 12, 4, 6, 18, 2, 54, 18, 42, 10, 8, 16, 6, 8, 12, 16, 18, 36, 20, 6, 10, 14, 36, 10, 8, 10, 14, 28, 12, 6, 2, 12, 18, 4, 8, 22, 18, 8, 22, 18, 8, 6, 4, 6, 18, 12, 18, 8, 22, 6, 20, 6, 4, 12, 14, 6, 24, 6, 4, 8, 10, 6, 12, 12, 12, 26, 4, 8, 6, 16, 8, 12, 16, 30, 12, 8, 4, 8, 10, 18, 14, 16, 8, 40, 6, 8, 30, 28, 12, 6, 2, 4, 20, 4, 14, 6, 12, 22, 8, 12, 22, 8, 18, 4]
private lemma gBlk302_ok : checkGaps 438721 gBlk302 = true := by decide +kernel

private def gBlk303 : List ℕ := [6, 8, 24, 12, 6, 4, 6, 32, 10, 2, 28, 26, 4, 6, 2, 18, 10, 6, 6, 2, 16, 2, 10, 2, 60, 10, 2, 16, 8, 4, 2, 28, 6, 6, 8, 22, 8, 12, 34, 2, 12, 10, 18, 14, 30, 10, 8, 28, 2, 12, 6, 24, 4, 2, 22, 18, 12, 2, 10, 20, 6, 22, 6, 2, 4, 8, 6, 30, 12, 10, 8, 4, 2, 36, 18, 4, 6, 6, 18, 26, 12, 30, 10, 2, 42, 18, 22, 6, 12, 18, 20, 18, 6, 4, 20, 10, 6, 6, 18, 20, 6, 6, 12, 16, 20, 30, 6, 10, 24, 14, 36, 10, 2, 12, 16, 2, 10, 2, 36, 10, 20, 6]
private lemma gBlk303_ok : checkGaps 440333 gBlk303 = true := by decide +kernel

private def gBlk304 : List ℕ := [10, 14, 16, 18, 32, 4, 2, 10, 8, 4, 2, 28, 8, 28, 12, 12, 18, 8, 4, 6, 14, 6, 4, 12, 8, 6, 10, 12, 8, 6, 28, 12, 8, 28, 8, 6, 30, 4, 30, 2, 40, 8, 10, 12, 18, 2, 10, 2, 16, 14, 6, 34, 2, 4, 2, 22, 8, 10, 14, 58, 8, 4, 18, 12, 14, 6, 10, 6, 8, 4, 8, 18, 10, 6, 6, 2, 6, 6, 18, 18, 24, 16, 42, 2, 10, 6, 8, 4, 6, 14, 6, 22, 2, 16, 2, 4, 14, 12, 28, 6, 6, 18, 6, 6, 2, 6, 4, 18, 14, 18, 6, 4, 6, 6, 6, 14, 10, 8, 10, 2, 48, 6]
private lemma gBlk304_ok : checkGaps 441913 gBlk304 = true := by decide +kernel

private def gBlk305 : List ℕ := [6, 10, 6, 20, 18, 6, 6, 4, 8, 6, 16, 14, 22, 12, 32, 10, 8, 10, 2, 4, 20, 4, 12, 6, 20, 30, 28, 2, 12, 10, 20, 18, 4, 6, 2, 10, 6, 14, 46, 14, 16, 2, 4, 6, 2, 12, 6, 10, 8, 22, 2, 12, 30, 4, 12, 2, 6, 22, 14, 4, 32, 10, 20, 4, 8, 6, 4, 20, 16, 6, 6, 2, 6, 22, 44, 18, 10, 6, 2, 4, 14, 34, 2, 4, 2, 52, 2, 18, 22, 6, 12, 2, 6, 4, 14, 30, 6, 4, 2, 10, 8, 6, 4, 12, 20, 18, 16, 14, 4, 8, 22, 6, 24, 12, 26, 28, 24, 2, 10, 8, 6, 16]
private lemma gBlk305_ok : checkGaps 443347 gBlk305 = true := by decide +kernel

private def gBlk306 : List ℕ := [8, 18, 4, 6, 8, 6, 4, 6, 8, 28, 8, 16, 14, 4, 8, 22, 18, 2, 10, 2, 36, 18, 4, 6, 6, 38, 16, 12, 14, 4, 12, 30, 32, 10, 8, 4, 14, 10, 14, 18, 24, 64, 6, 14, 6, 10, 14, 22, 8, 30, 4, 26, 6, 10, 6, 8, 22, 12, 2, 16, 8, 34, 8, 4, 38, 6, 22, 2, 18, 10, 8, 22, 18, 6, 18, 6, 6, 8, 40, 6, 6, 24, 2, 34, 6, 32, 12, 28, 6, 24, 12, 6, 12, 38, 10, 2, 6, 24, 6, 4, 30, 2, 10, 6, 14, 16, 14, 10, 20, 10, 24, 2, 10, 2, 16, 24, 6, 14, 12, 4, 26, 30]
private lemma gBlk306_ok : checkGaps 444833 gBlk306 = true := by decide +kernel

private def gBlk307 : List ℕ := [16, 12, 8, 28, 6, 6, 38, 10, 56, 4, 14, 22, 6, 8, 6, 46, 8, 12, 24, 18, 10, 2, 16, 2, 10, 12, 18, 18, 14, 18, 10, 8, 34, 14, 12, 22, 6, 12, 14, 4, 36, 6, 14, 4, 14, 6, 4, 12, 14, 10, 2, 4, 48, 8, 4, 8, 22, 48, 8, 18, 12, 4, 6, 2, 12, 4, 14, 28, 12, 6, 14, 28, 2, 40, 6, 20, 4, 36, 6, 18, 2, 40, 6, 8, 22, 12, 2, 24, 6, 4, 2, 12, 18, 18, 6, 10, 8, 6, 36, 18, 22, 8, 12, 10, 14, 4, 26, 10, 6, 20, 18, 10, 18, 2, 16, 2, 10, 8, 10, 6, 6, 8]
private lemma gBlk307_ok : checkGaps 446533 gBlk307 = true := by decide +kernel

private def gBlk308 : List ℕ := [34, 8, 54, 6, 4, 8, 30, 12, 4, 6, 6, 8, 10, 24, 30, 68, 12, 30, 36, 10, 20, 4, 2, 34, 20, 10, 6, 24, 6, 8, 28, 24, 8, 6, 22, 14, 10, 6, 8, 4, 2, 6, 4, 24, 20, 12, 30, 24, 4, 2, 4, 8, 40, 26, 6, 10, 14, 10, 12, 2, 18, 4, 8, 10, 2, 28, 2, 6, 18, 16, 6, 12, 2, 6, 18, 12, 4, 8, 10, 12, 14, 6, 10, 18, 18, 12, 6, 2, 18, 4, 18, 14, 70, 6, 8, 6, 4, 2, 22, 18, 12, 8, 24, 10, 8, 6, 4, 8, 4, 6, 42, 18, 8, 6, 10, 14, 10, 14, 12, 18, 28, 42]
private lemma gBlk308_ok : checkGaps 448207 gBlk308 = true := by decide +kernel

private def gBlk309 : List ℕ := [8, 12, 10, 8, 4, 8, 16, 2, 12, 10, 8, 10, 38, 4, 6, 6, 18, 2, 10, 14, 10, 24, 8, 24, 6, 10, 8, 6, 4, 12, 18, 2, 18, 10, 6, 6, 2, 10, 32, 6, 12, 6, 10, 6, 8, 12, 10, 8, 10, 20, 22, 6, 2, 6, 6, 10, 26, 4, 24, 6, 18, 6, 12, 2, 16, 24, 2, 6, 28, 14, 16, 12, 8, 34, 6, 20, 10, 2, 4, 6, 2, 6, 12, 10, 2, 6, 12, 22, 2, 4, 6, 6, 14, 4, 12, 14, 6, 22, 20, 6, 16, 26, 12, 6, 12, 24, 4, 6, 6, 50, 18, 4, 2, 18, 6, 42, 28, 2, 22, 2, 6, 4]
private lemma gBlk309_ok : checkGaps 449921 gBlk309 = true := by decide +kernel

private def gBlk310 : List ℕ := [18, 6, 6, 18, 26, 10, 14, 28, 2, 40, 18, 20, 4, 18, 6, 6, 26, 22, 8, 12, 16, 20, 6, 4, 2, 10, 2, 10, 8, 10, 14, 24, 6, 18, 12, 10, 6, 24, 8, 6, 22, 14, 6, 18, 4, 2, 6, 12, 12, 4, 2, 22, 6, 20, 22, 8, 10, 6, 8, 36, 6, 4, 44, 28, 2, 10, 20, 10, 12, 14, 6, 6, 30, 10, 14, 4, 32, 34, 14, 16, 8, 42, 10, 44, 22, 2, 10, 2, 4, 2, 10, 30, 8, 10, 14, 18, 4, 38, 16, 2, 12, 30, 28, 14, 24, 10, 6, 8, 10, 26, 12, 4, 50, 30, 4, 26, 6, 34, 6, 24, 20, 34]
private lemma gBlk310_ok : checkGaps 451313 gBlk310 = true := by decide +kernel

private def gBlk311 : List ℕ := [12, 14, 4, 6, 14, 4, 20, 16, 2, 10, 8, 10, 12, 8, 22, 20, 4, 8, 10, 6, 12, 18, 20, 4, 6, 2, 42, 30, 10, 66, 26, 6, 10, 2, 28, 2, 16, 14, 6, 4, 2, 16, 8, 4, 12, 20, 4, 2, 28, 20, 40, 2, 24, 10, 14, 4, 26, 12, 18, 6, 10, 8, 18, 12, 16, 6, 8, 18, 12, 10, 2, 6, 22, 2, 16, 30, 32, 10, 8, 24, 16, 12, 2, 6, 10, 2, 16, 6, 24, 20, 6, 10, 18, 20, 6, 4, 18, 8, 22, 8, 34, 2, 30, 18, 6, 6, 28, 2, 4, 30, 2, 24, 6, 18, 10, 36, 6, 30, 2, 10, 2, 36]
private lemma gBlk311_ok : checkGaps 453107 gBlk311 = true := by decide +kernel

private def gBlk312 : List ℕ := [4, 14, 22, 24, 20, 4, 2, 10, 30, 2, 16, 12, 2, 10, 12, 24, 2, 4, 18, 12, 8, 22, 14, 6, 40, 6, 24, 26, 10, 8, 4, 6, 24, 18, 8, 6, 4, 24, 2, 6, 22, 18, 8, 4, 12, 6, 2, 12, 28, 12, 8, 6, 12, 12, 6, 6, 18, 10, 2, 6, 10, 2, 22, 14, 4, 6, 20, 16, 6, 18, 2, 4, 24, 20, 12, 22, 2, 4, 14, 10, 6, 20, 24, 22, 6, 20, 18, 4, 18, 14, 18, 18, 22, 12, 8, 12, 16, 8, 12, 4, 6, 8, 6, 10, 14, 10, 14, 30, 16, 2, 10, 30, 2, 16, 26, 30, 10, 8, 42, 10, 36, 20]
private lemma gBlk312_ok : checkGaps 454759 gBlk312 = true := by decide +kernel

private def gBlk313 : List ℕ := [4, 14, 10, 26, 6, 18, 12, 12, 6, 4, 38, 4, 14, 6, 6, 10, 14, 4, 2, 12, 10, 6, 20, 4, 2, 10, 18, 6, 2, 4, 26, 4, 14, 30, 10, 26, 4, 2, 22, 18, 2, 10, 50, 6, 4, 18, 2, 22, 26, 10, 20, 12, 10, 2, 10, 8, 22, 6, 8, 30, 4, 6, 2, 18, 22, 12, 2, 30, 6, 12, 12, 16, 12, 12, 14, 4, 6, 2, 28, 12, 14, 6, 24, 4, 14, 12, 4, 2, 4, 8, 10, 12, 26, 10, 38, 4, 6, 30, 6, 6, 12, 36, 2, 12, 22, 8, 10, 8, 4, 6, 8, 10, 14, 28, 18, 32, 10, 14, 4, 12, 8, 34]
private lemma gBlk313_ok : checkGaps 456349 gBlk313 = true := by decide +kernel

private def gBlk314 : List ℕ := [18, 14, 10, 30, 36, 2, 6, 22, 18, 12, 8, 6, 4, 6, 6, 50, 4, 50, 6, 10, 2, 6, 10, 12, 20, 70, 8, 6, 4, 6, 24, 6, 14, 22, 2, 6, 42, 28, 6, 18, 30, 2, 10, 24, 2, 4, 20, 6, 12, 10, 8, 10, 12, 12, 6, 14, 18, 18, 10, 18, 42, 2, 6, 10, 12, 30, 14, 16, 12, 6, 20, 4, 8, 18, 10, 2, 4, 8, 6, 4, 6, 6, 14, 6, 10, 6, 2, 6, 10, 42, 2, 22, 14, 40, 2, 12, 28, 14, 6, 4, 24, 14, 22, 8, 12, 4, 20, 4, 2, 10, 20, 4, 6, 14, 24, 6, 16, 20, 4, 2, 10, 30]
private lemma gBlk314_ok : checkGaps 457871 gBlk314 = true := by decide +kernel

private def gBlk315 : List ℕ := [12, 2, 70, 14, 4, 8, 4, 8, 16, 2, 22, 6, 14, 12, 46, 14, 28, 12, 14, 12, 12, 6, 36, 30, 10, 6, 8, 24, 52, 26, 12, 12, 10, 6, 2, 6, 4, 8, 12, 16, 20, 10, 14, 10, 8, 22, 6, 14, 16, 20, 22, 8, 4, 36, 12, 24, 6, 8, 6, 10, 6, 8, 34, 12, 14, 54, 12, 18, 10, 18, 20, 10, 8, 6, 4, 6, 14, 16, 24, 12, 2, 10, 50, 6, 10, 6, 20, 16, 12, 2, 28, 20, 12, 4, 6, 6, 18, 12, 2, 18, 4, 6, 2, 6, 4, 18, 2, 6, 34, 2, 6, 34, 8, 18, 24, 4, 24, 12, 8, 16, 26, 6]
private lemma gBlk315_ok : checkGaps 459509 gBlk315 = true := by decide +kernel

private def gBlk316 : List ℕ := [18, 12, 4, 24, 2, 10, 8, 6, 4, 6, 26, 22, 12, 14, 4, 2, 24, 4, 2, 24, 12, 28, 14, 40, 8, 12, 18, 4, 6, 18, 12, 14, 24, 10, 2, 4, 14, 10, 84, 2, 16, 24, 18, 26, 4, 26, 4, 12, 24, 14, 6, 6, 30, 28, 26, 6, 6, 18, 6, 6, 4, 18, 18, 32, 10, 8, 22, 18, 24, 8, 36, 4, 20, 6, 24, 12, 4, 24, 8, 10, 2, 16, 6, 24, 14, 10, 2, 6, 30, 12, 6, 10, 12, 2, 6, 12, 18, 22, 12, 2, 10, 6, 8, 6, 4, 20, 16, 6, 8, 6, 6, 34, 54, 14, 10, 12, 8, 10, 6, 12, 2, 10]
private lemma gBlk316_ok : checkGaps 461239 gBlk316 = true := by decide +kernel

private def gBlk317 : List ℕ := [26, 10, 6, 30, 20, 28, 2, 60, 10, 54, 24, 8, 18, 6, 6, 12, 6, 10, 2, 12, 22, 8, 6, 6, 10, 6, 2, 18, 4, 20, 24, 12, 34, 14, 4, 2, 4, 2, 24, 18, 10, 2, 10, 8, 6, 12, 30, 34, 14, 6, 10, 6, 14, 16, 14, 18, 6, 24, 6, 6, 10, 18, 6, 20, 16, 6, 2, 18, 12, 6, 6, 16, 2, 16, 12, 2, 28, 14, 10, 14, 6, 10, 8, 10, 12, 14, 22, 12, 8, 30, 10, 2, 6, 4, 2, 28, 2, 24, 4, 12, 24, 14, 6, 6, 16, 2, 10, 18, 2, 16, 24, 20, 10, 2, 30, 6, 18, 10, 12, 8, 12, 4]
private lemma gBlk317_ok : checkGaps 462911 gBlk317 = true := by decide +kernel

private def gBlk318 : List ℕ := [38, 16, 2, 10, 8, 4, 26, 4, 12, 14, 4, 26, 16, 24, 12, 42, 6, 2, 4, 14, 4, 2, 4, 24, 2, 6, 4, 6, 24, 14, 22, 18, 12, 8, 6, 4, 12, 2, 10, 2, 10, 20, 10, 6, 8, 4, 2, 6, 22, 20, 6, 4, 6, 2, 10, 18, 12, 14, 18, 10, 2, 4, 2, 4, 14, 22, 2, 48, 12, 6, 4, 12, 6, 18, 2, 12, 6, 36, 6, 4, 24, 12, 14, 30, 6, 54, 6, 12, 10, 30, 6, 24, 20, 12, 6, 10, 20, 22, 20, 18, 4, 18, 20, 16, 2, 10, 12, 12, 8, 46, 6, 8, 16, 12, 2, 16, 30, 12, 20, 10, 8, 6]
private lemma gBlk318_ok : checkGaps 464483 gBlk318 = true := by decide +kernel

private def gBlk319 : List ℕ := [10, 18, 8, 4, 6, 8, 4, 30, 18, 14, 18, 10, 2, 18, 42, 4, 14, 6, 6, 10, 20, 18, 10, 8, 18, 12, 4, 36, 14, 18, 10, 32, 34, 20, 10, 6, 8, 6, 6, 6, 24, 16, 18, 12, 2, 22, 44, 6, 6, 4, 14, 4, 26, 10, 14, 18, 34, 6, 38, 12, 4, 6, 32, 6, 40, 6, 6, 8, 4, 42, 18, 2, 18, 18, 4, 18, 6, 24, 12, 14, 12, 4, 24, 2, 22, 32, 4, 20, 12, 4, 20, 18, 28, 18, 14, 6, 10, 24]
private lemma gBlk319_ok : checkGaps 466033 gBlk319 = true := by decide +kernel

private def checkGapsBlocks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | prev, gs :: rest => checkGaps prev gs && checkGapsBlocks (scanEnd prev gs) rest

private lemma checkGapsBlocks_sound :
    ∀ prev blks, checkGapsBlocks prev blks = true → checkGaps prev blks.flatten = true
  | _, [], _ => rfl
  | prev, gs :: rest, h => by
    dsimp [checkGapsBlocks] at h
    rw [Bool.and_eq_true] at h
    exact checkGaps_append prev gs rest.flatten h.1 (checkGapsBlocks_sound (scanEnd prev gs) rest h.2)

private def gTail19 : List (List ℕ) := [gBlk304, gBlk305, gBlk306, gBlk307, gBlk308, gBlk309, gBlk310, gBlk311, gBlk312, gBlk313, gBlk314, gBlk315, gBlk316, gBlk317, gBlk318, gBlk319]
private lemma gTail19_ok : checkGapsBlocks 441913 gTail19 = true := by
  dsimp [gTail19]
  have hE304 : scanEnd 441913 gBlk304 = 443347 := by decide +kernel
  rw [checkGapsBlocks, gBlk304_ok, hE304, Bool.true_and]
  have hE305 : scanEnd 443347 gBlk305 = 444833 := by decide +kernel
  rw [checkGapsBlocks, gBlk305_ok, hE305, Bool.true_and]
  have hE306 : scanEnd 444833 gBlk306 = 446533 := by decide +kernel
  rw [checkGapsBlocks, gBlk306_ok, hE306, Bool.true_and]
  have hE307 : scanEnd 446533 gBlk307 = 448207 := by decide +kernel
  rw [checkGapsBlocks, gBlk307_ok, hE307, Bool.true_and]
  have hE308 : scanEnd 448207 gBlk308 = 449921 := by decide +kernel
  rw [checkGapsBlocks, gBlk308_ok, hE308, Bool.true_and]
  have hE309 : scanEnd 449921 gBlk309 = 451313 := by decide +kernel
  rw [checkGapsBlocks, gBlk309_ok, hE309, Bool.true_and]
  have hE310 : scanEnd 451313 gBlk310 = 453107 := by decide +kernel
  rw [checkGapsBlocks, gBlk310_ok, hE310, Bool.true_and]
  have hE311 : scanEnd 453107 gBlk311 = 454759 := by decide +kernel
  rw [checkGapsBlocks, gBlk311_ok, hE311, Bool.true_and]
  have hE312 : scanEnd 454759 gBlk312 = 456349 := by decide +kernel
  rw [checkGapsBlocks, gBlk312_ok, hE312, Bool.true_and]
  have hE313 : scanEnd 456349 gBlk313 = 457871 := by decide +kernel
  rw [checkGapsBlocks, gBlk313_ok, hE313, Bool.true_and]
  have hE314 : scanEnd 457871 gBlk314 = 459509 := by decide +kernel
  rw [checkGapsBlocks, gBlk314_ok, hE314, Bool.true_and]
  have hE315 : scanEnd 459509 gBlk315 = 461239 := by decide +kernel
  rw [checkGapsBlocks, gBlk315_ok, hE315, Bool.true_and]
  have hE316 : scanEnd 461239 gBlk316 = 462911 := by decide +kernel
  rw [checkGapsBlocks, gBlk316_ok, hE316, Bool.true_and]
  have hE317 : scanEnd 462911 gBlk317 = 464483 := by decide +kernel
  rw [checkGapsBlocks, gBlk317_ok, hE317, Bool.true_and]
  have hE318 : scanEnd 464483 gBlk318 = 466033 := by decide +kernel
  rw [checkGapsBlocks, gBlk318_ok, hE318, Bool.true_and]
  have hE319 : scanEnd 466033 gBlk319 = 467471 := by decide +kernel
  rw [checkGapsBlocks, gBlk319_ok, hE319, Bool.true_and]
  rfl

private def gTail18 : List (List ℕ) := gBlk288 :: gBlk289 :: gBlk290 :: gBlk291 :: gBlk292 :: gBlk293 :: gBlk294 :: gBlk295 :: gBlk296 :: gBlk297 :: gBlk298 :: gBlk299 :: gBlk300 :: gBlk301 :: gBlk302 :: gBlk303 :: gTail19
private lemma gTail18_ok : checkGapsBlocks 416797 gTail18 = true := by
  dsimp [gTail18]
  have hE288 : scanEnd 416797 gBlk288 = 418337 := by decide +kernel
  rw [checkGapsBlocks, gBlk288_ok, hE288, Bool.true_and]
  have hE289 : scanEnd 418337 gBlk289 = 419827 := by decide +kernel
  rw [checkGapsBlocks, gBlk289_ok, hE289, Bool.true_and]
  have hE290 : scanEnd 419827 gBlk290 = 421469 := by decide +kernel
  rw [checkGapsBlocks, gBlk290_ok, hE290, Bool.true_and]
  have hE291 : scanEnd 421469 gBlk291 = 423091 := by decide +kernel
  rw [checkGapsBlocks, gBlk291_ok, hE291, Bool.true_and]
  have hE292 : scanEnd 423091 gBlk292 = 424577 := by decide +kernel
  rw [checkGapsBlocks, gBlk292_ok, hE292, Bool.true_and]
  have hE293 : scanEnd 424577 gBlk293 = 426229 := by decide +kernel
  rw [checkGapsBlocks, gBlk293_ok, hE293, Bool.true_and]
  have hE294 : scanEnd 426229 gBlk294 = 427879 := by decide +kernel
  rw [checkGapsBlocks, gBlk294_ok, hE294, Bool.true_and]
  have hE295 : scanEnd 427879 gBlk295 = 429487 := by decide +kernel
  rw [checkGapsBlocks, gBlk295_ok, hE295, Bool.true_and]
  have hE296 : scanEnd 429487 gBlk296 = 430957 := by decide +kernel
  rw [checkGapsBlocks, gBlk296_ok, hE296, Bool.true_and]
  have hE297 : scanEnd 430957 gBlk297 = 432413 := by decide +kernel
  rw [checkGapsBlocks, gBlk297_ok, hE297, Bool.true_and]
  have hE298 : scanEnd 432413 gBlk298 = 433943 := by decide +kernel
  rw [checkGapsBlocks, gBlk298_ok, hE298, Bool.true_and]
  have hE299 : scanEnd 433943 gBlk299 = 435427 := by decide +kernel
  rw [checkGapsBlocks, gBlk299_ok, hE299, Bool.true_and]
  have hE300 : scanEnd 435427 gBlk300 = 437011 := by decide +kernel
  rw [checkGapsBlocks, gBlk300_ok, hE300, Bool.true_and]
  have hE301 : scanEnd 437011 gBlk301 = 438721 := by decide +kernel
  rw [checkGapsBlocks, gBlk301_ok, hE301, Bool.true_and]
  have hE302 : scanEnd 438721 gBlk302 = 440333 := by decide +kernel
  rw [checkGapsBlocks, gBlk302_ok, hE302, Bool.true_and]
  have hE303 : scanEnd 440333 gBlk303 = 441913 := by decide +kernel
  rw [checkGapsBlocks, gBlk303_ok, hE303, Bool.true_and]
  exact gTail19_ok

private def gTail17 : List (List ℕ) := gBlk272 :: gBlk273 :: gBlk274 :: gBlk275 :: gBlk276 :: gBlk277 :: gBlk278 :: gBlk279 :: gBlk280 :: gBlk281 :: gBlk282 :: gBlk283 :: gBlk284 :: gBlk285 :: gBlk286 :: gBlk287 :: gTail18
private lemma gTail17_ok : checkGapsBlocks 391399 gTail17 = true := by
  dsimp [gTail17]
  have hE272 : scanEnd 391399 gBlk272 = 392923 := by decide +kernel
  rw [checkGapsBlocks, gBlk272_ok, hE272, Bool.true_and]
  have hE273 : scanEnd 392923 gBlk273 = 394393 := by decide +kernel
  rw [checkGapsBlocks, gBlk273_ok, hE273, Bool.true_and]
  have hE274 : scanEnd 394393 gBlk274 = 396031 := by decide +kernel
  rw [checkGapsBlocks, gBlk274_ok, hE274, Bool.true_and]
  have hE275 : scanEnd 396031 gBlk275 = 397643 := by decide +kernel
  rw [checkGapsBlocks, gBlk275_ok, hE275, Bool.true_and]
  have hE276 : scanEnd 397643 gBlk276 = 399163 := by decide +kernel
  rw [checkGapsBlocks, gBlk276_ok, hE276, Bool.true_and]
  have hE277 : scanEnd 399163 gBlk277 = 400753 := by decide +kernel
  rw [checkGapsBlocks, gBlk277_ok, hE277, Bool.true_and]
  have hE278 : scanEnd 400753 gBlk278 = 402487 := by decide +kernel
  rw [checkGapsBlocks, gBlk278_ok, hE278, Bool.true_and]
  have hE279 : scanEnd 402487 gBlk279 = 404099 := by decide +kernel
  rw [checkGapsBlocks, gBlk279_ok, hE279, Bool.true_and]
  have hE280 : scanEnd 404099 gBlk280 = 405719 := by decide +kernel
  rw [checkGapsBlocks, gBlk280_ok, hE280, Bool.true_and]
  have hE281 : scanEnd 405719 gBlk281 = 407383 := by decide +kernel
  rw [checkGapsBlocks, gBlk281_ok, hE281, Bool.true_and]
  have hE282 : scanEnd 407383 gBlk282 = 408923 := by decide +kernel
  rw [checkGapsBlocks, gBlk282_ok, hE282, Bool.true_and]
  have hE283 : scanEnd 408923 gBlk283 = 410453 := by decide +kernel
  rw [checkGapsBlocks, gBlk283_ok, hE283, Bool.true_and]
  have hE284 : scanEnd 410453 gBlk284 = 412007 := by decide +kernel
  rw [checkGapsBlocks, gBlk284_ok, hE284, Bool.true_and]
  have hE285 : scanEnd 412007 gBlk285 = 413711 := by decide +kernel
  rw [checkGapsBlocks, gBlk285_ok, hE285, Bool.true_and]
  have hE286 : scanEnd 413711 gBlk286 = 415147 := by decide +kernel
  rw [checkGapsBlocks, gBlk286_ok, hE286, Bool.true_and]
  have hE287 : scanEnd 415147 gBlk287 = 416797 := by decide +kernel
  rw [checkGapsBlocks, gBlk287_ok, hE287, Bool.true_and]
  exact gTail18_ok

private def gTail16 : List (List ℕ) := gBlk256 :: gBlk257 :: gBlk258 :: gBlk259 :: gBlk260 :: gBlk261 :: gBlk262 :: gBlk263 :: gBlk264 :: gBlk265 :: gBlk266 :: gBlk267 :: gBlk268 :: gBlk269 :: gBlk270 :: gBlk271 :: gTail17
private lemma gTail16_ok : checkGapsBlocks 366167 gTail16 = true := by
  dsimp [gTail16]
  have hE256 : scanEnd 366167 gBlk256 = 367637 := by decide +kernel
  rw [checkGapsBlocks, gBlk256_ok, hE256, Bool.true_and]
  have hE257 : scanEnd 367637 gBlk257 = 369269 := by decide +kernel
  rw [checkGapsBlocks, gBlk257_ok, hE257, Bool.true_and]
  have hE258 : scanEnd 369269 gBlk258 = 371083 := by decide +kernel
  rw [checkGapsBlocks, gBlk258_ok, hE258, Bool.true_and]
  have hE259 : scanEnd 371083 gBlk259 = 372677 := by decide +kernel
  rw [checkGapsBlocks, gBlk259_ok, hE259, Bool.true_and]
  have hE260 : scanEnd 372677 gBlk260 = 374203 := by decide +kernel
  rw [checkGapsBlocks, gBlk260_ok, hE260, Bool.true_and]
  have hE261 : scanEnd 374203 gBlk261 = 375643 := by decide +kernel
  rw [checkGapsBlocks, gBlk261_ok, hE261, Bool.true_and]
  have hE262 : scanEnd 375643 gBlk262 = 377257 := by decide +kernel
  rw [checkGapsBlocks, gBlk262_ok, hE262, Bool.true_and]
  have hE263 : scanEnd 377257 gBlk263 = 378893 := by decide +kernel
  rw [checkGapsBlocks, gBlk263_ok, hE263, Bool.true_and]
  have hE264 : scanEnd 378893 gBlk264 = 380383 := by decide +kernel
  rw [checkGapsBlocks, gBlk264_ok, hE264, Bool.true_and]
  have hE265 : scanEnd 380383 gBlk265 = 382037 := by decide +kernel
  rw [checkGapsBlocks, gBlk265_ok, hE265, Bool.true_and]
  have hE266 : scanEnd 382037 gBlk266 = 383657 := by decide +kernel
  rw [checkGapsBlocks, gBlk266_ok, hE266, Bool.true_and]
  have hE267 : scanEnd 383657 gBlk267 = 385153 := by decide +kernel
  rw [checkGapsBlocks, gBlk267_ok, hE267, Bool.true_and]
  have hE268 : scanEnd 385153 gBlk268 = 386651 := by decide +kernel
  rw [checkGapsBlocks, gBlk268_ok, hE268, Bool.true_and]
  have hE269 : scanEnd 386651 gBlk269 = 388391 := by decide +kernel
  rw [checkGapsBlocks, gBlk269_ok, hE269, Bool.true_and]
  have hE270 : scanEnd 388391 gBlk270 = 389953 := by decide +kernel
  rw [checkGapsBlocks, gBlk270_ok, hE270, Bool.true_and]
  have hE271 : scanEnd 389953 gBlk271 = 391399 := by decide +kernel
  rw [checkGapsBlocks, gBlk271_ok, hE271, Bool.true_and]
  exact gTail17_ok

private def gTail15 : List (List ℕ) := gBlk240 :: gBlk241 :: gBlk242 :: gBlk243 :: gBlk244 :: gBlk245 :: gBlk246 :: gBlk247 :: gBlk248 :: gBlk249 :: gBlk250 :: gBlk251 :: gBlk252 :: gBlk253 :: gBlk254 :: gBlk255 :: gTail16
private lemma gTail15_ok : checkGapsBlocks 341203 gTail15 = true := by
  dsimp [gTail15]
  have hE240 : scanEnd 341203 gBlk240 = 342733 := by decide +kernel
  rw [checkGapsBlocks, gBlk240_ok, hE240, Bool.true_and]
  have hE241 : scanEnd 342733 gBlk241 = 344257 := by decide +kernel
  rw [checkGapsBlocks, gBlk241_ok, hE241, Bool.true_and]
  have hE242 : scanEnd 344257 gBlk242 = 345853 := by decide +kernel
  rw [checkGapsBlocks, gBlk242_ok, hE242, Bool.true_and]
  have hE243 : scanEnd 345853 gBlk243 = 347329 := by decide +kernel
  rw [checkGapsBlocks, gBlk243_ok, hE243, Bool.true_and]
  have hE244 : scanEnd 347329 gBlk244 = 348919 := by decide +kernel
  rw [checkGapsBlocks, gBlk244_ok, hE244, Bool.true_and]
  have hE245 : scanEnd 348919 gBlk245 = 350521 := by decide +kernel
  rw [checkGapsBlocks, gBlk245_ok, hE245, Bool.true_and]
  have hE246 : scanEnd 350521 gBlk246 = 352021 := by decide +kernel
  rw [checkGapsBlocks, gBlk246_ok, hE246, Bool.true_and]
  have hE247 : scanEnd 352021 gBlk247 = 353567 := by decide +kernel
  rw [checkGapsBlocks, gBlk247_ok, hE247, Bool.true_and]
  have hE248 : scanEnd 353567 gBlk248 = 355007 := by decide +kernel
  rw [checkGapsBlocks, gBlk248_ok, hE248, Bool.true_and]
  have hE249 : scanEnd 355007 gBlk249 = 356663 := by decide +kernel
  rw [checkGapsBlocks, gBlk249_ok, hE249, Bool.true_and]
  have hE250 : scanEnd 356663 gBlk250 = 358277 := by decide +kernel
  rw [checkGapsBlocks, gBlk250_ok, hE250, Bool.true_and]
  have hE251 : scanEnd 358277 gBlk251 = 359731 := by decide +kernel
  rw [checkGapsBlocks, gBlk251_ok, hE251, Bool.true_and]
  have hE252 : scanEnd 359731 gBlk252 = 361511 := by decide +kernel
  rw [checkGapsBlocks, gBlk252_ok, hE252, Bool.true_and]
  have hE253 : scanEnd 361511 gBlk253 = 363067 := by decide +kernel
  rw [checkGapsBlocks, gBlk253_ok, hE253, Bool.true_and]
  have hE254 : scanEnd 363067 gBlk254 = 364601 := by decide +kernel
  rw [checkGapsBlocks, gBlk254_ok, hE254, Bool.true_and]
  have hE255 : scanEnd 364601 gBlk255 = 366167 := by decide +kernel
  rw [checkGapsBlocks, gBlk255_ok, hE255, Bool.true_and]
  exact gTail16_ok

private def gTail14 : List (List ℕ) := gBlk224 :: gBlk225 :: gBlk226 :: gBlk227 :: gBlk228 :: gBlk229 :: gBlk230 :: gBlk231 :: gBlk232 :: gBlk233 :: gBlk234 :: gBlk235 :: gBlk236 :: gBlk237 :: gBlk238 :: gBlk239 :: gTail15
private lemma gTail14_ok : checkGapsBlocks 316663 gTail14 = true := by
  dsimp [gTail14]
  have hE224 : scanEnd 316663 gBlk224 = 318161 := by decide +kernel
  rw [checkGapsBlocks, gBlk224_ok, hE224, Bool.true_and]
  have hE225 : scanEnd 318161 gBlk225 = 319547 := by decide +kernel
  rw [checkGapsBlocks, gBlk225_ok, hE225, Bool.true_and]
  have hE226 : scanEnd 319547 gBlk226 = 321073 := by decide +kernel
  rw [checkGapsBlocks, gBlk226_ok, hE226, Bool.true_and]
  have hE227 : scanEnd 321073 gBlk227 = 322583 := by decide +kernel
  rw [checkGapsBlocks, gBlk227_ok, hE227, Bool.true_and]
  have hE228 : scanEnd 322583 gBlk228 = 324217 := by decide +kernel
  rw [checkGapsBlocks, gBlk228_ok, hE228, Bool.true_and]
  have hE229 : scanEnd 324217 gBlk229 = 325673 := by decide +kernel
  rw [checkGapsBlocks, gBlk229_ok, hE229, Bool.true_and]
  have hE230 : scanEnd 325673 gBlk230 = 327251 := by decide +kernel
  rw [checkGapsBlocks, gBlk230_ok, hE230, Bool.true_and]
  have hE231 : scanEnd 327251 gBlk231 = 328721 := by decide +kernel
  rw [checkGapsBlocks, gBlk231_ok, hE231, Bool.true_and]
  have hE232 : scanEnd 328721 gBlk232 = 330241 := by decide +kernel
  rw [checkGapsBlocks, gBlk232_ok, hE232, Bool.true_and]
  have hE233 : scanEnd 330241 gBlk233 = 331781 := by decide +kernel
  rw [checkGapsBlocks, gBlk233_ok, hE233, Bool.true_and]
  have hE234 : scanEnd 331781 gBlk234 = 333383 := by decide +kernel
  rw [checkGapsBlocks, gBlk234_ok, hE234, Bool.true_and]
  have hE235 : scanEnd 333383 gBlk235 = 334963 := by decide +kernel
  rw [checkGapsBlocks, gBlk235_ok, hE235, Bool.true_and]
  have hE236 : scanEnd 334963 gBlk236 = 336529 := by decide +kernel
  rw [checkGapsBlocks, gBlk236_ok, hE236, Bool.true_and]
  have hE237 : scanEnd 336529 gBlk237 = 337973 := by decide +kernel
  rw [checkGapsBlocks, gBlk237_ok, hE237, Bool.true_and]
  have hE238 : scanEnd 337973 gBlk238 = 339649 := by decide +kernel
  rw [checkGapsBlocks, gBlk238_ok, hE238, Bool.true_and]
  have hE239 : scanEnd 339649 gBlk239 = 341203 := by decide +kernel
  rw [checkGapsBlocks, gBlk239_ok, hE239, Bool.true_and]
  exact gTail15_ok

private def gTail13 : List (List ℕ) := gBlk208 :: gBlk209 :: gBlk210 :: gBlk211 :: gBlk212 :: gBlk213 :: gBlk214 :: gBlk215 :: gBlk216 :: gBlk217 :: gBlk218 :: gBlk219 :: gBlk220 :: gBlk221 :: gBlk222 :: gBlk223 :: gTail14
private lemma gTail13_ok : checkGapsBlocks 291869 gTail13 = true := by
  dsimp [gTail13]
  have hE208 : scanEnd 291869 gBlk208 = 293473 := by decide +kernel
  rw [checkGapsBlocks, gBlk208_ok, hE208, Bool.true_and]
  have hE209 : scanEnd 293473 gBlk209 = 295039 := by decide +kernel
  rw [checkGapsBlocks, gBlk209_ok, hE209, Bool.true_and]
  have hE210 : scanEnd 295039 gBlk210 = 296663 := by decide +kernel
  rw [checkGapsBlocks, gBlk210_ok, hE210, Bool.true_and]
  have hE211 : scanEnd 296663 gBlk211 = 298213 := by decide +kernel
  rw [checkGapsBlocks, gBlk211_ok, hE211, Bool.true_and]
  have hE212 : scanEnd 298213 gBlk212 = 299861 := by decide +kernel
  rw [checkGapsBlocks, gBlk212_ok, hE212, Bool.true_and]
  have hE213 : scanEnd 299861 gBlk213 = 301333 := by decide +kernel
  rw [checkGapsBlocks, gBlk213_ok, hE213, Bool.true_and]
  have hE214 : scanEnd 301333 gBlk214 = 302941 := by decide +kernel
  rw [checkGapsBlocks, gBlk214_ok, hE214, Bool.true_and]
  have hE215 : scanEnd 302941 gBlk215 = 304373 := by decide +kernel
  rw [checkGapsBlocks, gBlk215_ok, hE215, Bool.true_and]
  have hE216 : scanEnd 304373 gBlk216 = 305771 := by decide +kernel
  rw [checkGapsBlocks, gBlk216_ok, hE216, Bool.true_and]
  have hE217 : scanEnd 305771 gBlk217 = 307277 := by decide +kernel
  rw [checkGapsBlocks, gBlk217_ok, hE217, Bool.true_and]
  have hE218 : scanEnd 307277 gBlk218 = 308951 := by decide +kernel
  rw [checkGapsBlocks, gBlk218_ok, hE218, Bool.true_and]
  have hE219 : scanEnd 308951 gBlk219 = 310507 := by decide +kernel
  rw [checkGapsBlocks, gBlk219_ok, hE219, Bool.true_and]
  have hE220 : scanEnd 310507 gBlk220 = 312161 := by decide +kernel
  rw [checkGapsBlocks, gBlk220_ok, hE220, Bool.true_and]
  have hE221 : scanEnd 312161 gBlk221 = 313613 := by decide +kernel
  rw [checkGapsBlocks, gBlk221_ok, hE221, Bool.true_and]
  have hE222 : scanEnd 313613 gBlk222 = 315109 := by decide +kernel
  rw [checkGapsBlocks, gBlk222_ok, hE222, Bool.true_and]
  have hE223 : scanEnd 315109 gBlk223 = 316663 := by decide +kernel
  rw [checkGapsBlocks, gBlk223_ok, hE223, Bool.true_and]
  exact gTail14_ok

private def gTail12 : List (List ℕ) := gBlk192 :: gBlk193 :: gBlk194 :: gBlk195 :: gBlk196 :: gBlk197 :: gBlk198 :: gBlk199 :: gBlk200 :: gBlk201 :: gBlk202 :: gBlk203 :: gBlk204 :: gBlk205 :: gBlk206 :: gBlk207 :: gTail13
private lemma gTail12_ok : checkGapsBlocks 267391 gTail12 = true := by
  dsimp [gTail12]
  have hE192 : scanEnd 267391 gBlk192 = 268817 := by decide +kernel
  rw [checkGapsBlocks, gBlk192_ok, hE192, Bool.true_and]
  have hE193 : scanEnd 268817 gBlk193 = 270299 := by decide +kernel
  rw [checkGapsBlocks, gBlk193_ok, hE193, Bool.true_and]
  have hE194 : scanEnd 270299 gBlk194 = 271829 := by decide +kernel
  rw [checkGapsBlocks, gBlk194_ok, hE194, Bool.true_and]
  have hE195 : scanEnd 271829 gBlk195 = 273289 := by decide +kernel
  rw [checkGapsBlocks, gBlk195_ok, hE195, Bool.true_and]
  have hE196 : scanEnd 273289 gBlk196 = 274951 := by decide +kernel
  rw [checkGapsBlocks, gBlk196_ok, hE196, Bool.true_and]
  have hE197 : scanEnd 274951 gBlk197 = 276389 := by decide +kernel
  rw [checkGapsBlocks, gBlk197_ok, hE197, Bool.true_and]
  have hE198 : scanEnd 276389 gBlk198 = 277999 := by decide +kernel
  rw [checkGapsBlocks, gBlk198_ok, hE198, Bool.true_and]
  have hE199 : scanEnd 277999 gBlk199 = 279571 := by decide +kernel
  rw [checkGapsBlocks, gBlk199_ok, hE199, Bool.true_and]
  have hE200 : scanEnd 279571 gBlk200 = 281053 := by decide +kernel
  rw [checkGapsBlocks, gBlk200_ok, hE200, Bool.true_and]
  have hE201 : scanEnd 281053 gBlk201 = 282493 := by decide +kernel
  rw [checkGapsBlocks, gBlk201_ok, hE201, Bool.true_and]
  have hE202 : scanEnd 282493 gBlk202 = 284149 := by decide +kernel
  rw [checkGapsBlocks, gBlk202_ok, hE202, Bool.true_and]
  have hE203 : scanEnd 284149 gBlk203 = 285599 := by decide +kernel
  rw [checkGapsBlocks, gBlk203_ok, hE203, Bool.true_and]
  have hE204 : scanEnd 285599 gBlk204 = 287233 := by decide +kernel
  rw [checkGapsBlocks, gBlk204_ok, hE204, Bool.true_and]
  have hE205 : scanEnd 287233 gBlk205 = 288929 := by decide +kernel
  rw [checkGapsBlocks, gBlk205_ok, hE205, Bool.true_and]
  have hE206 : scanEnd 288929 gBlk206 = 290369 := by decide +kernel
  rw [checkGapsBlocks, gBlk206_ok, hE206, Bool.true_and]
  have hE207 : scanEnd 290369 gBlk207 = 291869 := by decide +kernel
  rw [checkGapsBlocks, gBlk207_ok, hE207, Bool.true_and]
  exact gTail13_ok

private def gTail11 : List (List ℕ) := gBlk176 :: gBlk177 :: gBlk178 :: gBlk179 :: gBlk180 :: gBlk181 :: gBlk182 :: gBlk183 :: gBlk184 :: gBlk185 :: gBlk186 :: gBlk187 :: gBlk188 :: gBlk189 :: gBlk190 :: gBlk191 :: gTail12
private lemma gTail11_ok : checkGapsBlocks 243077 gTail11 = true := by
  dsimp [gTail11]
  have hE176 : scanEnd 243077 gBlk176 = 244547 := by decide +kernel
  rw [checkGapsBlocks, gBlk176_ok, hE176, Bool.true_and]
  have hE177 : scanEnd 244547 gBlk177 = 246049 := by decide +kernel
  rw [checkGapsBlocks, gBlk177_ok, hE177, Bool.true_and]
  have hE178 : scanEnd 246049 gBlk178 = 247579 := by decide +kernel
  rw [checkGapsBlocks, gBlk178_ok, hE178, Bool.true_and]
  have hE179 : scanEnd 247579 gBlk179 = 248903 := by decide +kernel
  rw [checkGapsBlocks, gBlk179_ok, hE179, Bool.true_and]
  have hE180 : scanEnd 248903 gBlk180 = 250643 := by decide +kernel
  rw [checkGapsBlocks, gBlk180_ok, hE180, Bool.true_and]
  have hE181 : scanEnd 250643 gBlk181 = 252001 := by decide +kernel
  rw [checkGapsBlocks, gBlk181_ok, hE181, Bool.true_and]
  have hE182 : scanEnd 252001 gBlk182 = 253613 := by decide +kernel
  rw [checkGapsBlocks, gBlk182_ok, hE182, Bool.true_and]
  have hE183 : scanEnd 253613 gBlk183 = 255097 := by decide +kernel
  rw [checkGapsBlocks, gBlk183_ok, hE183, Bool.true_and]
  have hE184 : scanEnd 255097 gBlk184 = 256579 := by decide +kernel
  rw [checkGapsBlocks, gBlk184_ok, hE184, Bool.true_and]
  have hE185 : scanEnd 256579 gBlk185 = 258197 := by decide +kernel
  rw [checkGapsBlocks, gBlk185_ok, hE185, Bool.true_and]
  have hE186 : scanEnd 258197 gBlk186 = 259691 := by decide +kernel
  rw [checkGapsBlocks, gBlk186_ok, hE186, Bool.true_and]
  have hE187 : scanEnd 259691 gBlk187 = 261323 := by decide +kernel
  rw [checkGapsBlocks, gBlk187_ok, hE187, Bool.true_and]
  have hE188 : scanEnd 261323 gBlk188 = 262877 := by decide +kernel
  rw [checkGapsBlocks, gBlk188_ok, hE188, Bool.true_and]
  have hE189 : scanEnd 262877 gBlk189 = 264353 := by decide +kernel
  rw [checkGapsBlocks, gBlk189_ok, hE189, Bool.true_and]
  have hE190 : scanEnd 264353 gBlk190 = 265873 := by decide +kernel
  rw [checkGapsBlocks, gBlk190_ok, hE190, Bool.true_and]
  have hE191 : scanEnd 265873 gBlk191 = 267391 := by decide +kernel
  rw [checkGapsBlocks, gBlk191_ok, hE191, Bool.true_and]
  exact gTail12_ok

private def gTail10 : List (List ℕ) := gBlk160 :: gBlk161 :: gBlk162 :: gBlk163 :: gBlk164 :: gBlk165 :: gBlk166 :: gBlk167 :: gBlk168 :: gBlk169 :: gBlk170 :: gBlk171 :: gBlk172 :: gBlk173 :: gBlk174 :: gBlk175 :: gTail11
private lemma gTail10_ok : checkGapsBlocks 218941 gTail10 = true := by
  dsimp [gTail10]
  have hE160 : scanEnd 218941 gBlk160 = 220357 := by decide +kernel
  rw [checkGapsBlocks, gBlk160_ok, hE160, Bool.true_and]
  have hE161 : scanEnd 220357 gBlk161 = 221827 := by decide +kernel
  rw [checkGapsBlocks, gBlk161_ok, hE161, Bool.true_and]
  have hE162 : scanEnd 221827 gBlk162 = 223303 := by decide +kernel
  rw [checkGapsBlocks, gBlk162_ok, hE162, Bool.true_and]
  have hE163 : scanEnd 223303 gBlk163 = 224869 := by decide +kernel
  rw [checkGapsBlocks, gBlk163_ok, hE163, Bool.true_and]
  have hE164 : scanEnd 224869 gBlk164 = 226357 := by decide +kernel
  rw [checkGapsBlocks, gBlk164_ok, hE164, Bool.true_and]
  have hE165 : scanEnd 226357 gBlk165 = 227849 := by decide +kernel
  rw [checkGapsBlocks, gBlk165_ok, hE165, Bool.true_and]
  have hE166 : scanEnd 227849 gBlk166 = 229283 := by decide +kernel
  rw [checkGapsBlocks, gBlk166_ok, hE166, Bool.true_and]
  have hE167 : scanEnd 229283 gBlk167 = 230693 := by decide +kernel
  rw [checkGapsBlocks, gBlk167_ok, hE167, Bool.true_and]
  have hE168 : scanEnd 230693 gBlk168 = 232217 := by decide +kernel
  rw [checkGapsBlocks, gBlk168_ok, hE168, Bool.true_and]
  have hE169 : scanEnd 232217 gBlk169 = 233921 := by decide +kernel
  rw [checkGapsBlocks, gBlk169_ok, hE169, Bool.true_and]
  have hE170 : scanEnd 233921 gBlk170 = 235397 := by decide +kernel
  rw [checkGapsBlocks, gBlk170_ok, hE170, Bool.true_and]
  have hE171 : scanEnd 235397 gBlk171 = 237019 := by decide +kernel
  rw [checkGapsBlocks, gBlk171_ok, hE171, Bool.true_and]
  have hE172 : scanEnd 237019 gBlk172 = 238531 := by decide +kernel
  rw [checkGapsBlocks, gBlk172_ok, hE172, Bool.true_and]
  have hE173 : scanEnd 238531 gBlk173 = 240049 := by decide +kernel
  rw [checkGapsBlocks, gBlk173_ok, hE173, Bool.true_and]
  have hE174 : scanEnd 240049 gBlk174 = 241561 := by decide +kernel
  rw [checkGapsBlocks, gBlk174_ok, hE174, Bool.true_and]
  have hE175 : scanEnd 241561 gBlk175 = 243077 := by decide +kernel
  rw [checkGapsBlocks, gBlk175_ok, hE175, Bool.true_and]
  exact gTail11_ok

private def gTail9 : List (List ℕ) := gBlk144 :: gBlk145 :: gBlk146 :: gBlk147 :: gBlk148 :: gBlk149 :: gBlk150 :: gBlk151 :: gBlk152 :: gBlk153 :: gBlk154 :: gBlk155 :: gBlk156 :: gBlk157 :: gBlk158 :: gBlk159 :: gTail10
private lemma gTail9_ok : checkGapsBlocks 194917 gTail9 = true := by
  dsimp [gTail9]
  have hE144 : scanEnd 194917 gBlk144 = 196439 := by decide +kernel
  rw [checkGapsBlocks, gBlk144_ok, hE144, Bool.true_and]
  have hE145 : scanEnd 196439 gBlk145 = 197909 := by decide +kernel
  rw [checkGapsBlocks, gBlk145_ok, hE145, Bool.true_and]
  have hE146 : scanEnd 197909 gBlk146 = 199403 := by decide +kernel
  rw [checkGapsBlocks, gBlk146_ok, hE146, Bool.true_and]
  have hE147 : scanEnd 199403 gBlk147 = 200927 := by decide +kernel
  rw [checkGapsBlocks, gBlk147_ok, hE147, Bool.true_and]
  have hE148 : scanEnd 200927 gBlk148 = 202387 := by decide +kernel
  rw [checkGapsBlocks, gBlk148_ok, hE148, Bool.true_and]
  have hE149 : scanEnd 202387 gBlk149 = 203969 := by decide +kernel
  rw [checkGapsBlocks, gBlk149_ok, hE149, Bool.true_and]
  have hE150 : scanEnd 203969 gBlk150 = 205463 := by decide +kernel
  rw [checkGapsBlocks, gBlk150_ok, hE150, Bool.true_and]
  have hE151 : scanEnd 205463 gBlk151 = 206939 := by decide +kernel
  rw [checkGapsBlocks, gBlk151_ok, hE151, Bool.true_and]
  have hE152 : scanEnd 206939 gBlk152 = 208367 := by decide +kernel
  rw [checkGapsBlocks, gBlk152_ok, hE152, Bool.true_and]
  have hE153 : scanEnd 208367 gBlk153 = 209801 := by decide +kernel
  rw [checkGapsBlocks, gBlk153_ok, hE153, Bool.true_and]
  have hE154 : scanEnd 209801 gBlk154 = 211217 := by decide +kernel
  rw [checkGapsBlocks, gBlk154_ok, hE154, Bool.true_and]
  have hE155 : scanEnd 211217 gBlk155 = 212843 := by decide +kernel
  rw [checkGapsBlocks, gBlk155_ok, hE155, Bool.true_and]
  have hE156 : scanEnd 212843 gBlk156 = 214297 := by decide +kernel
  rw [checkGapsBlocks, gBlk156_ok, hE156, Bool.true_and]
  have hE157 : scanEnd 214297 gBlk157 = 215857 := by decide +kernel
  rw [checkGapsBlocks, gBlk157_ok, hE157, Bool.true_and]
  have hE158 : scanEnd 215857 gBlk158 = 217387 := by decide +kernel
  rw [checkGapsBlocks, gBlk158_ok, hE158, Bool.true_and]
  have hE159 : scanEnd 217387 gBlk159 = 218941 := by decide +kernel
  rw [checkGapsBlocks, gBlk159_ok, hE159, Bool.true_and]
  exact gTail10_ok

private def gTail8 : List (List ℕ) := gBlk128 :: gBlk129 :: gBlk130 :: gBlk131 :: gBlk132 :: gBlk133 :: gBlk134 :: gBlk135 :: gBlk136 :: gBlk137 :: gBlk138 :: gBlk139 :: gBlk140 :: gBlk141 :: gBlk142 :: gBlk143 :: gTail9
private lemma gTail8_ok : checkGapsBlocks 171427 gTail8 = true := by
  dsimp [gTail8]
  have hE128 : scanEnd 171427 gBlk128 = 172801 := by decide +kernel
  rw [checkGapsBlocks, gBlk128_ok, hE128, Bool.true_and]
  have hE129 : scanEnd 172801 gBlk129 = 174299 := by decide +kernel
  rw [checkGapsBlocks, gBlk129_ok, hE129, Bool.true_and]
  have hE130 : scanEnd 174299 gBlk130 = 175909 := by decide +kernel
  rw [checkGapsBlocks, gBlk130_ok, hE130, Bool.true_and]
  have hE131 : scanEnd 175909 gBlk131 = 177239 := by decide +kernel
  rw [checkGapsBlocks, gBlk131_ok, hE131, Bool.true_and]
  have hE132 : scanEnd 177239 gBlk132 = 178793 := by decide +kernel
  rw [checkGapsBlocks, gBlk132_ok, hE132, Bool.true_and]
  have hE133 : scanEnd 178793 gBlk133 = 180071 := by decide +kernel
  rw [checkGapsBlocks, gBlk133_ok, hE133, Bool.true_and]
  have hE134 : scanEnd 180071 gBlk134 = 181751 := by decide +kernel
  rw [checkGapsBlocks, gBlk134_ok, hE134, Bool.true_and]
  have hE135 : scanEnd 181751 gBlk135 = 183119 := by decide +kernel
  rw [checkGapsBlocks, gBlk135_ok, hE135, Bool.true_and]
  have hE136 : scanEnd 183119 gBlk136 = 184627 := by decide +kernel
  rw [checkGapsBlocks, gBlk136_ok, hE136, Bool.true_and]
  have hE137 : scanEnd 184627 gBlk137 = 185993 := by decide +kernel
  rw [checkGapsBlocks, gBlk137_ok, hE137, Bool.true_and]
  have hE138 : scanEnd 185993 gBlk138 = 187423 := by decide +kernel
  rw [checkGapsBlocks, gBlk138_ok, hE138, Bool.true_and]
  have hE139 : scanEnd 187423 gBlk139 = 188957 := by decide +kernel
  rw [checkGapsBlocks, gBlk139_ok, hE139, Bool.true_and]
  have hE140 : scanEnd 188957 gBlk140 = 190507 := by decide +kernel
  rw [checkGapsBlocks, gBlk140_ok, hE140, Bool.true_and]
  have hE141 : scanEnd 190507 gBlk141 = 191969 := by decide +kernel
  rw [checkGapsBlocks, gBlk141_ok, hE141, Bool.true_and]
  have hE142 : scanEnd 191969 gBlk142 = 193387 := by decide +kernel
  rw [checkGapsBlocks, gBlk142_ok, hE142, Bool.true_and]
  have hE143 : scanEnd 193387 gBlk143 = 194917 := by decide +kernel
  rw [checkGapsBlocks, gBlk143_ok, hE143, Bool.true_and]
  exact gTail9_ok

private def gTail7 : List (List ℕ) := gBlk112 :: gBlk113 :: gBlk114 :: gBlk115 :: gBlk116 :: gBlk117 :: gBlk118 :: gBlk119 :: gBlk120 :: gBlk121 :: gBlk122 :: gBlk123 :: gBlk124 :: gBlk125 :: gBlk126 :: gBlk127 :: gTail8
private lemma gTail7_ok : checkGapsBlocks 147811 gTail7 = true := by
  dsimp [gTail7]
  have hE112 : scanEnd 147811 gBlk112 = 149287 := by decide +kernel
  rw [checkGapsBlocks, gBlk112_ok, hE112, Bool.true_and]
  have hE113 : scanEnd 149287 gBlk113 = 150707 := by decide +kernel
  rw [checkGapsBlocks, gBlk113_ok, hE113, Bool.true_and]
  have hE114 : scanEnd 150707 gBlk114 = 152063 := by decide +kernel
  rw [checkGapsBlocks, gBlk114_ok, hE114, Bool.true_and]
  have hE115 : scanEnd 152063 gBlk115 = 153511 := by decide +kernel
  rw [checkGapsBlocks, gBlk115_ok, hE115, Bool.true_and]
  have hE116 : scanEnd 153511 gBlk116 = 155009 := by decide +kernel
  rw [checkGapsBlocks, gBlk116_ok, hE116, Bool.true_and]
  have hE117 : scanEnd 155009 gBlk117 = 156521 := by decide +kernel
  rw [checkGapsBlocks, gBlk117_ok, hE117, Bool.true_and]
  have hE118 : scanEnd 156521 gBlk118 = 157933 := by decide +kernel
  rw [checkGapsBlocks, gBlk118_ok, hE118, Bool.true_and]
  have hE119 : scanEnd 157933 gBlk119 = 159503 := by decide +kernel
  rw [checkGapsBlocks, gBlk119_ok, hE119, Bool.true_and]
  have hE120 : scanEnd 159503 gBlk120 = 160903 := by decide +kernel
  rw [checkGapsBlocks, gBlk120_ok, hE120, Bool.true_and]
  have hE121 : scanEnd 160903 gBlk121 = 162493 := by decide +kernel
  rw [checkGapsBlocks, gBlk121_ok, hE121, Bool.true_and]
  have hE122 : scanEnd 162493 gBlk122 = 163883 := by decide +kernel
  rw [checkGapsBlocks, gBlk122_ok, hE122, Bool.true_and]
  have hE123 : scanEnd 163883 gBlk123 = 165449 := by decide +kernel
  rw [checkGapsBlocks, gBlk123_ok, hE123, Bool.true_and]
  have hE124 : scanEnd 165449 gBlk124 = 166949 := by decide +kernel
  rw [checkGapsBlocks, gBlk124_ok, hE124, Bool.true_and]
  have hE125 : scanEnd 166949 gBlk125 = 168463 := by decide +kernel
  rw [checkGapsBlocks, gBlk125_ok, hE125, Bool.true_and]
  have hE126 : scanEnd 168463 gBlk126 = 169951 := by decide +kernel
  rw [checkGapsBlocks, gBlk126_ok, hE126, Bool.true_and]
  have hE127 : scanEnd 169951 gBlk127 = 171427 := by decide +kernel
  rw [checkGapsBlocks, gBlk127_ok, hE127, Bool.true_and]
  exact gTail8_ok

private def gTail6 : List (List ℕ) := gBlk96 :: gBlk97 :: gBlk98 :: gBlk99 :: gBlk100 :: gBlk101 :: gBlk102 :: gBlk103 :: gBlk104 :: gBlk105 :: gBlk106 :: gBlk107 :: gBlk108 :: gBlk109 :: gBlk110 :: gBlk111 :: gTail7
private lemma gTail6_ok : checkGapsBlocks 124739 gTail6 = true := by
  dsimp [gTail6]
  have hE96 : scanEnd 124739 gBlk96 = 126143 := by decide +kernel
  rw [checkGapsBlocks, gBlk96_ok, hE96, Bool.true_and]
  have hE97 : scanEnd 126143 gBlk97 = 127663 := by decide +kernel
  rw [checkGapsBlocks, gBlk97_ok, hE97, Bool.true_and]
  have hE98 : scanEnd 127663 gBlk98 = 129011 := by decide +kernel
  rw [checkGapsBlocks, gBlk98_ok, hE98, Bool.true_and]
  have hE99 : scanEnd 129011 gBlk99 = 130447 := by decide +kernel
  rw [checkGapsBlocks, gBlk99_ok, hE99, Bool.true_and]
  have hE100 : scanEnd 130447 gBlk100 = 131933 := by decide +kernel
  rw [checkGapsBlocks, gBlk100_ok, hE100, Bool.true_and]
  have hE101 : scanEnd 131933 gBlk101 = 133327 := by decide +kernel
  rw [checkGapsBlocks, gBlk101_ok, hE101, Bool.true_and]
  have hE102 : scanEnd 133327 gBlk102 = 134867 := by decide +kernel
  rw [checkGapsBlocks, gBlk102_ok, hE102, Bool.true_and]
  have hE103 : scanEnd 134867 gBlk103 = 136273 := by decide +kernel
  rw [checkGapsBlocks, gBlk103_ok, hE103, Bool.true_and]
  have hE104 : scanEnd 136273 gBlk104 = 137597 := by decide +kernel
  rw [checkGapsBlocks, gBlk104_ok, hE104, Bool.true_and]
  have hE105 : scanEnd 137597 gBlk105 = 139109 := by decide +kernel
  rw [checkGapsBlocks, gBlk105_ok, hE105, Bool.true_and]
  have hE106 : scanEnd 139109 gBlk106 = 140533 := by decide +kernel
  rw [checkGapsBlocks, gBlk106_ok, hE106, Bool.true_and]
  have hE107 : scanEnd 140533 gBlk107 = 141907 := by decide +kernel
  rw [checkGapsBlocks, gBlk107_ok, hE107, Bool.true_and]
  have hE108 : scanEnd 141907 gBlk108 = 143483 := by decide +kernel
  rw [checkGapsBlocks, gBlk108_ok, hE108, Bool.true_and]
  have hE109 : scanEnd 143483 gBlk109 = 144967 := by decide +kernel
  rw [checkGapsBlocks, gBlk109_ok, hE109, Bool.true_and]
  have hE110 : scanEnd 144967 gBlk110 = 146383 := by decide +kernel
  rw [checkGapsBlocks, gBlk110_ok, hE110, Bool.true_and]
  have hE111 : scanEnd 146383 gBlk111 = 147811 := by decide +kernel
  rw [checkGapsBlocks, gBlk111_ok, hE111, Bool.true_and]
  exact gTail7_ok

private def gTail5 : List (List ℕ) := gBlk80 :: gBlk81 :: gBlk82 :: gBlk83 :: gBlk84 :: gBlk85 :: gBlk86 :: gBlk87 :: gBlk88 :: gBlk89 :: gBlk90 :: gBlk91 :: gBlk92 :: gBlk93 :: gBlk94 :: gBlk95 :: gTail6
private lemma gTail5_ok : checkGapsBlocks 101929 gTail5 = true := by
  dsimp [gTail5]
  have hE80 : scanEnd 101929 gBlk80 = 103393 := by decide +kernel
  rw [checkGapsBlocks, gBlk80_ok, hE80, Bool.true_and]
  have hE81 : scanEnd 103393 gBlk81 = 104773 := by decide +kernel
  rw [checkGapsBlocks, gBlk81_ok, hE81, Bool.true_and]
  have hE82 : scanEnd 104773 gBlk82 = 106261 := by decide +kernel
  rw [checkGapsBlocks, gBlk82_ok, hE82, Bool.true_and]
  have hE83 : scanEnd 106261 gBlk83 = 107699 := by decide +kernel
  rw [checkGapsBlocks, gBlk83_ok, hE83, Bool.true_and]
  have hE84 : scanEnd 107699 gBlk84 = 109063 := by decide +kernel
  rw [checkGapsBlocks, gBlk84_ok, hE84, Bool.true_and]
  have hE85 : scanEnd 109063 gBlk85 = 110543 := by decide +kernel
  rw [checkGapsBlocks, gBlk85_ok, hE85, Bool.true_and]
  have hE86 : scanEnd 110543 gBlk86 = 111919 := by decide +kernel
  rw [checkGapsBlocks, gBlk86_ok, hE86, Bool.true_and]
  have hE87 : scanEnd 111919 gBlk87 = 113327 := by decide +kernel
  rw [checkGapsBlocks, gBlk87_ok, hE87, Bool.true_and]
  have hE88 : scanEnd 113327 gBlk88 = 114799 := by decide +kernel
  rw [checkGapsBlocks, gBlk88_ok, hE88, Bool.true_and]
  have hE89 : scanEnd 114799 gBlk89 = 116191 := by decide +kernel
  rw [checkGapsBlocks, gBlk89_ok, hE89, Bool.true_and]
  have hE90 : scanEnd 116191 gBlk90 = 117679 := by decide +kernel
  rw [checkGapsBlocks, gBlk90_ok, hE90, Bool.true_and]
  have hE91 : scanEnd 117679 gBlk91 = 119099 := by decide +kernel
  rw [checkGapsBlocks, gBlk91_ok, hE91, Bool.true_and]
  have hE92 : scanEnd 119099 gBlk92 = 120569 := by decide +kernel
  rw [checkGapsBlocks, gBlk92_ok, hE92, Bool.true_and]
  have hE93 : scanEnd 120569 gBlk93 = 121931 := by decide +kernel
  rw [checkGapsBlocks, gBlk93_ok, hE93, Bool.true_and]
  have hE94 : scanEnd 121931 gBlk94 = 123341 := by decide +kernel
  rw [checkGapsBlocks, gBlk94_ok, hE94, Bool.true_and]
  have hE95 : scanEnd 123341 gBlk95 = 124739 := by decide +kernel
  rw [checkGapsBlocks, gBlk95_ok, hE95, Bool.true_and]
  exact gTail6_ok

private def gTail4 : List (List ℕ) := gBlk64 :: gBlk65 :: gBlk66 :: gBlk67 :: gBlk68 :: gBlk69 :: gBlk70 :: gBlk71 :: gBlk72 :: gBlk73 :: gBlk74 :: gBlk75 :: gBlk76 :: gBlk77 :: gBlk78 :: gBlk79 :: gTail5
private lemma gTail4_ok : checkGapsBlocks 79693 gTail4 = true := by
  dsimp [gTail4]
  have hE64 : scanEnd 79693 gBlk64 = 81023 := by decide +kernel
  rw [checkGapsBlocks, gBlk64_ok, hE64, Bool.true_and]
  have hE65 : scanEnd 81023 gBlk65 = 82351 := by decide +kernel
  rw [checkGapsBlocks, gBlk65_ok, hE65, Bool.true_and]
  have hE66 : scanEnd 82351 gBlk66 = 83777 := by decide +kernel
  rw [checkGapsBlocks, gBlk66_ok, hE66, Bool.true_and]
  have hE67 : scanEnd 83777 gBlk67 = 85201 := by decide +kernel
  rw [checkGapsBlocks, gBlk67_ok, hE67, Bool.true_and]
  have hE68 : scanEnd 85201 gBlk68 = 86573 := by decide +kernel
  rw [checkGapsBlocks, gBlk68_ok, hE68, Bool.true_and]
  have hE69 : scanEnd 86573 gBlk69 = 87961 := by decide +kernel
  rw [checkGapsBlocks, gBlk69_ok, hE69, Bool.true_and]
  have hE70 : scanEnd 87961 gBlk70 = 89449 := by decide +kernel
  rw [checkGapsBlocks, gBlk70_ok, hE70, Bool.true_and]
  have hE71 : scanEnd 89449 gBlk71 = 90793 := by decide +kernel
  rw [checkGapsBlocks, gBlk71_ok, hE71, Bool.true_and]
  have hE72 : scanEnd 90793 gBlk72 = 92221 := by decide +kernel
  rw [checkGapsBlocks, gBlk72_ok, hE72, Bool.true_and]
  have hE73 : scanEnd 92221 gBlk73 = 93491 := by decide +kernel
  rw [checkGapsBlocks, gBlk73_ok, hE73, Bool.true_and]
  have hE74 : scanEnd 93491 gBlk74 = 94903 := by decide +kernel
  rw [checkGapsBlocks, gBlk74_ok, hE74, Bool.true_and]
  have hE75 : scanEnd 94903 gBlk75 = 96259 := by decide +kernel
  rw [checkGapsBlocks, gBlk75_ok, hE75, Bool.true_and]
  have hE76 : scanEnd 96259 gBlk76 = 97711 := by decide +kernel
  rw [checkGapsBlocks, gBlk76_ok, hE76, Bool.true_and]
  have hE77 : scanEnd 97711 gBlk77 = 99119 := by decide +kernel
  rw [checkGapsBlocks, gBlk77_ok, hE77, Bool.true_and]
  have hE78 : scanEnd 99119 gBlk78 = 100537 := by decide +kernel
  rw [checkGapsBlocks, gBlk78_ok, hE78, Bool.true_and]
  have hE79 : scanEnd 100537 gBlk79 = 101929 := by decide +kernel
  rw [checkGapsBlocks, gBlk79_ok, hE79, Bool.true_and]
  exact gTail5_ok

private def gTail3 : List (List ℕ) := gBlk48 :: gBlk49 :: gBlk50 :: gBlk51 :: gBlk52 :: gBlk53 :: gBlk54 :: gBlk55 :: gBlk56 :: gBlk57 :: gBlk58 :: gBlk59 :: gBlk60 :: gBlk61 :: gBlk62 :: gBlk63 :: gTail4
private lemma gTail3_ok : checkGapsBlocks 57793 gTail3 = true := by
  dsimp [gTail3]
  have hE48 : scanEnd 57793 gBlk48 = 59119 := by decide +kernel
  rw [checkGapsBlocks, gBlk48_ok, hE48, Bool.true_and]
  have hE49 : scanEnd 59119 gBlk49 = 60497 := by decide +kernel
  rw [checkGapsBlocks, gBlk49_ok, hE49, Bool.true_and]
  have hE50 : scanEnd 60497 gBlk50 = 61879 := by decide +kernel
  rw [checkGapsBlocks, gBlk50_ok, hE50, Bool.true_and]
  have hE51 : scanEnd 61879 gBlk51 = 63317 := by decide +kernel
  rw [checkGapsBlocks, gBlk51_ok, hE51, Bool.true_and]
  have hE52 : scanEnd 63317 gBlk52 = 64661 := by decide +kernel
  rw [checkGapsBlocks, gBlk52_ok, hE52, Bool.true_and]
  have hE53 : scanEnd 64661 gBlk53 = 65963 := by decide +kernel
  rw [checkGapsBlocks, gBlk53_ok, hE53, Bool.true_and]
  have hE54 : scanEnd 65963 gBlk54 = 67369 := by decide +kernel
  rw [checkGapsBlocks, gBlk54_ok, hE54, Bool.true_and]
  have hE55 : scanEnd 67369 gBlk55 = 68737 := by decide +kernel
  rw [checkGapsBlocks, gBlk55_ok, hE55, Bool.true_and]
  have hE56 : scanEnd 68737 gBlk56 = 70177 := by decide +kernel
  rw [checkGapsBlocks, gBlk56_ok, hE56, Bool.true_and]
  have hE57 : scanEnd 70177 gBlk57 = 71437 := by decide +kernel
  rw [checkGapsBlocks, gBlk57_ok, hE57, Bool.true_and]
  have hE58 : scanEnd 71437 gBlk58 = 72797 := by decide +kernel
  rw [checkGapsBlocks, gBlk58_ok, hE58, Bool.true_and]
  have hE59 : scanEnd 72797 gBlk59 = 74197 := by decide +kernel
  rw [checkGapsBlocks, gBlk59_ok, hE59, Bool.true_and]
  have hE60 : scanEnd 74197 gBlk60 = 75541 := by decide +kernel
  rw [checkGapsBlocks, gBlk60_ok, hE60, Bool.true_and]
  have hE61 : scanEnd 75541 gBlk61 = 76949 := by decide +kernel
  rw [checkGapsBlocks, gBlk61_ok, hE61, Bool.true_and]
  have hE62 : scanEnd 76949 gBlk62 = 78277 := by decide +kernel
  rw [checkGapsBlocks, gBlk62_ok, hE62, Bool.true_and]
  have hE63 : scanEnd 78277 gBlk63 = 79693 := by decide +kernel
  rw [checkGapsBlocks, gBlk63_ok, hE63, Bool.true_and]
  exact gTail4_ok

private def gTail2 : List (List ℕ) := gBlk32 :: gBlk33 :: gBlk34 :: gBlk35 :: gBlk36 :: gBlk37 :: gBlk38 :: gBlk39 :: gBlk40 :: gBlk41 :: gBlk42 :: gBlk43 :: gBlk44 :: gBlk45 :: gBlk46 :: gBlk47 :: gTail3
private lemma gTail2_ok : checkGapsBlocks 36809 gTail2 = true := by
  dsimp [gTail2]
  have hE32 : scanEnd 36809 gBlk32 = 38149 := by decide +kernel
  rw [checkGapsBlocks, gBlk32_ok, hE32, Bool.true_and]
  have hE33 : scanEnd 38149 gBlk33 = 39397 := by decide +kernel
  rw [checkGapsBlocks, gBlk33_ok, hE33, Bool.true_and]
  have hE34 : scanEnd 39397 gBlk34 = 40787 := by decide +kernel
  rw [checkGapsBlocks, gBlk34_ok, hE34, Bool.true_and]
  have hE35 : scanEnd 40787 gBlk35 = 41999 := by decide +kernel
  rw [checkGapsBlocks, gBlk35_ok, hE35, Bool.true_and]
  have hE36 : scanEnd 41999 gBlk36 = 43237 := by decide +kernel
  rw [checkGapsBlocks, gBlk36_ok, hE36, Bool.true_and]
  have hE37 : scanEnd 43237 gBlk37 = 44617 := by decide +kernel
  rw [checkGapsBlocks, gBlk37_ok, hE37, Bool.true_and]
  have hE38 : scanEnd 44617 gBlk38 = 45959 := by decide +kernel
  rw [checkGapsBlocks, gBlk38_ok, hE38, Bool.true_and]
  have hE39 : scanEnd 45959 gBlk39 = 47317 := by decide +kernel
  rw [checkGapsBlocks, gBlk39_ok, hE39, Bool.true_and]
  have hE40 : scanEnd 47317 gBlk40 = 48623 := by decide +kernel
  rw [checkGapsBlocks, gBlk40_ok, hE40, Bool.true_and]
  have hE41 : scanEnd 48623 gBlk41 = 49919 := by decide +kernel
  rw [checkGapsBlocks, gBlk41_ok, hE41, Bool.true_and]
  have hE42 : scanEnd 49919 gBlk42 = 51263 := by decide +kernel
  rw [checkGapsBlocks, gBlk42_ok, hE42, Bool.true_and]
  have hE43 : scanEnd 51263 gBlk43 = 52567 := by decide +kernel
  rw [checkGapsBlocks, gBlk43_ok, hE43, Bool.true_and]
  have hE44 : scanEnd 52567 gBlk44 = 53891 := by decide +kernel
  rw [checkGapsBlocks, gBlk44_ok, hE44, Bool.true_and]
  have hE45 : scanEnd 53891 gBlk45 = 55229 := by decide +kernel
  rw [checkGapsBlocks, gBlk45_ok, hE45, Bool.true_and]
  have hE46 : scanEnd 55229 gBlk46 = 56531 := by decide +kernel
  rw [checkGapsBlocks, gBlk46_ok, hE46, Bool.true_and]
  have hE47 : scanEnd 56531 gBlk47 = 57793 := by decide +kernel
  rw [checkGapsBlocks, gBlk47_ok, hE47, Bool.true_and]
  exact gTail3_ok

private def gTail1 : List (List ℕ) := gBlk16 :: gBlk17 :: gBlk18 :: gBlk19 :: gBlk20 :: gBlk21 :: gBlk22 :: gBlk23 :: gBlk24 :: gBlk25 :: gBlk26 :: gBlk27 :: gBlk28 :: gBlk29 :: gBlk30 :: gBlk31 :: gTail2
private lemma gTail1_ok : checkGapsBlocks 16927 gTail1 = true := by
  dsimp [gTail1]
  have hE16 : scanEnd 16927 gBlk16 = 18097 := by decide +kernel
  rw [checkGapsBlocks, gBlk16_ok, hE16, Bool.true_and]
  have hE17 : scanEnd 18097 gBlk17 = 19391 := by decide +kernel
  rw [checkGapsBlocks, gBlk17_ok, hE17, Bool.true_and]
  have hE18 : scanEnd 19391 gBlk18 = 20543 := by decide +kernel
  rw [checkGapsBlocks, gBlk18_ok, hE18, Bool.true_and]
  have hE19 : scanEnd 20543 gBlk19 = 21751 := by decide +kernel
  rw [checkGapsBlocks, gBlk19_ok, hE19, Bool.true_and]
  have hE20 : scanEnd 21751 gBlk20 = 22963 := by decide +kernel
  rw [checkGapsBlocks, gBlk20_ok, hE20, Bool.true_and]
  have hE21 : scanEnd 22963 gBlk21 = 24109 := by decide +kernel
  rw [checkGapsBlocks, gBlk21_ok, hE21, Bool.true_and]
  have hE22 : scanEnd 24109 gBlk22 = 25453 := by decide +kernel
  rw [checkGapsBlocks, gBlk22_ok, hE22, Bool.true_and]
  have hE23 : scanEnd 25453 gBlk23 = 26699 := by decide +kernel
  rw [checkGapsBlocks, gBlk23_ok, hE23, Bool.true_and]
  have hE24 : scanEnd 26699 gBlk24 = 27947 := by decide +kernel
  rw [checkGapsBlocks, gBlk24_ok, hE24, Bool.true_and]
  have hE25 : scanEnd 27947 gBlk25 = 29179 := by decide +kernel
  rw [checkGapsBlocks, gBlk25_ok, hE25, Bool.true_and]
  have hE26 : scanEnd 29179 gBlk26 = 30509 := by decide +kernel
  rw [checkGapsBlocks, gBlk26_ok, hE26, Bool.true_and]
  have hE27 : scanEnd 30509 gBlk27 = 31769 := by decide +kernel
  rw [checkGapsBlocks, gBlk27_ok, hE27, Bool.true_and]
  have hE28 : scanEnd 31769 gBlk28 = 32999 := by decide +kernel
  rw [checkGapsBlocks, gBlk28_ok, hE28, Bool.true_and]
  have hE29 : scanEnd 32999 gBlk29 = 34261 := by decide +kernel
  rw [checkGapsBlocks, gBlk29_ok, hE29, Bool.true_and]
  have hE30 : scanEnd 34261 gBlk30 = 35527 := by decide +kernel
  rw [checkGapsBlocks, gBlk30_ok, hE30, Bool.true_and]
  have hE31 : scanEnd 35527 gBlk31 = 36809 := by decide +kernel
  rw [checkGapsBlocks, gBlk31_ok, hE31, Bool.true_and]
  exact gTail2_ok

private def gTail0 : List (List ℕ) := gBlk0 :: gBlk1 :: gBlk2 :: gBlk3 :: gBlk4 :: gBlk5 :: gBlk6 :: gBlk7 :: gBlk8 :: gBlk9 :: gBlk10 :: gBlk11 :: gBlk12 :: gBlk13 :: gBlk14 :: gBlk15 :: gTail1
private lemma gTail0_ok : checkGapsBlocks 1 gTail0 = true := by
  dsimp [gTail0]
  have hE0 : scanEnd 1 gBlk0 = 673 := by decide +kernel
  rw [checkGapsBlocks, gBlk0_ok, hE0, Bool.true_and]
  have hE1 : scanEnd 673 gBlk1 = 1549 := by decide +kernel
  rw [checkGapsBlocks, gBlk1_ok, hE1, Bool.true_and]
  have hE2 : scanEnd 1549 gBlk2 = 2473 := by decide +kernel
  rw [checkGapsBlocks, gBlk2_ok, hE2, Bool.true_and]
  have hE3 : scanEnd 2473 gBlk3 = 3491 := by decide +kernel
  rw [checkGapsBlocks, gBlk3_ok, hE3, Bool.true_and]
  have hE4 : scanEnd 3491 gBlk4 = 4493 := by decide +kernel
  rw [checkGapsBlocks, gBlk4_ok, hE4, Bool.true_and]
  have hE5 : scanEnd 4493 gBlk5 = 5531 := by decide +kernel
  rw [checkGapsBlocks, gBlk5_ok, hE5, Bool.true_and]
  have hE6 : scanEnd 5531 gBlk6 = 6607 := by decide +kernel
  rw [checkGapsBlocks, gBlk6_ok, hE6, Bool.true_and]
  have hE7 : scanEnd 6607 gBlk7 = 7691 := by decide +kernel
  rw [checkGapsBlocks, gBlk7_ok, hE7, Bool.true_and]
  have hE8 : scanEnd 7691 gBlk8 = 8819 := by decide +kernel
  rw [checkGapsBlocks, gBlk8_ok, hE8, Bool.true_and]
  have hE9 : scanEnd 8819 gBlk9 = 9887 := by decide +kernel
  rw [checkGapsBlocks, gBlk9_ok, hE9, Bool.true_and]
  have hE10 : scanEnd 9887 gBlk10 = 11071 := by decide +kernel
  rw [checkGapsBlocks, gBlk10_ok, hE10, Bool.true_and]
  have hE11 : scanEnd 11071 gBlk11 = 12251 := by decide +kernel
  rw [checkGapsBlocks, gBlk11_ok, hE11, Bool.true_and]
  have hE12 : scanEnd 12251 gBlk12 = 13367 := by decide +kernel
  rw [checkGapsBlocks, gBlk12_ok, hE12, Bool.true_and]
  have hE13 : scanEnd 13367 gBlk13 = 14563 := by decide +kernel
  rw [checkGapsBlocks, gBlk13_ok, hE13, Bool.true_and]
  have hE14 : scanEnd 14563 gBlk14 = 15679 := by decide +kernel
  rw [checkGapsBlocks, gBlk14_ok, hE14, Bool.true_and]
  have hE15 : scanEnd 15679 gBlk15 = 16927 := by decide +kernel
  rw [checkGapsBlocks, gBlk15_ok, hE15, Bool.true_and]
  exact gTail1_ok

private def allGBlks : List (List ℕ) := gTail0

private lemma allGBlks_ok : checkGapsBlocks 1 allGBlks = true := gTail0_ok

private def allGaps : List ℕ := allGBlks.flatten

private lemma allGaps_len : allGaps.length = 39016 := by
  have hsum : (allGBlks.map List.length).sum = 39016 := by decide +kernel
  rw [allGaps, List.length_flatten, hsum]

private def primes39016 : List ℕ := scanGaps 1 allGaps

private lemma primes39016_len : primes39016.length = 39016 := by
  rw [primes39016, scanGaps_len, allGaps_len]

private lemma nth_prime_eq (i : ℕ) (hi : i < 39016) :
    Nat.nth Nat.Prime i = primes39016[i]'(by rw [primes39016_len]; exact hi) := by
  have hcnt0 : Nat.count Nat.Prime (1 + 1) = 0 := by
    rw [Nat.count_eq_zero ⟨2, Nat.prime_two⟩, Nat.nth_prime_zero_eq_two]
  have hchk : checkGaps 1 allGaps = true := checkGapsBlocks_sound 1 allGBlks allGBlks_ok
  simpa [primes39016] using checkGaps_nth allGaps 1 0 hchk hcnt0 i (by rw [allGaps_len]; exact hi)

private def skipGBlks : ℕ → ℕ → ℕ → List (List ℕ) → ℕ × ℕ × List (List ℕ)
  | 0, cnt, s, rest => (cnt, s, rest)
  | _ + 1, cnt, s, [] => (cnt, s, [])
  | k + 1, cnt, s, gs :: rest => skipGBlks k (cnt + gs.length) (s + gs.sum) rest

private def SkipInv (cnt s : ℕ) (rest : List (List ℕ)) : Prop :=
  ∃ pref : List ℕ, allGaps = pref ++ rest.flatten ∧ pref.length = cnt ∧ scanEnd 1 pref = s

private lemma skipGBlks_inv :
    ∀ k cnt s rest, SkipInv cnt s rest →
      let st := skipGBlks k cnt s rest
      SkipInv st.1 st.2.1 st.2.2
  | 0, _, _, _, h => h
  | _ + 1, _, _, [], h => h
  | k + 1, cnt, s, gs :: rest, ⟨pref, heq, hlen, hs⟩ => by
    have hinv' : SkipInv (cnt + gs.length) (s + gs.sum) rest := by
      refine ⟨pref ++ gs, ?_, ?_, ?_⟩
      · simpa [List.flatten_cons, List.append_assoc] using heq
      · simp [hlen]
      · simp [scanEnd, ← hs, Nat.add_assoc]
    exact skipGBlks_inv k (cnt + gs.length) (s + gs.sum) rest hinv'

private lemma my_getElem_congr_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) :
    l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

private lemma my_getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) :
    l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma primes39016_skip_getElem {cnt s : ℕ} {head tl : List ℕ} {pref : List ℕ}
    (heq : allGaps = pref ++ (head ++ tl)) (hlen : pref.length = cnt) (hs : scanEnd 1 pref = s)
    {t : ℕ} (ht : t < head.length) :
    primes39016[cnt + t]'(by
      rw [primes39016_len, ← allGaps_len, heq, List.length_append, List.length_append, hlen]
      omega) = (scanGaps s head)[t]'(by rw [scanGaps_len]; exact ht) := by
  have hsplit : primes39016 = scanGaps 1 pref ++ (scanGaps s head ++ scanGaps (scanEnd s head) tl) := by
    rw [primes39016, heq, scanGaps_append, hs, scanGaps_append]
  have hlen_pref : (scanGaps 1 pref).length = cnt := by rw [scanGaps_len, hlen]
  have hlen1 : cnt + t < (scanGaps 1 pref ++ (scanGaps s head ++ scanGaps (scanEnd s head) tl)).length := by
    simp only [List.length_append, scanGaps_len, hlen]; omega
  rw [my_getElem_congr_list hsplit _ hlen1]
  rw [List.getElem_append_right (by omega)]
  have hidx : cnt + t - (scanGaps 1 pref).length = t := by omega
  have hlen2 : cnt + t - (scanGaps 1 pref).length < (scanGaps s head ++ scanGaps (scanEnd s head) tl).length := by
    simp only [List.length_append, scanGaps_len]; omega
  rw [my_getElem_congr_idx hidx hlen2 (by simp only [List.length_append, scanGaps_len]; omega)]
  exact List.getElem_append_left (by rw [scanGaps_len]; exact ht)

private def checkPairGaps (i s1 s2 : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => true
  | _ :: _, [_] => true
  | g1 :: rest1, g2a :: g2b :: rest2 =>
    let p1 := s1 + g1
    let p2 := s2 + g2a + g2b
    decide (p2 < 2 * p1 + 2 * (i + 1)) && checkPairGaps (i + 1) p1 p2 rest1 rest2

private lemma checkPairGaps_sound :
    ∀ (gs1 gs2 : List ℕ) (i s1 s2 : ℕ),
      checkPairGaps i s1 s2 gs1 gs2 = true →
      ∀ t (ht1 : t < gs1.length) (ht2 : 2 * t + 1 < gs2.length),
        (scanGaps s2 gs2)[2 * t + 1]'(by rw [scanGaps_len]; exact ht2) <
          2 * (scanGaps s1 gs1)[t]'(by rw [scanGaps_len]; exact ht1) + 2 * (i + t + 1)
  | [], _, _, _, _, _, t, ht1, _ => by simp at ht1
  | _ :: _, [], _, _, _, _, t, _, ht2 => by simp at ht2
  | _ :: _, [_], _, _, _, _, t, _, ht2 => by simp at ht2
  | g1 :: rest1, g2a :: g2b :: rest2, i, s1, s2, h, t, ht1, ht2 => by
    dsimp [checkPairGaps] at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hcmp, hrest⟩
    cases t with
    | zero => simpa [scanGaps, Nat.add_assoc] using hcmp
    | succ k =>
      have hk1 : k < rest1.length := by simp at ht1; omega
      have hk2 : 2 * k + 1 < rest2.length := by simp at ht2; omega
      have hrec := checkPairGaps_sound rest1 rest2 (i + 1) (s1 + g1) (s2 + g2a + g2b) hrest k hk1 hk2
      have hL : (scanGaps s2 (g2a :: g2b :: rest2))[2 * (k + 1) + 1]'(by rw [scanGaps_len]; exact ht2) =
          (scanGaps (s2 + g2a + g2b) rest2)[2 * k + 1]'(by rw [scanGaps_len]; exact hk2) := by
        have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        have hlen' : (2 * k + 1) + 1 + 1 < (scanGaps s2 (g2a :: g2b :: rest2)).length := by
          rw [scanGaps_len]; simp only [List.length_cons] at *; omega
        rw [my_getElem_congr_idx hidx _ hlen']
        simp only [scanGaps, List.getElem_cons_succ]
      have hR : (scanGaps s1 (g1 :: rest1))[k + 1]'(by rw [scanGaps_len]; exact ht1) =
          (scanGaps (s1 + g1) rest1)[k]'(by rw [scanGaps_len]; exact hk1) := rfl
      rw [hL, hR]
      omega

private def checkPairIdx (b lo pairs : ℕ) : Bool :=
  let st1 := skipGBlks b 0 1 allGBlks
  let st2 := skipGBlks (2 * b) 0 1 allGBlks
  (st1.1 == lo) && (st2.1 == 2 * lo) &&
    match st1.2.2, st2.2.2 with
    | gs1 :: _, gs2a :: gs2b :: _ =>
      decide (pairs ≤ gs1.length) && decide (2 * pairs ≤ (gs2a ++ gs2b).length) &&
        checkPairGaps st1.1 st1.2.1 st2.2.1 gs1 (gs2a ++ gs2b)
    | _, _ => false

private lemma checkPairIdx_sound {b lo pairs : ℕ} (h : checkPairIdx b lo pairs = true)
    {n : ℕ} (hn1 : lo + 1 ≤ n) (hn2 : n ≤ lo + pairs) (hhi : 2 * n - 1 < 39016) :
    (OMA.S_oeis_a074766.prime (2 * n) : ℤ) - 2 * OMA.S_oeis_a074766.prime n < 2 * n := by
  have hinv0 : SkipInv 0 1 allGBlks := ⟨[], rfl, rfl, rfl⟩
  have hinv1 := skipGBlks_inv b 0 1 allGBlks hinv0
  have hinv2 := skipGBlks_inv (2 * b) 0 1 allGBlks hinv0
  dsimp only at hinv1 hinv2
  dsimp [checkPairIdx] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hst1, hst2⟩, hmatch⟩
  cases hm1 : (skipGBlks b 0 1 allGBlks).2.2 with
  | nil => rw [hm1] at hmatch; simp at hmatch
  | cons gs1 tl1 =>
    cases hm2 : (skipGBlks (2 * b) 0 1 allGBlks).2.2 with
    | nil => rw [hm1, hm2] at hmatch; simp at hmatch
    | cons gs2a tl2' =>
      cases tl2' with
      | nil => rw [hm1, hm2] at hmatch; simp at hmatch
      | cons gs2b tl2 =>
        rw [hm1, hm2] at hmatch
        rw [hm1] at hinv1
        rw [hm2] at hinv2
        dsimp only at hmatch
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
        rcases hmatch with ⟨⟨hp1, hp2⟩, hchk⟩
        rcases hinv1 with ⟨pref1, heq1, hlen1, hs1⟩
        rcases hinv2 with ⟨pref2, heq2, hlen2, hs2⟩
        set t := n - 1 - lo
        have ht1 : t < gs1.length := by omega
        have ht2 : 2 * t + 1 < (gs2a ++ gs2b).length := by omega
        have hpg := checkPairGaps_sound gs1 (gs2a ++ gs2b) _ _ _ hchk t ht1 ht2
        rw [hst1] at hpg
        have heq1' : allGaps = pref1 ++ (gs1 ++ tl1.flatten) := by simpa [List.flatten_cons, List.append_assoc] using heq1
        have heq2' : allGaps = pref2 ++ ((gs2a ++ gs2b) ++ tl2.flatten) := by simpa [List.flatten_cons, List.append_assoc] using heq2
        have hp_n := primes39016_skip_getElem heq1' hlen1 hs1 ht1
        have hp_2n := primes39016_skip_getElem heq2' hlen2 hs2 ht2
        have idx1 : (skipGBlks b 0 1 allGBlks).1 + t = n - 1 := by omega
        have idx2 : (skipGBlks (2 * b) 0 1 allGBlks).1 + (2 * t + 1) = 2 * n - 1 := by omega
        have hni : n - 1 < 39016 := by omega
        have hn_eq : OMA.S_oeis_a074766.prime n = (scanGaps (skipGBlks b 0 1 allGBlks).2.1 gs1)[t]'(by rw [scanGaps_len]; exact ht1) := by
          dsimp [OMA.S_oeis_a074766.prime]
          rw [nth_prime_eq (n - 1) hni]
          exact (my_getElem_congr_idx idx1.symm _ _).trans hp_n
        have h2n_eq : OMA.S_oeis_a074766.prime (2 * n) = (scanGaps (skipGBlks (2 * b) 0 1 allGBlks).2.1 (gs2a ++ gs2b))[2 * t + 1]'(by rw [scanGaps_len]; exact ht2) := by
          dsimp [OMA.S_oeis_a074766.prime]
          rw [nth_prime_eq (2 * n - 1) hhi]
          exact (my_getElem_congr_idx idx2.symm _ _).trans hp_2n
        have hlt_nat : OMA.S_oeis_a074766.prime (2 * n) < 2 * OMA.S_oeis_a074766.prime n + 2 * n := by
          rw [hn_eq, h2n_eq]
          simpa [show lo + t + 1 = n by omega] using hpg
        omega

private lemma rPair0 : checkPairIdx 0 0 122 = true := by decide +kernel
private lemma rPair1 : checkPairIdx 1 122 122 = true := by decide +kernel
private lemma rPair2 : checkPairIdx 2 244 122 = true := by decide +kernel
private lemma rPair3 : checkPairIdx 3 366 122 = true := by decide +kernel
private lemma rPair4 : checkPairIdx 4 488 122 = true := by decide +kernel
private lemma rPair5 : checkPairIdx 5 610 122 = true := by decide +kernel
private lemma rPair6 : checkPairIdx 6 732 122 = true := by decide +kernel
private lemma rPair7 : checkPairIdx 7 854 122 = true := by decide +kernel
private lemma rPair8 : checkPairIdx 8 976 122 = true := by decide +kernel
private lemma rPair9 : checkPairIdx 9 1098 122 = true := by decide +kernel
private lemma rPair10 : checkPairIdx 10 1220 122 = true := by decide +kernel
private lemma rPair11 : checkPairIdx 11 1342 122 = true := by decide +kernel
private lemma rPair12 : checkPairIdx 12 1464 122 = true := by decide +kernel
private lemma rPair13 : checkPairIdx 13 1586 122 = true := by decide +kernel
private lemma rPair14 : checkPairIdx 14 1708 122 = true := by decide +kernel
private lemma rPair15 : checkPairIdx 15 1830 122 = true := by decide +kernel
private lemma rPair16 : checkPairIdx 16 1952 122 = true := by decide +kernel
private lemma rPair17 : checkPairIdx 17 2074 122 = true := by decide +kernel
private lemma rPair18 : checkPairIdx 18 2196 122 = true := by decide +kernel
private lemma rPair19 : checkPairIdx 19 2318 122 = true := by decide +kernel
private lemma rPair20 : checkPairIdx 20 2440 122 = true := by decide +kernel
private lemma rPair21 : checkPairIdx 21 2562 122 = true := by decide +kernel
private lemma rPair22 : checkPairIdx 22 2684 122 = true := by decide +kernel
private lemma rPair23 : checkPairIdx 23 2806 122 = true := by decide +kernel
private lemma rPair24 : checkPairIdx 24 2928 122 = true := by decide +kernel
private lemma rPair25 : checkPairIdx 25 3050 122 = true := by decide +kernel
private lemma rPair26 : checkPairIdx 26 3172 122 = true := by decide +kernel
private lemma rPair27 : checkPairIdx 27 3294 122 = true := by decide +kernel
private lemma rPair28 : checkPairIdx 28 3416 122 = true := by decide +kernel
private lemma rPair29 : checkPairIdx 29 3538 122 = true := by decide +kernel
private lemma rPair30 : checkPairIdx 30 3660 122 = true := by decide +kernel
private lemma rPair31 : checkPairIdx 31 3782 122 = true := by decide +kernel
private lemma rPair32 : checkPairIdx 32 3904 122 = true := by decide +kernel
private lemma rPair33 : checkPairIdx 33 4026 122 = true := by decide +kernel
private lemma rPair34 : checkPairIdx 34 4148 122 = true := by decide +kernel
private lemma rPair35 : checkPairIdx 35 4270 122 = true := by decide +kernel
private lemma rPair36 : checkPairIdx 36 4392 122 = true := by decide +kernel
private lemma rPair37 : checkPairIdx 37 4514 122 = true := by decide +kernel
private lemma rPair38 : checkPairIdx 38 4636 122 = true := by decide +kernel
private lemma rPair39 : checkPairIdx 39 4758 122 = true := by decide +kernel
private lemma rPair40 : checkPairIdx 40 4880 122 = true := by decide +kernel
private lemma rPair41 : checkPairIdx 41 5002 122 = true := by decide +kernel
private lemma rPair42 : checkPairIdx 42 5124 122 = true := by decide +kernel
private lemma rPair43 : checkPairIdx 43 5246 122 = true := by decide +kernel
private lemma rPair44 : checkPairIdx 44 5368 122 = true := by decide +kernel
private lemma rPair45 : checkPairIdx 45 5490 122 = true := by decide +kernel
private lemma rPair46 : checkPairIdx 46 5612 122 = true := by decide +kernel
private lemma rPair47 : checkPairIdx 47 5734 122 = true := by decide +kernel
private lemma rPair48 : checkPairIdx 48 5856 122 = true := by decide +kernel
private lemma rPair49 : checkPairIdx 49 5978 122 = true := by decide +kernel
private lemma rPair50 : checkPairIdx 50 6100 122 = true := by decide +kernel
private lemma rPair51 : checkPairIdx 51 6222 122 = true := by decide +kernel
private lemma rPair52 : checkPairIdx 52 6344 122 = true := by decide +kernel
private lemma rPair53 : checkPairIdx 53 6466 122 = true := by decide +kernel
private lemma rPair54 : checkPairIdx 54 6588 122 = true := by decide +kernel
private lemma rPair55 : checkPairIdx 55 6710 122 = true := by decide +kernel
private lemma rPair56 : checkPairIdx 56 6832 122 = true := by decide +kernel
private lemma rPair57 : checkPairIdx 57 6954 122 = true := by decide +kernel
private lemma rPair58 : checkPairIdx 58 7076 122 = true := by decide +kernel
private lemma rPair59 : checkPairIdx 59 7198 122 = true := by decide +kernel
private lemma rPair60 : checkPairIdx 60 7320 122 = true := by decide +kernel
private lemma rPair61 : checkPairIdx 61 7442 122 = true := by decide +kernel
private lemma rPair62 : checkPairIdx 62 7564 122 = true := by decide +kernel
private lemma rPair63 : checkPairIdx 63 7686 122 = true := by decide +kernel
private lemma rPair64 : checkPairIdx 64 7808 122 = true := by decide +kernel
private lemma rPair65 : checkPairIdx 65 7930 122 = true := by decide +kernel
private lemma rPair66 : checkPairIdx 66 8052 122 = true := by decide +kernel
private lemma rPair67 : checkPairIdx 67 8174 122 = true := by decide +kernel
private lemma rPair68 : checkPairIdx 68 8296 122 = true := by decide +kernel
private lemma rPair69 : checkPairIdx 69 8418 122 = true := by decide +kernel
private lemma rPair70 : checkPairIdx 70 8540 122 = true := by decide +kernel
private lemma rPair71 : checkPairIdx 71 8662 122 = true := by decide +kernel
private lemma rPair72 : checkPairIdx 72 8784 122 = true := by decide +kernel
private lemma rPair73 : checkPairIdx 73 8906 122 = true := by decide +kernel
private lemma rPair74 : checkPairIdx 74 9028 122 = true := by decide +kernel
private lemma rPair75 : checkPairIdx 75 9150 122 = true := by decide +kernel
private lemma rPair76 : checkPairIdx 76 9272 122 = true := by decide +kernel
private lemma rPair77 : checkPairIdx 77 9394 122 = true := by decide +kernel
private lemma rPair78 : checkPairIdx 78 9516 122 = true := by decide +kernel
private lemma rPair79 : checkPairIdx 79 9638 122 = true := by decide +kernel
private lemma rPair80 : checkPairIdx 80 9760 122 = true := by decide +kernel
private lemma rPair81 : checkPairIdx 81 9882 122 = true := by decide +kernel
private lemma rPair82 : checkPairIdx 82 10004 122 = true := by decide +kernel
private lemma rPair83 : checkPairIdx 83 10126 122 = true := by decide +kernel
private lemma rPair84 : checkPairIdx 84 10248 122 = true := by decide +kernel
private lemma rPair85 : checkPairIdx 85 10370 122 = true := by decide +kernel
private lemma rPair86 : checkPairIdx 86 10492 122 = true := by decide +kernel
private lemma rPair87 : checkPairIdx 87 10614 122 = true := by decide +kernel
private lemma rPair88 : checkPairIdx 88 10736 122 = true := by decide +kernel
private lemma rPair89 : checkPairIdx 89 10858 122 = true := by decide +kernel
private lemma rPair90 : checkPairIdx 90 10980 122 = true := by decide +kernel
private lemma rPair91 : checkPairIdx 91 11102 122 = true := by decide +kernel
private lemma rPair92 : checkPairIdx 92 11224 122 = true := by decide +kernel
private lemma rPair93 : checkPairIdx 93 11346 122 = true := by decide +kernel
private lemma rPair94 : checkPairIdx 94 11468 122 = true := by decide +kernel
private lemma rPair95 : checkPairIdx 95 11590 122 = true := by decide +kernel
private lemma rPair96 : checkPairIdx 96 11712 122 = true := by decide +kernel
private lemma rPair97 : checkPairIdx 97 11834 122 = true := by decide +kernel
private lemma rPair98 : checkPairIdx 98 11956 122 = true := by decide +kernel
private lemma rPair99 : checkPairIdx 99 12078 122 = true := by decide +kernel
private lemma rPair100 : checkPairIdx 100 12200 122 = true := by decide +kernel
private lemma rPair101 : checkPairIdx 101 12322 122 = true := by decide +kernel
private lemma rPair102 : checkPairIdx 102 12444 122 = true := by decide +kernel
private lemma rPair103 : checkPairIdx 103 12566 122 = true := by decide +kernel
private lemma rPair104 : checkPairIdx 104 12688 122 = true := by decide +kernel
private lemma rPair105 : checkPairIdx 105 12810 122 = true := by decide +kernel
private lemma rPair106 : checkPairIdx 106 12932 122 = true := by decide +kernel
private lemma rPair107 : checkPairIdx 107 13054 122 = true := by decide +kernel
private lemma rPair108 : checkPairIdx 108 13176 122 = true := by decide +kernel
private lemma rPair109 : checkPairIdx 109 13298 122 = true := by decide +kernel
private lemma rPair110 : checkPairIdx 110 13420 122 = true := by decide +kernel
private lemma rPair111 : checkPairIdx 111 13542 122 = true := by decide +kernel
private lemma rPair112 : checkPairIdx 112 13664 122 = true := by decide +kernel
private lemma rPair113 : checkPairIdx 113 13786 122 = true := by decide +kernel
private lemma rPair114 : checkPairIdx 114 13908 122 = true := by decide +kernel
private lemma rPair115 : checkPairIdx 115 14030 122 = true := by decide +kernel
private lemma rPair116 : checkPairIdx 116 14152 122 = true := by decide +kernel
private lemma rPair117 : checkPairIdx 117 14274 122 = true := by decide +kernel
private lemma rPair118 : checkPairIdx 118 14396 122 = true := by decide +kernel
private lemma rPair119 : checkPairIdx 119 14518 122 = true := by decide +kernel
private lemma rPair120 : checkPairIdx 120 14640 122 = true := by decide +kernel
private lemma rPair121 : checkPairIdx 121 14762 122 = true := by decide +kernel
private lemma rPair122 : checkPairIdx 122 14884 122 = true := by decide +kernel
private lemma rPair123 : checkPairIdx 123 15006 122 = true := by decide +kernel
private lemma rPair124 : checkPairIdx 124 15128 122 = true := by decide +kernel
private lemma rPair125 : checkPairIdx 125 15250 122 = true := by decide +kernel
private lemma rPair126 : checkPairIdx 126 15372 122 = true := by decide +kernel
private lemma rPair127 : checkPairIdx 127 15494 122 = true := by decide +kernel
private lemma rPair128 : checkPairIdx 128 15616 122 = true := by decide +kernel
private lemma rPair129 : checkPairIdx 129 15738 122 = true := by decide +kernel
private lemma rPair130 : checkPairIdx 130 15860 122 = true := by decide +kernel
private lemma rPair131 : checkPairIdx 131 15982 122 = true := by decide +kernel
private lemma rPair132 : checkPairIdx 132 16104 122 = true := by decide +kernel
private lemma rPair133 : checkPairIdx 133 16226 122 = true := by decide +kernel
private lemma rPair134 : checkPairIdx 134 16348 122 = true := by decide +kernel
private lemma rPair135 : checkPairIdx 135 16470 122 = true := by decide +kernel
private lemma rPair136 : checkPairIdx 136 16592 122 = true := by decide +kernel
private lemma rPair137 : checkPairIdx 137 16714 122 = true := by decide +kernel
private lemma rPair138 : checkPairIdx 138 16836 122 = true := by decide +kernel
private lemma rPair139 : checkPairIdx 139 16958 122 = true := by decide +kernel
private lemma rPair140 : checkPairIdx 140 17080 122 = true := by decide +kernel
private lemma rPair141 : checkPairIdx 141 17202 122 = true := by decide +kernel
private lemma rPair142 : checkPairIdx 142 17324 122 = true := by decide +kernel
private lemma rPair143 : checkPairIdx 143 17446 122 = true := by decide +kernel
private lemma rPair144 : checkPairIdx 144 17568 122 = true := by decide +kernel
private lemma rPair145 : checkPairIdx 145 17690 122 = true := by decide +kernel
private lemma rPair146 : checkPairIdx 146 17812 122 = true := by decide +kernel
private lemma rPair147 : checkPairIdx 147 17934 122 = true := by decide +kernel
private lemma rPair148 : checkPairIdx 148 18056 122 = true := by decide +kernel
private lemma rPair149 : checkPairIdx 149 18178 122 = true := by decide +kernel
private lemma rPair150 : checkPairIdx 150 18300 122 = true := by decide +kernel
private lemma rPair151 : checkPairIdx 151 18422 122 = true := by decide +kernel
private lemma rPair152 : checkPairIdx 152 18544 122 = true := by decide +kernel
private lemma rPair153 : checkPairIdx 153 18666 122 = true := by decide +kernel
private lemma rPair154 : checkPairIdx 154 18788 122 = true := by decide +kernel
private lemma rPair155 : checkPairIdx 155 18910 122 = true := by decide +kernel
private lemma rPair156 : checkPairIdx 156 19032 122 = true := by decide +kernel
private lemma rPair157 : checkPairIdx 157 19154 122 = true := by decide +kernel
private lemma rPair158 : checkPairIdx 158 19276 122 = true := by decide +kernel
private lemma rPair159 : checkPairIdx 159 19398 110 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a074766_R1.H1 := by
  intro n hn1 hn_lt
  by_cases h_9761 : n < 9761
  · by_cases h_4881 : n < 4881
    · by_cases h_2441 : n < 2441
      · by_cases h_1221 : n < 1221
        · by_cases h_611 : n < 611
          · by_cases h_245 : n < 245
            · by_cases h_123 : n < 123
              · exact checkPairIdx_sound rPair0 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair1 (by omega) (by omega) (by omega)
            · by_cases h_367 : n < 367
              · exact checkPairIdx_sound rPair2 (by omega) (by omega) (by omega)
              · by_cases h_489 : n < 489
                · exact checkPairIdx_sound rPair3 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair4 (by omega) (by omega) (by omega)
          · by_cases h_855 : n < 855
            · by_cases h_733 : n < 733
              · exact checkPairIdx_sound rPair5 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair6 (by omega) (by omega) (by omega)
            · by_cases h_977 : n < 977
              · exact checkPairIdx_sound rPair7 (by omega) (by omega) (by omega)
              · by_cases h_1099 : n < 1099
                · exact checkPairIdx_sound rPair8 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair9 (by omega) (by omega) (by omega)
        · by_cases h_1831 : n < 1831
          · by_cases h_1465 : n < 1465
            · by_cases h_1343 : n < 1343
              · exact checkPairIdx_sound rPair10 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair11 (by omega) (by omega) (by omega)
            · by_cases h_1587 : n < 1587
              · exact checkPairIdx_sound rPair12 (by omega) (by omega) (by omega)
              · by_cases h_1709 : n < 1709
                · exact checkPairIdx_sound rPair13 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair14 (by omega) (by omega) (by omega)
          · by_cases h_2075 : n < 2075
            · by_cases h_1953 : n < 1953
              · exact checkPairIdx_sound rPair15 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair16 (by omega) (by omega) (by omega)
            · by_cases h_2197 : n < 2197
              · exact checkPairIdx_sound rPair17 (by omega) (by omega) (by omega)
              · by_cases h_2319 : n < 2319
                · exact checkPairIdx_sound rPair18 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair19 (by omega) (by omega) (by omega)
      · by_cases h_3661 : n < 3661
        · by_cases h_3051 : n < 3051
          · by_cases h_2685 : n < 2685
            · by_cases h_2563 : n < 2563
              · exact checkPairIdx_sound rPair20 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair21 (by omega) (by omega) (by omega)
            · by_cases h_2807 : n < 2807
              · exact checkPairIdx_sound rPair22 (by omega) (by omega) (by omega)
              · by_cases h_2929 : n < 2929
                · exact checkPairIdx_sound rPair23 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair24 (by omega) (by omega) (by omega)
          · by_cases h_3295 : n < 3295
            · by_cases h_3173 : n < 3173
              · exact checkPairIdx_sound rPair25 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair26 (by omega) (by omega) (by omega)
            · by_cases h_3417 : n < 3417
              · exact checkPairIdx_sound rPair27 (by omega) (by omega) (by omega)
              · by_cases h_3539 : n < 3539
                · exact checkPairIdx_sound rPair28 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair29 (by omega) (by omega) (by omega)
        · by_cases h_4271 : n < 4271
          · by_cases h_3905 : n < 3905
            · by_cases h_3783 : n < 3783
              · exact checkPairIdx_sound rPair30 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair31 (by omega) (by omega) (by omega)
            · by_cases h_4027 : n < 4027
              · exact checkPairIdx_sound rPair32 (by omega) (by omega) (by omega)
              · by_cases h_4149 : n < 4149
                · exact checkPairIdx_sound rPair33 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair34 (by omega) (by omega) (by omega)
          · by_cases h_4515 : n < 4515
            · by_cases h_4393 : n < 4393
              · exact checkPairIdx_sound rPair35 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair36 (by omega) (by omega) (by omega)
            · by_cases h_4637 : n < 4637
              · exact checkPairIdx_sound rPair37 (by omega) (by omega) (by omega)
              · by_cases h_4759 : n < 4759
                · exact checkPairIdx_sound rPair38 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair39 (by omega) (by omega) (by omega)
    · by_cases h_7321 : n < 7321
      · by_cases h_6101 : n < 6101
        · by_cases h_5491 : n < 5491
          · by_cases h_5125 : n < 5125
            · by_cases h_5003 : n < 5003
              · exact checkPairIdx_sound rPair40 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair41 (by omega) (by omega) (by omega)
            · by_cases h_5247 : n < 5247
              · exact checkPairIdx_sound rPair42 (by omega) (by omega) (by omega)
              · by_cases h_5369 : n < 5369
                · exact checkPairIdx_sound rPair43 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair44 (by omega) (by omega) (by omega)
          · by_cases h_5735 : n < 5735
            · by_cases h_5613 : n < 5613
              · exact checkPairIdx_sound rPair45 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair46 (by omega) (by omega) (by omega)
            · by_cases h_5857 : n < 5857
              · exact checkPairIdx_sound rPair47 (by omega) (by omega) (by omega)
              · by_cases h_5979 : n < 5979
                · exact checkPairIdx_sound rPair48 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair49 (by omega) (by omega) (by omega)
        · by_cases h_6711 : n < 6711
          · by_cases h_6345 : n < 6345
            · by_cases h_6223 : n < 6223
              · exact checkPairIdx_sound rPair50 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair51 (by omega) (by omega) (by omega)
            · by_cases h_6467 : n < 6467
              · exact checkPairIdx_sound rPair52 (by omega) (by omega) (by omega)
              · by_cases h_6589 : n < 6589
                · exact checkPairIdx_sound rPair53 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair54 (by omega) (by omega) (by omega)
          · by_cases h_6955 : n < 6955
            · by_cases h_6833 : n < 6833
              · exact checkPairIdx_sound rPair55 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair56 (by omega) (by omega) (by omega)
            · by_cases h_7077 : n < 7077
              · exact checkPairIdx_sound rPair57 (by omega) (by omega) (by omega)
              · by_cases h_7199 : n < 7199
                · exact checkPairIdx_sound rPair58 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair59 (by omega) (by omega) (by omega)
      · by_cases h_8541 : n < 8541
        · by_cases h_7931 : n < 7931
          · by_cases h_7565 : n < 7565
            · by_cases h_7443 : n < 7443
              · exact checkPairIdx_sound rPair60 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair61 (by omega) (by omega) (by omega)
            · by_cases h_7687 : n < 7687
              · exact checkPairIdx_sound rPair62 (by omega) (by omega) (by omega)
              · by_cases h_7809 : n < 7809
                · exact checkPairIdx_sound rPair63 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair64 (by omega) (by omega) (by omega)
          · by_cases h_8175 : n < 8175
            · by_cases h_8053 : n < 8053
              · exact checkPairIdx_sound rPair65 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair66 (by omega) (by omega) (by omega)
            · by_cases h_8297 : n < 8297
              · exact checkPairIdx_sound rPair67 (by omega) (by omega) (by omega)
              · by_cases h_8419 : n < 8419
                · exact checkPairIdx_sound rPair68 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair69 (by omega) (by omega) (by omega)
        · by_cases h_9151 : n < 9151
          · by_cases h_8785 : n < 8785
            · by_cases h_8663 : n < 8663
              · exact checkPairIdx_sound rPair70 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair71 (by omega) (by omega) (by omega)
            · by_cases h_8907 : n < 8907
              · exact checkPairIdx_sound rPair72 (by omega) (by omega) (by omega)
              · by_cases h_9029 : n < 9029
                · exact checkPairIdx_sound rPair73 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair74 (by omega) (by omega) (by omega)
          · by_cases h_9395 : n < 9395
            · by_cases h_9273 : n < 9273
              · exact checkPairIdx_sound rPair75 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair76 (by omega) (by omega) (by omega)
            · by_cases h_9517 : n < 9517
              · exact checkPairIdx_sound rPair77 (by omega) (by omega) (by omega)
              · by_cases h_9639 : n < 9639
                · exact checkPairIdx_sound rPair78 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair79 (by omega) (by omega) (by omega)
  · by_cases h_14641 : n < 14641
    · by_cases h_12201 : n < 12201
      · by_cases h_10981 : n < 10981
        · by_cases h_10371 : n < 10371
          · by_cases h_10005 : n < 10005
            · by_cases h_9883 : n < 9883
              · exact checkPairIdx_sound rPair80 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair81 (by omega) (by omega) (by omega)
            · by_cases h_10127 : n < 10127
              · exact checkPairIdx_sound rPair82 (by omega) (by omega) (by omega)
              · by_cases h_10249 : n < 10249
                · exact checkPairIdx_sound rPair83 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair84 (by omega) (by omega) (by omega)
          · by_cases h_10615 : n < 10615
            · by_cases h_10493 : n < 10493
              · exact checkPairIdx_sound rPair85 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair86 (by omega) (by omega) (by omega)
            · by_cases h_10737 : n < 10737
              · exact checkPairIdx_sound rPair87 (by omega) (by omega) (by omega)
              · by_cases h_10859 : n < 10859
                · exact checkPairIdx_sound rPair88 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair89 (by omega) (by omega) (by omega)
        · by_cases h_11591 : n < 11591
          · by_cases h_11225 : n < 11225
            · by_cases h_11103 : n < 11103
              · exact checkPairIdx_sound rPair90 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair91 (by omega) (by omega) (by omega)
            · by_cases h_11347 : n < 11347
              · exact checkPairIdx_sound rPair92 (by omega) (by omega) (by omega)
              · by_cases h_11469 : n < 11469
                · exact checkPairIdx_sound rPair93 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair94 (by omega) (by omega) (by omega)
          · by_cases h_11835 : n < 11835
            · by_cases h_11713 : n < 11713
              · exact checkPairIdx_sound rPair95 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair96 (by omega) (by omega) (by omega)
            · by_cases h_11957 : n < 11957
              · exact checkPairIdx_sound rPair97 (by omega) (by omega) (by omega)
              · by_cases h_12079 : n < 12079
                · exact checkPairIdx_sound rPair98 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair99 (by omega) (by omega) (by omega)
      · by_cases h_13421 : n < 13421
        · by_cases h_12811 : n < 12811
          · by_cases h_12445 : n < 12445
            · by_cases h_12323 : n < 12323
              · exact checkPairIdx_sound rPair100 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair101 (by omega) (by omega) (by omega)
            · by_cases h_12567 : n < 12567
              · exact checkPairIdx_sound rPair102 (by omega) (by omega) (by omega)
              · by_cases h_12689 : n < 12689
                · exact checkPairIdx_sound rPair103 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair104 (by omega) (by omega) (by omega)
          · by_cases h_13055 : n < 13055
            · by_cases h_12933 : n < 12933
              · exact checkPairIdx_sound rPair105 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair106 (by omega) (by omega) (by omega)
            · by_cases h_13177 : n < 13177
              · exact checkPairIdx_sound rPair107 (by omega) (by omega) (by omega)
              · by_cases h_13299 : n < 13299
                · exact checkPairIdx_sound rPair108 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair109 (by omega) (by omega) (by omega)
        · by_cases h_14031 : n < 14031
          · by_cases h_13665 : n < 13665
            · by_cases h_13543 : n < 13543
              · exact checkPairIdx_sound rPair110 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair111 (by omega) (by omega) (by omega)
            · by_cases h_13787 : n < 13787
              · exact checkPairIdx_sound rPair112 (by omega) (by omega) (by omega)
              · by_cases h_13909 : n < 13909
                · exact checkPairIdx_sound rPair113 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair114 (by omega) (by omega) (by omega)
          · by_cases h_14275 : n < 14275
            · by_cases h_14153 : n < 14153
              · exact checkPairIdx_sound rPair115 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair116 (by omega) (by omega) (by omega)
            · by_cases h_14397 : n < 14397
              · exact checkPairIdx_sound rPair117 (by omega) (by omega) (by omega)
              · by_cases h_14519 : n < 14519
                · exact checkPairIdx_sound rPair118 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair119 (by omega) (by omega) (by omega)
    · by_cases h_17081 : n < 17081
      · by_cases h_15861 : n < 15861
        · by_cases h_15251 : n < 15251
          · by_cases h_14885 : n < 14885
            · by_cases h_14763 : n < 14763
              · exact checkPairIdx_sound rPair120 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair121 (by omega) (by omega) (by omega)
            · by_cases h_15007 : n < 15007
              · exact checkPairIdx_sound rPair122 (by omega) (by omega) (by omega)
              · by_cases h_15129 : n < 15129
                · exact checkPairIdx_sound rPair123 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair124 (by omega) (by omega) (by omega)
          · by_cases h_15495 : n < 15495
            · by_cases h_15373 : n < 15373
              · exact checkPairIdx_sound rPair125 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair126 (by omega) (by omega) (by omega)
            · by_cases h_15617 : n < 15617
              · exact checkPairIdx_sound rPair127 (by omega) (by omega) (by omega)
              · by_cases h_15739 : n < 15739
                · exact checkPairIdx_sound rPair128 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair129 (by omega) (by omega) (by omega)
        · by_cases h_16471 : n < 16471
          · by_cases h_16105 : n < 16105
            · by_cases h_15983 : n < 15983
              · exact checkPairIdx_sound rPair130 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair131 (by omega) (by omega) (by omega)
            · by_cases h_16227 : n < 16227
              · exact checkPairIdx_sound rPair132 (by omega) (by omega) (by omega)
              · by_cases h_16349 : n < 16349
                · exact checkPairIdx_sound rPair133 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair134 (by omega) (by omega) (by omega)
          · by_cases h_16715 : n < 16715
            · by_cases h_16593 : n < 16593
              · exact checkPairIdx_sound rPair135 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair136 (by omega) (by omega) (by omega)
            · by_cases h_16837 : n < 16837
              · exact checkPairIdx_sound rPair137 (by omega) (by omega) (by omega)
              · by_cases h_16959 : n < 16959
                · exact checkPairIdx_sound rPair138 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair139 (by omega) (by omega) (by omega)
      · by_cases h_18301 : n < 18301
        · by_cases h_17691 : n < 17691
          · by_cases h_17325 : n < 17325
            · by_cases h_17203 : n < 17203
              · exact checkPairIdx_sound rPair140 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair141 (by omega) (by omega) (by omega)
            · by_cases h_17447 : n < 17447
              · exact checkPairIdx_sound rPair142 (by omega) (by omega) (by omega)
              · by_cases h_17569 : n < 17569
                · exact checkPairIdx_sound rPair143 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair144 (by omega) (by omega) (by omega)
          · by_cases h_17935 : n < 17935
            · by_cases h_17813 : n < 17813
              · exact checkPairIdx_sound rPair145 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair146 (by omega) (by omega) (by omega)
            · by_cases h_18057 : n < 18057
              · exact checkPairIdx_sound rPair147 (by omega) (by omega) (by omega)
              · by_cases h_18179 : n < 18179
                · exact checkPairIdx_sound rPair148 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair149 (by omega) (by omega) (by omega)
        · by_cases h_18911 : n < 18911
          · by_cases h_18545 : n < 18545
            · by_cases h_18423 : n < 18423
              · exact checkPairIdx_sound rPair150 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair151 (by omega) (by omega) (by omega)
            · by_cases h_18667 : n < 18667
              · exact checkPairIdx_sound rPair152 (by omega) (by omega) (by omega)
              · by_cases h_18789 : n < 18789
                · exact checkPairIdx_sound rPair153 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair154 (by omega) (by omega) (by omega)
          · by_cases h_19155 : n < 19155
            · by_cases h_19033 : n < 19033
              · exact checkPairIdx_sound rPair155 (by omega) (by omega) (by omega)
              · exact checkPairIdx_sound rPair156 (by omega) (by omega) (by omega)
            · by_cases h_19277 : n < 19277
              · exact checkPairIdx_sound rPair157 (by omega) (by omega) (by omega)
              · by_cases h_19399 : n < 19399
                · exact checkPairIdx_sound rPair158 (by omega) (by omega) (by omega)
                · exact checkPairIdx_sound rPair159 (by omega) (by omega) (by omega)
