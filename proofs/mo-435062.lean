import OMAStatements.S_mo_435062
import Mathlib

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction

lemma grp_bound {G : Type*} [CommGroup G] [Finite G] (i : ℕ) (hi : i ≠ 0)
    (hdvd : i ∣ Monoid.exponent G) :
    Nat.card {u : G // u ^ i = 1} * (Monoid.exponent G / i) ≤ Nat.card G := by
  set f := powMonoidHom (α := G) i with hf
  have hker : Nat.card {u : G // u ^ i = 1} = Nat.card f.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [hf, MonoidHom.mem_ker]))
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
  have hord : orderOf (g ^ i) = Monoid.exponent G / i := by
    rw [orderOf_pow_of_dvd hi (hg ▸ hdvd), hg]
  have hmem : g ^ i ∈ f.range := ⟨g, rfl⟩
  have h1 : orderOf (⟨g ^ i, hmem⟩ : f.range) ≤ Nat.card f.range := orderOf_le_card
  rw [Subgroup.orderOf_mk, hord] at h1
  have h2 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker] at h2
  rw [hker, ← h2]
  exact Nat.mul_le_mul_left _ h1

lemma sol_le (d a : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    solutionCount d a ≤ Nat.card {u : (ZMod d)ˣ // u ^ a = 1} := by
  classical
  have : NeZero d := ⟨by omega⟩
  let f : ℕ → (ZMod d)ˣ := fun x => if h : x.Coprime d then ZMod.unitOfCoprime x h else 1
  have hcop : ∀ x, Nat.ModEq d (x ^ a) 1 → x.Coprime d := by
    intro x hx
    have h1 : Nat.gcd (x ^ a) d = Nat.gcd 1 d := hx.gcd_eq
    rw [Nat.gcd_one_left] at h1
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self x (by omega)) h1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold solutionCount
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    have hc := hcop x hx.2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f, dif_pos hc]
    ext
    have := (ZMod.natCast_eq_natCast_iff (x ^ a) 1 d).2 hx.2
    push_cast at this
    simpa using this
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
    have hcx := hcop x hx.2
    have hcy := hcop y hy.2
    simp only [f, dif_pos hcx, dif_pos hcy] at hxy
    have h2 : (x : ZMod d) = (y : ZMod d) := by
      have := congrArg Units.val hxy
      simpa using this
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rcases Nat.lt_or_ge x d with h3 | h3 <;> rcases Nat.lt_or_ge y d with h4 | h4
    · rwa [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h2
    · have : y = d := by omega
      subst this
      rw [Nat.mod_eq_of_lt h3, Nat.mod_self] at h2; omega
    · have : x = d := by omega
      subst this
      rw [Nat.mod_eq_of_lt h4, Nat.mod_self] at h2; omega
    · omega

lemma term_le (d i : ℕ) (hd : 1 ≤ d) (hi : i ∈ (carmichael d).divisors) :
    (solutionCount d i : ℝ) / i ≤ (d.totient : ℝ) / (carmichael d : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  rw [Nat.mem_divisors] at hi
  have hi0 : i ≠ 0 := by rintro rfl; exact hi.2 (zero_dvd_iff.1 hi.1)
  have hexp : carmichael d = Monoid.exponent (ZMod d)ˣ := carmichael_eq_exponent (by omega)
  have hb := grp_bound (G := (ZMod d)ˣ) i hi0 (hexp ▸ hi.1)
  have hcard : Nat.card (ZMod d)ˣ = d.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hcard, ← hexp] at hb
  have hs := sol_le d i hd (Nat.one_le_iff_ne_zero.2 hi0)
  have hl : 0 < carmichael d := Nat.pos_of_ne_zero hi.2
  have hdiv : carmichael d / i * i = carmichael d := Nat.div_mul_cancel hi.1
  have key : solutionCount d i * carmichael d ≤ d.totient * i := by
    calc solutionCount d i * carmichael d = solutionCount d i * (carmichael d / i) * i := by
          rw [mul_assoc, hdiv]
      _ ≤ Nat.card {u : (ZMod d)ˣ // u ^ i = 1} * (carmichael d / i) * i := by gcongr
      _ ≤ d.totient * i := by gcongr
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hi0) (by exact_mod_cast hl)]
  exact_mod_cast key

lemma wc_le (d : ℕ) (hd : 1 ≤ d) :
    weightedCount d ≤ ((carmichael d).divisors.card : ℝ) * ((d.totient : ℝ) / (carmichael d : ℝ)) := by
  unfold weightedCount
  calc ∑ i ∈ (carmichael d).divisors, (solutionCount d i : ℝ) / (i : ℝ)
      ≤ ∑ i ∈ (carmichael d).divisors, (d.totient : ℝ) / (carmichael d : ℝ) :=
        Finset.sum_le_sum fun i hi => term_le d i hd hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end OMA.Aux435062

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction

lemma card_divisors_sq_le (n : ℕ) : (n.divisors.card) ^ 2 ≤ 4 * n := by
  classical
  set S := n.divisors.filter (fun d => d * d ≤ n) with hSdef
  have hS : S ⊆ Finset.Icc 1 (Nat.sqrt n) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2), Nat.le_sqrt.2 hd.2⟩
  have hcard : S.card ≤ Nat.sqrt n := by
    simpa using Finset.card_le_card hS
  have hsub : n.divisors ⊆ S ∪ S.image (fun d => n / d) := by
    intro d hd
    have hd' := Nat.mem_divisors.1 hd
    by_cases h : d * d ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, h⟩)
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      obtain ⟨e, he⟩ := hd'.1
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · rw [h0, zero_mul] at he; exact absurd he hd'.2
        · exact h0
      have hne : n / d = e := by rw [he, Nat.mul_div_cancel_left e hdpos]
      refine ⟨n / d, Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd'.1, hd'.2⟩, ?_⟩, ?_⟩
      · rw [hne]
        rw [he] at h ⊢
        have : e < d := by
          by_contra hc
          exact h (Nat.mul_le_mul_left d (not_lt.1 hc))
        nlinarith
      · exact Nat.div_div_self hd'.1 hd'.2
  have h1 : n.divisors.card ≤ 2 * Nat.sqrt n := by
    calc n.divisors.card ≤ (S ∪ S.image (fun d => n / d)).card := Finset.card_le_card hsub
      _ ≤ S.card + (S.image (fun d => n / d)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 * Nat.sqrt n := by omega
  have h2 := Nat.sqrt_le' n
  calc n.divisors.card ^ 2 ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 4 * (Nat.sqrt n) ^ 2 := by ring
    _ ≤ 4 * n := by omega

lemma gcd_lcm_dvd (k : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) :
    Nat.gcd k (A.lcm f) ∣ ∏ b ∈ A, Nat.gcd k (f b) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    rw [Finset.lcm_insert, Finset.prod_insert hx]
    calc Nat.gcd k (lcm (f x) (A.lcm f)) ∣ Nat.gcd k (f x * A.lcm f) :=
          Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.lcm_dvd_mul _ _)
      _ ∣ Nat.gcd k (f x) * Nat.gcd k (A.lcm f) := gcd_mul_dvd_mul_gcd (α := ℕ) _ _ _
      _ ∣ Nat.gcd k (f x) * ∏ b ∈ A, Nat.gcd k (f b) := mul_dvd_mul_left _ ih

lemma prod_le_lcm_mul (A : Finset ℕ) (f : ℕ → ℕ) (G : ℕ) (hG : 1 ≤ G)
    (hf : ∀ a ∈ A, 0 < f a)
    (hgcd : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.gcd (f a) (f b) ≤ G) :
    ∏ a ∈ A, f a ≤ A.lcm f * G ^ (A.card ^ 2) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    have ih' := ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
      (fun a ha b hb hab => hgcd a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    rw [Finset.prod_insert hx, Finset.lcm_insert, Finset.card_insert_of_notMem hx]
    set L := A.lcm f with hL
    have hfx : 0 < f x := hf x (Finset.mem_insert_self _ _)
    have hg : Nat.gcd (f x) L ≤ G ^ A.card := by
      have h1 := gcd_lcm_dvd (f x) A f
      have hpos : 0 < ∏ b ∈ A, Nat.gcd (f x) (f b) :=
        Finset.prod_pos (fun b _ => Nat.gcd_pos_of_pos_left _ hfx)
      calc Nat.gcd (f x) L ≤ ∏ b ∈ A, Nat.gcd (f x) (f b) := Nat.le_of_dvd hpos h1
        _ ≤ ∏ _b ∈ A, G := Finset.prod_le_prod' (fun b hb => hgcd x (Finset.mem_insert_self _ _) b
            (Finset.mem_insert_of_mem hb) (by rintro rfl; exact hx hb))
        _ = G ^ A.card := Finset.prod_const _
    have hgl : Nat.gcd (f x) L * Nat.lcm (f x) L = f x * L := Nat.gcd_mul_lcm _ _
    have hexp : A.card + A.card ^ 2 ≤ (A.card + 1) ^ 2 := by nlinarith
    calc f x * ∏ a ∈ A, f a ≤ f x * (L * G ^ (A.card ^ 2)) := Nat.mul_le_mul_left _ ih'
      _ = (f x * L) * G ^ (A.card ^ 2) := by ring
      _ = Nat.lcm (f x) L * Nat.gcd (f x) L * G ^ (A.card ^ 2) := by rw [← hgl]; ring
      _ ≤ Nat.lcm (f x) L * G ^ A.card * G ^ (A.card ^ 2) := by gcongr
      _ = Nat.lcm (f x) L * G ^ (A.card + A.card ^ 2) := by rw [mul_assoc, ← pow_add]
      _ ≤ lcm (f x) L * G ^ ((A.card + 1) ^ 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hG hexp)

lemma lcm_dvd_carmichael (d : ℕ) : d.primeFactors.lcm (fun p => p - 1) ∣ carmichael d := by
  apply Finset.lcm_dvd
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h1 : carmichael p ∣ carmichael d := carmichael_dvd hpd
  by_cases h2 : p = 2
  · subst h2; simp
  · have h3 : carmichael p = p - 1 := by
      have := carmichael_pow_of_prime_ne_two 1 hpr h2
      rw [pow_one, Nat.totient_prime hpr] at this
      exact this
    rw [← h3]; exact h1

lemma carmichael_pos (d : ℕ) (hd : 1 ≤ d) : 0 < carmichael d := by
  have : NeZero d := ⟨by omega⟩
  rw [carmichael_eq_exponent (by omega)]
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

lemma lower (d M G : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G) (hM : ∀ m, m ^ 2 ∣ d → m ≤ M)
    (hgcd : ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) ≤ G) :
    d ≤ carmichael d * (M ^ 2 * 2 ^ d.primeFactors.card * G ^ (d.primeFactors.card ^ 2)) := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree d
  have hb : b ≤ M := hM b ⟨a, hab.symm⟩
  have ha_le : a ≤ ∏ p ∈ d.primeFactors, p := by
    rw [← Nat.prod_primeFactors_of_squarefree ha]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact Nat.primeFactors_mono ⟨b ^ 2, by rw [← hab]; ring⟩ (by omega)
    · intro p hp _; exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hrad : ∏ p ∈ d.primeFactors, p ≤ 2 ^ d.primeFactors.card * ∏ p ∈ d.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp; have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hlcm : ∏ p ∈ d.primeFactors, (p - 1) ≤
      d.primeFactors.lcm (fun p => p - 1) * G ^ (d.primeFactors.card ^ 2) :=
    prod_le_lcm_mul _ _ G hG
      (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega) hgcd
  have hlam : d.primeFactors.lcm (fun p => p - 1) ≤ carmichael d :=
    Nat.le_of_dvd (carmichael_pos d hd) (lcm_dvd_carmichael d)
  set w := d.primeFactors.card
  calc d = b ^ 2 * a := hab.symm
    _ ≤ M ^ 2 * (2 ^ w * (d.primeFactors.lcm (fun p => p - 1) * G ^ (w ^ 2))) := by
        gcongr
        exact ha_le.trans (hrad.trans (Nat.mul_le_mul_left _ hlcm))
    _ ≤ M ^ 2 * (2 ^ w * (carmichael d * G ^ (w ^ 2))) := by gcongr
    _ = carmichael d * (M ^ 2 * 2 ^ w * G ^ (w ^ 2)) := by ring

end OMA.Aux435062

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction

lemma harm_le (N : ℕ) : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
  have h1 : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [h1]
  have h2 := harmonic_le_one_add_log N
  have h3 : Real.log N ≤ (Nat.log 2 N : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
      have h4 : Real.log N ≤ Real.log ((2:ℝ) ^ (Nat.log 2 N + 1)) :=
        Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hlt.le)
      rw [Real.log_pow] at h4
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      push_cast at h4
      have h5 : ((Nat.log 2 N : ℝ) + 1) * Real.log 2 ≤ (Nat.log 2 N : ℝ) + 1 := by
        have : (0:ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by positivity
        nlinarith
      linarith
  push_cast; linarith

lemma Icc_eq_Ioc (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma card_dvd_le (N m : ℕ) : (((Finset.Icc 1 N).filter (fun d => m ∣ d)).card : ℝ) ≤ (N : ℝ) / m := by
  rw [Icc_eq_Ioc, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

lemma tele (M : ℕ) (hM : 1 ≤ M) (N : ℕ) : ∑ m ∈ Finset.Ioc M N, (1:ℝ) / (m:ℝ) ^ 2 ≤ 1 / M := by
  have key : ∀ N, M ≤ N → ∑ m ∈ Finset.Ioc M N, (1:ℝ) / (m:ℝ) ^ 2 ≤ 1 / M - 1 / N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn]
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_trans hM hn
      have h : (1:ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_or_gt M N with h | h
  · have := key N h
    have : (0:ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp

open Classical in
lemma bad2_card (N l : ℕ) (hl : 1 ≤ l) :
    (((Finset.Icc 1 N).filter (fun d => ∃ m, l < m ∧ m ^ 2 ∣ d)).card : ℝ) ≤ (N : ℝ) / l := by
  have hsub : (Finset.Icc 1 N).filter (fun d => ∃ m, l < m ∧ m ^ 2 ∣ d) ⊆
      (Finset.Ioc l N).biUnion (fun m => (Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hd2⟩, m, hm, hmd⟩ := hd
    rw [Finset.mem_biUnion]
    have hmN : m ≤ N := by
      have h1 : m ^ 2 ≤ d := Nat.le_of_dvd (by omega) hmd
      nlinarith
    exact ⟨m, Finset.mem_Ioc.2 ⟨hm, hmN⟩, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hd1, hd2⟩, hmd⟩⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.Ioc l N)
    (t := fun m => (Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d))
  have h3 : (((Finset.Ioc l N).biUnion (fun m => (Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d))).card : ℝ)
      ≤ ∑ m ∈ Finset.Ioc l N, (N : ℝ) * (1 / (m : ℝ) ^ 2) := by
    calc _ ≤ ((∑ m ∈ Finset.Ioc l N, ((Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d)).card : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = ∑ m ∈ Finset.Ioc l N, (((Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d)).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ m ∈ Finset.Ioc l N, (N : ℝ) * (1 / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro m _
          have := card_dvd_le N (m ^ 2)
          push_cast at this
          rw [mul_one_div]; exact this
  rw [← Finset.mul_sum] at h3
  have h4 := tele l hl N
  have h5 : (N : ℝ) * ∑ m ∈ Finset.Ioc l N, 1 / (m : ℝ) ^ 2 ≤ N * (1 / l) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ ≤ (((Finset.Ioc l N).biUnion (fun m => (Finset.Icc 1 N).filter (fun d => m ^ 2 ∣ d))).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ N * (1 / l) := h5
    _ = N / l := by ring

lemma bad1_card (N l : ℕ) (hl : 1 ≤ l) :
    (((Finset.Icc 1 N).filter (fun d => d * l < N)).card : ℝ) ≤ (N : ℝ) / l := by
  have h : 0 < l := hl
  have hsub : (Finset.Icc 1 N).filter (fun d => d * l < N) ⊆ Finset.Icc 1 (N / l) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.mem_Icc]
    exact ⟨hd.1.1, (Nat.le_div_iff_mul_le h).2 hd.2.le⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((Finset.Icc 1 N).filter (fun d => d * l < N)).card ≤ N / l := by simpa using h1
  calc _ ≤ ((N / l : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ _ := Nat.cast_div_le

end OMA.Aux435062

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction

lemma recip_sum (N g l : ℕ) (hg : 1 ≤ g) (hH : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a ≤ l) :
    ∑ a ∈ (Finset.Icc 2 N).filter (fun a => g ∣ a - 1), (1:ℝ) / a ≤ l / g := by
  set A := (Finset.Icc 2 N).filter (fun a => g ∣ a - 1) with hA
  have hmem : ∀ a ∈ A, 2 ≤ a ∧ a ≤ N ∧ (a - 1) / g * g = a - 1 ∧ 1 ≤ (a - 1) / g := by
    intro a ha
    rw [hA, Finset.mem_filter, Finset.mem_Icc] at ha
    have h1 := Nat.div_mul_cancel ha.2
    refine ⟨ha.1.1, ha.1.2, h1, ?_⟩
    rcases Nat.eq_zero_or_pos ((a - 1) / g) with h | h
    · rw [h, zero_mul] at h1; omega
    · exact h
  have hinj : Set.InjOn (fun a => (a - 1) / g) A := by
    intro a ha b hb hab
    have h1 := hmem a ha
    have h2 := hmem b hb
    simp only at hab
    have : a - 1 = b - 1 := by rw [← h1.2.2.1, ← h2.2.2.1, hab]
    omega
  have hle : ∀ a ∈ A, (1:ℝ) / a ≤ (1 / g) * (1 / (((a - 1) / g : ℕ) : ℝ)) := by
    intro a ha
    obtain ⟨h1, _, h3, h4⟩ := hmem a ha
    rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    have : g * ((a - 1) / g) ≤ a := by rw [mul_comm, h3]; omega
    exact_mod_cast this
  have hsub : A.image (fun a => (a - 1) / g) ⊆ Finset.Icc 1 N := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    obtain ⟨h1, h2, h3, h4⟩ := hmem a ha
    rw [Finset.mem_Icc]
    exact ⟨h4, (Nat.div_le_self _ _).trans (by omega)⟩
  calc ∑ a ∈ A, (1:ℝ) / a ≤ ∑ a ∈ A, (1 / g) * (1 / (((a - 1) / g : ℕ) : ℝ)) := Finset.sum_le_sum hle
    _ = (1 / g) * ∑ j ∈ A.image (fun a => (a - 1) / g), (1:ℝ) / j := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1 / g) * ∑ j ∈ Finset.Icc 1 N, (1:ℝ) / j := by
        gcongr
    _ ≤ (1 / g) * l := by gcongr
    _ = l / g := by ring

open Classical in
lemma bad3_card (N l : ℕ) (hl : 1 ≤ l) (hH : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a ≤ l) :
    (((Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, ∃ q ∈ d.primeFactors,
      p ≠ q ∧ l ^ 3 < Nat.gcd (p - 1) (q - 1))).card : ℝ) ≤ (N : ℝ) / l := by
  set A : ℕ → Finset ℕ := fun g => (Finset.Icc 2 N).filter (fun a => g ∣ a - 1) with hA
  set F : ℕ × ℕ → Finset ℕ := fun ab => (Finset.Icc 1 N).filter (fun d => ab.1 * ab.2 ∣ d) with hF
  set T := (Finset.Ioc (l ^ 3) N).biUnion (fun g => (A g ×ˢ A g).biUnion F) with hT
  have hsub : (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, ∃ q ∈ d.primeFactors,
      p ≠ q ∧ l ^ 3 < Nat.gcd (p - 1) (q - 1)) ⊆ T := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hd2⟩, p, hp, q, hq, hpq, hg⟩ := hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) hpd).trans hd2
    have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hqd).trans hd2
    have hp2 := hpp.two_le
    have hq2 := hqp.two_le
    have hgN : Nat.gcd (p - 1) (q - 1) ≤ N :=
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)).trans (by omega)
    rw [hT, Finset.mem_biUnion]
    refine ⟨Nat.gcd (p - 1) (q - 1), Finset.mem_Ioc.2 ⟨hg, hgN⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨(p, q), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp2, hpN⟩, Nat.gcd_dvd_left _ _⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq2, hqN⟩, Nat.gcd_dvd_right _ _⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hd1, hd2⟩,
        Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hpp hqp).2 hpq) hpd hqd⟩
  have hnat : T.card ≤ ∑ g ∈ Finset.Ioc (l ^ 3) N, ∑ ab ∈ A g ×ˢ A g, (F ab).card := by
    calc T.card ≤ ∑ g ∈ Finset.Ioc (l ^ 3) N, ((A g ×ˢ A g).biUnion F).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun g _ => Finset.card_biUnion_le)
  have hreal : (T.card : ℝ) ≤ ∑ g ∈ Finset.Ioc (l ^ 3) N, (N : ℝ) * ((l : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2)) := by
    calc (T.card : ℝ) ≤ ((∑ g ∈ Finset.Ioc (l ^ 3) N, ∑ ab ∈ A g ×ˢ A g, (F ab).card : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = ∑ g ∈ Finset.Ioc (l ^ 3) N, ∑ ab ∈ A g ×ˢ A g, ((F ab).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ g ∈ Finset.Ioc (l ^ 3) N, ∑ ab ∈ A g ×ˢ A g, (N : ℝ) * ((1 / (ab.1 : ℝ)) * (1 / (ab.2 : ℝ))) := by
          apply Finset.sum_le_sum; intro g _; apply Finset.sum_le_sum; intro ab _
          have := card_dvd_le N (ab.1 * ab.2)
          rw [hF]; push_cast at this
          calc _ ≤ (N : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := this
            _ = _ := by rw [one_div_mul_one_div, mul_one_div]
      _ = ∑ g ∈ Finset.Ioc (l ^ 3) N, (N : ℝ) * ((∑ a ∈ A g, (1:ℝ) / a) * (∑ b ∈ A g, (1:ℝ) / b)) := by
          apply Finset.sum_congr rfl; intro g _
          rw [← Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ ∑ g ∈ Finset.Ioc (l ^ 3) N, (N : ℝ) * ((l : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum; intro g hg
          have hg1 : 1 ≤ g := by
            have := (Finset.mem_Ioc.1 hg).1
            have : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hl
            omega
          have h1 := recip_sum N g l hg1 hH
          have h0 : 0 ≤ ∑ a ∈ A g, (1:ℝ) / a := Finset.sum_nonneg (fun _ _ => by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ a ∈ A g, (1:ℝ) / a) * (∑ b ∈ A g, (1:ℝ) / b) ≤ (l / g) * (l / g) :=
                mul_le_mul h1 h1 h0 (by positivity)
            _ = (l : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) := by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hreal
  have hl3 : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hl
  have ht := tele (l ^ 3) hl3 N
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (N : ℝ) * ((l : ℝ) ^ 2 * ∑ g ∈ Finset.Ioc (l ^ 3) N, 1 / (g : ℝ) ^ 2) := hreal
    _ ≤ (N : ℝ) * ((l : ℝ) ^ 2 * (1 / ((l ^ 3 : ℕ) : ℝ))) := by gcongr
    _ = N / l := by push_cast; field_simp

lemma two_pow_le_card_divisors (d : ℕ) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ d.divisors.card := by
  rw [Nat.card_divisors hd, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have : d.factorization p ≠ 0 := Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
  omega

lemma sum_card_divisors (N l : ℕ) (hH : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a ≤ l) :
    ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) ≤ N * l := by
  have h1 : ∀ d ∈ Finset.Icc 1 N, d.divisors = (Finset.Icc 1 N).filter (fun a => a ∣ d) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have := Nat.le_of_dvd (by omega) h1
      have : 0 < a := Nat.pos_of_dvd_of_pos h1 (by omega)
      exact ⟨⟨this, by omega⟩, h1⟩
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  have h2 : ∑ d ∈ Finset.Icc 1 N, d.divisors.card =
      ∑ a ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun d => a ∣ d)).card := by
    rw [Finset.sum_congr rfl (fun d hd => by rw [h1 d hd])]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ)
      = ((∑ d ∈ Finset.Icc 1 N, d.divisors.card : ℕ) : ℝ) := by push_cast; rfl
    _ = ∑ a ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun d => a ∣ d)).card : ℝ) := by
        rw [h2]; push_cast; rfl
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ) * (1 / a) := by
        apply Finset.sum_le_sum; intro a _
        rw [mul_one_div]; exact card_dvd_le N a
    _ = N * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by rw [Finset.mul_sum]
    _ ≤ N * l := by gcongr

lemma bad4_card (N l : ℕ) (hl : 1 ≤ l) (hH : ∑ a ∈ Finset.Icc 1 N, (1:ℝ) / a ≤ l) :
    (((Finset.Icc 1 N).filter (fun d => l ^ 2 < 2 ^ d.primeFactors.card)).card : ℝ) ≤ (N : ℝ) / l := by
  set B := (Finset.Icc 1 N).filter (fun d => l ^ 2 < 2 ^ d.primeFactors.card) with hB
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl
  have h1 : (B.card : ℝ) * (l : ℝ) ^ 2 ≤ N * l := by
    calc (B.card : ℝ) * (l : ℝ) ^ 2 = ∑ d ∈ B, ((l ^ 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ d ∈ B, ((2 ^ d.primeFactors.card : ℕ) : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          rw [hB, Finset.mem_filter] at hd
          exact_mod_cast hd.2.le
      _ ≤ ∑ d ∈ Finset.Icc 1 N, ((2 ^ d.primeFactors.card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (d.divisors.card : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_Icc] at hd
          exact_mod_cast two_pow_le_card_divisors d (by omega)
      _ ≤ N * l := sum_card_divisors N l hH
  rw [le_div_iff₀ hlpos]
  nlinarith

end OMA.Aux435062

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction Filter Topology

lemma poly_exp (j : ℕ) (hj : 20 ≤ j) : (j + 1) * (21 + 15 * (2 * j + 2) ^ 2) + 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h60 : 339 * n + 358 ≤ 60 * n ^ 3 := by nlinarith
    have key : (n + 1 + 1) * (21 + 15 * (2 * (n + 1) + 2) ^ 2) + 2
        ≤ 2 * ((n + 1) * (21 + 15 * (2 * n + 2) ^ 2) + 2) := by
      ring_nf; nlinarith
    calc (n + 1 + 1) * (21 + 15 * (2 * (n + 1) + 2) ^ 2) + 2
        ≤ 2 * ((n + 1) * (21 + 15 * (2 * n + 2) ^ 2) + 2) := key
      _ ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

lemma asym (k : ℕ) (hk20 : 2 ^ 20 ≤ k) :
    (k + 2) * ((k + 2) ^ (4 + 3 * (2 * Nat.log 2 (k + 2) + 2) ^ 2)) ^ 5 ≤ 2 ^ k := by
  obtain ⟨l, hl⟩ : ∃ l, l = k + 2 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 l := ⟨_, rfl⟩
  rw [← hl, ← hj]
  have hl20 : 2 ^ 20 ≤ l := by omega
  have hj20 : 20 ≤ j := hj ▸ Nat.le_log_of_pow_le (by norm_num) hl20
  have hlt : l < 2 ^ (j + 1) := hj ▸ Nat.lt_pow_succ_log_self (by norm_num) l
  have h2j : 2 ^ j ≤ l := hj ▸ Nat.pow_log_le_self 2 (by omega)
  have hpe := poly_exp j hj20
  obtain ⟨E, hE⟩ : ∃ E, E = 4 + 3 * (2 * j + 2) ^ 2 := ⟨_, rfl⟩
  rw [← hE]
  have h1 : l * (l ^ E) ^ 5 = l ^ (E * 5 + 1) := by rw [← pow_mul, pow_succ']
  have h2 : l ^ (E * 5 + 1) ≤ (2 ^ (j + 1)) ^ (E * 5 + 1) := Nat.pow_le_pow_left hlt.le _
  have h3 : (2 ^ (j + 1)) ^ (E * 5 + 1) = 2 ^ ((j + 1) * (E * 5 + 1)) := by rw [← pow_mul]
  have h4 : (j + 1) * (E * 5 + 1) ≤ k := by
    have : (j + 1) * (E * 5 + 1) = (j + 1) * (21 + 15 * (2 * j + 2) ^ 2) := by rw [hE]; ring
    omega
  calc l * (l ^ E) ^ 5 = l ^ (E * 5 + 1) := h1
    _ ≤ 2 ^ ((j + 1) * (E * 5 + 1)) := h3 ▸ h2
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h4

lemma final_ineq (lam tau d : ℕ) (hlam : 1 ≤ lam) (htau : tau ^ 2 ≤ 4 * lam) (hd : d ^ 4 ≤ lam ^ 5) :
    (tau : ℝ) * ((d : ℝ) / lam) ≤ 2 * (lam : ℝ) ^ (3 / 4 : ℝ) := by
  have hx : (0:ℝ) < lam := by exact_mod_cast hlam
  have ht : ((tau : ℝ)) ^ 2 ≤ 4 * lam := by exact_mod_cast htau
  have hd' : ((d : ℝ)) ^ 4 ≤ (lam : ℝ) ^ 5 := by exact_mod_cast hd
  have hb : (0:ℝ) ≤ 2 * (lam : ℝ) ^ (3 / 4 : ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hb
  have hpow : ((lam : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (lam : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [mul_pow, mul_pow, hpow, div_pow]
  have ht4 : ((tau : ℝ)) ^ 4 ≤ 16 * (lam : ℝ) ^ 2 := by
    have h0 : (0:ℝ) ≤ (tau : ℝ) ^ 2 := by positivity
    nlinarith
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (tau : ℝ) ^ 4 * (d : ℝ) ^ 4 ≤ (16 * (lam : ℝ) ^ 2) * (lam : ℝ) ^ 5 :=
        mul_le_mul ht4 hd' (by positivity) (by positivity)
    _ = 2 ^ 4 * (lam : ℝ) ^ 3 * (lam : ℝ) ^ 4 := by ring

open Classical in
lemma good (N d : ℕ) (hN : 2 ^ 20 ≤ Nat.log 2 N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (h1 : ¬ d * (Nat.log 2 N + 2) < N)
    (h2 : ¬ ∃ m, (Nat.log 2 N + 2) < m ∧ m ^ 2 ∣ d)
    (h3 : ¬ ∃ p ∈ d.primeFactors, ∃ q ∈ d.primeFactors, p ≠ q ∧
      (Nat.log 2 N + 2) ^ 3 < Nat.gcd (p - 1) (q - 1))
    (h4 : ¬ (Nat.log 2 N + 2) ^ 2 < 2 ^ d.primeFactors.card) :
    weightedCount d ≤ 2 * (carmichael d : ℝ) ^ (3 / 4 : ℝ) := by
  set l := Nat.log 2 N + 2 with hl
  set j := Nat.log 2 l with hj
  set w := d.primeFactors.card with hw
  have hl1 : 1 ≤ l := by omega
  have hM : ∀ m, m ^ 2 ∣ d → m ≤ l := by
    intro m hm; by_contra hc; exact h2 ⟨m, by omega, hm⟩
  have hgcd : ∀ p ∈ d.primeFactors, ∀ q ∈ d.primeFactors, p ≠ q → Nat.gcd (p - 1) (q - 1) ≤ l ^ 3 := by
    intro p hp q hq hpq; by_contra hc; exact h3 ⟨p, hp, q, hq, hpq, by omega⟩
  have hlow := lower d l (l ^ 3) hd1 (Nat.one_le_pow _ _ hl1) hM hgcd
  have hlt : l < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
  have hw2 : 2 ^ w ≤ l ^ 2 := not_lt.1 h4
  have hwj : w ≤ 2 * j + 2 := by
    have : 2 ^ w < 2 ^ (2 * j + 2) := by
      calc 2 ^ w ≤ l ^ 2 := hw2
        _ < (2 ^ (j + 1)) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
        _ = 2 ^ (2 * j + 2) := by rw [← pow_mul]; ring_nf
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
  set E := 4 + 3 * (2 * j + 2) ^ 2 with hE
  have hK : l ^ 2 * 2 ^ w * (l ^ 3) ^ (w ^ 2) ≤ l ^ E := by
    have hw3 : (l ^ 3) ^ (w ^ 2) ≤ l ^ (3 * (2 * j + 2) ^ 2) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right hl1
      have : w ^ 2 ≤ (2 * j + 2) ^ 2 := Nat.pow_le_pow_left hwj 2
      omega
    calc l ^ 2 * 2 ^ w * (l ^ 3) ^ (w ^ 2) ≤ l ^ 2 * l ^ 2 * l ^ (3 * (2 * j + 2) ^ 2) := by
          gcongr
      _ = l ^ E := by rw [← pow_add, ← pow_add]
  have hdK : d ≤ carmichael d * l ^ E := hlow.trans (Nat.mul_le_mul_left _ hK)
  have hN0 : N ≠ 0 := by
    intro h; rw [h, Nat.log_zero_right] at hN; exact absurd hN (by norm_num)
  have has : l * (l ^ E) ^ 5 ≤ N := (asym (Nat.log 2 N) hN).trans (Nat.pow_log_le_self 2 hN0)
  have hK5 : (l ^ E) ^ 5 ≤ d := by
    have : l * (l ^ E) ^ 5 ≤ l * d := by
      calc l * (l ^ E) ^ 5 ≤ N := has
        _ ≤ d * l := not_lt.1 h1
        _ = l * d := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hd4 : d ^ 4 ≤ carmichael d ^ 5 := by
    have h5 : d ^ 5 ≤ carmichael d ^ 5 * d := by
      calc d ^ 5 ≤ (carmichael d * l ^ E) ^ 5 := Nat.pow_le_pow_left hdK 5
        _ = carmichael d ^ 5 * (l ^ E) ^ 5 := by ring
        _ ≤ carmichael d ^ 5 * d := Nat.mul_le_mul_left _ hK5
    have : d ^ 4 * d ≤ carmichael d ^ 5 * d := by rw [← pow_succ]; exact h5
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hlam := carmichael_pos d hd1
  have hwc := wc_le d hd1
  have htot : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hfin := final_ineq (carmichael d) (carmichael d).divisors.card d hlam
    (card_divisors_sq_le _) hd4
  calc weightedCount d ≤ ((carmichael d).divisors.card : ℝ) * ((d.totient : ℝ) / (carmichael d : ℝ)) := hwc
    _ ≤ ((carmichael d).divisors.card : ℝ) * ((d : ℝ) / (carmichael d : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htot (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ ≤ _ := hfin

end OMA.Aux435062

namespace OMA.Aux435062

open OMA.S_mo_435062 ArithmeticFunction Filter Topology

lemma aux_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (B : Finset ℕ)
    (hB : ∀ d ∈ Finset.Icc 1 N, ¬ P d → d ∈ B) :
    N ≤ ((Finset.Icc 1 N).filter P).card + B.card ∧ ((Finset.Icc 1 N).filter P).card ≤ N := by
  constructor
  · have hsub : Finset.Icc 1 N ⊆ (Finset.Icc 1 N).filter P ∪ B := by
      intro d hd
      by_cases h : P d
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, h⟩)
      · exact Finset.mem_union_right _ (hB d hd h)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa using this
  · have := Finset.card_filter_le (Finset.Icc 1 N) P
    simpa using this

lemma prop_bounds (P : ℕ → Prop) (N : ℕ) (hN : 1 ≤ N) (B : Finset ℕ)
    (hB : ∀ d ∈ Finset.Icc 1 N, ¬ P d → d ∈ B) :
    1 - (B.card : ℝ) / N ≤ proportion P N ∧ proportion P N ≤ 1 := by
  classical
  unfold proportion
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := aux_count P N B hB
  constructor
  · have h3 : (N : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) + B.card := by exact_mod_cast h1
    have h4 : 1 - (B.card : ℝ) / N = ((N : ℝ) - B.card) / N := by field_simp
    rw [h4]
    apply div_le_div_of_nonneg_right _ hN'.le
    linarith
  · rw [div_le_one hN']
    exact_mod_cast h2

lemma tendsto_l : Tendsto (fun N : ℕ => ((Nat.log 2 N + 2 : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply Filter.tendsto_atTop_atTop.2
  intro b
  exact ⟨2 ^ b, fun N hN => le_trans (Nat.le_log_of_pow_le (by norm_num) hN) (by omega)⟩

end OMA.Aux435062

open OMA.Aux435062 OMA.S_mo_435062 ArithmeticFunction Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  classical
  refine ⟨3 / 4, by norm_num, by norm_num, 2, by norm_num, ?_⟩
  have hlim : Tendsto (fun N : ℕ => 1 - 4 / ((Nat.log 2 N + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (4:ℝ))).div_atTop tendsto_l
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 ^ 2 ^ 20)] with N hN
    have hk : 2 ^ 20 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
    have hN1 : 1 ≤ N := by
      by_contra h
      have h0 : N = 0 := by omega
      rw [h0, Nat.log_zero_right] at hk
      exact absurd hk (by norm_num)
    set l := Nat.log 2 N + 2 with hl
    have hl1 : 1 ≤ l := by omega
    have hH := harm_le N
    rw [← hl] at hH
    set B1 := (Finset.Icc 1 N).filter (fun d => d * l < N) with hB1
    set B2 := (Finset.Icc 1 N).filter (fun d => ∃ m, l < m ∧ m ^ 2 ∣ d) with hB2
    set B3 := (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, ∃ q ∈ d.primeFactors,
      p ≠ q ∧ l ^ 3 < Nat.gcd (p - 1) (q - 1)) with hB3
    set B4 := (Finset.Icc 1 N).filter (fun d => l ^ 2 < 2 ^ d.primeFactors.card) with hB4
    have hB : ∀ d ∈ Finset.Icc 1 N,
        ¬ (weightedCount d ≤ 2 * (ArithmeticFunction.carmichael d : ℝ) ^ (3 / 4 : ℝ)) →
        d ∈ B1 ∪ B2 ∪ B3 ∪ B4 := by
      intro d hd hP
      have hd' := Finset.mem_Icc.1 hd
      by_contra hnot
      simp only [Finset.mem_union, not_or] at hnot
      obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hnot
      rw [hB1, Finset.mem_filter] at n1
      rw [hB2, Finset.mem_filter] at n2
      rw [hB3, Finset.mem_filter] at n3
      rw [hB4, Finset.mem_filter] at n4
      exact hP (good N d hk hd'.1 hd'.2 (fun h => n1 ⟨hd, h⟩) (fun h => n2 ⟨hd, h⟩)
        (fun h => n3 ⟨hd, h⟩) (fun h => n4 ⟨hd, h⟩))
    have hcard : ((B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) ≤ 4 * ((N : ℝ) / l) := by
      have c1 := bad1_card N l hl1
      have c2 := bad2_card N l hl1
      have c3 := bad3_card N l hl1 hH
      have c4 := bad4_card N l hl1 hH
      have hu : (B1 ∪ B2 ∪ B3 ∪ B4).card ≤ B1.card + B2.card + B3.card + B4.card := by
        calc (B1 ∪ B2 ∪ B3 ∪ B4).card ≤ (B1 ∪ B2 ∪ B3).card + B4.card := Finset.card_union_le _ _
          _ ≤ (B1 ∪ B2).card + B3.card + B4.card := by
              gcongr; exact Finset.card_union_le _ _
          _ ≤ B1.card + B2.card + B3.card + B4.card := by
              gcongr; exact Finset.card_union_le _ _
      calc ((B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) ≤ (B1.card : ℝ) + B2.card + B3.card + B4.card := by
            exact_mod_cast hu
        _ ≤ 4 * ((N : ℝ) / l) := by linarith
    have hpb := (prop_bounds _ N hN1 (B1 ∪ B2 ∪ B3 ∪ B4) hB).1
    have hN' : (0:ℝ) < N := by exact_mod_cast hN1
    have hl' : (0:ℝ) < l := by exact_mod_cast hl1
    have : (4 : ℝ) / l = 4 * ((N : ℝ) / l) / N := by field_simp
    calc 1 - 4 / ((Nat.log 2 N + 2 : ℕ) : ℝ) = 1 - 4 * ((N : ℝ) / l) / N := by rw [← this]
      _ ≤ 1 - ((B1 ∪ B2 ∪ B3 ∪ B4).card : ℝ) / N := by gcongr
      _ ≤ _ := hpb
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (prop_bounds _ N hN (Finset.Icc 1 N) (fun d hd _ => hd)).2
