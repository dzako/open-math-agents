import OMAStatements.S_mo_487893

open OMA.S_mo_487893
open Matrix

namespace OMA.P_mo_487893

/-! ### Part 1: Generating-function identities for `hsymm` and `esymm` over subsets -/

private noncomputable def hsymmSet (R : Type) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (k : ℕ) : MvPolynomial (Fin n) R :=
  ∑ s ∈ S.sym k, (s.1.map MvPolynomial.X).prod

private noncomputable def esymmSet (R : Type) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (k : ℕ) : MvPolynomial (Fin n) R :=
  ∑ A ∈ S.powersetCard k, ∏ l ∈ A, (MvPolynomial.X l : MvPolynomial (Fin n) R)

private lemma hsymmSet_univ (R : Type) [CommRing R] {n : ℕ} (k : ℕ) :
    hsymmSet R (Finset.univ : Finset (Fin n)) k = MvPolynomial.hsymm (Fin n) R k := by
  simp [hsymmSet, MvPolynomial.hsymm, Finset.sym_univ]

private lemma hsymmSet_zero (R : Type) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    hsymmSet R S 0 = 1 := by
  simp [hsymmSet]
  rfl

private lemma hsymmSet_empty_succ (R : Type) [CommRing R] {n : ℕ} (k : ℕ) :
    hsymmSet R (∅ : Finset (Fin n)) (k + 1) = 0 := by
  simp [hsymmSet]

private lemma hsymmSet_insert_succ (R : Type) [CommRing R] {n : ℕ}
    {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S) (k : ℕ) :
    hsymmSet R (insert a S) (k + 1) =
      hsymmSet R S (k + 1) + MvPolynomial.X a * hsymmSet R (insert a S) k := by
  unfold hsymmSet
  have hunion : (insert a S).sym (k + 1) =
      S.sym (k + 1) ∪ ((insert a S).sym k).image (Sym.cons a) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_sym_iff, Finset.mem_image, Finset.mem_insert]
    constructor
    · intro hm
      by_cases ham : a ∈ m
      · right
        have hmem1 : a ∈ m.1 := ham
        let m' : Sym (Fin n) k := ⟨m.1.erase a, by
          have := Multiset.card_erase_of_mem hmem1
          rw [m.2, Nat.pred_succ] at this
          exact this⟩
        refine ⟨m', ?_, ?_⟩
        · intro b hb
          exact hm b (Multiset.mem_of_mem_erase hb)
        · apply Subtype.ext
          exact Multiset.cons_erase hmem1
      · left
        intro b hb
        rcases hm b hb with rfl | hS
        · exact (ham hb).elim
        · exact hS
    · rintro (hS | ⟨m', hm', rfl⟩)
      · intro b hb
        exact Or.inr (hS b hb)
      · intro b hb
        rw [Sym.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact Or.inl rfl
        · exact hm' b hb'
  have hdisj : Disjoint (S.sym (k + 1)) (((insert a S).sym k).image (Sym.cons a)) := by
    rw [Finset.disjoint_left]
    intro m hmS hmI
    rw [Finset.mem_image] at hmI
    obtain ⟨m', _, rfl⟩ := hmI
    rw [Finset.mem_sym_iff] at hmS
    exact ha (hmS a (Sym.mem_cons_self a m'))
  have hinj : Function.Injective (Sym.cons a : Sym (Fin n) k → Sym (Fin n) (k + 1)) := by
    intro s₁ s₂ h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    exact (Multiset.cons_inj_right a).mp hval
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  change ((a ::ₘ s.1).map MvPolynomial.X).prod = MvPolynomial.X a * (s.1.map MvPolynomial.X).prod
  rw [Multiset.map_cons, Multiset.prod_cons]

private lemma esymmSet_zero (R : Type) [CommRing R] {n : ℕ} (S : Finset (Fin n)) :
    esymmSet R S 0 = 1 := by
  simp [esymmSet]

private lemma esymmSet_empty_succ (R : Type) [CommRing R] {n : ℕ} (k : ℕ) :
    esymmSet R (∅ : Finset (Fin n)) (k + 1) = 0 := by
  unfold esymmSet
  rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

private lemma esymmSet_of_card_lt (R : Type) [CommRing R] {n : ℕ}
    {S : Finset (Fin n)} {k : ℕ} (hk : S.card < k) :
    esymmSet R S k = 0 := by
  unfold esymmSet
  rw [Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]

private lemma esymmSet_insert_succ (R : Type) [CommRing R] {n : ℕ}
    {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S) (k : ℕ) :
    esymmSet R (insert a S) (k + 1) =
      esymmSet R S (k + 1) + MvPolynomial.X a * esymmSet R S k := by
  unfold esymmSet
  have hunion : (insert a S).powersetCard (k + 1) =
      S.powersetCard (k + 1) ∪ (S.powersetCard k).image (insert a) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard⟩
      by_cases haA : a ∈ A
      · right
        refine ⟨A.erase a, ⟨?_, ?_⟩, Finset.insert_erase haA⟩
        · intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
          rcases Finset.mem_insert.mp (hsub hbA) with rfl | hbS
          · exact (hba rfl).elim
          · exact hbS
        · rw [Finset.card_erase_of_mem haA, hcard]
          simp
      · left
        refine ⟨?_, hcard⟩
        intro b hbA
        rcases Finset.mem_insert.mp (hsub hbA) with rfl | hbS
        · exact (haA hbA).elim
        · exact hbS
    · rintro (⟨hsub, hcard⟩ | ⟨B, ⟨hsub, hcard⟩, rfl⟩)
      · exact ⟨hsub.trans (Finset.subset_insert a S), hcard⟩
      · have haB : a ∉ B := fun h => ha (hsub h)
        exact ⟨Finset.insert_subset_insert a hsub, by rw [Finset.card_insert_of_notMem haB, hcard]⟩
  have hdisj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro A hAS hAI
    rw [Finset.mem_image] at hAI
    obtain ⟨B, _, rfl⟩ := hAI
    exact ha ((Finset.mem_powersetCard.mp hAS).1 (Finset.mem_insert_self a B))
  have hinj : Set.InjOn (insert a) (S.powersetCard k : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have ha₁ : a ∉ B₁ := fun h => ha ((Finset.mem_powersetCard.mp hB₁).1 h)
    have ha₂ : a ∉ B₂ := fun h => ha ((Finset.mem_powersetCard.mp hB₂).1 h)
    have := congrArg (fun s => Finset.erase s a) hEq
    simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun B hB => ?_
  have haB : a ∉ B := fun h => ha ((Finset.mem_powersetCard.mp hB).1 h)
  rw [Finset.prod_insert haB]

private lemma coeff_mul_one_sub_C_mul_X {A : Type*} [CommRing A]
    (f : PowerSeries A) (c : A) :
    ∀ k : ℕ,
      PowerSeries.coeff k (f * (1 - PowerSeries.C c * PowerSeries.X)) =
        match k with
        | 0 => PowerSeries.coeff 0 f
        | m + 1 => PowerSeries.coeff (m + 1) f - c * PowerSeries.coeff m f := by
  intro k
  rw [mul_sub, mul_one, map_sub]
  have hmul : f * (PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C c * (f * PowerSeries.X) := by
    rw [mul_left_comm]
  rw [hmul, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    have hX : PowerSeries.coeff 0 (f * PowerSeries.X) = 0 := by
      rw [PowerSeries.coeff_mul]
      simp [PowerSeries.coeff_X]
    simp [hX]
  | succ m =>
    have hX : PowerSeries.coeff (m + 1) (f * PowerSeries.X) = PowerSeries.coeff m f := by
      rw [← pow_one (PowerSeries.X : PowerSeries A)]
      exact PowerSeries.coeff_mul_X_pow f 1 m
    simp [hX]

private lemma hsymm_genfun_mul_prod (R : Type) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) :
    PowerSeries.mk (fun k => hsymmSet R S k) *
      ∏ l ∈ S, (1 - PowerSeries.C (MvPolynomial.X l : MvPolynomial (Fin n) R) * PowerSeries.X) =
      1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, mul_one]
    ext k
    cases k with
    | zero => simp [hsymmSet_zero]
    | succ m => simp [hsymmSet_empty_succ]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hstep : PowerSeries.mk (fun k => hsymmSet R (insert a S) k) *
        (1 - PowerSeries.C (MvPolynomial.X a : MvPolynomial (Fin n) R) * PowerSeries.X) =
        PowerSeries.mk (fun k => hsymmSet R S k) := by
      refine PowerSeries.ext fun k => ?_
      rw [coeff_mul_one_sub_C_mul_X]
      cases k with
      | zero => simp [hsymmSet_zero]
      | succ m =>
        simp only [PowerSeries.coeff_mk]
        rw [hsymmSet_insert_succ R ha m]
        ring
    rw [← mul_assoc, hstep, ih]

private lemma esymm_genfun_eq_prod (R : Type) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) :
    PowerSeries.mk (fun k => (-1 : MvPolynomial (Fin n) R) ^ k * esymmSet R S k) =
      ∏ l ∈ S, (1 - PowerSeries.C (MvPolynomial.X l : MvPolynomial (Fin n) R) * PowerSeries.X) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine PowerSeries.ext fun k => ?_
    cases k with
    | zero => simp [esymmSet_zero]
    | succ m => simp [esymmSet_empty_succ]
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ← ih, mul_comm]
    refine PowerSeries.ext fun k => ?_
    rw [coeff_mul_one_sub_C_mul_X]
    cases k with
    | zero => simp [esymmSet_zero]
    | succ m =>
      simp only [PowerSeries.coeff_mk, esymmSet_insert_succ R ha m, pow_succ]
      ring

private lemma geom_series_mul_one_sub {A : Type*} [CommRing A] (c : A) :
    PowerSeries.mk (fun m => c ^ m) * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  ext k
  rw [coeff_mul_one_sub_C_mul_X]
  cases k with
  | zero => simp
  | succ m =>
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false, pow_succ']
    ring

private lemma hsymm_mul_esymm_erase_genfun (R : Type) [CommRing R] {n : ℕ} (j : Fin n) :
    PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
      PowerSeries.mk (fun s =>
        (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) =
      PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m) := by
  let f : Fin n → PowerSeries (MvPolynomial (Fin n) R) :=
    fun l => 1 - PowerSeries.C (MvPolynomial.X l : MvPolynomial (Fin n) R) * PowerSeries.X
  have hH : PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) =
      PowerSeries.mk (fun k => hsymmSet R (Finset.univ : Finset (Fin n)) k) := by
    ext k
    simp [hsymmSet_univ]
  have hE : PowerSeries.mk (fun s =>
        (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) =
      ∏ l ∈ Finset.univ.erase j, f l :=
    esymm_genfun_eq_prod R (Finset.univ.erase j)
  have hprod : (∏ l ∈ Finset.univ.erase j, f l) * f j = ∏ l ∈ (Finset.univ : Finset (Fin n)), f l := by
    rw [mul_comm]
    exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)
  have hHEF : PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
      PowerSeries.mk (fun s =>
        (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) * f j = 1 := by
    rw [hH, hE, mul_assoc, hprod]
    exact hsymm_genfun_mul_prod R Finset.univ
  have hFG : f j * PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m) = 1 := by
    rw [mul_comm]
    exact geom_series_mul_one_sub (MvPolynomial.X j : MvPolynomial (Fin n) R)
  calc
    PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
        PowerSeries.mk (fun s =>
          (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s)
        = PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
            PowerSeries.mk (fun s =>
              (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) * 1 :=
          (mul_one _).symm
    _ = PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
          PowerSeries.mk (fun s =>
            (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) *
          (f j * PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m)) := by
          rw [hFG]
    _ = (PowerSeries.mk (fun k => MvPolynomial.hsymm (Fin n) R k) *
          PowerSeries.mk (fun s =>
            (-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) * f j) *
          PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m) := by
          rw [← mul_assoc]
    _ = 1 * PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m) := by
          rw [hHEF]
    _ = PowerSeries.mk (fun m => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ m) := one_mul _

/-! ### Part 2: Generalized Jacobi–Trudi = Bialternant Identity -/

private noncomputable def jtMatrix (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i j => hsymmInt R n ((α i : ℤ) - (i : ℤ) + (j : ℤ))

private noncomputable def eMatrix (R : Type) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun k j => (-1 : MvPolynomial (Fin n) R) ^ (n - 1 - (k : ℕ)) *
    esymmSet R (Finset.univ.erase j) (n - 1 - (k : ℕ))

private noncomputable def powMatrix (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
  fun i j => (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ γ i

private lemma jtMatrix_mul_eMatrix (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    jtMatrix R α * eMatrix R n = powMatrix R (fun i => α i + delta n i) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  set d : ℕ := α i + delta n i
  have hgen := congrArg (PowerSeries.coeff d) (hsymm_mul_esymm_erase_genfun R j)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at hgen
  -- Convert antidiagonal sum to sum over s ∈ range (d + 1)
  have hanti : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
      MvPolynomial.hsymm (Fin n) R p.1 *
        ((-1 : MvPolynomial (Fin n) R) ^ p.2 * esymmSet R (Finset.univ.erase j) p.2) =
      ∑ s ∈ Finset.range (d + 1),
        MvPolynomial.hsymm (Fin n) R (d - s) *
          ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsle : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : d - (d - s) = s := Nat.sub_sub_self hsle
    simp [hsub]
  simp only [PowerSeries.coeff_mk] at hgen
  rw [hanti] at hgen
  -- Replace the sum over range (d + 1) with a sum over Fin n (extending by 0 using hsymmInt & esymmSet_of_card_lt)
  have hfin : ∑ s : Fin n,
      hsymmInt R n ((d : ℤ) - (s : ℤ)) *
        ((-1 : MvPolynomial (Fin n) R) ^ (s : ℕ) * esymmSet R (Finset.univ.erase j) (s : ℕ)) =
      ∑ s ∈ Finset.range (d + 1),
        MvPolynomial.hsymm (Fin n) R (d - s) *
          ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) := by
    rw [Fin.sum_univ_eq_sum_range (fun s =>
      hsymmInt R n ((d : ℤ) - (s : ℤ)) *
        ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s))]
    set N := max n (d + 1)
    have hL : ∑ s ∈ Finset.range n,
        hsymmInt R n ((d : ℤ) - (s : ℤ)) *
          ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) =
        ∑ s ∈ Finset.range N,
          hsymmInt R n ((d : ℤ) - (s : ℤ)) *
            ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left n (d + 1))) fun s _ hs => ?_
      have hcard : (Finset.univ.erase j).card < s := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        simp only [Finset.mem_range] at hs
        have hpos : 0 < n := Fin.pos j
        omega
      rw [esymmSet_of_card_lt R hcard, mul_zero, mul_zero]
    have hR : ∑ s ∈ Finset.range (d + 1),
        MvPolynomial.hsymm (Fin n) R (d - s) *
          ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) =
        ∑ s ∈ Finset.range N,
          hsymmInt R n ((d : ℤ) - (s : ℤ)) *
            ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) := by
      have hsub : ∑ s ∈ Finset.range (d + 1),
          MvPolynomial.hsymm (Fin n) R (d - s) *
            ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) =
          ∑ s ∈ Finset.range (d + 1),
            hsymmInt R n ((d : ℤ) - (s : ℤ)) *
              ((-1 : MvPolynomial (Fin n) R) ^ s * esymmSet R (Finset.univ.erase j) s) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hnonneg : ¬ ((d : ℤ) - (s : ℤ) < 0) := by omega
        have htoNat : ((d : ℤ) - (s : ℤ)).toNat = d - s := by omega
        simp [hsymmInt, hnonneg, htoNat]
      rw [hsub]
      refine Finset.sum_subset (Finset.range_mono (le_max_right n (d + 1))) fun s _ hs => ?_
      simp only [Finset.mem_range] at hs
      have hneg : (d : ℤ) - (s : ℤ) < 0 := by omega
      simp [hsymmInt, hneg]
    rw [hL, hR]
  -- Reindex k ↦ Fin.rev k
  have hrev : ∑ k : Fin n, jtMatrix R α i k * eMatrix R n k j =
      ∑ s : Fin n,
        hsymmInt R n ((d : ℤ) - (s : ℤ)) *
          ((-1 : MvPolynomial (Fin n) R) ^ (s : ℕ) * esymmSet R (Finset.univ.erase j) (s : ℕ)) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    simp only [jtMatrix, eMatrix, Fin.revPerm_apply, Fin.val_rev]
    have hidx : (α i : ℤ) - (i : ℤ) + (k : ℤ) = (d : ℤ) - ((n - 1 - (k : ℕ) : ℕ) : ℤ) := by
      have hi : (i : ℕ) ≤ n - 1 := by omega
      have hk : (k : ℕ) ≤ n - 1 := by omega
      dsimp only [d, delta]
      omega
    have hsub : n - 1 - (k : ℕ) = n - ((k : ℕ) + 1) := by omega
    rw [hidx, hsub]
  rw [hrev, hfin, hgen]
  rfl

private lemma det_jtMatrix_zero (R : Type) [CommRing R] (n : ℕ) :
    Matrix.det (jtMatrix R (fun _ : Fin n => 0)) = 1 := by
  have htri : (jtMatrix R (fun _ : Fin n => 0)).IsUpperTriangular := by
    intro i j hij
    simp only [jtMatrix, hsymmInt]
    have hneg : ((0 : ℕ) : ℤ) - (i : ℤ) + (j : ℤ) < 0 := by
      have : (j : ℕ) < (i : ℕ) := hij
      omega
    rw [if_pos hneg]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [jtMatrix, hsymmInt, MvPolynomial.hsymm_zero]

private lemma det_powMatrix_eq (R : Type) [CommRing R] {n : ℕ} (γ : Fin n → ℕ) :
    Matrix.det (powMatrix R γ) =
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) * alternant R γ := by
  have htrans : (powMatrix R γ)ᵀ =
      (Matrix.of (fun i j : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ γ (Fin.rev j))).submatrix
        id Fin.revPerm := by
    refine Matrix.ext fun i j => ?_
    simp [powMatrix, Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← Matrix.det_transpose, htrans, Matrix.det_permute']
  rfl

lemma jacobiTrudi_mul_alternant (R : Type) [CommRing R] (n : ℕ) (α : Fin n → ℕ) :
    jacobiTrudi R α * alternant R (delta n) = alternant R (fun i => α i + delta n i) := by
  have h0 : Matrix.det (eMatrix R n) = Matrix.det (powMatrix R (delta n)) := by
    have h := congrArg Matrix.det (jtMatrix_mul_eMatrix R (fun _ : Fin n => 0))
    rw [Matrix.det_mul, det_jtMatrix_zero, one_mul] at h
    simpa using h
  have hα : jacobiTrudi R α * Matrix.det (eMatrix R n) =
      Matrix.det (powMatrix R (fun i => α i + delta n i)) := by
    have h := congrArg Matrix.det (jtMatrix_mul_eMatrix R α)
    rw [Matrix.det_mul] at h
    exact h
  rw [h0, det_powMatrix_eq, det_powMatrix_eq] at hα
  set ε : MvPolynomial (Fin n) R :=
    ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : MvPolynomial (Fin n) R)
  have hε2 : ε * ε = 1 := by
    have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ)) *
        ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ)) = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n))) with
      | inl h => simp [h]
      | inr h => simp [h]
    dsimp only [ε]
    rw [← Int.cast_mul, hsign, Int.cast_one]
  have hα' : ε * (jacobiTrudi R α * alternant R (delta n)) =
      ε * alternant R (fun i => α i + delta n i) := by
    dsimp only [ε]
    linear_combination hα
  calc
    jacobiTrudi R α * alternant R (delta n)
        = (ε * ε) * (jacobiTrudi R α * alternant R (delta n)) := by rw [hε2, one_mul]
    _ = ε * (ε * (jacobiTrudi R α * alternant R (delta n))) := by ring
    _ = ε * (ε * alternant R (fun i => α i + delta n i)) := by rw [hα']
    _ = (ε * ε) * alternant R (fun i => α i + delta n i) := by ring
    _ = alternant R (fun i => α i + delta n i) := by rw [hε2, one_mul]

/-! ### Part 3: Alternant sum identity, Vandermonde nonvanishing, and main theorem -/

private lemma alternant_delta_eq_vandermonde (R : Type) [CommRing R] (n : ℕ) :
    alternant R (delta n) = Matrix.det (Matrix.vandermonde (fun i : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) R))) := by
  unfold alternant
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.vandermonde_apply, delta, Fin.val_rev]
  have hsub : n - 1 - (n - ((j : ℕ) + 1)) = (j : ℕ) := by omega
  rw [hsub]

private lemma alternant_delta_ne_zero_int (n : ℕ) :
    alternant ℤ (delta n) ≠ 0 := by
  rw [alternant_delta_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact MvPolynomial.X_injective hij

private lemma sum_rearrangements_comp {n : ℕ} {A : Type*} [AddCommMonoid A]
    (lam : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) (f : (Fin n → ℕ) → A) :
    ∑ α ∈ rearrangements lam, f (α ∘ τ) = ∑ α ∈ rearrangements lam, f α := by
  refine Finset.sum_bij (fun α _ => α ∘ τ) ?_ ?_ ?_ ?_
  · intro α hα
    rw [rearrangements, Finset.mem_image] at hα ⊢
    obtain ⟨σ, _, rfl⟩ := hα
    exact ⟨σ * τ, Finset.mem_univ _, rfl⟩
  · intro α₁ _ α₂ _ h
    funext i
    have := congrFun h (τ⁻¹ i)
    simpa using this
  · intro β hβ
    rw [rearrangements, Finset.mem_image] at hβ
    obtain ⟨σ, _, rfl⟩ := hβ
    let σ' : Equiv.Perm (Fin n) := σ * τ⁻¹
    refine ⟨lam ∘ σ', ?_, ?_⟩
    · rw [rearrangements, Finset.mem_image]
      exact ⟨σ', Finset.mem_univ _, rfl⟩
    · funext i
      simp [σ']
  · intro _ _
    rfl

private lemma sum_alternant_rearrangements (R : Type) [CommRing R] {n : ℕ}
    (lam : Fin n → ℕ) :
    ∑ α ∈ rearrangements lam, alternant R (fun i => α i + delta n i) =
      monomialSymm R lam * alternant R (delta n) := by
  have hdet : ∀ γ : Fin n → ℕ, alternant R γ =
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℤ) •
          ∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) ^ γ (Fin.rev i) := by
    intro γ
    change (Matrix.of (fun i j : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ γ (Fin.rev j))).det = _
    simpa [Units.smul_def] using
      (Matrix.det_apply (M := Matrix.of (fun i j : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ γ (Fin.rev j))))
  simp_rw [hdet]
  rw [Finset.sum_comm]
  rw [monomialSymm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [zsmul_eq_mul]
  rw [← Finset.mul_sum]
  let τ : Equiv.Perm (Fin n) := Fin.revPerm * σ⁻¹
  have hprod : ∀ α : Fin n → ℕ,
      ∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) ^
          (α (Fin.rev i) + delta n (Fin.rev i)) =
        (∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) R) ^
          (α ∘ τ) k) *
        ∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) R) ^
          delta n (Fin.rev i) := by
    intro α
    simp_rw [pow_add]
    rw [Finset.prod_mul_distrib]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [τ]
  simp_rw [hprod]
  rw [← Finset.sum_mul]
  rw [sum_rearrangements_comp lam τ
    (fun β => ∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) R) ^ β k)]
  ring

private lemma map_hsymmInt (R : Type) [CommRing R] (n : ℕ) (k : ℤ) :
    MvPolynomial.map (Int.castRingHom R) (hsymmInt ℤ n k) = hsymmInt R n k := by
  unfold hsymmInt
  split_ifs
  · exact map_zero _
  · exact MvPolynomial.map_hsymm (Fin n) ℤ k.toNat (Int.castRingHom R)

private lemma map_jacobiTrudi (R : Type) [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial.map (Int.castRingHom R) (jacobiTrudi ℤ α) = jacobiTrudi R α := by
  unfold jacobiTrudi
  change (MvPolynomial.map (Int.castRingHom R))
      (Matrix.det (Matrix.of (fun i j : Fin n => hsymmInt ℤ n ((α i : ℤ) - (i : ℤ) + (j : ℤ))))) = _
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  exact map_hsymmInt R n _

private lemma map_monomialSymm (R : Type) [CommRing R] {n : ℕ} (lam : Fin n → ℕ) :
    MvPolynomial.map (Int.castRingHom R) (monomialSymm ℤ lam) = monomialSymm R lam := by
  unfold monomialSymm
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.map_X]

private lemma monomialSymm_eq_sum_jacobiTrudi_int {n : ℕ} (lam : Fin n → ℕ) :
    monomialSymm ℤ lam = ∑ α ∈ rearrangements lam, jacobiTrudi ℤ α := by
  have hmul : (∑ α ∈ rearrangements lam, jacobiTrudi ℤ α) * alternant ℤ (delta n) =
      monomialSymm ℤ lam * alternant ℤ (delta n) := by
    rw [Finset.sum_mul]
    calc
      ∑ α ∈ rearrangements lam, jacobiTrudi ℤ α * alternant ℤ (delta n)
          = ∑ α ∈ rearrangements lam, alternant ℤ (fun i => α i + delta n i) := by
            refine Finset.sum_congr rfl fun α _ => jacobiTrudi_mul_alternant ℤ n α
      _ = monomialSymm ℤ lam * alternant ℤ (delta n) := sum_alternant_rearrangements ℤ lam
  exact (mul_right_cancel₀ (alternant_delta_ne_zero_int n) hmul).symm

lemma monomialSymm_eq_sum_jacobiTrudi (R : Type) [CommRing R] (n : ℕ) (lam : Fin n → ℕ) :
    monomialSymm R lam = ∑ α ∈ rearrangements lam, jacobiTrudi R α := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (monomialSymm_eq_sum_jacobiTrudi_int lam)
  rw [map_monomialSymm, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun α _ => map_jacobiTrudi R α

/-! ### Part 4: Straightening rules and explicit `n = 3, λ = (2, 1, 0)` example -/

private lemma jacobiTrudi_eq_zero_of_eq (R : Type) [CommRing R] {n : ℕ} {α : Fin n → ℕ}
    {i j : Fin n} (hij : i ≠ j) (heq : α i + delta n i = α j + delta n j) :
    jacobiTrudi R α = 0 := by
  have hint : jacobiTrudi ℤ α = 0 := by
    have hmul : jacobiTrudi ℤ α * alternant ℤ (delta n) = 0 := by
      rw [jacobiTrudi_mul_alternant]
      unfold alternant
      refine Matrix.det_zero_of_column_eq (i := Fin.rev i) (j := Fin.rev j) ?_ ?_
      · intro h
        exact hij (Fin.rev_injective h)
      · intro k
        simp only [Fin.rev_rev, heq]
    exact (mul_eq_zero.mp hmul).resolve_right (alternant_delta_ne_zero_int n)
  rw [← map_jacobiTrudi R α, hint, map_zero]

private lemma jacobiTrudi_eq_neg_of_swap (R : Type) [CommRing R] {n : ℕ}
    {α β : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (hswap : ∀ k : Fin n, β k + delta n k = α (Equiv.swap i j k) + delta n (Equiv.swap i j k)) :
    jacobiTrudi R β = -jacobiTrudi R α := by
  have hint : jacobiTrudi ℤ β = -jacobiTrudi ℤ α := by
    have hmul : jacobiTrudi ℤ β * alternant ℤ (delta n) =
        (-jacobiTrudi ℤ α) * alternant ℤ (delta n) := by
      rw [neg_mul, jacobiTrudi_mul_alternant, jacobiTrudi_mul_alternant]
      let τ : Equiv.Perm (Fin n) := Equiv.swap (Fin.rev i) (Fin.rev j)
      have hsub : Matrix.of (fun r c : Fin n =>
            (MvPolynomial.X r : MvPolynomial (Fin n) ℤ) ^
              (β (Fin.rev c) + delta n (Fin.rev c))) =
          (Matrix.of (fun r c : Fin n =>
            (MvPolynomial.X r : MvPolynomial (Fin n) ℤ) ^
              (α (Fin.rev c) + delta n (Fin.rev c)))).submatrix id τ := by
        refine Matrix.ext fun r c => ?_
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, τ]
        rw [hswap (Fin.rev c)]
        have hrev_swap : Fin.rev (Equiv.swap (Fin.rev i) (Fin.rev j) c) =
            Equiv.swap i j (Fin.rev c) := by
          by_cases hci : c = Fin.rev i
          · subst hci; simp
          · by_cases hcj : c = Fin.rev j
            · subst hcj; simp
            · have h1 : Fin.rev c ≠ i := fun h => hci (by rw [← h, Fin.rev_rev])
              have h2 : Fin.rev c ≠ j := fun h => hcj (by rw [← h, Fin.rev_rev])
              simp [Equiv.swap_apply_of_ne_of_ne hci hcj, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [hrev_swap]
      unfold alternant
      change Matrix.det (Matrix.of (fun r c : Fin n =>
            (MvPolynomial.X r : MvPolynomial (Fin n) ℤ) ^
              (β (Fin.rev c) + delta n (Fin.rev c)))) = _
      rw [hsub, Matrix.det_permute']
      have hne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_injective h)
      have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
      simp [hsign]
      rfl
    exact mul_right_cancel₀ (alternant_delta_ne_zero_int n) hmul
  rw [← map_jacobiTrudi R β, ← map_jacobiTrudi R α, hint, map_neg]

private lemma rearrangements_210 :
    rearrangements (![2, 1, 0] : Fin 3 → ℕ) =
      {![2, 1, 0], ![1, 2, 0], ![2, 0, 1], ![1, 0, 2], ![0, 2, 1], ![0, 1, 2]} := by
  decide

lemma example_210 (R : Type) [CommRing R] :
    jacobiTrudi R (![1, 2, 0]) = 0 ∧
    jacobiTrudi R (![2, 0, 1]) = 0 ∧
    jacobiTrudi R (![0, 1, 2]) = 0 ∧
    jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) ∧
    jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) ∧
    monomialSymm R (![2, 1, 0]) =
      jacobiTrudi R (![2, 1, 0]) - 2 * jacobiTrudi R (![1, 1, 1]) := by
  have h120 : jacobiTrudi R (![1, 2, 0]) = 0 :=
    jacobiTrudi_eq_zero_of_eq R (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) (by decide)
  have h201 : jacobiTrudi R (![2, 0, 1]) = 0 :=
    jacobiTrudi_eq_zero_of_eq R (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) (by decide)
  have h012 : jacobiTrudi R (![0, 1, 2]) = 0 :=
    jacobiTrudi_eq_zero_of_eq R (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) (by decide)
  have h102 : jacobiTrudi R (![1, 0, 2]) = -jacobiTrudi R (![1, 1, 1]) :=
    jacobiTrudi_eq_neg_of_swap R (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) (by decide)
  have h021 : jacobiTrudi R (![0, 2, 1]) = -jacobiTrudi R (![1, 1, 1]) :=
    jacobiTrudi_eq_neg_of_swap R (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) (by decide)
  refine ⟨h120, h201, h012, h102, h021, ?_⟩
  rw [monomialSymm_eq_sum_jacobiTrudi, rearrangements_210]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h120, h201, h102, h021, h012]
  ring

end OMA.P_mo_487893

theorem OMA.solution : type_of% @OMA.S_mo_487893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n α
    exact OMA.P_mo_487893.jacobiTrudi_mul_alternant R n α
  · intro R _ n lam
    exact OMA.P_mo_487893.monomialSymm_eq_sum_jacobiTrudi R n lam
  · intro R _
    exact OMA.P_mo_487893.example_210 R
