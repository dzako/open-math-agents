import OMAStatements.S_mo_258512

namespace OMA.S_mo_258512.Pf
open OMA.S_mo_258512 OMA.S_mo_258512.QuantumExterior OMA.S_mo_258512.QuantumNormalize

variable {K : Type} [Field K] {n : ℕ}

section
variable {A : Type*} [Ring A] [Algebra K A]

omit [Algebra K A] in
lemma eval_cons (g : Fin n → A) (i : Fin n) (w : List (Fin n)) :
    eval g (i :: w) = g i * eval g w := by simp [eval]

omit [Algebra K A] in
lemma eval_append (g : Fin n → A) (w v : List (Fin n)) :
    eval g (w ++ v) = eval g w * eval g v := by simp [eval]

omit [Algebra K A] in
lemma eval_nil (g : Fin n → A) : eval g ([] : List (Fin n)) = 1 := by simp [eval]

lemma coeff_cons (s : Fin n → Fin n → Kˣ) (i : Fin n) (w : List (Fin n)) :
    coeff s (i :: w) = weight s i w * coeff s w := rfl

lemma weight_perm (s : Fin n → Fin n → Kˣ) (i : Fin n) {w v : List (Fin n)} (h : w.Perm v) :
    weight s i w = weight s i v := by
  unfold weight; exact (h.map _).prod_eq

/-- reordering lemma -/
lemma perm_lemma (s : Fin n → Fin n → Kˣ) (g : Fin n → A)
    (hsw : ∀ x y, x ≠ y → (s y x : K) • (g x * g y) = (s x y : K) • (g y * g x))
    {w v : List (Fin n)} (h : w.Perm v) :
    (coeff s v : K) • eval g w = (coeff s w : K) • eval g v := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    rename_i l1 l2
    simp only [coeff_cons, eval_cons, Units.val_mul, weight_perm s x h]
    rw [mul_smul, mul_smul, ← mul_smul_comm (coeff s l2 : K), ← mul_smul_comm (coeff s l1 : K), ih]
  | swap x y l =>
    simp only [coeff_cons, eval_cons, Units.val_mul, ← mul_assoc]
    by_cases hxy : x = y
    · subst hxy; rfl
    have h1 : weight s y (x :: l) = s y x * weight s y l := by simp [weight]
    have h2 : weight s x (y :: l) = s x y * weight s x l := by simp [weight]
    rw [h1, h2]
    have := hsw y x (Ne.symm hxy)
    simp only [Units.val_mul]
    have e1 : ((s x y : K) * weight s x l * weight s y l * coeff s l) • (g y * g x * eval g l)
        = ((weight s x l : K) * weight s y l * coeff s l) • (((s x y : K) • (g y * g x)) * eval g l) := by
      rw [smul_mul_assoc, smul_smul]; ring_nf
    have e2 : ((s y x : K) * weight s y l * weight s x l * coeff s l) • (g x * g y * eval g l)
        = ((weight s x l : K) * weight s y l * coeff s l) • (((s y x : K) • (g x * g y)) * eval g l) := by
      rw [smul_mul_assoc, smul_smul]; ring_nf
    rw [e1, e2, this]
  | trans h1 h2 ih1 ih2 =>
    rename_i l1 l2 l3
    have hu : (coeff s l2 : K) ≠ 0 := Units.ne_zero _
    apply smul_right_injective _ hu
    simp only
    rw [smul_comm, ih1, smul_comm, ih2, smul_smul, smul_smul, mul_comm]
end

section Q
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))


lemma mk_eval (w : List (Fin n)) :
    RingQuot.mkAlgHom K (SparseRel m s R pairs) (eval (FreeAlgebra.ι K) w) = eval (sparseGen m s R pairs) w := by
  unfold eval; rw [map_list_prod, List.map_map]; rfl

lemma swap_rel (hc : covered pairs) (x y : Fin n) (hxy : x ≠ y) :
    (s y x : K) • ((sparseGen m s R pairs) x * (sparseGen m s R pairs) y) = (s x y : K) • ((sparseGen m s R pairs) y * (sparseGen m s R pairs) x) := by
  have := RingQuot.mkAlgHom_rel K (SparseRel.swap (m := m) (s := s) (R := R) x y hxy (hc x y hxy))
  simpa only [sparseGen, map_smul, map_mul] using this

lemma extra_rel (r : Bin K n) (hr : r ∈ R) :
    eval (sparseGen m s R pairs) r.src = (r.scalar : K) • eval (sparseGen m s R pairs) r.dst := by
  have := RingQuot.mkAlgHom_rel K (SparseRel.extra (m := m) (s := s) (pairs := pairs) r hr)
  rw [map_smul, mk_eval, mk_eval] at this
  exact this

lemma power_rel (i : Fin n) : (sparseGen m s R pairs) i ^ (m i + 1) = 0 := by
  have := RingQuot.mkAlgHom_rel K (SparseRel.power (m := m) (s := s) (R := R) (pairs := pairs) i)
  simpa only [sparseGen, map_pow, map_zero] using this

lemma perm_Q (hc : covered pairs) {w v : List (Fin n)} (h : w.Perm v) :
    (coeff s v : K) • eval (sparseGen m s R pairs) w = (coeff s w : K) • eval (sparseGen m s R pairs) v :=
  perm_lemma s (sparseGen m s R pairs) (swap_rel m s R pairs hc) h

lemma zero_of_perm (hc : covered pairs) {w v : List (Fin n)} (h : w.Perm v)
    (hv : eval (sparseGen m s R pairs) v = 0) : eval (sparseGen m s R pairs) w = 0 := by
  have := perm_Q m s R pairs hc h
  rw [hv, smul_zero] at this
  exact (smul_eq_zero.mp this).resolve_left (Units.ne_zero _)

lemma bad_zero (hc : covered pairs) (r : Bin K n) (hr : r ∈ R) (hf : ¬ fits s r) :
    eval (sparseGen m s R pairs) r.src = 0 := by
  have h1 := extra_rel m s R pairs r hr
  have h2 := perm_Q m s R pairs hc r.perm
  rw [h1, smul_smul] at h2
  have h3 : (((coeff s r.dst : K) * r.scalar) - coeff s r.src) • eval (sparseGen m s R pairs) r.dst = 0 := by
    have e := sub_smul ((coeff s r.dst : K) * r.scalar) (coeff s r.src : K) (eval (sparseGen m s R pairs) r.dst)
    rw [h2, sub_self] at e
    exact e
  have hne : ((coeff s r.dst : K) * r.scalar) - coeff s r.src ≠ 0 := by
    intro h0
    apply hf
    unfold fits
    ext
    simp only [Units.val_mul]
    linear_combination -h0
  rw [h1, (smul_eq_zero.mp h3).resolve_left hne, smul_zero]

def cnt (w : List (Fin n)) : Fin n → ℕ := fun j => w.count j

def Dm (u : Fin n → ℕ) : Prop :=
  (∀ k, u k ≤ m k) ∧ ∀ r ∈ R, ¬ fits s r → ¬ ∀ j ∈ r.src, 1 ≤ u j

lemma eval_replicate {A : Type*} [Ring A] (gg : Fin n → A) (c : ℕ) (k : Fin n) :
    eval gg (List.replicate c k) = gg k ^ c := by
  simp [eval, List.map_replicate, List.prod_replicate]

lemma Z (hc : covered pairs) (w : List (Fin n)) (hw : ¬ Dm m s R (cnt w)) : eval (sparseGen m s R pairs) w = 0 := by
  unfold Dm at hw
  rw [not_and_or] at hw
  rcases hw with hw | hw
  · push Not at hw
    obtain ⟨k, hk⟩ := hw
    have hp := (List.filter_append_perm (fun x => x == k) w).symm
    apply zero_of_perm m s R pairs hc hp
    rw [eval_append, List.filter_beq, eval_replicate]
    rw [pow_eq_zero_of_le (show m k + 1 ≤ w.count k from hk) (power_rel m s R pairs k), zero_mul]
  · push Not at hw
    obtain ⟨r, hr, hf, hall⟩ := hw
    have hsub : r.src ⊆ w := by
      intro j hj
      have := hall j hj
      exact List.count_pos_iff.mp (by simpa [cnt] using this)
    obtain ⟨l, hl1, hl2⟩ := r.nodup.subperm hsub
    obtain ⟨t, ht⟩ := List.Sublist.exists_perm_append hl2
    apply zero_of_perm m s R pairs hc (ht.trans (hl1.append_right t))
    rw [eval_append, bad_zero m s R pairs hc r hr hf, zero_mul]

end Q

section Rep
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n))

abbrev V (K : Type) [Field K] (n : ℕ) := (Fin n → ℕ) →₀ K

def wt (k : Fin n) (u : Fin n → ℕ) : K := ∏ j, (s k j : K) ^ (u j)

open Classical in
noncomputable def rho (k : Fin n) : Module.End K (V K n) :=
  Finsupp.linearCombination K (fun u => if Dm m s R (u + Pi.single k 1) then
    wt s k u • Finsupp.single (u + Pi.single k 1) (1 : K) else 0)

open Classical in
lemma rho_single (k : Fin n) (u : Fin n → ℕ) (c : K) :
    rho m s R k (Finsupp.single u c) = c • (if Dm m s R (u + Pi.single k 1) then
      wt s k u • Finsupp.single (u + Pi.single k 1) (1 : K) else 0) := by
  unfold rho
  rw [Finsupp.linearCombination_single]

lemma cnt_cons (i : Fin n) (w : List (Fin n)) : cnt (i :: w) = cnt w + Pi.single i 1 := by
  funext j
  simp only [cnt, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have : (i == j) = false := by simpa using Ne.symm h
    simp [this, h]

lemma cnt_nil : cnt ([] : List (Fin n)) = 0 := by funext j; simp [cnt]

lemma wt_add_single (i a : Fin n) (v : Fin n → ℕ) :
    wt s i (v + Pi.single a 1) = wt s i v * s i a := by
  unfold wt
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma wt_add_cnt (i : Fin n) (u : Fin n → ℕ) (w : List (Fin n)) :
    wt s i (u + cnt w) = wt s i u * weight s i w := by
  induction w with
  | nil => simp [cnt_nil, weight]
  | cons a w ih =>
    rw [cnt_cons, ← add_assoc, wt_add_single, ih]
    simp [weight, Units.val_mul]
    ring

lemma Dm_mono {v v' : Fin n → ℕ} (h : v ≤ v') (hv : Dm m s R v') : Dm m s R v := by
  refine ⟨fun k => (h k).trans (hv.1 k), fun r hr hf hall => hv.2 r hr hf ?_⟩
  intro j hj; exact (hall j hj).trans (h j)

def P (w : List (Fin n)) (u : Fin n → ℕ) : K := (w.map (fun a => wt s a u)).prod

open Classical in
lemma WF (w : List (Fin n)) (u : Fin n → ℕ) (hu : Dm m s R u) :
    eval (rho m s R) w (Finsupp.single u 1) = if Dm m s R (u + cnt w) then
      ((coeff s w : K) * P s w u) • Finsupp.single (u + cnt w) (1 : K) else 0 := by
  induction w with
  | nil => simp [eval, cnt_nil, coeff, P, hu]
  | cons i w ih =>
    rw [eval_cons, Module.End.mul_apply, ih]
    by_cases hD : Dm m s R (u + cnt w)
    · rw [if_pos hD, map_smul, rho_single, cnt_cons, ← add_assoc]
      by_cases hD2 : Dm m s R (u + cnt w + Pi.single i 1)
      · rw [if_pos hD2, if_pos hD2, smul_smul, smul_smul, wt_add_cnt]
        congr 1
        simp [coeff_cons, P, Units.val_mul]
        ring
      · rw [if_neg hD2, if_neg hD2, smul_zero, smul_zero]
    · rw [if_neg hD, map_zero, cnt_cons, ← add_assoc, if_neg]
      intro h2
      exact hD (Dm_mono m s R (fun j => by simp) h2)

open Classical in
lemma WFn (w : List (Fin n)) (u : Fin n → ℕ) (hu : ¬ Dm m s R u) :
    eval (rho m s R) w (Finsupp.single u 1) = if w = [] then Finsupp.single u 1 else 0 := by
  induction w with
  | nil => simp [eval]
  | cons i w ih =>
    rw [eval_cons, Module.End.mul_apply, ih]
    by_cases hw : w = []
    · rw [if_pos hw, rho_single, if_neg, smul_zero, if_neg (List.cons_ne_nil _ _)]
      intro h; exact hu (Dm_mono m s R (fun j => by simp) h)
    · rw [if_neg hw, map_zero, if_neg (List.cons_ne_nil _ _)]

lemma cnt_perm {w v : List (Fin n)} (h : w.Perm v) : cnt w = cnt v := by
  funext j; exact h.count_eq j

lemma P_perm (u : Fin n → ℕ) {w v : List (Fin n)} (h : w.Perm v) : P s w u = P s v u := by
  unfold P; exact (h.map _).prod_eq

lemma RL {w1 w2 : List (Fin n)} (h : w1.Perm w2) (hne : w1 ≠ []) (α β : K)
    (hc : ∀ u, Dm m s R u → Dm m s R (u + cnt w1) → α * coeff s w1 = β * coeff s w2) :
    α • eval (rho m s R) w1 = β • eval (rho m s R) w2 := by
  classical
  have hne2 : w2 ≠ [] := by
    intro h2; subst h2; exact hne (List.Perm.eq_nil h)
  apply Finsupp.lhom_ext
  intro u b
  rw [← Finsupp.smul_single_one]
  simp only [LinearMap.smul_apply, map_smul]
  by_cases hu : Dm m s R u
  · rw [WF m s R w1 u hu, WF m s R w2 u hu, ← cnt_perm h, ← P_perm s u h]
    by_cases hD : Dm m s R (u + cnt w1)
    · rw [if_pos hD, if_pos hD, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have := hc u hu hD
      linear_combination (b * P s w1 u) * this
    · rw [if_neg hD, if_neg hD]; simp
  · rw [WFn m s R w1 u hu, WFn m s R w2 u hu, if_neg hne, if_neg hne2]; simp

lemma Dm_zero : Dm m s R 0 := by
  refine ⟨fun k => Nat.zero_le _, fun r _ _ hall => ?_⟩
  have : r.src ≠ [] := by
    intro h; have := r.mixed; rw [h] at this; simp at this
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ this
  have := hall j hj
  simp at this

lemma lift_eval (w : List (Fin n)) :
    FreeAlgebra.lift K (rho m s R) (eval (FreeAlgebra.ι K) w) = eval (rho m s R) w := by
  unfold eval; rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

lemma cnt_replicate (c : ℕ) (k : Fin n) : cnt (List.replicate c k) k = c := by
  simp [cnt]

lemma rel_ok (pairs : Finset (Finset (Fin n))) ⦃x y : Free K n⦄
    (h : SparseRel m s R pairs x y) :
    FreeAlgebra.lift K (rho m s R) x = FreeAlgebra.lift K (rho m s R) y := by
  cases h with
  | power i =>
    rw [map_zero, ← eval_replicate, lift_eval]
    have := RL m s R (List.Perm.refl (List.replicate (m i + 1) i))
      (by simp) 1 0 (fun u _ hD => absurd (hD.1 i) (by
        simp only [Pi.add_apply, cnt_replicate]; omega))
    simpa using this
  | swap i j ne edge =>
    rw [map_smul, map_smul]
    have e1 : FreeAlgebra.ι K i * FreeAlgebra.ι K j = eval (FreeAlgebra.ι K) [i, j] := by simp [eval]
    have e2 : FreeAlgebra.ι K j * FreeAlgebra.ι K i = eval (FreeAlgebra.ι K) [j, i] := by simp [eval]
    rw [e1, e2, lift_eval, lift_eval]
    apply RL m s R (List.Perm.swap j i []) (by simp)
    intro u _ _
    simp [coeff, weight]
    ring
  | extra r hr =>
    rw [map_smul, lift_eval, lift_eval]
    have := RL m s R r.perm (by
      intro h; have := r.mixed; rw [h] at this; simp at this) 1 (r.scalar : K) (by
      intro u _ hD
      by_cases hf : fits s r
      · rw [one_mul, hf, Units.val_mul]
      · exfalso
        apply hD.2 r hr hf
        intro j hj
        have : 1 ≤ cnt r.src j := List.count_pos_iff.mpr hj
        simp only [Pi.add_apply]; omega)
    simpa using this

noncomputable def Phi (pairs : Finset (Finset (Fin n))) :
    SparseQ m s R pairs →ₐ[K] Module.End K (V K n) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (rho m s R), rel_ok m s R pairs⟩

lemma Phi_eval (pairs : Finset (Finset (Fin n))) (w : List (Fin n)) :
    Phi m s R pairs (eval (sparseGen m s R pairs) w) = eval (rho m s R) w := by
  rw [← mk_eval, Phi, RingQuot.liftAlgHom_mkAlgHom_apply, lift_eval]

lemma Phi_gen (pairs : Finset (Finset (Fin n))) (i : Fin n) :
    Phi m s R pairs (sparseGen m s R pairs i) = rho m s R i := by
  rw [sparseGen, Phi, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

lemma wt_zero (k : Fin n) : wt s k 0 = 1 := by simp [wt]

lemma wt_ne_zero (k : Fin n) (u : Fin n → ℕ) : wt s k u ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact pow_ne_zero _ (Units.ne_zero _)

lemma P_zero (w : List (Fin n)) : P s w 0 = 1 := by
  simp [P, wt_zero]

open Classical in
lemma psi_eval (pairs : Finset (Finset (Fin n))) (w : List (Fin n)) :
    Phi m s R pairs (eval (sparseGen m s R pairs) w) (Finsupp.single 0 1) =
      if Dm m s R (cnt w) then (coeff s w : K) • Finsupp.single (cnt w) (1 : K) else 0 := by
  rw [Phi_eval, WF m s R w 0 (Dm_zero m s R), zero_add, P_zero, mul_one]

open Classical in
lemma PW (k : Fin n) (f : V K n) (u : Fin n → ℕ) :
    rho m s R k f (u + Pi.single k 1) =
      if Dm m s R (u + Pi.single k 1) then wt s k u * f u else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 =>
    rw [(rho m s R k).map_add f1 f2, Finsupp.add_apply, h1, h2, Finsupp.add_apply]
    split_ifs <;> ring
  | single a b =>
    rw [rho_single]
    by_cases hau : a = u
    · subst hau
      split_ifs <;> simp [mul_comm]
    · have hne : a + Pi.single k 1 ≠ u + Pi.single k 1 := fun h => hau (add_right_cancel h)
      split_ifs <;> simp [hne, hau]

def canon (v : Fin n → ℕ) : List (Fin n) := (List.ofFn fun k => List.replicate (v k) k).flatten

lemma cnt_canon (v : Fin n → ℕ) : cnt (canon v) = v := by
  funext j
  simp only [cnt, canon, List.count_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.count_replicate]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma perm_canon (w : List (Fin n)) : w.Perm (canon (cnt w)) := by
  rw [List.perm_iff_count]
  intro a
  have := congrFun (cnt_canon (cnt w)) a
  simp only [cnt] at this ⊢
  exact this.symm

lemma sum_cnt (w : List (Fin n)) : ∑ k, cnt w k = w.length := by
  induction w with
  | nil => simp [cnt_nil]
  | cons i w ih =>
    rw [cnt_cons]
    simp [Finset.sum_add_distrib, ih]

end Rep

lemma lift_eval_gen {A : Type*} [Ring A] [Algebra K A] (gg : Fin n → A) (w : List (Fin n)) :
    FreeAlgebra.lift K gg (eval (FreeAlgebra.ι K) w) = eval gg w := by
  unfold eval; rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

section Main
variable (m : Exp n) (s : Fin n → Fin n → Kˣ) (R : List (Bin K n)) (pairs : Finset (Finset (Fin n)))


lemma mem_socle (a : SparseQ m s R pairs) :
    a ∈ sparseSocle m s R pairs ↔ ∀ i, (sparseGen m s R pairs) i * a = 0 := by
  simp [sparseSocle, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]

def box : Finset (Fin n → ℕ) := Fintype.piFinset (fun k => Finset.range (m k + 1))

lemma mem_box (v : Fin n → ℕ) : v ∈ box m ↔ ∀ k, v k ≤ m k := by
  simp [box, Fintype.mem_piFinset]

lemma Dm_iff (hf : ∀ r ∈ R, fits s r) (u : Fin n → ℕ) : Dm m s R u ↔ ∀ k, u k ≤ m k := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun r hr hnf => absurd (hf r hr) hnf⟩

lemma word_mem (hc : covered pairs) (w : List (Fin n)) :
    eval (sparseGen m s R pairs) w ∈ Submodule.span K ((fun v => eval (sparseGen m s R pairs) (canon v)) '' (box m : Set (Fin n → ℕ))) := by
  by_cases hD : Dm m s R (cnt w)
  · have hp := perm_Q m s R pairs hc (perm_canon w)
    have hmem : (coeff s w : K) • eval (sparseGen m s R pairs) (canon (cnt w)) ∈
        Submodule.span K ((fun v => eval (sparseGen m s R pairs) (canon v)) '' (box m : Set (Fin n → ℕ))) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨cnt w, (mem_box m _).mpr hD.1, rfl⟩)
    have : eval (sparseGen m s R pairs) w = ((coeff s (canon (cnt w)) : K)⁻¹) • ((coeff s w : K) • eval (sparseGen m s R pairs) (canon (cnt w))) := by
      rw [← hp, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hmem
  · rw [Z m s R pairs hc w hD]
    exact Submodule.zero_mem _

lemma span_all (hc : covered pairs) (a : SparseQ m s R pairs) :
    a ∈ Submodule.span K ((fun v => eval (sparseGen m s R pairs) (canon v)) '' (box m : Set (Fin n → ℕ))) := by
  set M := Submodule.span K ((fun v => eval (sparseGen m s R pairs) (canon v)) '' (box m : Set (Fin n → ℕ)))
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K _ a
  suffices H : ∀ y ∈ M, RingQuot.mkAlgHom K (SparseRel m s R pairs) x * y ∈ M by
    have := H 1 (by rw [← eval_nil (sparseGen m s R pairs)]; exact word_mem m s R pairs hc [])
    rwa [mul_one] at this
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    intro y hy
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact M.smul_mem r hy
  | grade1 i =>
    intro y hy
    change (sparseGen m s R pairs) i * y ∈ M
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, _, rfl⟩ := hx
      rw [← eval_cons]
      exact word_mem m s R pairs hc _
    | zero => rw [mul_zero]; exact M.zero_mem
    | add x y _ _ h1 h2 => rw [mul_add]; exact M.add_mem h1 h2
    | smul r x _ h => rw [mul_smul_comm]; exact M.smul_mem r h
  | mul a b ha hb =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hy)
  | add a b ha hb =>
    intro y hy
    rw [map_add, add_mul]
    exact M.add_mem (ha _ hy) (hb _ hy)

lemma g_mul_canon (k : Fin n) (u : Fin n → ℕ) :
    (sparseGen m s R pairs) k * eval (sparseGen m s R pairs) (canon u) = eval (sparseGen m s R pairs) (k :: canon u) := (eval_cons _ _ _).symm

lemma cnt_k_canon (k : Fin n) (u : Fin n → ℕ) : cnt (k :: canon u) = u + Pi.single k 1 := by
  rw [cnt_cons, cnt_canon]

lemma psi_canon (u : Fin n → ℕ) (hu : Dm m s R u) :
    Phi m s R pairs (eval (sparseGen m s R pairs) (canon u)) (Finsupp.single 0 1) =
      (coeff s (canon u) : K) • Finsupp.single u (1 : K) := by
  classical
  rw [psi_eval, cnt_canon, if_pos hu]

lemma psi_sum (hf : ∀ r ∈ R, fits s r) (c : ↥(box m : Set (Fin n → ℕ)) → K)
    (v : Fin n → ℕ) (hv : v ∈ box m) :
    Phi m s R pairs (∑ i, c i • eval (sparseGen m s R pairs) (canon (i : Fin n → ℕ))) (Finsupp.single 0 1) v =
      c ⟨v, hv⟩ * coeff s (canon v) := by
  classical
  rw [map_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ⟨v, hv⟩]
  · rw [map_smul, LinearMap.smul_apply, psi_canon m s R pairs v
      ((Dm_iff m s R hf v).mpr ((mem_box m v).mp hv))]
    simp
  · intro b _ hb
    rw [map_smul, LinearMap.smul_apply, psi_canon m s R pairs b
      ((Dm_iff m s R hf b).mpr ((mem_box m b).mp b.2))]
    have : (b : Fin n → ℕ) ≠ v := fun h => hb (Subtype.ext h)
    simp [this]
  · simp

theorem backward (hc : covered pairs) (hf : ∀ r ∈ R, fits s r) :
    nilpotentWords m s R pairs ∧ Module.finrank K (sparseSocle m s R pairs) = 1 := by
  classical
  constructor
  · refine ⟨∑ k, m k + 1, fun w hw => Z m s R pairs hc w ?_⟩
    intro hD
    have h1 := sum_cnt w
    have h2 : ∑ k, cnt w k ≤ ∑ k, m k := Finset.sum_le_sum (fun k _ => hD.1 k)
    omega
  · have hDm : Dm m s R m := (Dm_iff m s R hf m).mpr (fun k => le_rfl)
    have hT : eval (sparseGen m s R pairs) (canon m) ≠ 0 := by
      intro h
      have := psi_canon m s R pairs m hDm
      rw [h, map_zero, LinearMap.zero_apply] at this
      have h2 := congrArg (fun f => f m) this
      simp at h2
      exact Units.ne_zero _ h2.symm
    have hS : sparseSocle m s R pairs = K ∙ eval (sparseGen m s R pairs) (canon m) := by
      apply le_antisymm
      · intro a ha
        rw [mem_socle] at ha
        obtain ⟨c, rfl⟩ := (Fintype.mem_span_image_iff_exists_fun K).mp
          (span_all m s R pairs hc a)
        have hz : ∀ v : ↥(box m : Set (Fin n → ℕ)), (v : Fin n → ℕ) ≠ m → c v = 0 := by
          intro v hv
          have hvb : ∀ k, (v : Fin n → ℕ) k ≤ m k := (mem_box m _).mp v.2
          obtain ⟨k, hk⟩ : ∃ k, (v : Fin n → ℕ) k < m k := by
            by_contra h
            push Not at h
            exact hv (funext fun k => le_antisymm (hvb k) (h k))
          have h0 := congrArg (fun a => Phi m s R pairs a (Finsupp.single 0 1)
            ((v : Fin n → ℕ) + Pi.single k 1)) (ha k)
          simp only [map_mul, Module.End.mul_apply, Phi_gen, map_zero, LinearMap.zero_apply,
            Finsupp.coe_zero, Pi.zero_apply] at h0
          rw [PW, if_pos] at h0
          · rw [psi_sum m s R pairs hf c v v.2] at h0
            have := mul_eq_zero.mp h0
            rcases this with h3 | h3
            · exact absurd h3 (wt_ne_zero s k v)
            · rcases mul_eq_zero.mp h3 with h4 | h4
              · simpa using h4
              · exact absurd h4 (Units.ne_zero _)
          · rw [Dm_iff m s R hf]
            intro j
            by_cases hj : j = k
            · subst hj; simp; omega
            · simp [hj, hvb j]
        have hmb : m ∈ box m := (mem_box m m).mpr (fun k => le_rfl)
        rw [Finset.sum_eq_single ⟨m, hmb⟩]
        · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · intro b _ hb
          rw [hz b (fun h => hb (Subtype.ext h)), zero_smul]
        · simp
      · rw [Submodule.span_singleton_le_iff_mem, mem_socle]
        intro i
        rw [g_mul_canon]
        apply Z m s R pairs hc
        rw [cnt_k_canon]
        intro hD
        have := hD.1 i
        simp at this
    rw [hS]
    exact finrank_span_singleton hT

lemma exists_outside (r : Bin K n) (h3 : 3 ≤ r.src.length) (F : Finset (Fin n)) (hF : F.card ≤ 2) :
    ∃ l ∈ r.src, l ∉ F := by
  classical
  by_contra h
  push Not at h
  have hsub : r.src.toFinset ⊆ F := fun x hx => h x (List.mem_toFinset.mp hx)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup r.nodup] at this
  omega

lemma lift_zero {A : Type*} [Ring A] [Algebra K A] (gg : Fin n → A)
    (hrel : ∀ ⦃x y⦄, SparseRel m s R pairs x y → FreeAlgebra.lift K gg x = FreeAlgebra.lift K gg y)
    (w : List (Fin n)) (h : eval (sparseGen m s R pairs) w = 0) : eval gg w = 0 := by
  have := congrArg (RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K gg, hrel⟩) h
  rw [← mk_eval, RingQuot.liftAlgHom_mkAlgHom_apply, map_zero] at this
  rw [← this]
  unfold eval; rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

lemma eval_flatten_rep {A : Type*} [Ring A] (gg : Fin n → A) (l : List (Fin n)) (c : ℕ) :
    eval gg (List.replicate c l).flatten = (eval gg l) ^ c := by
  induction c with
  | zero => simp [eval]
  | succ c ih => rw [List.replicate_succ, List.flatten_cons, eval_append, ih, pow_succ']

theorem fwd_covered (hm : ∀ i, 1 ≤ m i) (hR3 : ∀ r ∈ R, 3 ≤ r.src.length)
    (hnil : nilpotentWords m s R pairs) : covered pairs := by
  classical
  intro i j hij
  by_contra hp
  let Mx : Fin n → Matrix (Fin 2) (Fin 2) K := fun k =>
    if k = i then !![0, 1; 0, 0] else if k = j then !![0, 0; 1, 0] else 0
  have hMi : Mx i = !![0, 1; 0, 0] := by simp [Mx]
  have hMj : Mx j = !![0, 0; 1, 0] := by simp [Mx, Ne.symm hij]
  have hMo : ∀ k, k ≠ i → k ≠ j → Mx k = 0 := by intro k h1 h2; simp [Mx, h1, h2]
  have hsq : ∀ k, Mx k ^ 2 = 0 := by
    intro k
    by_cases h1 : k = i
    · subst h1; rw [hMi, sq, Matrix.mul_fin_two]; ext a b; fin_cases a <;> fin_cases b <;> simp
    by_cases h2 : k = j
    · subst h2; rw [hMj, sq, Matrix.mul_fin_two]; ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hMo k h1 h2]; simp
  have hrel : ∀ ⦃x y⦄, SparseRel m s R pairs x y →
      FreeAlgebra.lift K Mx x = FreeAlgebra.lift K Mx y := by
    intro x y h
    cases h with
    | power k =>
      rw [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
      exact pow_eq_zero_of_le (by have := hm k; omega) (hsq k)
    | swap a b ne edge =>
      simp only [map_smul, map_mul, FreeAlgebra.lift_ι_apply]
      have : Mx a = 0 ∨ Mx b = 0 := by
        by_cases ha1 : a = i
        · by_cases hb : b = j
          · subst ha1; subst hb; exact absurd edge hp
          · by_cases hb' : b = i
            · exact absurd (ha1.trans hb'.symm) ne
            · exact Or.inr (hMo b hb' hb)
        · by_cases ha2 : a = j
          · by_cases hb : b = i
            · subst ha2; subst hb; rw [Finset.pair_comm] at edge; exact absurd edge hp
            · by_cases hb' : b = j
              · exact absurd (ha2.trans hb'.symm) ne
              · exact Or.inr (hMo b hb hb')
          · exact Or.inl (hMo a ha1 ha2)
      rcases this with h0 | h0 <;> simp [h0]
    | extra r hr =>
      rw [map_smul, lift_eval_gen, lift_eval_gen]
      obtain ⟨c, hc, hcF⟩ := exists_outside r (hR3 r hr) {i, j} (Finset.card_le_two)
      have hc0 : Mx c = 0 := hMo c (fun h => hcF (by simp [h])) (fun h => hcF (by simp [h]))
      have z1 : eval Mx r.src = 0 := by
        unfold eval; apply List.prod_eq_zero; exact List.mem_map.mpr ⟨c, hc, hc0⟩
      have z2 : eval Mx r.dst = 0 := by
        unfold eval; apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨c, r.perm.subset hc, hc0⟩
      rw [z1, z2, smul_zero]
  obtain ⟨L, hL⟩ := hnil
  have hw := hL (List.replicate (L + 1) [i, j]).flatten (by simp; omega)
  have := lift_zero m s R pairs Mx hrel _ hw
  rw [eval_flatten_rep] at this
  have hE : eval Mx [i, j] = !![1, 0; 0, 0] := by
    simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hMi, hMj,
      Matrix.mul_fin_two]
    simp
  have hidem : IsIdempotentElem (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) := by
    unfold IsIdempotentElem; rw [Matrix.mul_fin_two]; simp
  rw [hE, hidem.pow_succ_eq] at this
  have h00 := congrFun (congrFun this 0) 0
  simp at h00

lemma exists_max (hR3 : ∀ r ∈ R, 3 ≤ r.src.length) (j : Fin n) :
    ∃ u : Fin n → ℕ, Dm m s R u ∧ m j ≤ u j ∧ ∀ k, ¬ Dm m s R (u + Pi.single k 1) := by
  classical
  let S := (box m).filter (fun u => Dm m s R u ∧ m j ≤ u j)
  have hne : S.Nonempty := by
    refine ⟨Pi.single j (m j), ?_⟩
    simp only [S, Finset.mem_filter, mem_box]
    have hle : ∀ k, (Pi.single j (m j) : Fin n → ℕ) k ≤ m k := by
      intro k; by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    refine ⟨hle, ⟨hle, fun r hr _ hall => ?_⟩, by simp⟩
    obtain ⟨l, hl, hlF⟩ := exists_outside r (hR3 r hr) {j} (by simp)
    have := hall l hl
    have hlj : l ≠ j := by simpa using hlF
    simp [hlj] at this
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S (fun u => ∑ k, u k) hne
  simp only [S, Finset.mem_filter] at hu
  refine ⟨u, hu.2.1, hu.2.2, fun k hk => ?_⟩
  have hin : u + Pi.single k 1 ∈ S := by
    simp only [S, Finset.mem_filter, mem_box]
    refine ⟨hk.1, hk, ?_⟩
    simp only [Pi.add_apply]; have := hu.2.2; omega
  have := hmax _ hin
  simp only [Pi.add_apply, Finset.sum_add_distrib] at this
  simp at this

theorem fwd_fits (hc : covered pairs) (hR3 : ∀ r ∈ R, 3 ≤ r.src.length) (hm : ∀ i, 1 ≤ m i)
    (hfin : Module.finrank K (sparseSocle m s R pairs) = 1) : ∀ r ∈ R, fits s r := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, hr0, hf0⟩ := hcon
  choose u hDu hmu hmaxu using exists_max m s R hR3
  have hsoc : ∀ j, eval (sparseGen m s R pairs) (canon (u j)) ∈ sparseSocle m s R pairs := by
    intro j
    rw [mem_socle]
    intro k
    rw [g_mul_canon]
    apply Z m s R pairs hc
    rw [cnt_k_canon]
    exact hmaxu j k
  have : Module.Free K ↥(sparseSocle m s R pairs) := Module.Free.of_divisionRing K ↥(sparseSocle m s R pairs)
  obtain ⟨v, _, hv⟩ := (finrank_eq_one_iff' (K := K) (V := ↥(sparseSocle m s R pairs))).mp hfin
  have hc' : ∀ j, ∃ c : K, c • (v : SparseQ m s R pairs) = eval (sparseGen m s R pairs) (canon (u j)) := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨_, hsoc j⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose c hcv using hc'
  set ψv := Phi m s R pairs (v : SparseQ m s R pairs) (Finsupp.single 0 1)
  have key : ∀ j x, (coeff s (canon (u j)) : K) * (Finsupp.single (u j) (1 : K)) x = c j * ψv x := by
    intro j x
    have := congrArg (fun a => Phi m s R pairs a (Finsupp.single 0 1) x) (hcv j)
    simp only [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at this
    rw [psi_canon m s R pairs (u j) (hDu j), Finsupp.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hψ : ∀ j, ψv (u j) ≠ 0 := by
    intro j h
    have := key j (u j)
    rw [h, mul_zero, Finsupp.single_eq_same, mul_one] at this
    exact Units.ne_zero _ this
  have hcj : ∀ j, c j ≠ 0 := by
    intro j h
    have := key j (u j)
    rw [h, zero_mul, Finsupp.single_eq_same, mul_one] at this
    exact Units.ne_zero _ this
  obtain ⟨j0, hj0⟩ := exists_outside r0 (hR3 r0 hr0) ∅ (by simp)
  have heq : ∀ j, u j = u j0 := by
    intro j
    by_contra hne
    have := key j0 (u j)
    have h2 : (Finsupp.single (u j0) (1:K)) (u j) = 0 := by
      rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
    rw [h2, mul_zero] at this
    exact (mul_ne_zero (hcj j0) (hψ j)) this.symm
  apply (hDu j0).2 r0 hr0 hf0
  intro l _
  rw [← heq l]
  exact (hm l).trans (hmu l)

end Main

end OMA.S_mo_258512.Pf

theorem OMA.solution : type_of% @OMA.S_mo_258512.main := by
  intro K _ n m s R pairs hm hR3
  constructor
  · rintro ⟨hnil, hfin⟩
    have hc := OMA.S_mo_258512.Pf.fwd_covered m s R pairs hm hR3 hnil
    exact ⟨hc, OMA.S_mo_258512.Pf.fwd_fits m s R pairs hc hR3 hm hfin⟩
  · rintro ⟨hc, hf⟩
    exact OMA.S_mo_258512.Pf.backward m s R pairs hc hf
