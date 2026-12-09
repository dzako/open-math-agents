import OMAStatements.S_mo_263964
import Mathlib

namespace MO263964

open OMA.S_mo_263964

noncomputable def S : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

theorem S_apply (f : ℕ → ℂ) (n : ℕ) : S f n = f (n + 1) := rfl

theorem hmul_add_left (f g h : ℕ → ℂ) : hmul (f + g) h = hmul f h + hmul g h := by
  funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)

theorem hmul_add_right (f g h : ℕ → ℂ) : hmul f (g + h) = hmul f g + hmul f h := by
  funext n; simp only [hmul, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)

theorem hmul_smul_left (c : ℂ) (f h : ℕ → ℂ) : hmul (c • f) h = c • hmul f h := by
  funext n; simp [hmul, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i _; ring

theorem hmul_smul_right (c : ℂ) (f h : ℕ → ℂ) : hmul f (c • h) = c • hmul f h := by
  funext n; simp [hmul, Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro i _; ring

theorem hmul_zero_left (h : ℕ → ℂ) : hmul 0 h = 0 := by
  funext n; simp [hmul]

theorem hmul_zero_right (h : ℕ → ℂ) : hmul h 0 = 0 := by
  funext n; simp [hmul]

theorem hmul_apply_zero (f g : ℕ → ℂ) : hmul f g 0 = f 0 * g 0 := by
  simp [hmul]

/-- the shift is a derivation of the Hurwitz product -/
theorem S_hmul (f g : ℕ → ℂ) : S (hmul f g) = hmul (S f) g + hmul f (S g) := by
  funext n
  simp only [S_apply, hmul, Pi.add_apply]
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun i => ((n.choose (i + 1) : ℕ) : ℂ) * f (i + 1) * g (n + 1 - (i + 1)))]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (fun i => ((n.choose i : ℕ) : ℂ) * f i * g (n - i + 1))]
  have h1 : ∀ i ∈ Finset.range (n + 1),
      ((n.choose i : ℕ) : ℂ) * f (i + 1) * g (n + 1 - (i + 1)) = (n.choose i : ℂ) * f (i + 1) * g (n - i) := by
    intro i _; rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : ∀ i ∈ Finset.range n,
      ((n.choose (i + 1) : ℕ) : ℂ) * f (i + 1) * g (n + 1 - (i + 1)) = (n.choose (i + 1) : ℂ) * f (i + 1) * g (n - (i + 1) + 1) := by
    intro i hi
    have : n + 1 - (i + 1) = n - (i + 1) + 1 := by
      have := Finset.mem_range.mp hi; omega
    rw [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp
  ring


theorem hmul_sub_left (f g h : ℕ → ℂ) : hmul (f - g) h = hmul f h - hmul g h := by
  funext n; simp only [hmul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem hmul_sub_right (f g h : ℕ → ℂ) : hmul f (g - h) = hmul f g - hmul f h := by
  funext n; simp only [hmul, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem S_pow_apply (k : ℕ) (x : ℕ → ℂ) (n : ℕ) : (S ^ k) x n = x (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, S_apply, ih]
    congr 1; omega

noncomputable def T (l : ℂ) : Module.End ℂ (ℕ → ℂ) := S - l • 1

theorem T_apply (l : ℂ) (g : ℕ → ℂ) : T l g = S g - l • g := by
  simp [T]

theorem T_hmul (l m : ℂ) (g h : ℕ → ℂ) :
    T (l + m) (hmul g h) = hmul (T l g) h + hmul g (T m h) := by
  rw [T_apply, T_apply, T_apply, S_hmul, hmul_sub_left, hmul_sub_right, hmul_smul_left,
    hmul_smul_right, add_smul]
  abel

theorem T_pow_hmul (l m : ℂ) : ∀ N a b (g h : ℕ → ℂ), a + b = N →
    (T l ^ a) g = 0 → (T m ^ b) h = 0 → (T (l + m) ^ (a + b)) (hmul g h) = 0 := by
  intro N
  induction N with
  | zero =>
    intro a b g h hab hg _
    have ha : a = 0 := by omega
    subst ha
    simp at hg
    subst hg
    simp [hmul_zero_left]
  | succ N ih =>
    intro a b g h hab hg hh
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp at hg
      subst hg
      simp [hmul_zero_left]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp at hh
      subst hh
      simp [hmul_zero_right]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [show a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 by omega, pow_succ, Module.End.mul_apply,
      T_hmul, map_add]
    have h1 : (T (l + m) ^ (a' + (b' + 1))) (hmul (T l g) h) = 0 := by
      apply ih a' (b' + 1) _ _ (by omega) _ hh
      rw [← Module.End.mul_apply, ← pow_succ]; exact hg
    have h2 : (T (l + m) ^ (a' + (b' + 1))) (hmul g (T m h)) = 0 := by
      rw [show a' + (b' + 1) = (a' + 1) + b' by omega]
      apply ih (a' + 1) b' _ _ (by omega) hg
      rw [← Module.End.mul_apply, ← pow_succ]; exact hh
    rw [h1, h2, add_zero]

noncomputable abbrev G (l : ℂ) : Submodule ℂ (ℕ → ℂ) := S.maxGenEigenspace l

theorem mem_G (l : ℂ) (x : ℕ → ℂ) : x ∈ G l ↔ ∃ k : ℕ, (T l ^ k) x = 0 := by
  simp [G, T, Module.End.mem_maxGenEigenspace]

theorem hmul_mem_G {l m : ℂ} {g h : ℕ → ℂ} (hg : g ∈ G l) (hh : h ∈ G m) :
    hmul g h ∈ G (l + m) := by
  rw [mem_G] at *
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  exact ⟨a + b, T_pow_hmul l m (a + b) a b g h rfl ha hb⟩


noncomputable abbrev W : Submodule ℂ (ℕ → ℂ) := ⨆ l, G l

theorem linrec_mem_W (f : ℕ → ℂ) (hf : LinRec f) : f ∈ W := by
  obtain ⟨r, c, hrc⟩ := hf
  let E : LinearRecurrence ℂ := ⟨r, c⟩
  have hfE : f ∈ E.solSpace := (E.is_sol_iff_mem_solSpace f).mp hrc
  have hS : ∀ x ∈ E.solSpace, S x ∈ E.solSpace := by
    intro x hx
    rw [← E.is_sol_iff_mem_solSpace] at hx ⊢
    intro n
    have := hx (n + 1)
    simp only [S_apply]
    rw [show n + E.order + 1 = n + 1 + E.order by omega, this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show n + 1 + (i : ℕ) = n + i + 1 by omega]
  have : FiniteDimensional ℂ E.solSpace := LinearEquiv.finiteDimensional E.toInit.symm
  have htop := Module.End.iSup_maxGenEigenspace_eq_top (S.restrict hS)
  have hmem : (⟨f, hfE⟩ : E.solSpace) ∈ ⨆ μ, Module.End.maxGenEigenspace (S.restrict hS) μ := by
    rw [htop]; exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem (f := E.solSpace.subtype) hmem
  rw [Submodule.map_iSup] at hmap
  have hle : (⨆ μ, Submodule.map E.solSpace.subtype
      (Module.End.maxGenEigenspace (S.restrict hS) μ)) ≤ W := by
    refine iSup_mono (fun μ => ?_)
    rw [Module.End.maxGenEigenspace, Module.End.genEigenspace_restrict]
    exact Submodule.map_comap_le _ _
  exact hle hmap


theorem exists_D : ∃ D : (ℕ → ℂ) →ₗ[ℂ] ℂ, ∀ l x, x ∈ G l → D x = l * x 0 := by
  have indep : iSupIndep G := Module.End.independent_maxGenEigenspace S
  let L : (Π₀ l, G l) →ₗ[ℂ] (ℕ → ℂ) := DFinsupp.lsum ℕ (fun l => (G l).subtype)
  have inj : Function.Injective L := indep.dfinsupp_lsum_injective
  let Φ : (Π₀ l, G l) →ₗ[ℂ] ℂ :=
    DFinsupp.lsum ℕ (fun l => l • ((LinearMap.proj 0 : (ℕ → ℂ) →ₗ[ℂ] ℂ).comp (G l).subtype))
  let e := LinearEquiv.ofInjective L inj
  obtain ⟨D, hD⟩ := LinearMap.exists_extend (Φ.comp e.symm.toLinearMap)
  refine ⟨D, fun l x hx => ?_⟩
  have hxL : L (DFinsupp.single l ⟨x, hx⟩) = x := by
    simp [L]
  have h1 : D x = (Φ.comp e.symm.toLinearMap) (e (DFinsupp.single l ⟨x, hx⟩)) := by
    rw [← hD]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    congr 1
    rw [LinearEquiv.ofInjective_apply, hxL]
  rw [h1]
  simp [Φ]

theorem hmul_mem_W {g h : ℕ → ℂ} (hg : g ∈ W) (hh : h ∈ W) : hmul g h ∈ W := by
  refine Submodule.iSup_induction G (motive := fun g => ∀ h, h ∈ W → hmul g h ∈ W) hg ?_ ?_ ?_ h hh
  · intro l g hgl h hh
    refine Submodule.iSup_induction G (motive := fun h => hmul g h ∈ W) hh ?_ ?_ ?_
    · intro m h hhm; exact Submodule.mem_iSup_of_mem (l + m) (hmul_mem_G hgl hhm)
    · rw [hmul_zero_right]; exact Submodule.zero_mem _
    · intro a b ha hb; rw [hmul_add_right]; exact Submodule.add_mem _ ha hb
  · intro h _; rw [hmul_zero_left]; exact Submodule.zero_mem _
  · intro a b ha hb h hh; rw [hmul_add_left]; exact Submodule.add_mem _ (ha h hh) (hb h hh)

theorem D_hmul (D : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hD : ∀ l x, x ∈ G l → D x = l * x 0)
    {g h : ℕ → ℂ} (hg : g ∈ W) (hh : h ∈ W) :
    D (hmul g h) = D g * h 0 + g 0 * D h := by
  refine Submodule.iSup_induction G
    (motive := fun g => ∀ h, h ∈ W → D (hmul g h) = D g * h 0 + g 0 * D h) hg ?_ ?_ ?_ h hh
  · intro l g hgl h hh
    refine Submodule.iSup_induction G
      (motive := fun h => D (hmul g h) = D g * h 0 + g 0 * D h) hh ?_ ?_ ?_
    · intro m h hhm
      rw [hD _ _ (hmul_mem_G hgl hhm), hD _ _ hgl, hD _ _ hhm, hmul_apply_zero]; ring
    · simp [hmul_zero_right]
    · intro a b ha hb; rw [hmul_add_right, map_add, ha, hb, map_add]; simp; ring
  · intro h _; simp [hmul_zero_left]
  · intro a b ha hb h hh
    rw [hmul_add_left, map_add, ha h hh, hb h hh, map_add]; simp; ring

theorem npow0_le : npow ℂ 0 ≤ W := by
  show Submodule.span ℂ {f | LinRec f} ≤ W
  rw [Submodule.span_le]
  intro f hf
  exact linrec_mem_W f hf

theorem npow1_le (x : ℕ → ℂ) (hx : x ∈ npow ℂ 1) : x ∈ W ∧ x 0 = 0 := by
  let W0 : Submodule ℂ (ℕ → ℂ) := W ⊓ LinearMap.ker (LinearMap.proj 0 : (ℕ → ℂ) →ₗ[ℂ] ℂ)
  have : npow ℂ 1 ≤ W0 := by
    show Submodule.span ℂ {x | ∃ g h, LinRec g ∧ g 0 = 0 ∧ h ∈ npow ℂ 0 ∧ x = hmul g h} ≤ W0
    rw [Submodule.span_le]
    rintro x ⟨g, h, hg, hg0, hh, rfl⟩
    refine ⟨hmul_mem_W (linrec_mem_W g hg) (npow0_le hh), ?_⟩
    simp [hmul_apply_zero, hg0]
  have := this hx
  exact ⟨this.1, by simpa using this.2⟩

theorem npow2_le (D : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hD : ∀ l x, x ∈ G l → D x = l * x 0) :
    npow ℂ 2 ≤ LinearMap.ker D := by
  show Submodule.span ℂ {x | ∃ g h, LinRec g ∧ g 0 = 0 ∧ h ∈ npow ℂ 1 ∧ x = hmul g h} ≤ _
  rw [Submodule.span_le]
  rintro x ⟨g, h, hg, hg0, hh, rfl⟩
  obtain ⟨hW, h0⟩ := npow1_le h hh
  show D (hmul g h) = 0
  rw [D_hmul D hD (linrec_mem_W g hg) hW, h0, hg0]; ring

theorem vanish_mem_mpow : ∀ (i : ℕ) (f : ℕ → ℂ), (∀ n < i, f n = 0) → f ∈ mpow ℂ i := by
  intro i
  induction i with
  | zero => intro f _; exact Submodule.mem_top
  | succ i ih =>
    intro f hf
    let e1 : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    let h : ℕ → ℂ := fun n => f (n + 1) / ((n : ℂ) + 1)
    have hh : h ∈ mpow ℂ i := ih h (fun n hn => by simp [h, hf (n + 1) (by omega)])
    have hfe : f = hmul e1 h := by
      funext n
      rcases n with _ | m
      · simp [hmul, e1, hf 0 (by omega)]
      · simp only [hmul]
        rw [Finset.sum_eq_single 1]
        · simp only [e1, if_pos rfl, Nat.choose_one_right, mul_one, h]
          rw [show m + 1 - 1 + 1 = m + 1 by omega]
          push_cast
          field_simp
        · intro b _ hb; simp [e1, hb]
        · intro hb; simp at hb
    have hmem : f ∈ Submodule.span ℂ {x | ∃ g h : ℕ → ℂ, g 0 = 0 ∧ h ∈ mpow ℂ i ∧ x = hmul g h} :=
      Submodule.subset_span ⟨e1, h, by simp [e1], hh, hfe⟩
    exact hmem

end MO263964

open MO263964 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263964.main) := by
  intro hmain
  obtain ⟨i, hi⟩ := (hmain ℂ).2 2
  let f : ℕ → ℂ := fun n => if i ≤ n then 1 else 0
  have hlin : OMA.S_mo_263964.LinRec f := by
    refine ⟨i + 1, fun j => if (j : ℕ) = i then 1 else 0, fun n => ?_⟩
    rw [Fin.sum_univ_castSucc]
    have h0 : ∀ j : Fin i, (if ((Fin.castSucc j : Fin (i + 1)) : ℕ) = i then (1 : ℂ) else 0) *
        f (n + ((Fin.castSucc j : Fin (i + 1)) : ℕ)) = 0 := by
      intro j
      have : ((Fin.castSucc j : Fin (i + 1)) : ℕ) ≠ i := by
        rw [Fin.val_castSucc]; exact Nat.ne_of_lt j.isLt
      rw [if_neg this, zero_mul]
    rw [Finset.sum_eq_zero (fun j _ => h0 j)]
    simp only [Fin.val_last, f]
    rw [if_pos (show i ≤ n + (i + 1) by omega), if_pos trivial, if_pos (show i ≤ n + i by omega)]; ring
  have hm : f ∈ OMA.S_mo_263964.mpow ℂ i := vanish_mem_mpow i f (fun n hn => by simp [f]; omega)
  have hn2 := hi f hlin hm
  obtain ⟨D, hD⟩ := exists_D
  have hDf : D f = 0 := npow2_le D hD hn2
  let u : ℕ → ℂ := fun _ => 1
  let t : ℕ → ℂ := fun n => if n < i then 1 else 0
  have hu : u ∈ G 1 := by
    rw [mem_G]; refine ⟨1, ?_⟩
    funext n; simp [T, S_apply, u]
  have ht : t ∈ G 0 := by
    rw [mem_G]; refine ⟨i, ?_⟩
    funext n; simp [T, S_pow_apply, t]
  have hft : f = u - t := by
    funext n; simp only [f, u, t, Pi.sub_apply]
    by_cases h : i ≤ n
    · simp [h, show ¬ n < i by omega]
    · simp [h, show n < i by omega]
  rw [hft, map_sub, hD 1 u hu, hD 0 t ht] at hDf
  simp [u] at hDf
