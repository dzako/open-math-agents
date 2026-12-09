import OMAStatements.S_mo_48750

namespace OMA.M48

open scoped BigOperators

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Fintype F] [Finite E]

noncomputable abbrev Fr : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E

theorem exists_pow (h6 : Module.finrank F E = 6) (ρ : E →ₐ[F] E) : ∃ k : ℕ, Fr F E ^ k = ρ := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow F E).2 ρ
  exact ⟨n.1, hn⟩

theorem pow_eq_iff (h6 : Module.finrank F E = 6) (a b : ℕ) : Fr F E ^ a = Fr F E ^ b ↔ a % 6 = b % 6 := by
  have ho : orderOf (Fr F E) = 6 := by rw [FiniteField.orderOf_frobeniusAlgHom, h6]
  have ea : Fr F E ^ a = Fr F E ^ (a % 6) := by rw [← ho, pow_mod_orderOf]
  have eb : Fr F E ^ b = Fr F E ^ (b % 6) := by rw [← ho, pow_mod_orderOf]
  rw [ea, eb]
  constructor
  · intro e
    have hinj := (FiniteField.bijective_frobeniusAlgHom_pow F E).1
    have h1 : (a % 6) < Module.finrank F E := by rw [h6]; exact Nat.mod_lt _ (by norm_num)
    have h2 : (b % 6) < Module.finrank F E := by rw [h6]; exact Nat.mod_lt _ (by norm_num)
    have := @hinj ⟨a % 6, h1⟩ ⟨b % 6, h2⟩ e
    simpa using congrArg Fin.val this
  · intro e; rw [e]

theorem pow_ne (h6 : Module.finrank F E = 6) (a b : ℕ) (h : a % 6 ≠ b % 6) : Fr F E ^ a ≠ Fr F E ^ b :=
  fun e => h ((pow_eq_iff F E h6 a b).mp e)

theorem comm (h6 : Module.finrank F E = 6) (ρ σ : E →ₐ[F] E) : ρ * σ = σ * ρ := by
  obtain ⟨a, rfl⟩ := exists_pow F E h6 ρ
  obtain ⟨b, rfl⟩ := exists_pow F E h6 σ
  rw [← pow_add, ← pow_add, add_comm]

def S : Submodule ℚ ((E →ₐ[F] E) → ℚ) where
  carrier := {x | ∀ σ, x (Fr F E ^ 3 * σ) = - x σ ∧ x σ + x (Fr F E ^ 2 * σ) + x (Fr F E ^ 4 * σ) = 0}
  add_mem' := by
    intro a b ha hb σ
    obtain ⟨h1, h2⟩ := ha σ
    obtain ⟨h3, h4⟩ := hb σ
    simp only [Pi.add_apply]
    constructor <;> linarith
  zero_mem' := by intro σ; simp
  smul_mem' := by
    intro c a ha σ
    obtain ⟨h1, h2⟩ := ha σ
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [h1]; ring
    · linear_combination c * h2

def wv (k : ℕ) : ℚ :=
  if k % 6 = 0 then 1 else if k % 6 = 1 then 3 else if k % 6 = 2 then 2
  else if k % 6 = 3 then -1 else if k % 6 = 4 then -3 else -2

theorem wv_mod (k : ℕ) : wv (k % 6) = wv k := by simp [wv]

theorem wv3 (k : ℕ) : wv (3 + k) = - wv k := by
  have h := Nat.mod_lt k (show 0 < 6 by norm_num)
  have e : (3 + k) % 6 = (3 + k % 6) % 6 := by omega
  rw [← wv_mod (3 + k), e, ← wv_mod k]
  interval_cases (k % 6) <;> norm_num [wv]

theorem wv24 (k : ℕ) : wv k + wv (2 + k) + wv (4 + k) = 0 := by
  have h := Nat.mod_lt k (show 0 < 6 by norm_num)
  have e2 : (2 + k) % 6 = (2 + k % 6) % 6 := by omega
  have e4 : (4 + k) % 6 = (4 + k % 6) % 6 := by omega
  rw [← wv_mod (2 + k), e2, ← wv_mod (4 + k), e4, ← wv_mod k]
  interval_cases (k % 6) <;> norm_num [wv]

theorem wv_inj (a b : ℕ) (h : wv a = wv b) : a % 6 = b % 6 := by
  have ha := Nat.mod_lt a (show 0 < 6 by norm_num)
  have hb := Nat.mod_lt b (show 0 < 6 by norm_num)
  rw [← wv_mod a, ← wv_mod b] at h
  interval_cases (a % 6) <;> interval_cases (b % 6) <;> first | rfl | (norm_num [wv] at h)

noncomputable def idx (h6 : Module.finrank F E = 6) (ρ : E →ₐ[F] E) : ℕ :=
  Classical.choose (exists_pow F E h6 ρ)

theorem idx_spec (h6 : Module.finrank F E = 6) (ρ : E →ₐ[F] E) : Fr F E ^ idx F E h6 ρ = ρ :=
  Classical.choose_spec (exists_pow F E h6 ρ)

theorem wv_idx (h6 : Module.finrank F E = 6) (j : ℕ) (ρ : E →ₐ[F] E) :
    wv (idx F E h6 (Fr F E ^ j * ρ)) = wv (j + idx F E h6 ρ) := by
  rw [← wv_mod, ← wv_mod (j + _)]
  congr 1
  rw [← pow_eq_iff F E h6, pow_add, idx_spec, idx_spec]

end OMA.M48

namespace OMA.M48

open OMA.S_mo_48750

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Fintype F] [Finite E]

theorem stable (h6 : Module.finrank F E = 6) : GaloisStable (S F E) := by
  intro g x hx σ
  obtain ⟨j, hj⟩ := exists_pow F E h6 g.toAlgHom
  have e : ∀ τ : E →ₐ[F] E, g.toAlgHom.comp τ = Fr F E ^ j * τ := fun τ => by rw [hj]; rfl
  have c : ∀ (k : ℕ) (τ : E →ₐ[F] E), Fr F E ^ j * (Fr F E ^ k * τ) = Fr F E ^ k * (Fr F E ^ j * τ) :=
    fun k τ => by rw [← mul_assoc, ← mul_assoc, comm F E h6 (Fr F E ^ j)]
  refine ⟨?_, ?_⟩
  · show x _ = - x _
    rw [e, e, c]; exact (hx _).1
  · show x _ + x _ + x _ = 0
    rw [e, e, e, c, c]; exact (hx _).2

theorem elliptic (h6 : Module.finrank F E = 6) : IsElliptic (S F E) := by
  intro σ τ h
  have hx : (fun ρ => wv (idx F E h6 ρ)) ∈ S F E := by
    intro ρ
    simp only
    rw [wv_idx, wv_idx, wv_idx, wv3]
    exact ⟨rfl, wv24 _⟩
  have := wv_inj _ _ (h _ hx)
  rw [← idx_spec F E h6 σ, ← idx_spec F E h6 τ, pow_eq_iff F E h6]
  exact this

theorem fr3 : ∃ g : E ≃ₐ[F] E, g.toAlgHom = Fr F E ^ 3 := by
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ 3, ?_⟩
  apply AlgHom.ext
  intro a
  simp only [AlgHom.coe_pow]
  rfl

theorem aniso : IsAnisotropic (S F E) := by
  intro x hx hinv
  funext σ
  obtain ⟨g, hg⟩ := fr3 F E
  have h1 := hinv g σ
  have h2 := (hx σ).1
  rw [hg] at h1
  change x (Fr F E ^ 3 * σ) = x σ at h1
  simp only [Pi.zero_apply]
  linarith

theorem fixes_pow (L : IntermediateField F E) (ρ : E →ₐ[F] E) (hρ : ∀ a ∈ L, ρ a = a) (m : ℕ) :
    ∀ a ∈ L, (ρ ^ m) a = a := by
  intro a ha
  rw [AlgHom.coe_pow]
  exact Function.iterate_fixed (hρ a ha) m

open Classical in
theorem norm_vec (L : IntermediateField F E) (ψ : E →ₐ[F] E) (hψ1 : ψ ≠ 1)
    (hfix : ∀ a ∈ L, ψ a = a) :
    NormZero L (fun σ => (if σ = 1 then (1:ℚ) else 0) - (if σ = ψ then 1 else 0)) := by
  classical
  intro τ
  have hc : ψ.comp L.val = (1 : E →ₐ[F] E).comp L.val := by
    apply AlgHom.ext; intro a; exact hfix a a.2
  have key : ∀ σ : E →ₐ[F] E, (if σ.comp L.val = τ then
      ((if σ = 1 then (1:ℚ) else 0) - (if σ = ψ then 1 else 0)) else 0) =
      (if σ = 1 then (if (1 : E →ₐ[F] E).comp L.val = τ then (1:ℚ) else 0) else 0) -
      (if σ = ψ then (if (1 : E →ₐ[F] E).comp L.val = τ then (1:ℚ) else 0) else 0) := by
    intro σ
    by_cases h1 : σ = 1
    · subst h1; simp [Ne.symm hψ1]
    · by_cases h2 : σ = ψ
      · subst h2; simp only [h1, hc, if_true, if_false]; split_ifs <;> norm_num
      · simp [h1, h2]
  convert (show (∑ σ : E →ₐ[F] E, ((if σ = 1 then (if (1 : E →ₐ[F] E).comp L.val = τ then (1:ℚ) else 0) else 0) -
      (if σ = ψ then (if (1 : E →ₐ[F] E).comp L.val = τ then (1:ℚ) else 0) else 0))) = 0 by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp) using 1
  exact Finset.sum_congr rfl (fun σ _ => key σ)

end OMA.M48

namespace OMA.M48

open OMA.S_mo_48750

variable (F E : Type*) [Field F] [Field E] [Algebra F E] [Fintype F] [Finite E]

theorem not_norm (h6 : Module.finrank F E = 6) [IsGalois F E] (L : IntermediateField F E)
    (hL : L ≠ ⊤) : ¬ ∀ x, x ∈ S F E ↔ NormZero L x := by
  classical
  intro h
  have hne : L.fixingSubgroup ≠ ⊥ := by
    intro hb; apply hL
    rw [← IsGalois.fixedField_fixingSubgroup L, hb, IntermediateField.fixedField_bot]
  obtain ⟨g, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have gfix : ∀ a ∈ L, (g.1 : E ≃ₐ[F] E) a = a := fun a ha => (mem_fixingSubgroup_iff _).mp g.2 a ha
  obtain ⟨j, hj⟩ := exists_pow F E h6 g.1.toAlgHom
  have hfj : ∀ a ∈ L, (Fr F E ^ j) a = a := by
    intro a ha; rw [hj]; exact gfix a ha
  have hj0 : j % 6 ≠ 0 := by
    intro h0
    apply hg1
    have : Fr F E ^ j = Fr F E ^ 0 := (pow_eq_iff F E h6 j 0).mpr (by simpa using h0)
    rw [pow_zero, hj] at this
    apply Subtype.ext
    apply AlgEquiv.coe_toAlgHom_injective
    exact this.trans rfl
  have hm : ∀ m k : ℕ, (j * m) % 6 = k % 6 → ∀ a ∈ L, (Fr F E ^ k) a = a := by
    intro m k hk a ha
    have := fixes_pow F E L _ hfj m a ha
    rwa [← pow_mul, (pow_eq_iff F E h6 _ k).mpr hk] at this
  have one_eq : (1 : E →ₐ[F] E) = Fr F E ^ 0 := (pow_zero _).symm
  have hcase : (∀ a ∈ L, (Fr F E ^ 3) a = a) ∨ (∀ a ∈ L, (Fr F E ^ 2) a = a) := by
    have hr := Nat.mod_lt j (show 0 < 6 by norm_num)
    have : j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
    rcases this with h | h | h | h | h
    · exact Or.inl (hm 3 3 (by rw [Nat.mul_mod, h]))
    · exact Or.inr (hm 1 2 (by rw [Nat.mul_mod, h]))
    · exact Or.inl (hm 1 3 (by rw [Nat.mul_mod, h]))
    · exact Or.inr (hm 2 2 (by rw [Nat.mul_mod, h]))
    · exact Or.inl (hm 3 3 (by rw [Nat.mul_mod, h]))
  rcases hcase with hf | hf
  · have n3 : Fr F E ^ 3 ≠ 1 := by rw [one_eq]; exact pow_ne F E h6 3 0 (by norm_num)
    have hv := (h _).mpr (norm_vec F E L _ n3 hf)
    have := (hv 1).2
    have n2 : Fr F E ^ 2 ≠ 1 := by rw [one_eq]; exact pow_ne F E h6 2 0 (by norm_num)
    have n4 : Fr F E ^ 4 ≠ 1 := by rw [one_eq]; exact pow_ne F E h6 4 0 (by norm_num)
    have n23 : Fr F E ^ 2 ≠ Fr F E ^ 3 := pow_ne F E h6 2 3 (by norm_num)
    have n43 : Fr F E ^ 4 ≠ Fr F E ^ 3 := pow_ne F E h6 4 3 (by norm_num)
    simp [mul_one, n2, n4, n23, n43, Ne.symm n3] at this
  · have n2 : Fr F E ^ 2 ≠ 1 := by rw [one_eq]; exact pow_ne F E h6 2 0 (by norm_num)
    have hv := (h _).mpr (norm_vec F E L _ n2 hf)
    have := (hv 1).1
    have n3 : Fr F E ^ 3 ≠ 1 := by rw [one_eq]; exact pow_ne F E h6 3 0 (by norm_num)
    have n32 : Fr F E ^ 3 ≠ Fr F E ^ 2 := pow_ne F E h6 3 2 (by norm_num)
    simp [mul_one, n3, n32, Ne.symm n2] at this

end OMA.M48

open OMA.S_mo_48750 in
noncomputable def OMA.M48.alg.{u, v} : Algebra (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) :=
  (ULift.ringEquiv.symm.toRingHom.comp
    ((algebraMap (ZMod 2) (GaloisField 2 6)).comp ULift.ringEquiv.toRingHom)).toAlgebra

open OMA.S_mo_48750 in
theorem OMA.M48.final.{u, v} (h : type_of% @OMA.S_mo_48750.main.{u, v}) : False := by
  let _ := OMA.M48.alg.{u, v}
  have hcardE : Nat.card (ULift.{v} (GaloisField 2 6)) = 2 ^ 6 := by
    rw [Nat.card_ulift]; exact GaloisField.card 2 6 (by norm_num)
  let _ : Module (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) := Algebra.toModule
  have hFin : Finite (ULift.{v} (GaloisField 2 6)) := Finite.of_equiv _ Equiv.ulift.symm
  let _ : Fintype (ULift.{v} (GaloisField 2 6)) := Fintype.ofFinite _
  have h6 : Module.finrank (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) = 6 := by
    have := Module.card_eq_pow_finrank (K := ULift.{u} (ZMod 2)) (V := ULift.{v} (GaloisField 2 6))
    rw [← Nat.card_eq_fintype_card, hcardE, Fintype.card_ulift, ZMod.card] at this
    exact (Nat.pow_right_injective le_rfl this).symm
  have : IsGalois (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) := inferInstance
  have : FiniteDimensional (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) := inferInstance
  have : Algebra.IsSeparable (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) := inferInstance
  obtain ⟨L, hL, hS⟩ := h (ULift.{u} (ZMod 2)) (ULift.{v} (GaloisField 2 6)) 6 (by norm_num) h6
    (ULift.{v} (GaloisField 2 6)) ⟨AlgHom.id _ _⟩ (OMA.M48.S _ _)
    (OMA.M48.stable _ _ h6) (OMA.M48.elliptic _ _ h6) (OMA.M48.aniso _ _)
  exact OMA.M48.not_norm _ _ h6 L hL hS

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48750.main) := fun h => OMA.M48.final h
