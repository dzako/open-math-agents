import OMAReductions.R_mo_52552_R1
import Mathlib

/-!
# Proof of mo-52552.R1.H1

Using `groupHomology.H1AddEquivOfIsTrivial`, `H₁(G; ℤ) ≃+ Additive (Abelianization G) ⊗[ℤ] ℤ ≃+ Additive (Abelianization G)`.
Hence `Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1)` implies `Subsingleton (Abelianization G)`,
so `commutator G = ⊤`. By induction, every term of `derivedSeries G` equals `⊤`. Since `G` is
solvable, `derivedSeries G n = ⊥` for some `n`, forcing `⊤ = ⊥` and thus `Subsingleton G`.
-/

open scoped TensorProduct

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := by
  intro G _ _ hsolv hH1
  let e1 : groupHomology (Rep.trivial ℤ G ℤ) 1 ≃+
      (Additive (Abelianization G)) ⊗[ℤ] (Rep.trivial ℤ G ℤ) :=
    groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  let e2 : (Additive (Abelianization G)) ⊗[ℤ] ℤ ≃+ Additive (Abelianization G) :=
    (TensorProduct.rid ℤ (Additive (Abelianization G))).toAddEquiv
  have hcomm : commutator G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have h1 : Abelianization.of g = 1 := by
      have hadd : Additive.ofMul (Abelianization.of g) = 0 := by
        apply (e1.trans e2).symm.injective
        exact @Subsingleton.elim _ hH1 _ _
      exact Additive.ofMul.injective hadd
    exact (QuotientGroup.eq_one_iff g).mp h1
  have hder : ∀ n : ℕ, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => exact derivedSeries_zero G
    | succ n ih =>
      rw [derivedSeries_succ, ih]
      exact hcomm
  obtain ⟨n, hn⟩ := hsolv
  have htop_bot : (⊤ : Subgroup G) = ⊥ := (hder n).symm.trans hn
  refine ⟨fun a b => ?_⟩
  have ha : a = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top a)
  have hb : b = 1 := Subgroup.mem_bot.mp (htop_bot ▸ Subgroup.mem_top b)
  rw [ha, hb]
