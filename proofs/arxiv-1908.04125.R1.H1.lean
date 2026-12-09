import OMAReductions.R_arxiv_1908_04125_R1
import Mathlib

/-!
# Exact factorization lemma for minimal logarithmic signatures (`arxiv-1908.04125.R1.H1`)

If a finite group `G` admits an exact factorization `G = A · B` with `A ⊓ B = ⊥` and
`|A| · |B| = |G|`, then pushing forward minimal logarithmic signatures of `A` and `B`
along the subgroup inclusions and concatenating yields a minimal logarithmic signature of `G`.
-/

namespace Arxiv190804125R1H1Proof

open OMA.S_arxiv_1908_04125 OMA.R_arxiv_1908_04125_R1

private lemma forall₂_append_mk {X Y : Type} {R : X → Y → Prop}
    {l₁ : List X} {m₁ : List Y} (h₁ : List.Forall₂ R l₁ m₁)
    {l₂ : List X} {m₂ : List Y} (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private theorem target_proof : OMA.R_arxiv_1908_04125_R1.H1 := by
  intro G _ _ A B hdisj hcard ⟨α, hα_ls, hα_len⟩ ⟨β, hβ_ls, hβ_len⟩
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  let eA : A ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let eB : B ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  let m : A × B → G := fun p => (p.1 : G) * (p.2 : G)
  have hm_inj : Function.Injective m := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp [m] at h
    have hmul : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
      have h1 : (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ =
          (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [h]
      simpa [mul_assoc] using h1
    have hmemA : ((a₂ : G)⁻¹ * (a₁ : G)) ∈ A := A.mul_mem (A.inv_mem a₂.2) a₁.2
    have hmemB : ((a₂ : G)⁻¹ * (a₁ : G)) ∈ B := by
      rw [hmul]; exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    have hmem_inf : ((a₂ : G)⁻¹ * (a₁ : G)) ∈ (A ⊓ B : Subgroup G) := ⟨hmemA, hmemB⟩
    rw [hdisj, Subgroup.mem_bot] at hmem_inf
    have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hmem_inf).symm
    have hb_eq : (b₂ : G) * (b₁ : G)⁻¹ = 1 := hmul.symm.trans hmem_inf
    have hb : b₁ = b₂ := Subtype.ext (eq_of_mul_inv_eq_one hb_eq).symm
    exact Prod.ext ha hb
  have hm_bij : Function.Bijective m := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hm_inj, ?_⟩
    rw [Fintype.card_prod]
    simpa [Nat.card_eq_fintype_card] using hcard
  let γA : List (Finset G) := α.map (fun S => S.map eA)
  let γB : List (Finset G) := β.map (fun S => S.map eB)
  refine ⟨γA ++ γB, ?_, ?_⟩
  · intro g
    obtain ⟨⟨a, b⟩, hab⟩ := hm_bij.2 g
    obtain ⟨lA, ⟨hlA_mem, hlA_prod⟩, hlA_uniq⟩ := hα_ls a
    obtain ⟨lB, ⟨hlB_mem, hlB_prod⟩, hlB_uniq⟩ := hβ_ls b
    refine ⟨lA.map eA ++ lB.map eB, ⟨?_, ?_⟩, ?_⟩
    · exact forall₂_append_mk (forall₂_map_embedding eA α lA hlA_mem)
        (forall₂_map_embedding eB β lB hlB_mem)
    · rw [List.prod_append, prod_map_subtype A lA, prod_map_subtype B lB, hlA_prod, hlB_prod]
      exact hab
    · intro l' ⟨hl'_mem, hl'_prod⟩
      obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := forall₂_append_split _ γA γB l' hl'_mem
      obtain ⟨lA', hlA'_mem, rfl⟩ := forall₂_of_map_embedding eA α l₁ hl₁
      obtain ⟨lB', hlB'_mem, rfl⟩ := forall₂_of_map_embedding eB β l₂ hl₂
      have hm_eq : m (lA'.prod, lB'.prod) = m (a, b) := by
        dsimp [m]
        rw [← prod_map_subtype A lA', ← prod_map_subtype B lB', ← List.prod_append, hl'_prod]
        exact hab.symm
      have hpair : (lA'.prod, lB'.prod) = (a, b) := hm_inj hm_eq
      have hA_eq : lA' = lA := hlA_uniq lA' ⟨hlA'_mem, congr_arg Prod.fst hpair⟩
      have hB_eq : lB' = lB := hlB_uniq lB' ⟨hlB'_mem, congr_arg Prod.snd hpair⟩
      rw [hA_eq, hB_eq]
  · have hlenA : (γA.map Finset.card).sum = (α.map Finset.card).sum := by
      dsimp [γA]
      rw [List.map_map]
      congr 1; apply List.map_congr_left
      intro S _; simp [Finset.card_map]
    have hlenB : (γB.map Finset.card).sum = (β.map Finset.card).sum := by
      dsimp [γB]
      rw [List.map_map]
      congr 1; apply List.map_congr_left
      intro S _; simp [Finset.card_map]
    have hA_ne : Nat.card A ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1, A.one_mem⟩, inferInstance⟩
    have hB_ne : Nat.card B ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨1, B.one_mem⟩, inferInstance⟩
    rw [List.map_append, List.sum_append, hlenA, hlenB, hα_len, hβ_len,
      ← weight_mul hA_ne hB_ne, hcard]

end Arxiv190804125R1H1Proof

theorem OMA.solution : OMA.R_arxiv_1908_04125_R1.H1 :=
  Arxiv190804125R1H1Proof.target_proof
