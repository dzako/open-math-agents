import OMAStatements.S_arxiv_1909_05456
import Mathlib

namespace OMA.P_arxiv_1909_05456

theorem parts_card_eq {G Ω : Type} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]
    (hT : MulAction.IsPretransitive G Ω) (P : Finpartition (Finset.univ : Finset Ω))
    (hP : ∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts)
    {B C : Finset Ω} (hB : B ∈ P.parts) (hC : C ∈ P.parts) : B.card = C.card := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
  obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hC
  obtain ⟨h, hh⟩ := hT.exists_smul_eq x y
  have himg : B.image (fun z => h • z) = C := by
    apply P.eq_of_mem_parts (hP h B hB) hC _ hy
    rw [Finset.mem_image]
    exact ⟨x, hx, hh⟩
  rw [← himg, Finset.card_image_of_injective _ (MulAction.injective h)]

theorem solution_main : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ hT P hP g
  set Fx := Finset.univ.filter (fun x : Ω => g • x = x) with hFx
  set FB := P.parts.filter (fun B => B.image (fun x => g • x) = B) with hFB
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    positivity
  obtain ⟨x0⟩ : Nonempty Ω := Fintype.card_pos_iff.mp hpos
  obtain ⟨B0, hB0, -⟩ := P.exists_mem (Finset.mem_univ x0)
  set k := B0.card with hk
  have hall : ∀ B ∈ P.parts, B.card = k := fun B hB => parts_card_eq hT P hP hB hB0
  have hn : Fintype.card Ω = P.parts.card * k := by
    rw [← Finset.card_univ, ← P.sum_card_parts, Finset.sum_congr rfl hall, Finset.sum_const,
      smul_eq_mul]
  have hfix : Fx.card ≤ FB.card * k := by
    have hsub : Fx ⊆ FB.biUnion id := by
      intro x hx
      rw [hFx, Finset.mem_filter] at hx
      obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_univ x)
      rw [Finset.mem_biUnion]
      refine ⟨B, ?_, hxB⟩
      rw [hFB, Finset.mem_filter]
      refine ⟨hB, P.eq_of_mem_parts (hP g B hB) hB ?_ hxB⟩
      rw [Finset.mem_image]
      exact ⟨x, hxB, hx.2⟩
    calc Fx.card ≤ (FB.biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ B ∈ FB, (id B).card := Finset.card_biUnion_le
      _ = ∑ B ∈ FB, k := by
          apply Finset.sum_congr rfl
          intro B hB
          exact hall B (Finset.mem_filter.mp hB).1
      _ = FB.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hm : 0 < P.parts.card := Finset.card_pos.mpr ⟨B0, hB0⟩
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hn, hk0, Nat.mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hk0
  rw [hn, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (Fx.card : ℚ) ≤ (FB.card : ℚ) * k := by exact_mod_cast hfix
  push_cast
  nlinarith [h1, (by positivity : (0 : ℚ) ≤ P.parts.card)]

end OMA.P_arxiv_1909_05456

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main :=
  OMA.P_arxiv_1909_05456.solution_main
