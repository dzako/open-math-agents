import OMAStatements.S_mo_186131
import Mathlib

namespace H186131

open OMA.S_mo_186131 Finset

theorem card_lt (n k : ℕ) (h : k ≤ n) :
    (univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have : (univ.filter (fun i : Fin n => i.val < k)).card = (Finset.range k).card := by
    apply Finset.card_bij' (fun i _ => i.val) (fun j hj => ⟨j, lt_of_lt_of_le (by simpa using hj) h⟩)
    all_goals intro x hx
    all_goals simp (config := {failIfUnchanged := false}) only [mem_range, mem_filter, mem_univ,
      true_and] at hx ⊢
    all_goals (first | exact hx | rfl)
  rw [this, Finset.card_range]

theorem back (n : ℕ) (G : Graph n) (f : Fin n → ℕ) (hG : simple n G) (hf : ∀ u, f u ≤ n)
    (mate : Vertex n → Vertex n) (hinv : ∀ a, mate (mate a) = a)
    (hm : ∀ a, if active n G f a = true then gadgetAdj n G f a (mate a) = true else mate a = a) :
    hasFactor n G f := by
  classical
  have hF : ∀ u v, G u v = true → mate (u, v, false) = (v, u, false) ∨
      ∃ i : Fin n, i.val < f u ∧ mate (u, v, false) = (u, i, true) := by
    intro u v huv
    have h := hm (u, v, false)
    simp only [active, huv, if_true] at h
    rcases hmv : mate (u, v, false) with ⟨w, z, b⟩
    rw [hmv] at h
    cases b with
    | false =>
      left
      simp [gadgetAdj, active, huv] at h
      obtain ⟨_, h1, h2⟩ := h
      rw [h1, h2]
    | true =>
      right
      simp [gadgetAdj, active, huv] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      exact ⟨z, h1, rfl⟩
  have hT : ∀ u (i : Fin n), i.val < f u → ∃ z, G u z = true ∧ mate (u, i, true) = (u, z, false) := by
    intro u i hi
    have h := hm (u, i, true)
    simp only [active, decide_eq_true hi, if_true] at h
    rcases hmv : mate (u, i, true) with ⟨w, z, b⟩
    rw [hmv] at h
    cases b with
    | false =>
      simp [gadgetAdj, active, hi] at h
      obtain ⟨h1, h2⟩ := h
      subst h2
      exact ⟨z, h1, rfl⟩
    | true =>
      simp [gadgetAdj, active] at h
  let H : Graph n := fun u v => G u v && (mate (u, v, false)).2.2
  have himp : ∀ u v, H u v = true → H v u = true := by
    intro u v huv
    simp only [H, Bool.and_eq_true] at huv ⊢
    obtain ⟨h1, h2⟩ := huv
    have h1' : G v u = true := by rw [hG.1]; exact h1
    refine ⟨h1', ?_⟩
    rcases hF v u h1' with h | ⟨i, _, h⟩
    · exfalso
      have : mate (u, v, false) = (v, u, false) := by rw [← h, hinv]
      rw [this] at h2
      simp at h2
    · rw [h]
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v
    cases h1 : H u v <;> cases h2 : H v u
    · rfl
    · have := himp v u h2; rw [h1] at this; exact this
    · have := himp u v h1; rw [h2] at this; exact this.symm
    · rfl
  · intro u
    simp [H, hG.2 u]
  · intro u v huv
    simp only [H, Bool.and_eq_true] at huv
    exact huv.1
  · intro u
    rw [← card_lt n (f u) (hf u)]
    apply Finset.card_bij' (fun v _ => (mate (u, v, false)).2.1) (fun i _ => (mate (u, i, true)).2.1)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and, H, Bool.and_eq_true] at hv ⊢
      rcases hF u v hv.1 with h | ⟨i, hi, h⟩
      · rw [h] at hv; simp at hv
      · rw [h]; exact hi
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨z, hz, h⟩ := hT u i hi
      simp only [mem_filter, mem_univ, true_and, H, Bool.and_eq_true]
      rw [h]
      refine ⟨hz, ?_⟩
      have : mate (u, z, false) = (u, i, true) := by rw [← h, hinv]
      rw [this]
    · intro v hv
      simp only [mem_filter, mem_univ, true_and, H, Bool.and_eq_true] at hv
      rcases hF u v hv.1 with h | ⟨i, hi, h⟩
      · rw [h] at hv; simp at hv
      · rw [h]
        have : mate (u, i, true) = (u, v, false) := by rw [← h, hinv]
        rw [this]
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      obtain ⟨z, hz, h⟩ := hT u i hi
      rw [h]
      have : mate (u, z, false) = (u, i, true) := by rw [← h, hinv]
      rw [this]

noncomputable def sF (n : ℕ) (H : Graph n) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => H u v = true)

theorem sF_card_le (n : ℕ) (H : Graph n) (u : Fin n) : (sF n H u).card ≤ n := by
  have := Finset.card_le_univ (sF n H u)
  simpa using this

noncomputable def idx (n : ℕ) (H : Graph n) (u v : Fin n) (hH : H u v = true) : Fin n :=
  ⟨((sF n H u).equivFin ⟨v, by simp [sF, hH]⟩).val,
    lt_of_lt_of_le (Fin.is_lt _) (sF_card_le n H u)⟩

noncomputable def mateF (n : ℕ) (G H : Graph n) : Vertex n → Vertex n
  | (u, v, false) =>
    if G u v = true then
      (if hH : H u v = true then (u, idx n H u v hH, true) else (v, u, false))
    else (u, v, false)
  | (u, i, true) =>
    if hi : i.val < (sF n H u).card then
      (u, ((sF n H u).equivFin.symm ⟨i.val, hi⟩).val, false)
    else (u, i, true)

theorem mF_edge_H (n : ℕ) (G H : Graph n) (u v : Fin n) (hg : G u v = true) (hh : H u v = true) :
    mateF n G H (u, v, false) = (u, idx n H u v hh, true) := by
  simp only [mateF, hg, if_true, dif_pos hh]

theorem mF_edge_nH (n : ℕ) (G H : Graph n) (u v : Fin n) (hg : G u v = true) (hh : ¬ H u v = true) :
    mateF n G H (u, v, false) = (v, u, false) := by
  simp only [mateF, hg, if_true, dif_neg hh]

theorem mF_nedge (n : ℕ) (G H : Graph n) (u v : Fin n) (hg : ¬ G u v = true) :
    mateF n G H (u, v, false) = (u, v, false) := by
  simp only [mateF, if_neg hg]

theorem mF_core (n : ℕ) (G H : Graph n) (u i : Fin n) (hi : i.val < (sF n H u).card) :
    mateF n G H (u, i, true) = (u, ((sF n H u).equivFin.symm ⟨i.val, hi⟩).val, false) := by
  simp only [mateF, dif_pos hi]

theorem mF_ncore (n : ℕ) (G H : Graph n) (u i : Fin n) (hi : ¬ i.val < (sF n H u).card) :
    mateF n G H (u, i, true) = (u, i, true) := by
  simp only [mateF, dif_neg hi]

theorem idx_lt (n : ℕ) (H : Graph n) (u v : Fin n) (hh : H u v = true) :
    (idx n H u v hh).val < (sF n H u).card := by
  simp only [idx]; exact Fin.is_lt _

theorem idx_val (n : ℕ) (H : Graph n) (u : Fin n) (w : {y // y ∈ sF n H u})
    (hh : H u w.val = true) : (idx n H u w.val hh).val = ((sF n H u).equivFin w).val := rfl

theorem core_mem (n : ℕ) (H : Graph n) (u : Fin n) (w : {y // y ∈ sF n H u}) : H u w.val = true := by
  have := w.2
  simpa [sF] using this

theorem fwd (n : ℕ) (G : Graph n) (f : Fin n → ℕ) (hG : simple n G) (H : Graph n)
    (hH : simple n H) (hHG : ∀ u v, H u v = true → G u v = true)
    (hdeg : ∀ u, (univ.filter (fun v => H u v = true)).card = f u) :
    (∀ u, f u ≤ n) ∧ gadgetHasMatching n G f := by
  classical
  have hdeg' : ∀ u, (sF n H u).card = f u := hdeg
  refine ⟨fun u => hdeg' u ▸ sF_card_le n H u, mateF n G H, ?_, ?_⟩
  · rintro ⟨u, x, b⟩
    cases b with
    | false =>
      by_cases hg : G u x = true
      · by_cases hh : H u x = true
        · rw [mF_edge_H n G H u x hg hh, mF_core n G H u _ (idx_lt n H u x hh)]
          congr 2
          simp only [idx]
          rw [Fin.eta, Equiv.symm_apply_apply]
        · have hg' : G x u = true := by rw [hG.1]; exact hg
          have hh' : ¬ H x u = true := by rw [hH.1]; exact hh
          rw [mF_edge_nH n G H u x hg hh, mF_edge_nH n G H x u hg' hh']
      · rw [mF_nedge n G H u x hg, mF_nedge n G H u x hg]
    | true =>
      by_cases hi : x.val < (sF n H u).card
      · rw [mF_core n G H u x hi]
        have hhw := core_mem n H u ((sF n H u).equivFin.symm ⟨x.val, hi⟩)
        have hgw : G u _ = true := hHG _ _ hhw
        rw [mF_edge_H n G H u _ hgw hhw]
        congr 2
        apply Fin.ext
        rw [idx_val n H u _ hhw, Equiv.apply_symm_apply]
      · rw [mF_ncore n G H u x hi, mF_ncore n G H u x hi]
  · rintro ⟨u, x, b⟩
    cases b with
    | false =>
      by_cases hg : G u x = true
      · simp only [active, hg, if_true]
        by_cases hh : H u x = true
        · have hlt : (idx n H u x hh).val < f u := hdeg' u ▸ idx_lt n H u x hh
          rw [mF_edge_H n G H u x hg hh]
          simp [gadgetAdj, active, hg, hlt]
        · have hg' : G x u = true := by rw [hG.1]; exact hg
          rw [mF_edge_nH n G H u x hg hh]
          simp [gadgetAdj, active, hg, hg']
      · have hg' : G u x = false := by simpa using hg
        simp only [active, hg', Bool.false_eq_true, if_false]
        exact mF_nedge n G H u x hg
    | true =>
      by_cases hi : x.val < f u
      · have hi' : x.val < (sF n H u).card := (hdeg' u).symm ▸ hi
        have hhw := core_mem n H u ((sF n H u).equivFin.symm ⟨x.val, hi'⟩)
        have hgw : G u _ = true := hHG _ _ hhw
        simp only [active, decide_eq_true hi, if_true]
        rw [mF_core n G H u x hi']
        simp [gadgetAdj, active, hi, hgw]
      · have hi' : ¬ x.val < (sF n H u).card := (hdeg' u).symm ▸ hi
        simp only [active, decide_eq_false hi, Bool.false_eq_true, if_false]
        exact mF_ncore n G H u x hi'

theorem main_proof : ∀ (n : Nat) (G : Graph n) (f : Fin n -> Nat),
    simple n G ->
    (hasFactor n G f <->
      (forall u, f u <= n) /\ gadgetHasMatching n G f) := by
  intro n G f hG
  constructor
  · rintro ⟨H, hH, hHG, hdeg⟩
    exact fwd n G f hG H hH hHG hdeg
  · rintro ⟨hf, mate, hinv, hm⟩
    exact back n G f hG hf mate hinv hm

end H186131

theorem OMA.solution : type_of% @OMA.S_mo_186131.main := H186131.main_proof
