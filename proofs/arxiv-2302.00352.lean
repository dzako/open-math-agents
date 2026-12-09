import OMAStatements.S_arxiv_2302_00352
import Mathlib

namespace OMA.P_arxiv_2302_00352

open OMA.S_arxiv_2302_00352

theorem isFlip_compl_iff {V : Type} (G H : SimpleGraph V) (k : ℕ) :
    IsFlip Gᶜ H k ↔ IsFlip G H k := by
  constructor
  · rintro ⟨part, t, ht, h⟩
    refine ⟨part, fun a b => ¬ t a b, ⟨fun a b hab hba => hab (ht.symm _ _ hba)⟩,
      fun v w hvw => ?_⟩
    rw [h v w hvw, SimpleGraph.compl_adj]
    tauto
  · rintro ⟨part, t, ht, h⟩
    refine ⟨part, fun a b => ¬ t a b, ⟨fun a b hab hba => hab (ht.symm _ _ hba)⟩,
      fun v w hvw => ?_⟩
    rw [h v w hvw, SimpleGraph.compl_adj]
    tauto

theorem wins_of_all {V : Type} (L : SimpleGraph V → Prop) (r : ℕ∞)
    (G1 G2 : SimpleGraph V) (hL : L G2) (h : ∀ w, Wins L r G2 w) (v : V) :
    Wins L r G1 v :=
  Wins.move G1 v G2 hL (fun w _ _ => h w)

theorem part_of_wins {V : Type} {G G' : SimpleGraph V} {k : ℕ} {r : ℕ∞} {v : V}
    (h : Wins (fun H => IsFlip G H k) r G' v) : Nonempty (V → Fin k) := by
  cases h with
  | move _ _ H hH _ =>
    obtain ⟨p, _⟩ := hH
    exact ⟨p⟩

theorem key {V : Type} (G : SimpleGraph V) (k : ℕ) (r : ℕ∞) :
    (∀ v, Wins (fun H => IsFlip G H k) r G v) ↔
      (∀ v, Wins (fun H => IsFlip G H k) r Gᶜ v) := by
  constructor
  · intro h v
    obtain ⟨p⟩ := part_of_wins (h v)
    exact wins_of_all _ _ _ _
      ⟨p, fun _ _ => False, ⟨fun _ _ h => h⟩, fun a b hab => by simp⟩ h v
  · intro h v
    obtain ⟨p⟩ := part_of_wins (h v)
    exact wins_of_all _ _ _ _
      ⟨p, fun _ _ => True, ⟨fun _ _ h => h⟩,
        fun a b hab => by simp [SimpleGraph.compl_adj, hab]⟩ h v

theorem solution_main : type_of% @OMA.S_arxiv_2302_00352.main := by
  intro V _ G r
  unfold flipWidth
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  have e : (fun H => IsFlip Gᶜ H k) = (fun H => IsFlip G H k) :=
    funext fun H => propext (isFlip_compl_iff G H k)
  rw [e]
  exact (key G k r).symm

end OMA.P_arxiv_2302_00352

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00352.main :=
  OMA.P_arxiv_2302_00352.solution_main
