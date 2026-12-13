import OMAReductions.R_arxiv_2003_00622_R1
import Mathlib
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2003_00622_R1.H1 := by
  intro n a b k S hS H hit path
  obtain ⟨A,_,sep,adj⟩ := path
  let i (t : Fin k) : Fin (2*k) := ⟨2*t.val,by omega⟩
  have pick (t : Fin k) :
      ∃ x ∈ S, ∃ j : Fin (2*k+1), 2*t.val ≤ j.val ∧ j.val ≤ 2*t.val+1 ∧ x ∈ A j := by
    obtain ⟨x,hx⟩ := hit _ (adj (i t))
    obtain ⟨hu,hs⟩ := mem_inter.mp hx
    refine ⟨x,hs,?_⟩
    rcases mem_union.mp hu with hl | hr
    · exact ⟨(i t).castSucc,le_rfl,Nat.le_succ _,hl⟩
    · exact ⟨(i t).succ,Nat.le_succ _,le_rfl,hr⟩
  choose x h j lo hi mem using pick
  have inj : Function.Injective x := by
    intro u v e
    by_cases hj : j u = j v
    · have eq := congrArg Fin.val hj
      have := lo u
      have := hi u
      have := lo v
      have := hi v
      apply Fin.ext
      omega
    · exact False.elim (disjoint_left.mp (sep _ _ hj) (mem u) (e.symm ▸ mem v))
  have sub : univ.image x ⊆ S := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact h w
  have hcard := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at hcard
  exact hS.not_ge hcard
