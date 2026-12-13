import OMAReductions.R_arxiv_2003_00622_R1
import Mathlib
open Finset Filter OMA.S_arxiv_2003_00622
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2003_00622_R1.H2 := by
  intro n r S hr hn hs F
  let U := (univ : Finset (Fin n)).powersetCard r
  have other : U.filter (fun e => ¬ (e ∩ S).Nonempty) = Sᶜ.powersetCard r := by
    ext e
    simp only [U,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨eq,h⟩
      exact ⟨fun x hx => mem_compl.mpr (fun hS => h ⟨x,mem_inter.mpr ⟨hx,hS⟩⟩),eq⟩
    · rintro ⟨sub,eq⟩
      exact ⟨eq,fun ⟨x,hx⟩ => (mem_compl.mp (sub (mem_inter.mp hx).1)) (mem_inter.mp hx).2⟩
  have total : F.card + (U.filter (fun e => ¬ (e ∩ S).Nonempty)).card = U.card :=
    card_filter_add_card_filter_not (s := U) (fun e => (e ∩ S).Nonempty)
  rw [other,card_powersetCard,card_compl,Fintype.card_fin] at total
  have uc : U.card = n.choose r := by simp [U,card_powersetCard]
  rw [uc] at total
  have small := card_pos.mpr hs
  have diff : (n-S.card).choose r < n.choose r := by
    obtain _ | n := n
    · omega
    obtain _ | r := r
    · omega
    have le := Nat.choose_le_choose r.succ (show n+1-S.card ≤ n by omega)
    rw [Nat.choose_succ_succ]
    exact lt_of_le_of_lt le (Nat.lt_add_of_pos_left (Nat.choose_pos (show r ≤ n by omega)))
  unfold crosscutSize
  omega
