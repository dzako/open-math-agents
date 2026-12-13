import OMAReductions.R_arxiv_2611_03427_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2611_03427_R1.H2 := by
  intro scalar n S cert T causal bound
  obtain ⟨conv,start,step⟩ := cert
  have extend (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (hx : x ∈ S k) :
      ∃ y ∈ S n, ∀ j : Fin n, j.val < k → y j = x j := by
    have grow (l : ℕ) (hkl : k ≤ l) (hl : l ≤ n) :
        ∃ y ∈ S l, ∀ j : Fin n, j.val < k → y j = x j := by
      induction l, hkl using Nat.le_induction with
      | base => exact ⟨x,hx,fun _ _ => rfl⟩
      | succ l h ih =>
        obtain ⟨y,hy,agree⟩ := ih (by omega)
        obtain ⟨z,hz,_,_,same,_⟩ := step ⟨l,hl⟩ y hy
        refine ⟨z,hz,fun j hj => ?_⟩
        exact (same j (by intro e; have := congrArg Fin.val e; simp at this; omega)).1.trans (agree j hj)
    exact grow n hk le_rfl
  have walk (k : ℕ) (hk : k ≤ n) :
      ∃ x ∈ S k, ∀ j : Fin n, j.val < k → (x - T x) j = -1 ∨ (x - T x) j = 1 := by
    induction k with
    | zero => exact ⟨0,start,fun _ h => by omega⟩
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨x,hx,old⟩ := ih (by omega)
      obtain ⟨y,hy,z,hz,same,hl,hr,width⟩ := step i x hx
      obtain ⟨v,hv,agree⟩ := extend k (by omega) x hx
      have small : |T x i| ≤ 1/2 := by
        rw [← causal i v x agree]
        exact bound v hv i
      obtain ⟨t,⟨lo,hi⟩,sign⟩ := scalar _ _ _ hl hr width small
      let a := (z i-t) / (z i-y i)
      let b := (t-y i) / (z i-y i)
      have hd : 0 < z i-y i := by linarith
      have hab : a + b = 1 := by
        unfold a b
        rw [← add_div,div_eq_iff hd.ne']
        ring
      let w := a • y + b • z
      have hw : w ∈ S (k+1) := conv _ hy hz
        (div_nonneg (sub_nonneg.mpr hi) hd.le)
        (div_nonneg (sub_nonneg.mpr lo) hd.le) hab
      have prev (j : Fin n) (hj : j < i) : w j = x j := by
        obtain ⟨e,f⟩ := same j hj.ne
        simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,f,← add_mul,hab,one_mul]
      refine ⟨w,hw,?_⟩
      intro j hj
      change j.val < i.val + 1 at hj
      rcases lt_or_eq_of_le (show j ≤ i from Nat.le_of_lt_succ hj) with hj' | eq
      · have ht := causal j w x (fun l h => prev l (h.trans hj'))
        simp only [Pi.sub_apply,ht,prev j hj']
        exact old j hj'
      · subst j
        have he : w i = t := by
          simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b]
          field_simp
          ring
        simp only [Pi.sub_apply,he,causal i w x prev]
        exact sign
  obtain ⟨x,hx,all⟩ := walk n le_rfl
  exact ⟨x,hx,fun i => all i i.isLt⟩
