import OMAStatements.S_mo_292971
import Mathlib

namespace OMA.P_mo_292971
open OMA.S_mo_292971

theorem decomp (m n : ℕ) (N : Fin m → Fin n → ℂ) :
    ∃ x : Fin (min m n) → Fin m → ℂ, ∃ y : Fin (min m n) → Fin n → ℂ,
      ∀ i j, N i j = ∑ l, x l i * y l j := by
  classical
  rcases le_total m n with h | h
  · refine ⟨fun l i => if i.val = l.val then 1 else 0,
      fun l j => if hl : l.val < m then N ⟨l.val, hl⟩ j else 0, fun i j => ?_⟩
    have hi : i.val < min m n := by have := i.2; omega
    rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin (min m n))]
    · simp [i.2]
    · intro b _ hb
      have : i.val ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · refine ⟨fun l i => if hl : l.val < n then N i ⟨l.val, hl⟩ else 0,
      fun l j => if j.val = l.val then 1 else 0, fun i j => ?_⟩
    have hj : j.val < min m n := by have := j.2; omega
    rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin (min m n))]
    · simp [j.2]
    · intro b _ hb
      have : j.val ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp

theorem merged_sub_split {ι : Type*} (m n r : ℕ) (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rintro T ⟨M, v, hv, hT⟩
  choose x y hxy using fun a => decomp m n (M a)
  let e := (finProdFinEquiv (m := r) (n := min m n))
  refine ⟨fun c => x (e.symm c).1 (e.symm c).2, fun c => y (e.symm c).1 (e.symm c).2,
    fun c => v (e.symm c).1, fun c => hv _, fun i j k => ?_⟩
  rw [hT, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [hxy a i j, Finset.sum_mul]

theorem split_sub_merged {ι : Type*} (m n r : ℕ) (P : Set (ι → ℂ)) :
    Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

theorem ones_atom {s : ℕ} (d : Fin s → ℕ) : (fun _ => (1 : ℂ)) ∈ atoms d :=
  ⟨fun _ _ => 1, fun k => by simp⟩

end OMA.P_mo_292971

open OMA.S_mo_292971 OMA.P_mo_292971 in
theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  classical
  intro m n s hm hn d hd
  have k0 : ((t : Fin s) → Fin (d t)) := fun t => ⟨0, hd t⟩
  refine ⟨fun r => ⟨split_sub_merged m n r _, merged_sub_split m n r _,
    closure_mono (split_sub_merged m n r _), closure_mono (merged_sub_split m n r _)⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1, fun _ _ => 1, fun _ => fun _ => 1,
      fun _ => ones_atom d, fun i j k => by simp⟩, ?_⟩
    have h0 : Merged m n 0 (atoms d) ⊆ {0} := by
      rintro T ⟨M, v, _, hT⟩
      funext i j k
      rw [hT]
      simp
    intro hc
    have := closure_mono h0 hc
    rw [closure_singleton] at this
    have := congrFun (congrFun (congrFun this ⟨0, hm⟩) ⟨0, hn⟩) k0
    simp at this
  · refine ⟨fun i j _ => if i.val = j.val then 1 else 0,
      ⟨fun _ i j => if i.val = j.val then 1 else 0, fun _ => fun _ => 1,
        fun _ => ones_atom d, fun i j k => by simp⟩, ?_⟩
    intro r hr hc
    -- the (r+1) x (r+1) leading minor of the slice at k0
    let Φ : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → ℂ := fun T =>
      Matrix.det (fun a b : Fin (r + 1) =>
        T ⟨a.val, by have := a.2; omega⟩ ⟨b.val, by have := b.2; omega⟩ k0)
    have hΦc : Continuous Φ := by
      apply Continuous.matrix_det
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact (continuous_apply k0).comp ((continuous_apply _).comp (continuous_apply _))
    have hΦ0 : Split m n r (atoms d) ⊆ Φ ⁻¹' {0} := by
      rintro T ⟨x, y, v, _, hT⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ]
      by_contra hne
      let X : Matrix (Fin (r + 1)) (Fin r) ℂ := fun a c => x c ⟨a.val, by have := a.2; omega⟩
      let Y : Matrix (Fin r) (Fin (r + 1)) ℂ := fun c b => y c ⟨b.val, by have := b.2; omega⟩ * v c k0
      have hN : (fun a b : Fin (r + 1) =>
          T ⟨a.val, by have := a.2; omega⟩ ⟨b.val, by have := b.2; omega⟩ k0) = X * Y := by
        funext a b
        rw [hT, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro c _
        simp only [X, Y]
        ring
      rw [hN] at hne
      have hu : IsUnit (X * Y) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
      have h1 := Matrix.rank_of_isUnit _ hu
      have h2 := Matrix.rank_mul_le_left X Y
      have h3 := Matrix.rank_le_width X
      rw [h1, Fintype.card_fin] at h2
      omega
    have hcl : closure (Split m n r (atoms d)) ⊆ Φ ⁻¹' {0} :=
      closure_minimal hΦ0 (isClosed_singleton.preimage hΦc)
    have := hcl hc
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ] at this
    have hI : (Matrix.of fun a b : Fin (r + 1) => if a.val = b.val then (1 : ℂ) else 0) = 1 := by
      ext a b
      simp [Matrix.one_apply, Fin.ext_iff]
    have h1 : Matrix.det (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) = 0 := by
      rw [← hI]
      exact this
    rw [Matrix.det_one] at h1
    exact one_ne_zero h1
