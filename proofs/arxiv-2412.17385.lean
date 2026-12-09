import OMAStatements.S_arxiv_2412_17385
import Mathlib

open Metric

theorem OMA.key {L : Type} [NormedField L] [IsUltrametricDist L] (K : Subfield L)
    (h : ∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) (z : L) (hz : z ∉ K) (k : L)
    (hk : k ∈ K) : infDist z (K : Set L) < ‖z - k‖ := by
  have hne : z - k ≠ 0 := by
    intro h0; apply hz; rw [sub_eq_zero.mp h0]; exact hk
  obtain ⟨k', hk'⟩ := h (z - k) hne
  have hmem : k + (k' : L) ∈ (K : Set L) := K.add_mem hk k'.2
  calc infDist z (K : Set L) ≤ dist z (k + k') := infDist_le_dist_of_mem hmem
    _ = ‖z - k - k'‖ := by rw [dist_eq_norm]; ring_nf
    _ < ‖z - k‖ := hk'

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_17385.main := by
  intro L _ _ K _ x y a b h hx hy hd
  have hne : (K : Set L).Nonempty := ⟨0, K.zero_mem⟩
  rw [dist_eq_norm] at hd
  have ha : (a : L) ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul, zero_add] at hd
    have := OMA.key K h y hy b b.2
    linarith
  have hapos : 0 < ‖(a : L)‖ := norm_pos_iff.mpr ha
  -- step 2
  have s2 : infDist y (K : Set L) ≤ ‖(a : L)‖ * infDist x (K : Set L) := by
    rw [← div_le_iff₀' hapos]
    rw [le_infDist hne]
    intro k'' hk''
    rw [div_le_iff₀' hapos, dist_eq_norm]
    by_contra hlt
    rw [not_le] at hlt
    have hk : (a : L) * k'' + b ∈ K := K.add_mem (K.mul_mem a.2 hk'') b.2
    have e1 : ‖(a : L)‖ * ‖x - k''‖ = ‖((a : L) * x + b) - ((a : L) * k'' + b)‖ := by
      rw [← norm_mul]; ring_nf
    have hkey := OMA.key K h y hy _ hk
    have := IsUltrametricDist.norm_add_le_max (y - ((a : L) * x + b))
      (((a : L) * x + b) - ((a : L) * k'' + b))
    have e2 : y - ((a : L) * x + b) + (((a : L) * x + b) - ((a : L) * k'' + b))
        = y - ((a : L) * k'' + b) := by ring
    rw [e2] at this
    have : ‖y - ((a : L) * k'' + b)‖ ≤ infDist y (K : Set L) := by
      refine this.trans (max_le hd ?_)
      linarith
    linarith
  -- step 3
  have s3 : ‖(a : L)‖ * infDist x (K : Set L) ≤ infDist y (K : Set L) := by
    rw [le_infDist hne]
    intro k hk
    rw [dist_eq_norm]
    have hk'' : (k - b) / (a : L) ∈ K := K.div_mem (K.sub_mem hk b.2) a.2
    have h1 : infDist x (K : Set L) ≤ ‖x - (k - b) / (a : L)‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hk''
    have e1 : ‖(a : L)‖ * ‖x - (k - b) / (a : L)‖ = ‖((a : L) * x + b) - k‖ := by
      rw [← norm_mul]; congr 1; field_simp; ring
    have := IsUltrametricDist.norm_add_le_max (((a : L) * x + b) - y) (y - k)
    have e2 : ((a : L) * x + b) - y + (y - k) = ((a : L) * x + b) - k := by ring
    rw [e2] at this
    have hkey := OMA.key K h y hy k hk
    have hn : ‖((a : L) * x + b) - y‖ = ‖y - ((a : L) * x + b)‖ := norm_sub_rev _ _
    calc ‖(a : L)‖ * infDist x (K : Set L) ≤ ‖(a : L)‖ * ‖x - (k - b) / (a : L)‖ :=
          mul_le_mul_of_nonneg_left h1 hapos.le
      _ = ‖((a : L) * x + b) - k‖ := e1
      _ ≤ ‖y - k‖ := this.trans (max_le (by linarith) le_rfl)
  -- step 4
  have hcl : IsClosed (K : Set L) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace K›).isClosed
  have hdx : 0 < infDist x (K : Set L) := (hcl.notMem_iff_infDist_pos hne).mp hx
  rw [eq_div_iff hdx.ne']
  linarith
