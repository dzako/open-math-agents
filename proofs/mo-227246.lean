import OMAStatements.S_mo_227246
import Mathlib

namespace OMA.W208

/-- the row embedding: position 0 goes to row p, position a ≥ 1 to row a + 2 -/
def rowEmb (m r p : ℕ) (hp : p ≤ 2) (hr : r + 2 ≤ m) (hpm : p < m) : Fin r ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun a => ⟨if a.val = 0 then p else a.val + 2, by
      split_ifs
      · exact hpm
      · have := a.isLt; omega⟩)
    (by
      intro a b hab
      have hab' : a.val < b.val := hab
      show (if a.val = 0 then p else a.val + 2) < (if b.val = 0 then p else b.val + 2)
      split_ifs <;> omega)

theorem rowEmb_val (m r p : ℕ) (hp : p ≤ 2) (hr : r + 2 ≤ m) (hpm : p < m) (a : Fin r) :
    (rowEmb m r p hp hr hpm a).val = if a.val = 0 then p else a.val + 2 := rfl

theorem agree_card {m r : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hr : 0 < r)
    (hD : OMA.S_mo_227246.DistinctFrom A r) (hm : r + 2 ≤ m) (p q : Fin m)
    (hp : p.val ≤ 2) (hq : q.val ≤ 2) (hpq : p ≠ q) :
    (Finset.univ.filter (fun c => A p c = A q c)).card < r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hcon
  let j : Fin r ↪o Fin m := J.orderEmbOfFin hJc
  let i := rowEmb m r p.val hp hm p.isLt
  let i' := rowEmb m r q.val hq hm q.isLt
  have hsub : A.submatrix i j = A.submatrix i' j := by
    ext a b
    simp only [Matrix.submatrix_apply]
    have hjb : j b ∈ J := Finset.orderEmbOfFin_mem J hJc b
    have hjb' := hJ hjb
    simp only [Finset.mem_filter] at hjb'
    by_cases ha : a.val = 0
    · have e1 : i a = p := by
        apply Fin.ext; simp only [i, rowEmb_val, ha, if_true]
      have e2 : i' a = q := by
        apply Fin.ext; simp only [i', rowEmb_val, ha, if_true]
      rw [e1, e2]; exact hjb'.2
    · have e : i a = i' a := by
        apply Fin.ext; simp only [i, i', rowEmb_val, ha, if_false]
      rw [e]
  have := (hD r le_rfl i j i' j hsub).1
  have h0 := congrArg (fun e => (e ⟨0, hr⟩ : Fin m).val) this
  simp only [i, i', rowEmb_val, if_true] at h0
  exact hpq (Fin.ext h0)

theorem part1 (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (hr : 0 < r)
    (hB : OMA.S_mo_227246.Binary A) (hD : OMA.S_mo_227246.DistinctFrom A r) :
    m ≤ 3 * r + 3 := by
  by_contra hcon
  push Not at hcon
  have hm : r + 2 ≤ m := by omega
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, by omega⟩
  let p2 : Fin m := ⟨2, by omega⟩
  have h01 := agree_card A hr hD hm p0 p1 (by simp [p0]) (by simp [p1])
    (by simp [p0, p1, Fin.ext_iff])
  have h02 := agree_card A hr hD hm p0 p2 (by simp [p0]) (by simp [p2])
    (by simp [p0, p2, Fin.ext_iff])
  have h12 := agree_card A hr hD hm p1 p2 (by simp [p1]) (by simp [p2])
    (by simp [p1, p2, Fin.ext_iff])
  have hcov : (Finset.univ : Finset (Fin m)) ⊆
      (Finset.univ.filter (fun c => A p0 c = A p1 c)) ∪
      (Finset.univ.filter (fun c => A p0 c = A p2 c)) ∪
      (Finset.univ.filter (fun c => A p1 c = A p2 c)) := by
    intro c _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hB p0 c with h0 | h0 <;> rcases hB p1 c with h1 | h1 <;>
      rcases hB p2 c with h2 | h2 <;> simp [h0, h1, h2]
  have := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le
    ((Finset.univ.filter (fun c => A p0 c = A p1 c)) ∪
      (Finset.univ.filter (fun c => A p0 c = A p2 c)))
    (Finset.univ.filter (fun c => A p1 c = A p2 c))
  have hu2 := Finset.card_union_le
      (Finset.univ.filter (fun c => A p0 c = A p1 c))
      (Finset.univ.filter (fun c => A p0 c = A p2 c))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

end OMA.W208

theorem OMA.solution : type_of% @OMA.S_mo_227246.main := by
  refine ⟨OMA.W208.part1, ?_⟩
  intro γ hγ0 hγ1
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - γ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 12, Filter.eventually_ge_atTop 1] with n hn hn1
  rintro ⟨m, A, hrank, hB, hD⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hnpos γ
  have hr : 0 < ⌈(n : ℝ) ^ γ⌉₊ := Nat.ceil_pos.mpr hpow
  have h1 := OMA.W208.part1 m _ A hr hB hD
  have h2 : A.rank ≤ m := by
    have := Matrix.rank_le_width A
    simpa using this
  have hceil : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one hpow.le
  have hnm : (n : ℝ) ≤ 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 := by
    rw [hrank] at h2
    have : n ≤ 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 := h2.trans h1
    exact_mod_cast this
  have hsplit : (n : ℝ) = (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) := by
    rw [← Real.rpow_add hnpos]; simp
  have hn12 : (n : ℝ) ≥ 12 := by
    have h1' : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hn1) hγ0.le
    nlinarith
  nlinarith
