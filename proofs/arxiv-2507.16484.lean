import OMAStatements.S_arxiv_2507_16484
import Mathlib

namespace P250716484
open OMA.S_arxiv_2507_16484

lemma dA : diagonalOffset 4 = 3 := by decide +kernel

lemma dB : diagonalOffset 3 = 2 := by decide +kernel

def Amat (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 2, 2, 0; 2, 1 + 3 * t, 0, t; 2, 0, -1, 0; 0, t, 0, 1 + 2 * t]

lemma herm (t : ℝ) : (Amat t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Amat, Matrix.conjTranspose_apply]

lemma eig_iff (t : ℝ) (x : Vec) (l : ℝ) :
    eig t x l ↔ (2 * (x 1 + x 2) = l * x 0 ∧
      2 * x 0 + (1 + 3 * t) * x 1 + t * x 3 = l * x 1 ∧
      2 * x 0 - x 2 = l * x 2 ∧
      t * x 1 + (1 + 2 * t) * x 3 = l * x 3) := by
  unfold eig
  simp only [dA, dB]
  push_cast
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, ?_, h2, ?_⟩
    · linarith
    · linarith
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, ?_, h2, ?_⟩
    · linarith
    · linarith

lemma eig_of (t : ℝ) (x : Vec) (l : ℝ) (h : Matrix.mulVec (Amat t) x = l • x) : eig t x l := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [Amat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  rw [eig_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma tail_eq (t : ℝ) : tail t = ![2, t, 0, 0] := by
  unfold tail
  rw [dA, dB]
  norm_num

lemma dot_tail (t : ℝ) (v : Vec) : dot (tail t) v = 2 * v 0 + t * v 1 := by
  rw [tail_eq]
  simp [dot, Fin.sum_univ_four]

lemma dot_self (v : Vec) : dot v v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  simp [dot, Fin.sum_univ_four]; ring

lemma lift_apply (x : Vec) : lift x 0 = x 0 ∧ lift x 1 = x 1 + x 3 ∧ lift x 2 = x 2 ∧ lift x 3 = 0 := by
  simp [lift]

lemma lbound (t a b c d l : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (e0 : 2 * (b + c) = l * a) (e1 : 2 * a + (1 + 3 * t) * b + t * d = l * b)
    (e2 : 2 * a - c = l * c) (e3 : t * b + (1 + 2 * t) * d = l * d) : l ^ 2 ≤ 20 := by
  have hsq : l ^ 2 = (l * a) ^ 2 + (l * b) ^ 2 + (l * c) ^ 2 + (l * d) ^ 2 := by
    have : l ^ 2 = l ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by rw [hn, mul_one]
    rw [this]; ring
  rw [hsq, ← e0, ← e1, ← e2, ← e3]
  have q1 : (2 * (b + c)) ^ 2 ≤ 8 * (b ^ 2 + c ^ 2) := by nlinarith only [sq_nonneg (b - c)]
  have q2 : (2 * a + (1 + 3 * t) * b + t * d) ^ 2 ≤
      3 * (4 * a ^ 2 + (1 + 3 * t) ^ 2 * b ^ 2 + t ^ 2 * d ^ 2) := by
    nlinarith only [sq_nonneg (2 * a - (1 + 3 * t) * b), sq_nonneg (2 * a - t * d),
      sq_nonneg ((1 + 3 * t) * b - t * d)]
  have q3 : (2 * a - c) ^ 2 ≤ 2 * (4 * a ^ 2 + c ^ 2) := by nlinarith only [sq_nonneg (2 * a + c)]
  have q4 : (t * b + (1 + 2 * t) * d) ^ 2 ≤ 2 * (t ^ 2 * b ^ 2 + (1 + 2 * t) ^ 2 * d ^ 2) := by
    nlinarith only [sq_nonneg (t * b - (1 + 2 * t) * d)]
  have r1 : (1 + 3 * t) ^ 2 ≤ 2 := by nlinarith only [ht0, ht]
  have r2 : (1 + 2 * t) ^ 2 ≤ 2 := by nlinarith only [ht0, ht]
  have r3 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht]
  have hb2 := sq_nonneg b
  have hd2 := sq_nonneg d
  have hbb : (1 + 3 * t) ^ 2 * b ^ 2 ≤ 2 * b ^ 2 := mul_le_mul_of_nonneg_right r1 hb2
  have hdd : (1 + 2 * t) ^ 2 * d ^ 2 ≤ 2 * d ^ 2 := mul_le_mul_of_nonneg_right r2 hd2
  have htb : t ^ 2 * b ^ 2 ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right r3 hb2
  have htd : t ^ 2 * d ^ 2 ≤ 1 * d ^ 2 := mul_le_mul_of_nonneg_right r3 hd2
  linarith only [q1, q2, q3, q4, hbb, hdd, htb, htd, hn, sq_nonneg a, sq_nonneg c, hb2, hd2]

lemma abound (t a b c d : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (hadm : (2 * a + t * (b + d)) ^ 2 ≤ (1 / 10000) ^ 2 * (a ^ 2 + (b + d) ^ 2 + c ^ 2 + 0 ^ 2)) :
    |a| ≤ 1 / 8000 := by
  have hw : (b + d) ^ 2 ≤ 2 := by
    nlinarith only [sq_nonneg (b - d), sq_nonneg a, sq_nonneg c, hn]
  have hw' : |b + d| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hw]
  have hS : a ^ 2 + (b + d) ^ 2 + c ^ 2 + 0 ^ 2 ≤ 2 := by
    nlinarith only [sq_nonneg (b - d), hn]
  have hy2 : (2 * a + t * (b + d)) ^ 2 ≤ 2 / 10000 ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ (1 / 10000) ^ 2)
    linarith only [this, hadm]
  have hy : |2 * a + t * (b + d)| ≤ 3 / 20000 := by
    rw [abs_le]; constructor <;> nlinarith only [hy2]
  have htw : |t * (b + d)| ≤ 1 / 10000 := by
    rw [abs_mul, abs_of_pos ht0]
    nlinarith only [abs_nonneg (b + d), hw', ht, ht0]
  have h2 : |2 * a| ≤ 1 / 4000 := by
    have := abs_sub (2 * a + t * (b + d)) (t * (b + d))
    simp only [add_sub_cancel_right] at this
    linarith
  rw [abs_mul] at h2; norm_num at h2; linarith

lemma cbound (t a b c d l : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384)
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (hl : l ^ 2 ≤ 20) (ha : |a| ≤ 1 / 8000)
    (e0 : 2 * (b + c) = l * a) (e1 : 2 * a + (1 + 3 * t) * b + t * d = l * b)
    (e2 : 2 * a - c = l * c) :
    |c| ≤ 1 / 900 ∧ |b| ≤ 1 / 710 := by
  have hl' : |l| ≤ 9 / 2 := by
    rw [abs_le]; constructor <;> nlinarith only [hl]
  have key : (2 + 3 * t) * c = 4 * a + t * d - (l - 1 - 3 * t) * (l * a) / 2 := by
    linear_combination (-1 : ℝ) * e1 + (-1 : ℝ) * e2 - ((l - 1 - 3 * t) / 2) * e0
  have hP : |l * a| ≤ 9 / 16000 := by
    rw [abs_mul]
    calc |l| * |a| ≤ 9 / 2 * (1 / 8000) :=
          mul_le_mul hl' ha (abs_nonneg _) (by norm_num)
      _ = 9 / 16000 := by norm_num
  have hQ : |l - 1 - 3 * t| ≤ 23 / 4 := by
    rw [abs_le] at hl' ⊢; constructor <;> linarith
  have hR : |(l - 1 - 3 * t) * (l * a)| ≤ 207 / 64000 := by
    rw [abs_mul]
    calc |l - 1 - 3 * t| * |l * a| ≤ 23 / 4 * (9 / 16000) :=
          mul_le_mul hQ hP (abs_nonneg _) (by norm_num)
      _ = 207 / 64000 := by norm_num
  have hd1 : |d| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, hn]
  have htd : |t * d| ≤ 1 / 16384 := by
    rw [abs_mul, abs_of_pos ht0]; nlinarith only [abs_nonneg d, hd1, ht, ht0]
  have hc : |c| ≤ 1 / 900 := by
    have h3 : |(2 + 3 * t) * c| ≤ 4 * (1 / 8000) + 1 / 16384 + 207 / 64000 / 2 := by
      rw [key]
      have e := abs_sub (4 * a + t * d) ((l - 1 - 3 * t) * (l * a) / 2)
      have f := abs_add_le (4 * a) (t * d)
      rw [abs_div, abs_two] at e
      have g : |4 * a| = 4 * |a| := by rw [abs_mul]; norm_num
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 + 3 * t)] at h3
    nlinarith only [h3, abs_nonneg c, ht0]
  refine ⟨hc, ?_⟩
  have hb' : b = l * a / 2 - c := by linarith
  rw [hb']
  rw [abs_le] at hP hc ⊢
  constructor <;> linarith

/-- An admissible unit eigenvector is close to the fourth coordinate vector. -/
lemma near (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384) (x : Vec) (l : ℝ) (he : eig t x l)
    (hn : dot x x = 1)
    (hadm : dot (tail t) (lift x) ^ 2 ≤ (1 / 10000) ^ 2 * dot (lift x) (lift x)) :
    x 0 ^ 2 ≤ 1 / 50000000 ∧ x 1 ^ 2 ≤ 1 / 500000 ∧ x 2 ^ 2 ≤ 1 / 800000 ∧
      999 / 1000 ≤ x 3 ^ 2 := by
  rw [eig_iff] at he
  obtain ⟨e0, e1, e2, e3⟩ := he
  rw [dot_self] at hn
  obtain ⟨l0, l1, l2, l3⟩ := lift_apply x
  rw [dot_tail, dot_self, l0, l1, l2, l3] at hadm
  have hl := lbound t _ _ _ _ l ht0 ht hn e0 e1 e2 e3
  have ha := abound t _ _ _ _ ht0 ht hn hadm
  obtain ⟨hc, hb⟩ := cbound t _ _ _ _ l ht0 ht hn hl ha e0 e1 e2
  have sa : x 0 ^ 2 ≤ 1 / 50000000 := by
    have := sq_abs (x 0); nlinarith only [abs_nonneg (x 0), this, ha]
  have sb : x 1 ^ 2 ≤ 1 / 500000 := by
    have := sq_abs (x 1); nlinarith only [abs_nonneg (x 1), this, hb]
  have sc : x 2 ^ 2 ≤ 1 / 800000 := by
    have := sq_abs (x 2); nlinarith only [abs_nonneg (x 2), this, hc]
  refine ⟨sa, sb, sc, ?_⟩
  linarith

lemma two_adm (x y : Vec)
    (hx : x 0 ^ 2 ≤ 1 / 50000000 ∧ x 1 ^ 2 ≤ 1 / 500000 ∧ x 2 ^ 2 ≤ 1 / 800000 ∧
      999 / 1000 ≤ x 3 ^ 2)
    (hy : y 0 ^ 2 ≤ 1 / 50000000 ∧ y 1 ^ 2 ≤ 1 / 500000 ∧ y 2 ^ 2 ≤ 1 / 800000 ∧
      999 / 1000 ≤ y 3 ^ 2) (h : dot x y = 0) : False := by
  simp only [dot, Fin.sum_univ_four] at h
  obtain ⟨x0, x1, x2, x3⟩ := hx
  obtain ⟨y0, y1, y2, y3⟩ := hy
  have e3 : (x 3 * y 3) ^ 2 ≥ 998 / 1000 := by
    rw [mul_pow]; nlinarith
  have e0 : (x 0 * y 0) ^ 2 ≤ 1 / 50000000 := by
    rw [mul_pow]; nlinarith [sq_nonneg (x 0), sq_nonneg (y 0)]
  have e1 : (x 1 * y 1) ^ 2 ≤ 1 / 500000 := by
    rw [mul_pow]; nlinarith [sq_nonneg (x 1), sq_nonneg (y 1)]
  have e2 : (x 2 * y 2) ^ 2 ≤ 1 / 800000 := by
    rw [mul_pow]; nlinarith [sq_nonneg (x 2), sq_nonneg (y 2)]
  have hs : x 3 * y 3 = -(x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by linarith
  rw [hs, neg_sq] at e3
  nlinarith [sq_nonneg (x 0 * y 0 - x 1 * y 1), sq_nonneg (x 0 * y 0 - x 2 * y 2),
    sq_nonneg (x 1 * y 1 - x 2 * y 2)]

lemma no_within (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 16384) (s : Fin 4 → Vec) (l : Fin 4 → ℝ)
    (he : ∀ i, eig t (s i) (l i)) (ho : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0)
    (I : Finset (Fin 4)) : ¬ within t (1 / 10000) s I := by
  rintro ⟨h1, v, hv, hvc⟩
  have adm : ∀ j ∈ I, (s j) 0 ^ 2 ≤ 1 / 50000000 ∧ (s j) 1 ^ 2 ≤ 1 / 500000 ∧
      (s j) 2 ^ 2 ≤ 1 / 800000 ∧ 999 / 1000 ≤ (s j) 3 ^ 2 := by
    intro j hj
    refine near t ht0 ht (s j) (l j) (he j) (by simpa using ho j j) (h1 _ ?_)
    apply Submodule.subset_span
    exact ⟨s j, ⟨j, hj, rfl⟩, rfl⟩
  rcases I.eq_empty_or_nonempty with hI | ⟨i, hi⟩
  · subst hI
    simp at hv
    subst hv
    simp [dot, current, Fin.sum_univ_four] at hvc
    norm_num at hvc
  have hle : Submodule.span ℝ (lift '' (s '' (I : Set (Fin 4)))) ≤ Submodule.span ℝ {lift (s i)} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hji : j = i := by
      by_contra hne
      exact two_adm (s j) (s i) (adm j hj) (adm i hi) (by rw [ho j i, if_neg hne])
    subst hji
    exact Submodule.subset_span rfl
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle hv)
  obtain ⟨a0, a1, a2, a3⟩ := adm i hi
  obtain ⟨l0, l1, l2, l3⟩ := lift_apply (s i)
  rw [dot_self] at hvc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, l0, l1, l2, l3, current] at hvc
  simp at hvc
  set w := s i 1 + s i 3
  have hw : w ^ 2 ≥ 99 / 100 := by
    have hb : |s i 1| ≤ 1 / 700 := by
      rw [abs_le]; constructor <;> nlinarith
    have hd : 3 / 4 ≤ |s i 3| := by
      have := sq_abs (s i 3); nlinarith [abs_nonneg (s i 3)]
    have : 3 / 4 - 1 / 700 ≤ |w| := by
      have := abs_sub w (s i 1)
      rw [show w - s i 1 = s i 3 by simp only [w]; ring] at this
      linarith
    have := sq_abs w; nlinarith [abs_nonneg w]
  have hcw2 : (c * s i 2 - 1) ^ 2 ≤ 1 / 10000 ^ 2 := by nlinarith [sq_nonneg (c * s i 0), sq_nonneg (c * w)]
  have hcw1 : (c * w) ^ 2 ≤ 1 / 10000 ^ 2 := by nlinarith [sq_nonneg (c * s i 0), sq_nonneg (c * s i 2 - 1)]
  have hc2 : c ^ 2 ≤ 1 / 10000 ^ 2 * (100 / 99) := by
    rw [mul_pow] at hcw1; nlinarith [sq_nonneg c]
  have hge : c * s i 2 ≥ 1 / 2 := by nlinarith
  have : (c * s i 2) ^ 2 ≤ 1 / 10000 ^ 2 * (100 / 99) * (1 / 800000) := by
    rw [mul_pow]; exact mul_le_mul hc2 a2 (sq_nonneg _) (by positivity)
  nlinarith

end P250716484

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  intro h
  unfold OMA.S_arxiv_2507_16484.continuationBounds at h
  obtain ⟨m0, hm⟩ := h
  have hm' := hm (max 14 m0) le_rfl
  simp only at hm'
  have ht0 : (0 : ℝ) < (1 / 2) ^ (max 14 m0) := by positivity
  have ht : ((1 : ℝ) / 2) ^ (max 14 m0) ≤ 1 / 16384 := by
    calc ((1 : ℝ) / 2) ^ (max 14 m0) ≤ (1 / 2) ^ 14 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      _ = 1 / 16384 := by norm_num
  set t : ℝ := (1 / 2) ^ (max 14 m0)
  have hA := P250716484.herm t
  obtain ⟨I, hI⟩ := hm' (fun i k => hA.eigenvectorBasis i k) hA.eigenvalues
    (fun i => P250716484.eig_of t _ _ (hA.mulVec_eigenvectorBasis i))
    (fun i j => by
      have := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      rw [← this]
      simp [OMA.S_arxiv_2507_16484.dot, dotProduct, mul_comm])
  exact P250716484.no_within t ht0 ht _ _
    (fun i => P250716484.eig_of t _ _ (hA.mulVec_eigenvectorBasis i))
    (fun i j => by
      have := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      rw [← this]
      simp [OMA.S_arxiv_2507_16484.dot, dotProduct, mul_comm]) I hI
