import OMAStatements.S_mo_219837
import Mathlib

open Matrix Filter Topology Asymptotics

namespace OMA.Aux219837

def na (v : Fin 4 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2
def nb (v : Fin 4 → ℝ) : ℝ := v 2 ^ 2 + v 3 ^ 2
def Q (v : Fin 4 → ℝ) : ℝ := na v ^ 2 + na v * nb v + nb v ^ 2
noncomputable def f (v : Fin 4 → ℝ) : ℝ := √(√(Q v))

lemma na_nonneg (v : Fin 4 → ℝ) : 0 ≤ na v := by unfold na; positivity
lemma nb_nonneg (v : Fin 4 → ℝ) : 0 ≤ nb v := by unfold nb; positivity
lemma Q_nonneg (v : Fin 4 → ℝ) : 0 ≤ Q v := by
  unfold Q; have := na_nonneg v; have := nb_nonneg v; positivity

lemma vec_eq_zero {v : Fin 4 → ℝ} (h : na v + nb v = 0) : v = 0 := by
  unfold na nb at h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  funext i; fin_cases i <;> simp [h0, h1, h2, h3]

lemma nab_pos {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < na v + nb v := by
  rcases (add_nonneg (na_nonneg v) (nb_nonneg v)).lt_or_eq with h | h
  · exact h
  · exact absurd (vec_eq_zero h.symm) hv

lemma Q_pos {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < Q v := by
  have h := nab_pos hv
  have ha := na_nonneg v
  have hb := nb_nonneg v
  unfold Q; nlinarith [mul_pos h h, sq_nonneg (na v), sq_nonneg (nb v)]

lemma sqrt_le_one_iff' {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1 ↔ x ≤ 1 := by
  constructor
  · intro h; nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  · intro h; calc √x ≤ √1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one

lemma sqrt_lt_one_iff' {x : ℝ} (_hx : 0 ≤ x) : √x < 1 ↔ x < 1 := by
  rw [Real.sqrt_lt' one_pos]; norm_num

lemma sqrt_eq_one_iff' {x : ℝ} (hx : 0 ≤ x) : √x = 1 ↔ x = 1 := by
  constructor
  · intro h; nlinarith [Real.sq_sqrt hx]
  · intro h; rw [h, Real.sqrt_one]

lemma f_le_one_iff (v : Fin 4 → ℝ) : f v ≤ 1 ↔ Q v ≤ 1 := by
  unfold f
  rw [sqrt_le_one_iff' (Real.sqrt_nonneg _), sqrt_le_one_iff' (Q_nonneg v)]

lemma f_lt_one_iff (v : Fin 4 → ℝ) : f v < 1 ↔ Q v < 1 := by
  unfold f
  rw [sqrt_lt_one_iff' (Real.sqrt_nonneg _), sqrt_lt_one_iff' (Q_nonneg v)]

lemma f_eq_one_iff (v : Fin 4 → ℝ) : f v = 1 ↔ Q v = 1 := by
  unfold f
  rw [sqrt_eq_one_iff' (Real.sqrt_nonneg _), sqrt_eq_one_iff' (Q_nonneg v)]

lemma f_sq (v : Fin 4 → ℝ) : f v ^ 2 = √(Q v) := Real.sq_sqrt (Real.sqrt_nonneg _)

lemma f_zero : f 0 = 0 := by simp [f, Q, na, nb]

lemma f_pos {v : Fin 4 → ℝ} (hv : v ≠ 0) : 0 < f v := by
  unfold f; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (Q_pos hv))

lemma Q_smul (c : ℝ) (v : Fin 4 → ℝ) : Q (c • v) = c ^ 4 * Q v := by
  simp only [Q, na, nb, Pi.smul_apply, smul_eq_mul]; ring

lemma f_smul (c : ℝ) (v : Fin 4 → ℝ) : f (c • v) = |c| * f v := by
  unfold f; rw [Q_smul]
  have h1 : √(c ^ 4 * Q v) = c ^ 2 * √(Q v) := by
    rw [Real.sqrt_mul (by positivity), show c ^ 4 = (c ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

lemma abs_le_f_of (v : Fin 4 → ℝ) (t : ℝ) (key : t ^ 4 ≤ Q v) : |t| ≤ f v := by
  have : |t| = √(√(t ^ 4)) := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [this]; exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt key)

lemma abs_le_f (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ f v := by
  have ha := na_nonneg v
  have hb := nb_nonneg v
  have hab := mul_nonneg ha hb
  have s0 := sq_nonneg (v 0)
  have s1 := sq_nonneg (v 1)
  have s2 := sq_nonneg (v 2)
  have s3 := sq_nonneg (v 3)
  have k0 : v 0 ^ 4 ≤ Q v := by
    unfold Q na nb at *; nlinarith [mul_nonneg s0 s1, sq_nonneg (v 1 ^ 2)]
  have k1 : v 1 ^ 4 ≤ Q v := by
    unfold Q na nb at *; nlinarith [mul_nonneg s0 s1, sq_nonneg (v 0 ^ 2)]
  have k2 : v 2 ^ 4 ≤ Q v := by
    unfold Q na nb at *; nlinarith [mul_nonneg s2 s3, sq_nonneg (v 3 ^ 2)]
  have k3 : v 3 ^ 4 ≤ Q v := by
    unfold Q na nb at *; nlinarith [mul_nonneg s2 s3, sq_nonneg (v 2 ^ 2)]
  fin_cases i
  exacts [abs_le_f_of v _ k0, abs_le_f_of v _ k1, abs_le_f_of v _ k2, abs_le_f_of v _ k3]

lemma cvx_aux {u X Y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hu0 : 0 ≤ u)
    (hu : u ≤ s * X + t * Y) : u ^ 2 ≤ s * X ^ 2 + t * Y ^ 2 := by
  have h1 : u ^ 2 ≤ (s * X + t * Y) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h2 : s * X ^ 2 + t * Y ^ 2 - (s * X + t * Y) ^ 2 = s * t * (X - Y) ^ 2 := by
    have : t = 1 - s := by linarith
    subst this; ring
  nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (X - Y))]

lemma Q_alt (v : Fin 4 → ℝ) : Q v = ((na v + nb v) ^ 2 + na v ^ 2 + nb v ^ 2) / 2 := by
  unfold Q; ring

lemma na_comb (x y : Fin 4 → ℝ) (s t : ℝ) (hst : s + t = 1) :
    na (s • x + t • y) + s * t * na (x - y) = s * na x + t * na y := by
  have : t = 1 - s := by linarith
  subst this
  simp only [na, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma nb_comb (x y : Fin 4 → ℝ) (s t : ℝ) (hst : s + t = 1) :
    nb (s • x + t • y) + s * t * nb (x - y) = s * nb x + t * nb y := by
  have : t = 1 - s := by linarith
  subst this
  simp only [nb, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma Q_convex {x y : Fin 4 → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    Q (s • x + t • y) ≤ s * Q x + t * Q y := by
  have hA := na_comb x y s t hst
  have hB := nb_comb x y s t hst
  have hst0 := mul_nonneg hs ht
  have hA' : na (s • x + t • y) ≤ s * na x + t * na y := by
    nlinarith [mul_nonneg hst0 (na_nonneg (x - y))]
  have hB' : nb (s • x + t • y) ≤ s * nb x + t * nb y := by
    nlinarith [mul_nonneg hst0 (nb_nonneg (x - y))]
  have e1 := cvx_aux hs ht hst (na_nonneg _) hA'
  have e2 := cvx_aux hs ht hst (nb_nonneg _) hB'
  have e3 := cvx_aux hs ht hst (add_nonneg (na_nonneg (s • x + t • y)) (nb_nonneg _))
    (show na (s • x + t • y) + nb (s • x + t • y) ≤ s * (na x + nb x) + t * (na y + nb y) by
      linarith)
  rw [Q_alt, Q_alt x, Q_alt y]
  nlinarith [e1, e2, e3]

lemma Q_mid_lt {x y : Fin 4 → ℝ} (hxy : x ≠ y) :
    Q ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (Q x + Q y) / 2 := by
  have hA := na_comb x y (1 / 2) (1 / 2) (by norm_num)
  have hB := nb_comb x y (1 / 2) (1 / 2) (by norm_num)
  have hpos : 0 < na (x - y) + nb (x - y) := nab_pos (sub_ne_zero.2 hxy)
  have hna := na_nonneg (x - y)
  have hnb := nb_nonneg (x - y)
  have hA' : na ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ 1 / 2 * na x + 1 / 2 * na y := by
    nlinarith
  have hB' : nb ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ 1 / 2 * nb x + 1 / 2 * nb y := by
    nlinarith
  have hN : na ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + nb ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
      < 1 / 2 * (na x + nb x) + 1 / 2 * (na y + nb y) := by nlinarith
  have e1 := cvx_aux (by norm_num) (by norm_num) (by norm_num) (na_nonneg _) hA'
  have e2 := cvx_aux (by norm_num) (by norm_num) (by norm_num) (nb_nonneg _) hB'
  have e3 := cvx_aux (X := na x + nb x) (Y := na y + nb y) (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (na_nonneg x) (nb_nonneg x)))
      (mul_nonneg (by norm_num) (add_nonneg (na_nonneg y) (nb_nonneg y)))) le_rfl
  have hN2 : (na ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + nb ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ^ 2
      < (1 / 2 * (na x + nb x) + 1 / 2 * (na y + nb y)) ^ 2 :=
    pow_lt_pow_left₀ hN (add_nonneg (na_nonneg _) (nb_nonneg _)) two_ne_zero
  rw [Q_alt, Q_alt x, Q_alt y]
  nlinarith [e1, e2, e3, hN2]

lemma f_subadd (x y : Fin 4 → ℝ) : f (x + y) ≤ f x + f y := by
  by_cases hx : x = 0
  · subst hx; simp [f_zero]
  by_cases hy : y = 0
  · subst hy; simp [f_zero]
  have hfx : 0 < f x := f_pos hx
  have hfy : 0 < f y := f_pos hy
  have hx1 : Q ((f x)⁻¹ • x) = 1 := by
    rw [← f_eq_one_iff, f_smul, abs_of_pos (inv_pos.2 hfx), inv_mul_cancel₀ hfx.ne']
  have hy1 : Q ((f y)⁻¹ • y) = 1 := by
    rw [← f_eq_one_iff, f_smul, abs_of_pos (inv_pos.2 hfy), inv_mul_cancel₀ hfy.ne']
  have hst : 0 < f x + f y := by positivity
  have hcomb : (f x + f y)⁻¹ • (x + y) = (f x / (f x + f y)) • ((f x)⁻¹ • x)
      + (f y / (f x + f y)) • ((f y)⁻¹ • y) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hQle : Q ((f x + f y)⁻¹ • (x + y)) ≤ 1 := by
    rw [hcomb]
    calc _ ≤ f x / (f x + f y) * Q ((f x)⁻¹ • x) + f y / (f x + f y) * Q ((f y)⁻¹ • y) :=
          Q_convex (by positivity) (by positivity) (by field_simp)
      _ = 1 := by rw [hx1, hy1]; field_simp
  have h2 := (f_le_one_iff _).2 hQle
  rw [f_smul, abs_of_pos (inv_pos.2 hst)] at h2
  have h3 : f (x + y) = (f x + f y) * ((f x + f y)⁻¹ * f (x + y)) := by
    field_simp
  rw [h3]
  calc (f x + f y) * ((f x + f y)⁻¹ * f (x + y)) ≤ (f x + f y) * 1 := by gcongr
    _ = f x + f y := mul_one _

lemma f_strict (x y : Fin 4 → ℝ) (hx : f x ≤ 1) (hy : f y ≤ 1) (hxy : x ≠ y) :
    f ((1 / 2 : ℝ) • (x + y)) < 1 := by
  rw [f_lt_one_iff, smul_add]
  rw [f_le_one_iff] at hx hy
  have := Q_mid_lt hxy
  linarith

lemma Q_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n Q := by
  unfold Q na nb
  fun_prop

lemma f_contDiffAt {v : Fin 4 → ℝ} (hv : v ≠ 0) {n : WithTop ℕ∞} : ContDiffAt ℝ n f v := by
  have hQ := Q_pos hv
  have h1 : ContDiffAt ℝ n (fun w => √(Q w)) v := (Q_contDiff.contDiffAt).sqrt hQ.ne'
  exact h1.sqrt (Real.sqrt_pos.2 hQ).ne'

theorem det_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    det A = A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3
        + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3
        + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3
        + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2
        + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

/-- generic osculating matrix with parameters a b. -/
def kv (a b : ℝ) : Fin 4 → ℝ := ![2 * a + b, 2 * a + b, a + 2 * b, a + 2 * b]

def sv : Fin 4 → Fin 4 → ℝ := ![![2, 2, 1, 1], ![2, 2, 1, 1], ![1, 1, 2, 2], ![1, 1, 2, 2]]

def ev : Fin 4 → Fin 4 → ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

noncomputable def Ag (a b : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => x i * x j * (sv i j - kv a b i * kv a b j / 2) + ev i j * kv a b i / 2

set_option maxRecDepth 20000 in
theorem det_Ag (a b : ℝ) (x : Fin 4 → ℝ) :
    det (Ag a b x) = ((2 * a + b) * (a + 2 * b) / 4) *
      ((2 * a + b) * (a + 2 * b) / 4 + (a + 2 * b) / 2 * (2 - (2 * a + b) ^ 2 / 2) * (x 0 ^ 2 + x 1 ^ 2)
        + (2 * a + b) / 2 * (2 - (a + 2 * b) ^ 2 / 2) * (x 2 ^ 2 + x 3 ^ 2)
        + ((2 - (2 * a + b) ^ 2 / 2) * (2 - (a + 2 * b) ^ 2 / 2) - (1 - (2 * a + b) * (a + 2 * b) / 2) ^ 2)
          * (x 0 ^ 2 + x 1 ^ 2) * (x 2 ^ 2 + x 3 ^ 2)) := by
  rw [det_four]
  simp only [Ag, Matrix.of_apply, kv, sv, ev, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring


open OMA.S_mo_219837 (quad IsOsculating)

noncomputable def A0 (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Ag (na x) (nb x) x

noncomputable def qf (a b al be A B : ℝ) : ℝ :=
  (al + be) ^ 2 + al ^ 2 + be ^ 2 - ((2 * a + b) * al + (a + 2 * b) * be) ^ 2 / 2
    + ((2 * a + b) * A + (a + 2 * b) * B) / 2

lemma quad_Ag (a b : ℝ) (x w : Fin 4 → ℝ) :
    quad (Ag a b x) w = qf a b (x 0 * w 0 + x 1 * w 1) (x 2 * w 2 + x 3 * w 3) (na w) (nb w) := by
  simp only [quad, Ag, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply, kv, sv, ev,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, qf, na, nb]
  ring

lemma sv_symm (i j : Fin 4) : sv j i = sv i j := by
  fin_cases i <;> fin_cases j <;> simp [sv]

lemma ev_symm (a b : ℝ) (i j : Fin 4) : ev j i * kv a b j = ev i j * kv a b i := by
  fin_cases i <;> fin_cases j <;> simp [ev, kv]

lemma Ag_herm (a b : ℝ) (x : Fin 4 → ℝ) : (Ag a b x).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [Ag, Matrix.of_apply, star_trivial]
  rw [sv_symm, ev_symm]
  ring

lemma A0_posDef {x : Fin 4 → ℝ} (hQ : Q x = 1) : (A0 x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Ag_herm _ _ _) ?_
  intro w hw
  have hs : star w = w := by ext i; simp
  rw [hs]
  change 0 < quad (A0 x) w
  rw [A0, quad_Ag]
  have hx : x ≠ 0 := by
    rintro rfl; simp [Q, na, nb] at hQ
  have hxp := nab_pos hx
  have hwp := nab_pos hw
  have ha := na_nonneg x
  have hb := nb_nonneg x
  have hA := na_nonneg w
  have hB := nb_nonneg w
  have hQ' : na x ^ 2 + na x * nb x + nb x ^ 2 = 1 := hQ
  set a := na x
  set b := nb x
  set al := x 0 * w 0 + x 1 * w 1
  set be := x 2 * w 2 + x 3 * w 3
  have key : qf a b al be (na w) (nb w) =
      ((((a + b) * 2 * al - a * 2 * (al + be)) ^ 2 + ((a + b) * 2 * be - b * 2 * (al + be)) ^ 2
        + (a * 2 * be - b * 2 * al) ^ 2) / 8
      + ((a + b) * (na w + nb w) + a * na w + b * nb w) / 2) := by
    unfold qf
    linear_combination (-2 * (al ^ 2 + al * be + be ^ 2)) * hQ'
  rw [key]
  have h1 : 0 < (a + b) * (na w + nb w) := mul_pos hxp hwp
  have h2 := mul_nonneg ha hA
  have h3 := mul_nonneg hb hB
  positivity

lemma A0_det_lt {x : Fin 4 → ℝ} (hQ : Q x = 1) : (A0 x).det < 1 := by
  rw [A0, det_Ag, show x 0 ^ 2 + x 1 ^ 2 = na x from rfl, show x 2 ^ 2 + x 3 ^ 2 = nb x from rfl]
  have ha := na_nonneg x
  have hb := nb_nonneg x
  have hQ' : na x ^ 2 + na x * nb x + nb x ^ 2 = 1 := hQ
  set a := na x
  set b := nb x
  have h1 : (2 * a + b) * (a + 2 * b) / 4 *
      ((2 * a + b) * (a + 2 * b) / 4 + (a + 2 * b) / 2 * (2 - (2 * a + b) ^ 2 / 2) * a
        + (2 * a + b) / 2 * (2 - (a + 2 * b) ^ 2 / 2) * b
        + ((2 - (2 * a + b) ^ 2 / 2) * (2 - (a + 2 * b) ^ 2 / 2) - (1 - (2 * a + b) * (a + 2 * b) / 2) ^ 2)
          * a * b) = (2 + 3 * a * b) * (2 + 9 * a * b) / 16 := by
    linear_combination (-(4 * a ^ 4 + 32 * a ^ 3 * b + 63 * a ^ 2 * b ^ 2 - 2 * a ^ 2
      + 32 * a * b ^ 3 - 14 * a * b + 4 * b ^ 4 - 2 * b ^ 2 - 2) / 8) * hQ'
  rw [h1]
  have hab : a * b ≤ 1 / 3 := by nlinarith [sq_nonneg (a - b)]
  have hab0 := mul_nonneg ha hb
  nlinarith


lemma amgm4 (l : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ l i) (hs : ∑ i, l i ≤ 4) : ∏ i, l i ≤ 1 := by
  rw [Fin.prod_univ_four]
  rw [Fin.sum_univ_four] at hs
  have a0 := h0 0
  have a1 := h0 1
  have a2 := h0 2
  have a3 := h0 3
  have e1 : l 0 * l 1 ≤ ((l 0 + l 1) / 2) ^ 2 := by nlinarith [sq_nonneg (l 0 - l 1)]
  have e2 : l 2 * l 3 ≤ ((l 2 + l 3) / 2) ^ 2 := by nlinarith [sq_nonneg (l 2 - l 3)]
  have e3 : (l 0 + l 1) / 2 * ((l 2 + l 3) / 2) ≤ 1 := by
    nlinarith [sq_nonneg ((l 0 + l 1) / 2 - (l 2 + l 3) / 2)]
  have e4 : 0 ≤ (l 0 + l 1) / 2 * ((l 2 + l 3) / 2) := by positivity
  calc l 0 * l 1 * l 2 * l 3 = (l 0 * l 1) * (l 2 * l 3) := by ring
    _ ≤ ((l 0 + l 1) / 2) ^ 2 * ((l 2 + l 3) / 2) ^ 2 :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = ((l 0 + l 1) / 2 * ((l 2 + l 3) / 2)) ^ 2 := by ring
    _ ≤ 1 := by nlinarith

lemma det_le_one_of_psd (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.PosSemidef)
    (hd : ∀ i, M i i ≤ 1) : M.det ≤ 1 := by
  rw [hM.1.det_eq_prod_eigenvalues]
  have htr := hM.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at htr ⊢
  apply amgm4 _ (fun i => hM.eigenvalues_nonneg i)
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  linarith [hd 0, hd 1, hd 2, hd 3]

lemma det_ge_one (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.PosDef) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hTd : T.det = 1) (hT : ∀ y, quad A y ≤ 1 → f (T *ᵥ y) ≤ 1) : 1 ≤ A.det := by
  have hpos := hA.det_pos
  have hAu : IsUnit A.det := hpos.ne'.isUnit
  have hB : (A⁻¹).PosDef := hA.inv
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  have hdiag : ∀ i, (T * A⁻¹ * Tᵀ) i i ≤ 1 := by
    intro i
    set r : Fin 4 → ℝ := fun j => T i j with hr_def
    have hr : r ≠ 0 := by
      intro h0
      have : T.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i (fun j => congrFun h0 j)
      rw [hTd] at this
      exact one_ne_zero this
    set m := r ⬝ᵥ (A⁻¹ *ᵥ r) with hm_def
    have hm : 0 < m := by
      have := hB.dotProduct_mulVec_pos hr
      have hs : star r = r := by ext j; simp
      rwa [hs] at this
    have hMii : (T * A⁻¹ * Tᵀ) i i = m := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, hm_def, hr_def,
        Fin.sum_univ_four]
      ring
    rw [hMii]
    set y := (√m)⁻¹ • (A⁻¹ *ᵥ r) with hy_def
    have hsq : √m * √m = m := Real.mul_self_sqrt hm.le
    have hsp : 0 < √m := Real.sqrt_pos.2 hm
    have h1 : A *ᵥ (A⁻¹ *ᵥ r) = r := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have hqy : quad A y = 1 := by
      unfold quad
      rw [hy_def, Matrix.mulVec_smul, h1, smul_dotProduct, dotProduct_smul,
        dotProduct_comm (A⁻¹ *ᵥ r) r, ← hm_def]
      simp only [smul_eq_mul]
      field_simp
      linarith
    have hfy := hT y hqy.le
    have hcoord := abs_le_f (T *ᵥ y) i
    have hTy : (T *ᵥ y) i = √m := by
      change r ⬝ᵥ y = √m
      rw [hy_def, dotProduct_smul, ← hm_def, smul_eq_mul]
      field_simp
      linarith
    rw [hTy] at hcoord
    have h3 : √m ≤ 1 := le_trans (le_abs_self _) (hcoord.trans hfy)
    nlinarith
  have hMpsd : (T * A⁻¹ * Tᵀ).PosSemidef := by
    have := hB.posSemidef.mul_mul_conjTranspose_same T
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hdet := det_le_one_of_psd _ hMpsd hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hTd, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv'] at hdet
  simp only [one_mul, mul_one] at hdet
  exact (inv_le_one₀ hpos).1 hdet


lemma quad_single (M : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) : quad M (Pi.single i 1) = M i i := by
  simp [quad, single_dotProduct]

lemma quad_single_add (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    quad M (Pi.single i 1 + Pi.single j 1) = M i i + M i j + M j i + M j j := by
  simp only [quad, Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct, dotProduct_add,
    single_dotProduct, Matrix.col_apply, one_mul]
  ring

lemma quad_expand (M : Matrix (Fin 4) (Fin 4) ℝ) (x w : Fin 4 → ℝ) (t : ℝ) :
    quad M (x + t • w) + quad M (x + (-t) • w) = 2 * quad M x + 2 * t ^ 2 * quad M w := by
  simp only [quad, dotProduct, mulVec, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma quad_zero_of_littleO (M : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (h : (fun y => quad M y) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2)) (w : Fin 4 → ℝ) :
    quad M w = 0 := by
  have hx0 : quad M x = 0 := h.isBigO.eq_zero_of_norm_pow (by norm_num)
  have key : ∀ ε > 0, |quad M w| ≤ ε * ‖w‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def hε)
    set t := δ / (2 * (‖w‖ + 1)) with ht_def
    have ht : 0 < t := by positivity
    have hn1 : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hn2 : ‖(-t) • w‖ = t * ‖w‖ := by rw [neg_smul, norm_neg, hn1]
    have htw : t * ‖w‖ < δ := by
      have h1 : t * ‖w‖ ≤ t * (‖w‖ + 1) := by nlinarith [norm_nonneg w]
      have h2 : t * (‖w‖ + 1) = δ / 2 := by rw [ht_def]; field_simp
      linarith
    have b1 := hball (show dist (x + t • w) x < δ by
      rw [dist_eq_norm, add_sub_cancel_left, hn1]; exact htw)
    have b2 := hball (show dist (x + (-t) • w) x < δ by
      rw [dist_eq_norm, add_sub_cancel_left, hn2]; exact htw)
    simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_pow, abs_norm] at b1 b2
    rw [hn1] at b1
    rw [hn2] at b2
    have hexp := quad_expand M x w t
    rw [hx0] at hexp
    have h3 : |2 * t ^ 2 * quad M w| ≤ 2 * t ^ 2 * (ε * ‖w‖ ^ 2) := by
      have : 2 * t ^ 2 * quad M w = quad M (x + t • w) + quad M (x + (-t) • w) := by linarith
      rw [this]
      calc |quad M (x + t • w) + quad M (x + (-t) • w)|
          ≤ |quad M (x + t • w)| + |quad M (x + (-t) • w)| := abs_add_le _ _
        _ ≤ ε * (t * ‖w‖) ^ 2 + ε * (t * ‖w‖) ^ 2 := add_le_add b1 b2
        _ = 2 * t ^ 2 * (ε * ‖w‖ ^ 2) := by ring
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t ^ 2)] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  by_contra hne
  have hq : 0 < |quad M w| := abs_pos.2 hne
  have h4 := key (|quad M w| / (2 * (‖w‖ ^ 2 + 1))) (by positivity)
  have h5 : |quad M w| / (2 * (‖w‖ ^ 2 + 1)) * ‖w‖ ^ 2 < |quad M w| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖w‖]
  linarith

lemma osc_unique {A : Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ} (hA : IsOsculating f A x)
    (h0 : IsOsculating f (A0 x) x) : A = A0 x := by
  have hlo : (fun y => quad (A - A0 x) y) =o[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
    refine (h0.2.sub hA.2).congr_left (fun y => ?_)
    simp only [quad, Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hz := quad_zero_of_littleO (A - A0 x) x hlo
  have hsA : ∀ i j, A j i = A i j := by
    intro i j
    have := hA.1.1.apply i j
    simpa using this
  have hs0 : ∀ i j, A0 x j i = A0 x i j := by
    intro i j
    have := (Ag_herm (na x) (nb x) x).apply i j
    simpa [A0] using this
  have hd : ∀ i, (A - A0 x) i i = 0 := fun i => by
    have := hz (Pi.single i 1); rwa [quad_single] at this
  ext i j
  have h2 := hz (Pi.single i 1 + Pi.single j 1)
  rw [quad_single_add, hd i, hd j] at h2
  simp only [Matrix.sub_apply] at h2 ⊢
  rw [hsA i j, hs0 i j] at h2
  linarith


def du (x y : Fin 4 → ℝ) : ℝ := x 0 * (y 0 - x 0) + x 1 * (y 1 - x 1)
def dv (x y : Fin 4 → ℝ) : ℝ := x 2 * (y 2 - x 2) + x 3 * (y 3 - x 3)
def dU (x y : Fin 4 → ℝ) : ℝ := (y 0 - x 0) * (y 0 - x 0) + (y 1 - x 1) * (y 1 - x 1)
def dV (x y : Fin 4 → ℝ) : ℝ := (y 2 - x 2) * (y 2 - x 2) + (y 3 - x 3) * (y 3 - x 3)

def Lx (a b u v : ℝ) : ℝ := (2 * a + b) * u + (a + 2 * b) * v

noncomputable def S2x (a b u v U V : ℝ) : ℝ :=
  (u + v) * (u + v) + u * u + v * v + 1 / 2 * ((a + b) * (U + V) + a * U + b * V)
    - 1 / 2 * (Lx a b u v * Lx a b u v)

noncomputable def Rx (a b u v U V : ℝ) : ℝ :=
  2 * ((u + v) * (U + V) + u * U + v * V) + 1 / 2 * ((U + V) * (U + V) + U * U + V * V)
    - 2 * (Lx a b u v * S2x a b u v U V) - S2x a b u v U V * S2x a b u v U V

lemma alg_q (a b u v U V : ℝ) (hQ : a ^ 2 + a * b + b ^ 2 = 1) :
    qf a b (a + u) (b + v) (a + 2 * u + U) (b + 2 * v + V)
      = 1 + (Lx a b u v + S2x a b u v U V) := by
  unfold qf S2x Lx
  linear_combination (-2 * a ^ 2 - 2 * a * b - 4 * a * u - 2 * a * v - 2 * b ^ 2 - 2 * b * u
    - 4 * b * v + 1) * hQ

lemma alg_R (a b u v U V : ℝ) (hQ : a ^ 2 + a * b + b ^ 2 = 1) :
    (a + 2 * u + U) ^ 2 + (a + 2 * u + U) * (b + 2 * v + V) + (b + 2 * v + V) ^ 2
      - (1 + (Lx a b u v + S2x a b u v U V)) ^ 2 = Rx a b u v U V := by
  unfold Rx S2x Lx
  linear_combination hQ

lemma link_al (x y : Fin 4 → ℝ) : x 0 * y 0 + x 1 * y 1 = na x + du x y := by
  unfold na du; ring
lemma link_be (x y : Fin 4 → ℝ) : x 2 * y 2 + x 3 * y 3 = nb x + dv x y := by
  unfold nb dv; ring
lemma link_na (x y : Fin 4 → ℝ) : na y = na x + 2 * du x y + dU x y := by
  unfold na du dU; ring
lemma link_nb (x y : Fin 4 → ℝ) : nb y = nb x + 2 * dv x y + dV x y := by
  unfold nb dv dV; ring

lemma quad_A0_eq {x : Fin 4 → ℝ} (hQ : Q x = 1) (y : Fin 4 → ℝ) :
    quad (A0 x) y = 1 + (Lx (na x) (nb x) (du x y) (dv x y)
      + S2x (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y)) := by
  rw [A0, quad_Ag, link_al, link_be, link_na x y, link_nb x y]
  exact alg_q _ _ _ _ _ _ hQ

lemma Q_y_eq {x : Fin 4 → ℝ} (hQ : Q x = 1) (y : Fin 4 → ℝ) :
    Q y - (1 + (Lx (na x) (nb x) (du x y) (dv x y)
      + S2x (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y))) ^ 2
      = Rx (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y) := by
  have e : Q y = (na x + 2 * du x y + dU x y) ^ 2 + (na x + 2 * du x y + dU x y)
      * (nb x + 2 * dv x y + dV x y) + (nb x + 2 * dv x y + dV x y) ^ 2 := by
    unfold Q; rw [link_na x y, link_nb x y]
  rw [e]
  exact alg_R _ _ _ _ _ _ hQ

lemma Ocoord (x : Fin 4 → ℝ) (i : Fin 4) :
    (fun y : Fin 4 → ℝ => y i - x i) =O[𝓝 x] (fun y => ‖y - x‖ ^ 1) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
  rw [pow_one, one_mul, norm_norm]
  have := norm_le_pi_norm (y - x) i
  rwa [Pi.sub_apply] at this

lemma Omul {x : Fin 4 → ℝ} {f g : (Fin 4 → ℝ) → ℝ} {m n k : ℕ} (hk : m + n = k)
    (hf : f =O[𝓝 x] fun y => ‖y - x‖ ^ m) (hg : g =O[𝓝 x] fun y => ‖y - x‖ ^ n) :
    (fun y => f y * g y) =O[𝓝 x] fun y => ‖y - x‖ ^ k := by
  subst hk
  exact (hf.mul hg).congr_right (fun y => (pow_add _ m n).symm)

lemma Omono {x : Fin 4 → ℝ} {f : (Fin 4 → ℝ) → ℝ} {m n : ℕ} (hmn : m < n)
    (hf : f =O[𝓝 x] fun y => ‖y - x‖ ^ n) : f =O[𝓝 x] fun y => ‖y - x‖ ^ m :=
  hf.trans (isLittleO_pow_sub_pow_sub x hmn).isBigO

lemma O_du (x : Fin 4 → ℝ) : (fun y => du x y) =O[𝓝 x] (fun y => ‖y - x‖ ^ 1) :=
  ((Ocoord x 0).const_mul_left (x 0)).add ((Ocoord x 1).const_mul_left (x 1))
lemma O_dv (x : Fin 4 → ℝ) : (fun y => dv x y) =O[𝓝 x] (fun y => ‖y - x‖ ^ 1) :=
  ((Ocoord x 2).const_mul_left (x 2)).add ((Ocoord x 3).const_mul_left (x 3))
lemma O_dU (x : Fin 4 → ℝ) : (fun y => dU x y) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) :=
  (Omul (by norm_num) (Ocoord x 0) (Ocoord x 0)).add (Omul (by norm_num) (Ocoord x 1) (Ocoord x 1))
lemma O_dV (x : Fin 4 → ℝ) : (fun y => dV x y) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) :=
  (Omul (by norm_num) (Ocoord x 2) (Ocoord x 2)).add (Omul (by norm_num) (Ocoord x 3) (Ocoord x 3))

lemma O_L (x : Fin 4 → ℝ) (a b : ℝ) :
    (fun y => Lx a b (du x y) (dv x y)) =O[𝓝 x] (fun y => ‖y - x‖ ^ 1) :=
  ((O_du x).const_mul_left _).add ((O_dv x).const_mul_left _)

lemma O_S2 (x : Fin 4 → ℝ) (a b : ℝ) :
    (fun y => S2x a b (du x y) (dv x y) (dU x y) (dV x y)) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have huv := (O_du x).add (O_dv x)
  have hUV := (O_dU x).add (O_dV x)
  have t1 := Omul (k := 2) (by norm_num) huv huv
  have t2 := Omul (k := 2) (by norm_num) (O_du x) (O_du x)
  have t3 := Omul (k := 2) (by norm_num) (O_dv x) (O_dv x)
  have t4 := (((hUV.const_mul_left (a + b)).add ((O_dU x).const_mul_left a)).add
    ((O_dV x).const_mul_left b)).const_mul_left (1 / 2)
  have t5 := (Omul (k := 2) (by norm_num) (O_L x a b) (O_L x a b)).const_mul_left (1 / 2)
  exact (((t1.add t2).add t3).add t4).sub t5

lemma O_R (x : Fin 4 → ℝ) (a b : ℝ) :
    (fun y => Rx a b (du x y) (dv x y) (dU x y) (dV x y)) =O[𝓝 x] (fun y => ‖y - x‖ ^ 3) := by
  have huv := (O_du x).add (O_dv x)
  have hUV := (O_dU x).add (O_dV x)
  have t1 := (((Omul (k := 3) (by norm_num) huv hUV).add (Omul (k := 3) (by norm_num) (O_du x) (O_dU x))).add
    (Omul (k := 3) (by norm_num) (O_dv x) (O_dV x))).const_mul_left 2
  have t2 := Omono (by norm_num : 3 < 4) ((((Omul (k := 4) (by norm_num) hUV hUV).add
    (Omul (k := 4) (by norm_num) (O_dU x) (O_dU x))).add
    (Omul (k := 4) (by norm_num) (O_dV x) (O_dV x))).const_mul_left (1 / 2))
  have t3 := (Omul (k := 3) (by norm_num) (O_L x a b) (O_S2 x a b)).const_mul_left 2
  have t4 := Omono (by norm_num : 3 < 4) (Omul (k := 4) (by norm_num) (O_S2 x a b) (O_S2 x a b))
  exact ((t1.add t2).sub t3).sub t4

lemma A0_osc {x : Fin 4 → ℝ} (hQ : Q x = 1) : IsOsculating f (A0 x) x := by
  refine ⟨A0_posDef hQ, ?_⟩
  have hQ' : na x ^ 2 + na x * nb x + nb x ^ 2 = 1 := hQ
  set g : (Fin 4 → ℝ) → ℝ := fun y => Lx (na x) (nb x) (du x y) (dv x y)
    + S2x (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y) with hg
  have hgO : g =O[𝓝 x] (fun y => ‖y - x‖ ^ 1) :=
    (O_L x (na x) (nb x)).add (Omono (by norm_num : 1 < 2) (O_S2 x (na x) (nb x)))
  have hT : Tendsto g (𝓝 x) (𝓝 0) := by
    refine hgO.trans_tendsto ?_
    simpa using tendsto_norm_sub_self x
  have hev : ∀ᶠ y in 𝓝 x, |g y| < 1 / 2 := by
    filter_upwards [hT (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with y hy
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  have hbound : ∀ᶠ y in 𝓝 x, ‖f y ^ 2 - quad (A0 x) y‖
      ≤ 2 * ‖Rx (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y)‖ := by
    filter_upwards [hev] with y hy
    rw [f_sq, quad_A0_eq hQ, ← Q_y_eq hQ]
    have hs : 0 ≤ √(Q y) := Real.sqrt_nonneg _
    have hss : √(Q y) ^ 2 = Q y := Real.sq_sqrt (Q_nonneg y)
    have hq2 : 1 / 2 < 1 + g y := by have := (abs_lt.1 hy).1; linarith
    change ‖√(Q y) - (1 + g y)‖ ≤ 2 * ‖Q y - (1 + g y) ^ 2‖
    have hfac : Q y - (1 + g y) ^ 2 = (√(Q y) - (1 + g y)) * (√(Q y) + (1 + g y)) := by
      rw [show (√(Q y) - (1 + g y)) * (√(Q y) + (1 + g y)) = √(Q y) ^ 2 - (1 + g y) ^ 2 by ring,
        hss]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac,
      abs_mul, abs_of_pos (by linarith : 0 < √(Q y) + (1 + g y))]
    nlinarith [abs_nonneg (√(Q y) - (1 + g y))]
  have h1 : (fun y => f y ^ 2 - quad (A0 x) y) =O[𝓝 x]
      (fun y => Rx (na x) (nb x) (du x y) (dv x y) (dU x y) (dV x y)) := IsBigO.of_bound 2 hbound
  exact (h1.trans (O_R x (na x) (nb x))).trans_isLittleO
    (isLittleO_pow_sub_pow_sub x (by norm_num : 2 < 3))

end OMA.Aux219837

open OMA.Aux219837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219837.main) := by
  intro h
  have hcont : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ := fun v hv =>
    (f_contDiffAt (Set.mem_compl_singleton_iff.1 hv)).contDiffWithinAt
  obtain ⟨x, hx, A, hA, T, hT⟩ := h 4 (by norm_num) f hcont (fun y hy => f_pos hy) f_zero
    (fun c y => f_smul c y) f_subadd (fun x y hx hy hxy => f_strict x y hx hy hxy)
    (fun x hx => ⟨A0 x, A0_osc ((f_eq_one_iff x).1 hx)⟩)
  have hQx := (f_eq_one_iff x).1 hx
  have hAeq := osc_unique hA (A0_osc hQx)
  have h1 := det_ge_one A hA.1 (T : Matrix (Fin 4) (Fin 4) ℝ)
    (Matrix.SpecialLinearGroup.det_coe T) hT
  rw [hAeq] at h1
  linarith [A0_det_lt hQx]
