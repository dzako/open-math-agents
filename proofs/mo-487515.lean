import OMAStatements.S_mo_487515
import Mathlib

/-!
Proof for mo-487515: an explicit Cremona map of order 5 on Q(x, y) that stabilizes the curve 11a3.
f(x, y) = ((x + y)(x - y - 1) / D, y(y + 1) / D) with D = x^2 + x y - x - y^2 - 2 y.
f is built on the fraction field from a substitution into the localization at D (injective because the
substitution by f^4 undoes it); the five-fold iterate is the identity by explicit rational identities;
the curve polynomial is prime (monic quadratic in y over Q[x] without a root), which gives the last part.
-/

namespace OMA.P_mo_487515

open OMA.S_mo_487515

abbrev S := MvPolynomial (Fin 2) ℚ
abbrev K := FractionRing S

section polys
variable {R : Type*} [CommRing R]
def n1x (x y : R) : R := (x + y) * (x - y - 1)
def n1y (x y : R) : R := y * (y + 1)
def d1 (x y : R) : R := x ^ 2 + x * y - x - y ^ 2 - y - y
def n2x (x y : R) : R := x * (x + y)
def n2y (x y : R) : R := -((x + y) * (y + 1))
def d2 (x y : R) : R := x ^ 2 + x * y + y ^ 2 + y
def n3x (x y : R) : R := x * (x - y - 1)
def n3y (x y : R) : R := -(x * (x - 1))
def d3 (x y : R) : R := x ^ 2 - x * y - x + y ^ 2 + y
def n4x (x y : R) : R := (x + y) * (x - y - 1)
def n4y (x y : R) : R := -((x - 1) * (x - y - 1))
def d4 (x y : R) : R := x ^ 2 - x * y - x - x - y ^ 2 + 1
def e1 (x y : R) : R := -(y * (x - 1) * (x ^ 2 + x * y + y ^ 2 + y))
def e2 (x y : R) : R := (x - 1) * (x + y) * (x ^ 2 - x * y - x + y ^ 2 + y)
def e3 (x y : R) : R := -(y * (x + y) * (x ^ 2 - x * y - x - x - y ^ 2 + 1))
def e4 (x y : R) : R := -(y * (x - 1) * (x + y))
def e5 (x y : R) : R := (x - 1) * (y + 1) * (x - y - 1)
end polys

section maps
variable {F G Φ : Type*} [CommRing F] [CommRing G] [FunLike Φ F G] [RingHomClass Φ F G]
  (φ : Φ) (a b : F)
theorem map_n1x : φ (n1x a b) = n1x (φ a) (φ b) := by simp [n1x]
theorem map_n1y : φ (n1y a b) = n1y (φ a) (φ b) := by simp [n1y]
theorem map_d1 : φ (d1 a b) = d1 (φ a) (φ b) := by simp [d1]
theorem map_n2x : φ (n2x a b) = n2x (φ a) (φ b) := by simp [n2x]
theorem map_n2y : φ (n2y a b) = n2y (φ a) (φ b) := by simp [n2y]
theorem map_d2 : φ (d2 a b) = d2 (φ a) (φ b) := by simp [d2]
theorem map_n3x : φ (n3x a b) = n3x (φ a) (φ b) := by simp [n3x]
theorem map_n3y : φ (n3y a b) = n3y (φ a) (φ b) := by simp [n3y]
theorem map_d3 : φ (d3 a b) = d3 (φ a) (φ b) := by simp [d3]
theorem map_n4x : φ (n4x a b) = n4x (φ a) (φ b) := by simp [n4x]
theorem map_n4y : φ (n4y a b) = n4y (φ a) (φ b) := by simp [n4y]
theorem map_d4 : φ (d4 a b) = d4 (φ a) (φ b) := by simp [d4]
theorem map_e1 : φ (e1 a b) = e1 (φ a) (φ b) := by simp [e1]
theorem map_e2 : φ (e2 a b) = e2 (φ a) (φ b) := by simp [e2]
theorem map_e3 : φ (e3 a b) = e3 (φ a) (φ b) := by simp [e3]
theorem map_e4 : φ (e4 a b) = e4 (φ a) (φ b) := by simp [e4]
theorem map_e5 : φ (e5 a b) = e5 (φ a) (φ b) := by simp [e5]
end maps

section fld
variable {F : Type*} [Field F] (x y : F)

theorem dsub1 (h : d1 x y ≠ 0) :
    d1 (n1x x y / d1 x y) (n1y x y / d1 x y) = e1 x y / d1 x y ^ 2 := by
  generalize ht : d1 x y = t at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 h)]
  unfold d1 n1x n1y e1
  field_simp
  subst ht
  try unfold d1
  ring

theorem dsub2 (h : d1 x y ≠ 0) :
    d2 (n1x x y / d1 x y) (n1y x y / d1 x y) = e2 x y / d1 x y ^ 2 := by
  generalize ht : d1 x y = t at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 h)]
  unfold d2 n1x n1y e2
  field_simp
  subst ht
  try unfold d1
  ring

theorem dsub3 (h : d1 x y ≠ 0) :
    d3 (n1x x y / d1 x y) (n1y x y / d1 x y) = e3 x y / d1 x y ^ 2 := by
  generalize ht : d1 x y = t at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 h)]
  unfold d3 n1x n1y e3
  field_simp
  subst ht
  try unfold d1
  ring

theorem dsub4 (h : d1 x y ≠ 0) :
    d4 (n1x x y / d1 x y) (n1y x y / d1 x y) = e4 x y / d1 x y ^ 2 := by
  generalize ht : d1 x y = t at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 h)]
  unfold d4 n1x n1y e4
  field_simp
  subst ht
  try unfold d1
  ring

theorem dsub5 (h : d4 x y ≠ 0) :
    d1 (n4x x y / d4 x y) (n4y x y / d4 x y) = e5 x y / d4 x y ^ 2 := by
  generalize ht : d4 x y = t at h ⊢
  rw [eq_div_iff (pow_ne_zero 2 h)]
  unfold d1 n4x n4y e5
  field_simp
  subst ht
  try unfold d4
  ring

theorem step1x (h : d1 x y ≠ 0) (he : e1 x y ≠ 0) (h' : d2 x y ≠ 0) :
    n1x (n1x x y / d1 x y) (n1y x y / d1 x y) / d1 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n2x x y / d2 x y := by
  rw [dsub1 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e1 n2x d2
  field_simp
  subst ht
  try unfold d1
  ring

theorem step1y (h : d1 x y ≠ 0) (he : e1 x y ≠ 0) (h' : d2 x y ≠ 0) :
    n1y (n1x x y / d1 x y) (n1y x y / d1 x y) / d1 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n2y x y / d2 x y := by
  rw [dsub1 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e1 n2y d2
  field_simp
  subst ht
  try unfold d1
  ring

theorem step2x (h : d1 x y ≠ 0) (he : e2 x y ≠ 0) (h' : d3 x y ≠ 0) :
    n2x (n1x x y / d1 x y) (n1y x y / d1 x y) / d2 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n3x x y / d3 x y := by
  rw [dsub2 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e2 n2x n3x d3
  field_simp
  subst ht
  try unfold d1
  ring

theorem step2y (h : d1 x y ≠ 0) (he : e2 x y ≠ 0) (h' : d3 x y ≠ 0) :
    n2y (n1x x y / d1 x y) (n1y x y / d1 x y) / d2 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n3y x y / d3 x y := by
  rw [dsub2 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e2 n2y n3y d3
  field_simp
  subst ht
  try unfold d1
  ring

theorem step3x (h : d1 x y ≠ 0) (he : e3 x y ≠ 0) (h' : d4 x y ≠ 0) :
    n3x (n1x x y / d1 x y) (n1y x y / d1 x y) / d3 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n4x x y / d4 x y := by
  rw [dsub3 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e3 n3x n4x d4
  field_simp
  subst ht
  try unfold d1
  ring

theorem step3y (h : d1 x y ≠ 0) (he : e3 x y ≠ 0) (h' : d4 x y ≠ 0) :
    n3y (n1x x y / d1 x y) (n1y x y / d1 x y) / d3 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      n4y x y / d4 x y := by
  rw [dsub3 x y h, div_eq_div_iff (div_ne_zero he (pow_ne_zero 2 h)) h']
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e3 n3y n4y d4
  field_simp
  subst ht
  try unfold d1
  ring

theorem step4x (h : d1 x y ≠ 0) (he : e4 x y ≠ 0) :
    n4x (n1x x y / d1 x y) (n1y x y / d1 x y) / d4 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      x := by
  rw [dsub4 x y h, div_eq_iff (div_ne_zero he (pow_ne_zero 2 h))]
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e4 n4x
  field_simp
  subst ht
  try unfold d1
  ring

theorem step4y (h : d1 x y ≠ 0) (he : e4 x y ≠ 0) :
    n4y (n1x x y / d1 x y) (n1y x y / d1 x y) / d4 (n1x x y / d1 x y) (n1y x y / d1 x y) =
      y := by
  rw [dsub4 x y h, div_eq_iff (div_ne_zero he (pow_ne_zero 2 h))]
  generalize ht : d1 x y = t at h ⊢
  unfold n1x n1y e4 n4y
  field_simp
  subst ht
  try unfold d1
  ring

theorem inv5x (h : d4 x y ≠ 0) (he : e5 x y ≠ 0) :
    n1x (n4x x y / d4 x y) (n4y x y / d4 x y) / d1 (n4x x y / d4 x y) (n4y x y / d4 x y) =
      x := by
  rw [dsub5 x y h, div_eq_iff (div_ne_zero he (pow_ne_zero 2 h))]
  generalize ht : d4 x y = t at h ⊢
  unfold n4x n4y e5 n1x
  field_simp
  subst ht
  try unfold d4
  ring

theorem inv5y (h : d4 x y ≠ 0) (he : e5 x y ≠ 0) :
    n1y (n4x x y / d4 x y) (n4y x y / d4 x y) / d1 (n4x x y / d4 x y) (n4y x y / d4 x y) =
      y := by
  rw [dsub5 x y h, div_eq_iff (div_ne_zero he (pow_ne_zero 2 h))]
  generalize ht : d4 x y = t at h ⊢
  unfold n4x n4y e5 n1y
  field_simp
  subst ht
  try unfold d4
  ring

end fld

open Polynomial in
theorem no_poly_root (s : ℚ[X]) : s ^ 2 + s ≠ X ^ 3 - X ^ 2 := by
  intro h
  have h3 : (X ^ 3 - X ^ 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  by_cases hs : s.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hs] at h
    have := congrArg natDegree h
    rw [h3, ← C_pow, ← C_add, natDegree_C] at this
    omega
  · have h2 : (s ^ 2).natDegree = 2 * s.natDegree := natDegree_pow s 2
    have h5 : (s ^ 2 + s).natDegree = 2 * s.natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
    have := congrArg natDegree h
    omega

theorem curve_prime : Prime curve11a3 := by
  let e : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
    (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv ℚ 1)
  have heX0 : e (MvPolynomial.X 0) = Polynomial.C (MvPolynomial.X 0) := by
    change MvPolynomial.finSuccEquiv ℚ 1
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0)) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
    exact MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have heX1 : e (MvPolynomial.X 1) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv ℚ 1
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1)) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact MvPolynomial.finSuccEquiv_X_zero
  have hec : e curve11a3 = Polynomial.X ^ 2 + Polynomial.X -
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3 +
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 2 := by
    simp only [curve11a3, map_add, map_sub, map_pow, heX0, heX1]
  have hmon : (Polynomial.X ^ 2 + Polynomial.X -
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3 +
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 2).Monic := by
    monicity!
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X -
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3 +
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 2).natDegree = 2 := by
    compute_degree!
  have hroots : (Polynomial.X ^ 2 + Polynomial.X -
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3 +
      Polynomial.C (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 2).roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def] at hr
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    have := congrArg (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ))) hr
    simp only [map_sub, map_pow, map_add, map_zero, MvPolynomial.aeval_X] at this
    exact no_poly_root (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ)) r)
      (by linear_combination this)
  have hirr := (hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega)
    (by omega)).mpr hroots
  have hirr' : Irreducible (e curve11a3) := by
    rw [hec]
    exact hirr
  exact ((MulEquiv.irreducible_iff e).mp hirr').prime


section curvedefs
variable {R : Type*} [CommRing R]
def cv (x y : R) : R := y ^ 2 + y - x ^ 3 + x ^ 2
def ca (x y : R) : R := -(y * (x - 1) * (x + y))
def c1 (x y : R) : R := n1x x y - x * d1 x y
def c2 (x y : R) : R := n1y x y - y * d1 x y
end curvedefs

section maps2
variable {F G Φ : Type*} [CommRing F] [CommRing G] [FunLike Φ F G] [RingHomClass Φ F G]
  (φ : Φ) (a b : F)
theorem map_cv : φ (cv a b) = cv (φ a) (φ b) := by simp [cv]
theorem map_ca : φ (ca a b) = ca (φ a) (φ b) := by simp [ca]
theorem map_c1 : φ (c1 a b) = c1 (φ a) (φ b) := by simp [c1, n1x, d1]
theorem map_c2 : φ (c2 a b) = c2 (φ a) (φ b) := by simp [c2, n1y, d1]
end maps2

theorem curve_sub {F : Type*} [Field F] (x y : F) (h : d1 x y ≠ 0) :
    cv (n1x x y / d1 x y) (n1y x y / d1 x y) = ca x y / d1 x y ^ 3 * cv x y := by
  generalize ht : d1 x y = t at h ⊢
  unfold cv n1x n1y ca
  field_simp
  subst ht
  try unfold d1
  ring

noncomputable def xK : K := algebraMap S K (MvPolynomial.X 0)
noncomputable def yK : K := algebraMap S K (MvPolynomial.X 1)

theorem algK_ne (p : S) (hp : MvPolynomial.eval ![(-4 : ℚ), 1] p ≠ 0) :
    algebraMap S K p ≠ 0 := by
  intro h
  apply hp
  rw [(IsFractionRing.injective S K) (h.trans (map_zero _).symm), map_zero]

theorem d1K : d1 xK yK ≠ 0 := by
  have := algK_ne (d1 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_d1, d1])
  rwa [map_d1] at this
theorem d2K : d2 xK yK ≠ 0 := by
  have := algK_ne (d2 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_d2, d2])
  rwa [map_d2] at this
theorem d3K : d3 xK yK ≠ 0 := by
  have := algK_ne (d3 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_d3, d3])
  rwa [map_d3] at this
theorem d4K : d4 xK yK ≠ 0 := by
  have := algK_ne (d4 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_d4, d4])
  rwa [map_d4] at this
theorem e1K : e1 xK yK ≠ 0 := by
  have := algK_ne (e1 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_e1, e1])
  rwa [map_e1] at this
theorem e2K : e2 xK yK ≠ 0 := by
  have := algK_ne (e2 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_e2, e2])
  rwa [map_e2] at this
theorem e3K : e3 xK yK ≠ 0 := by
  have := algK_ne (e3 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_e3, e3])
  rwa [map_e3] at this
theorem e4K : e4 xK yK ≠ 0 := by
  have := algK_ne (e4 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_e4, e4])
  rwa [map_e4] at this
theorem e5K : e5 xK yK ≠ 0 := by
  have := algK_ne (e5 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_e5, e5])
  rwa [map_e5] at this
theorem c1K : c1 xK yK ≠ 0 := by
  have := algK_ne (c1 (MvPolynomial.X 0) (MvPolynomial.X 1)) (by norm_num [map_c1, c1, n1x, d1])
  rwa [map_c1] at this

noncomputable def Dp : S := d1 (MvPolynomial.X 0) (MvPolynomial.X 1)

theorem DpK : algebraMap S K Dp = d1 xK yK := map_d1 _ _ _

theorem Dp_ne : Dp ≠ 0 := by
  intro h
  apply d1K
  rw [← DpK, h, map_zero]

abbrev L := Localization.Away Dp

noncomputable def fL : S →ₐ[ℚ] L :=
  MvPolynomial.aeval ![algebraMap S L (n1x (MvPolynomial.X 0) (MvPolynomial.X 1)) *
      IsLocalization.Away.invSelf Dp,
    algebraMap S L (n1y (MvPolynomial.X 0) (MvPolynomial.X 1)) * IsLocalization.Away.invSelf Dp]

theorem fL_x : fL (MvPolynomial.X 0) = algebraMap S L (n1x (MvPolynomial.X 0) (MvPolynomial.X 1)) *
    IsLocalization.Away.invSelf Dp := by
  simp [fL]

theorem fL_y : fL (MvPolynomial.X 1) = algebraMap S L (n1y (MvPolynomial.X 0) (MvPolynomial.X 1)) *
    IsLocalization.Away.invSelf Dp := by
  simp [fL]

theorem unit_pow {T : Type*} [CommRing T] [Algebra ℚ T] (φ : S →ₐ[ℚ] T) (hu : IsUnit (φ Dp)) :
    ∀ y : Submonoid.powers Dp, IsUnit (φ y) := by
  rintro ⟨y, n, rfl⟩
  simp only [map_pow]
  exact hu.pow n

theorem lift_inv {T : Type*} [Field T] [Algebra ℚ T] (φ : L →ₐ[ℚ] T) :
    φ (IsLocalization.Away.invSelf Dp) = (φ (algebraMap S L Dp))⁻¹ := by
  have h := congrArg φ (IsLocalization.Away.mul_invSelf (S := L) Dp)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

noncomputable def jL : L →ₐ[ℚ] K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers Dp) (f := IsScalarTower.toAlgHom ℚ S K)
    (unit_pow _ (isUnit_iff_ne_zero.mpr (by
      rw [IsScalarTower.toAlgHom_apply, DpK]
      exact d1K)))

theorem jL_alg (a : S) : jL (algebraMap S L a) = algebraMap S K a := by
  simp [jL, IsLocalization.lift_eq]

theorem jL_inj : Function.Injective jL := by
  have := IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers Dp) (S := L)
    (jL : L →+* K) (by
      intro a ha
      change jL (algebraMap S L a) = 0 at ha
      rw [jL_alg] at ha
      rw [IsFractionRing.injective S K (ha.trans (map_zero _).symm), map_zero])
  exact this

noncomputable def g0 : S →ₐ[ℚ] K :=
  MvPolynomial.aeval ![n4x xK yK / d4 xK yK, n4y xK yK / d4 xK yK]

theorem g0x : g0 (MvPolynomial.X 0) = n4x xK yK / d4 xK yK := by simp [g0]
theorem g0y : g0 (MvPolynomial.X 1) = n4y xK yK / d4 xK yK := by simp [g0]

theorem g0D : g0 Dp = d1 (n4x xK yK / d4 xK yK) (n4y xK yK / d4 xK yK) := by
  rw [Dp, map_d1, g0x, g0y]

noncomputable def gL : L →ₐ[ℚ] K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers Dp) (f := g0)
    (unit_pow _ (isUnit_iff_ne_zero.mpr (by
      rw [g0D, dsub5 _ _ d4K]
      exact div_ne_zero e5K (pow_ne_zero 2 d4K))))

theorem gL_alg (a : S) : gL (algebraMap S L a) = g0 a := by
  simp [gL, IsLocalization.lift_eq]

theorem comp_eq : gL.comp fL = IsScalarTower.toAlgHom ℚ S K := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [AlgHom.comp_apply, fL_x, map_mul, gL_alg, lift_inv, gL_alg, g0D, map_n1x, g0x, g0y,
      ← div_eq_mul_inv, inv5x _ _ d4K e5K, IsScalarTower.toAlgHom_apply]
    rfl
  · rw [AlgHom.comp_apply, fL_y, map_mul, gL_alg, lift_inv, gL_alg, g0D, map_n1y, g0x, g0y,
      ← div_eq_mul_inv, inv5y _ _ d4K e5K, IsScalarTower.toAlgHom_apply]
    rfl

theorem fL_inj : Function.Injective fL := by
  intro a b h
  have h2 : (gL.comp fL) a = (gL.comp fL) b := by rw [AlgHom.comp_apply, h]; rfl
  rw [comp_eq, IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h2
  exact IsFractionRing.injective S K h2

theorem jf_inj : Function.Injective (jL.comp fL) := fun _ _ h => fL_inj (jL_inj h)

noncomputable def fK : K →ₐ[ℚ] K :=
  IsFractionRing.liftAlgHom (A := S) (K := K) (g := jL.comp fL) jf_inj

theorem fK_alg (a : S) : fK (algebraMap S K a) = jL (fL a) := by
  rw [fK, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem hfx : fK xK = n1x xK yK / d1 xK yK := by
  rw [xK, fK_alg, fL_x, map_mul, jL_alg, lift_inv, jL_alg, DpK, map_n1x, div_eq_mul_inv]
  rfl

theorem hfy : fK yK = n1y xK yK / d1 xK yK := by
  rw [yK, fK_alg, fL_y, map_mul, jL_alg, lift_inv, jL_alg, DpK, map_n1y, div_eq_mul_inv]
  rfl

theorem it1x : fK (n1x xK yK / d1 xK yK) = n2x xK yK / d2 xK yK := by
  rw [map_div₀, map_n1x, map_d1, hfx, hfy]; exact step1x _ _ d1K e1K d2K
theorem it1y : fK (n1y xK yK / d1 xK yK) = n2y xK yK / d2 xK yK := by
  rw [map_div₀, map_n1y, map_d1, hfx, hfy]; exact step1y _ _ d1K e1K d2K
theorem it2x : fK (n2x xK yK / d2 xK yK) = n3x xK yK / d3 xK yK := by
  rw [map_div₀, map_n2x, map_d2, hfx, hfy]; exact step2x _ _ d1K e2K d3K
theorem it2y : fK (n2y xK yK / d2 xK yK) = n3y xK yK / d3 xK yK := by
  rw [map_div₀, map_n2y, map_d2, hfx, hfy]; exact step2y _ _ d1K e2K d3K
theorem it3x : fK (n3x xK yK / d3 xK yK) = n4x xK yK / d4 xK yK := by
  rw [map_div₀, map_n3x, map_d3, hfx, hfy]; exact step3x _ _ d1K e3K d4K
theorem it3y : fK (n3y xK yK / d3 xK yK) = n4y xK yK / d4 xK yK := by
  rw [map_div₀, map_n3y, map_d3, hfx, hfy]; exact step3y _ _ d1K e3K d4K
theorem it4x : fK (n4x xK yK / d4 xK yK) = xK := by
  rw [map_div₀, map_n4x, map_d4, hfx, hfy]; exact step4x _ _ d1K e4K
theorem it4y : fK (n4y xK yK / d4 xK yK) = yK := by
  rw [map_div₀, map_n4y, map_d4, hfx, hfy]; exact step4y _ _ d1K e4K

theorem f5_alg : (fK.comp (fK.comp (fK.comp (fK.comp fK)))).comp (IsScalarTower.toAlgHom ℚ S K) =
    IsScalarTower.toAlgHom ℚ S K := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      show algebraMap S K (MvPolynomial.X 0) = xK from rfl, hfx, it1x, it2x, it3x, it4x]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      show algebraMap S K (MvPolynomial.X 1) = yK from rfl, hfy, it1y, it2y, it3y, it4y]

theorem f5_pt (a : S) : fK (fK (fK (fK (fK (algebraMap S K a))))) = algebraMap S K a := by
  have h := DFunLike.congr_fun f5_alg a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] at h
  exact h

theorem f5' (z : K) : fK (fK (fK (fK (fK z)))) = z := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  rw [map_div₀, map_div₀, map_div₀, map_div₀, map_div₀, f5_pt, f5_pt]

theorem f5 : fK.comp (fK.comp (fK.comp (fK.comp fK))) = AlgHom.id ℚ K := by
  ext z
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
  exact f5' z

noncomputable def fE : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom fK (fK.comp (fK.comp (fK.comp fK))) f5 (AlgHom.ext fun z => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    exact f5' z)

theorem fE_apply (z : K) : fE z = fK z := rfl
theorem fE_symm_apply (z : K) : fE.symm z = fK (fK (fK (fK z))) := rfl

theorem fE_order : orderOf fE = 5 := by
  have := Fact.mk Nat.prime_five
  apply orderOf_eq_prime
  · ext z
    simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, fE_apply, AlgEquiv.one_apply]
    exact f5' z
  · intro h
    have h1 := congrArg (fun e => e xK) h
    simp only [fE_apply, AlgEquiv.one_apply, hfx] at h1
    rw [div_eq_iff d1K] at h1
    apply c1K
    rw [c1, h1]
    ring

theorem not_dvd_a (P p : S) (hP : MvPolynomial.eval ![(0 : ℚ), -1] P = 0)
    (hp : MvPolynomial.eval ![(0 : ℚ), -1] p ≠ 0) : ¬ P ∣ p := by
  rintro ⟨q, rfl⟩
  apply hp
  rw [map_mul, hP, zero_mul]

theorem not_dvd_b (P p : S) (hP : MvPolynomial.eval ![(0 : ℚ), 0] P = 0)
    (hp : MvPolynomial.eval ![(0 : ℚ), 0] p ≠ 0) : ¬ P ∣ p := by
  rintro ⟨q, rfl⟩
  apply hp
  rw [map_mul, hP, zero_mul]
theorem cK : algebraMap S K curve11a3 = cv xK yK := map_cv _ _ _

theorem mainStmt :
    ∃ f : FractionRing (MvPolynomial (Fin 2) ℚ) ≃ₐ[ℚ]
          FractionRing (MvPolynomial (Fin 2) ℚ),
      orderOf f = 5 ∧
      (∀ i : Fin 2, IsRegularAtCurve curve11a3
        (f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X i)))) ∧
      (∀ i : Fin 2, IsRegularAtCurve curve11a3
        (f.symm (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X i)))) ∧
      (∃ a b : MvPolynomial (Fin 2) ℚ, ¬ curve11a3 ∣ a ∧ ¬ curve11a3 ∣ b ∧
        f (algebraMap (MvPolynomial (Fin 2) ℚ) _ curve11a3) =
          (algebraMap (MvPolynomial (Fin 2) ℚ) _ a /
           algebraMap (MvPolynomial (Fin 2) ℚ) _ b) *
          algebraMap (MvPolynomial (Fin 2) ℚ) _ curve11a3) ∧
      ¬ (∃ a b : MvPolynomial (Fin 2) ℚ, ¬ curve11a3 ∣ b ∧
        f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) -
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) =
          (algebraMap (MvPolynomial (Fin 2) ℚ) _ a /
           algebraMap (MvPolynomial (Fin 2) ℚ) _ b) *
          algebraMap (MvPolynomial (Fin 2) ℚ) _ curve11a3) := by
  have hP0 : MvPolynomial.eval ![(0 : ℚ), -1] curve11a3 = 0 := by norm_num [curve11a3]
  have hP1 : MvPolynomial.eval ![(0 : ℚ), 0] curve11a3 = 0 := by norm_num [curve11a3]
  have hD : ¬ curve11a3 ∣ Dp := not_dvd_a _ _ hP0 (by norm_num [Dp, d1])
  refine ⟨fE, fE_order, ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨n1x (MvPolynomial.X 0) (MvPolynomial.X 1), Dp, hD, ?_⟩
      rw [fE_apply]
      change fK xK = _
      rw [hfx, map_n1x, DpK]
      rfl
    · refine ⟨n1y (MvPolynomial.X 0) (MvPolynomial.X 1), Dp, hD, ?_⟩
      rw [fE_apply]
      change fK yK = _
      rw [hfy, map_n1y, DpK]
      rfl
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨n4x (MvPolynomial.X 0) (MvPolynomial.X 1), d4 (MvPolynomial.X 0) (MvPolynomial.X 1),
        not_dvd_b _ _ hP1 (by norm_num [d4]), ?_⟩
      rw [fE_symm_apply]
      change fK (fK (fK (fK xK))) = _
      rw [hfx, it1x, it2x, it3x, map_n4x, map_d4]
      rfl
    · refine ⟨n4y (MvPolynomial.X 0) (MvPolynomial.X 1), d4 (MvPolynomial.X 0) (MvPolynomial.X 1),
        not_dvd_b _ _ hP1 (by norm_num [d4]), ?_⟩
      rw [fE_symm_apply]
      change fK (fK (fK (fK yK))) = _
      rw [hfy, it1y, it2y, it3y, map_n4y, map_d4]
      rfl
  · refine ⟨ca (MvPolynomial.X 0) (MvPolynomial.X 1), Dp ^ 3,
      not_dvd_a _ _ hP0 (by norm_num [ca]), ?_, ?_⟩
    · intro h
      exact hD (curve_prime.dvd_of_dvd_pow h)
    · rw [fE_apply, cK, map_cv, hfx, hfy, curve_sub _ _ d1K, map_pow, DpK, map_ca]
      rfl
  · rintro ⟨a, b, hb, h⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb (dvd_zero _)
    have hbK : algebraMap S K b ≠ 0 := fun h0 =>
      hb0 (IsFractionRing.injective S K (h0.trans (map_zero _).symm))
    rw [fE_apply, cK] at h
    change fK yK - yK = _ at h
    rw [hfy] at h
    have h' : n1y xK yK - yK * d1 xK yK =
        algebraMap S K a / algebraMap S K b * cv xK yK * d1 xK yK := by
      rw [← h, sub_mul, div_mul_cancel₀ _ d1K]
    have key : algebraMap S K (c2 (MvPolynomial.X 0) (MvPolynomial.X 1) * b) =
        algebraMap S K (a * curve11a3 * Dp) := by
      rw [map_mul, map_mul, map_mul, map_c2, cK, DpK]
      change c2 xK yK * algebraMap S K b = algebraMap S K a * cv xK yK * d1 xK yK
      rw [c2, h', div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hbK]
    have key' := IsFractionRing.injective S K key
    have hdvd : curve11a3 ∣ c2 (MvPolynomial.X 0) (MvPolynomial.X 1) * b :=
      ⟨a * Dp, by rw [key']; ring⟩
    rcases curve_prime.dvd_or_dvd hdvd with h1 | h1
    · exact not_dvd_a _ _ hP0 (by norm_num [c2, n1y, d1]) h1
    · exact hb h1

end OMA.P_mo_487515

open OMA.P_mo_487515 in
theorem OMA.solution : type_of% @OMA.S_mo_487515.main := mainStmt
