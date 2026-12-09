import OMAStatements.S_oeis_a275452

/-!
Diagonale rationnelle pour A275452, énoncé de @ColeBallard.
Le résultat d'existence a été établi par Abdelaziz, Koutschan et Maillard
puis étudié par Bostan et Yurkevich. Ici W=x+y ; le coefficient diagonal
de H(W) se déduit d'un seul coefficient univarié et d'un facteur binomial.
-/
namespace ChristolDiagonal
open MvPowerSeries Finset
noncomputable section

abbrev B := MvPowerSeries (Fin 2) ℚ
def W : B := X 0 + X 1
def basis (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem basis_inj {i j k l : ℕ} : basis i j = basis k l ↔ i=k ∧ j=l := by
  constructor
  · intro h
    have h₀ := DFunLike.congr_fun h (0 : Fin 2)
    have h₁ := DFunLike.congr_fun h (1 : Fin 2)
    simpa [basis] using And.intro h₀ h₁
  · rintro ⟨rfl,rfl⟩
    rfl

theorem coeff_term (i j n c : ℕ) :
    coeff (basis n n) ((X 0 : B)^i * X 1^j * (c : B)) =
    if i=n ∧ j=n then (c : ℚ) else 0 := by
  rw [← map_natCast (C : ℚ →+* B) c, coeff_mul_C, X_pow_eq, X_pow_eq,
    monomial_mul_monomial, coeff_monomial]
  change (if basis n n = basis i j then (1:ℚ)*1 else 0) * (c:ℚ) = _
  by_cases hh : basis n n = basis i j
  · obtain ⟨h₁,h₂⟩ := basis_inj.mp hh
    simp [hh, h₁.symm, h₂.symm]
  · have hh' : ¬ (i=n ∧ j=n) := fun h => hh (basis_inj.mpr ⟨h.1.symm,h.2.symm⟩)
    simp [hh,hh']

theorem coeff_pow_W (m n : ℕ) :
    coeff (basis n n) (W^m) = if m=2*n then (m.choose n : ℚ) else 0 := by
  classical
  rw [W,add_pow,map_sum]
  simp_rw [coeff_term]
  by_cases hm : m=2*n
  · subst m
    rw [if_pos rfl,Finset.sum_eq_single n]
    · simp [show 2*n-n=n by omega]
    · intro k _ hne
      simp [hne]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    have hk' := mem_range.mp hk
    omega

theorem subst_W : PowerSeries.HasSubst W := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  simp [W]

theorem coeff_subst_W (f : PowerSeries ℚ) (n : ℕ) :
    coeff (basis n n) (PowerSeries.subst W f) = (2*n).choose n * PowerSeries.coeff (2*n) f := by
  rw [PowerSeries.coeff_subst subst_W]
  simp_rw [coeff_pow_W]
  rw [finsum_eq_single _ (2*n)]
  · simp [mul_comm]
  · intro k hk
    simp [hk]

/-- Dénominateur du changement de variable cubique. -/
def cubic {A : Type*} [Ring A] (w : A) : A := 3+3*w+w^2

abbrev P₃ := MvPolynomial (Fin 3) ℚ
abbrev T₃ := MvPowerSeries (Fin 3) ℚ
def W₃ : P₃ := MvPolynomial.X (0 : Fin 2).succ + MvPolynomial.X (1 : Fin 2).succ
def numerator : P₃ := 3*cubic W₃
def denominator : P₃ := (cubic W₃)^2 - MvPolynomial.X 0 * (27*(1+W₃)^9)

theorem denom_zero : MvPolynomial.constantCoeff denominator = 9 := by
  norm_num [denominator,W₃,cubic,map_ofNat]

def geom (v y : B) : PowerSeries B := PowerSeries.mk fun n => 3*v*(y*v^2)^n

theorem geom_equation (d v y : B) (hd : d*v=1) :
    geom v y * (PowerSeries.C (d^2) - PowerSeries.X * PowerSeries.C y) =
      PowerSeries.C (3*d) := by
  have hv : v*d^2=d := by linear_combination d*hd
  have hv2 : v^2*d^2=1 := by
    rw [← mul_pow, mul_comm v d,hd,one_pow]
  apply PowerSeries.ext
  intro n
  rw [mul_sub,←mul_assoc,map_sub,PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C]
  cases n with
  | zero =>
    simp [geom,PowerSeries.coeff_zero_mul_X]
    linear_combination (3:B)*hv
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [geom,PowerSeries.coeff_mk,PowerSeries.coeff_C, Nat.succ_ne_zero,if_false,pow_succ]
    linear_combination (3*v*(y*v^2)^n*y)*hv2

def liftW : PowerSeries ℚ →ₐ[ℚ] B := PowerSeries.substAlgHom subst_W
def d₁ : PowerSeries ℚ := cubic PowerSeries.X

theorem lift_X : liftW PowerSeries.X = W := by
  simpa [liftW,PowerSeries.coe_substAlgHom] using PowerSeries.subst_X subst_W

theorem lift_d : liftW d₁ = cubic W := by simp [d₁,cubic,lift_X,map_ofNat]

theorem coeffZ (n : ℕ) :
    PowerSeries.coeff n ((finSuccEquiv ℚ 2)
      ((numerator : T₃) * (denominator : T₃)⁻¹)) =
      liftW (3*d₁⁻¹*((27*(1+PowerSeries.X)^9)*(d₁⁻¹)^2)^n) := by
  let e := finSuccEquiv ℚ 2
  let v := liftW d₁⁻¹
  let d := cubic W
  let y := (27:B)*(1+W)^9
  have hcc : PowerSeries.constantCoeff d₁ ≠ 0 := by norm_num [d₁,cubic,map_ofNat]
  have hd : d*v=1 := by
    have h := congrArg liftW (PowerSeries.mul_inv_cancel _ hcc)
    simpa [d,v,map_mul,lift_d] using h
  let φ : P₃ →+* PowerSeries B := e.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
  have phi0 : φ (MvPolynomial.X 0) = PowerSeries.X := by
    change e ((MvPolynomial.X 0 : P₃) : T₃) = _
    rw [MvPolynomial.coe_X]
    exact finSuccEquiv_X_zero
  have phiS (j : Fin 2) : φ (MvPolynomial.X j.succ) = PowerSeries.C (X j) := by
    change e ((MvPolynomial.X j.succ : P₃) : T₃) = _
    rw [MvPolynomial.coe_X]
    exact finSuccEquiv_X_succ j
  have hW : φ W₃ = PowerSeries.C W := by
    rw [W₃,map_add,phiS,phiS,W,map_add]
  have hp : e (numerator : T₃) = PowerSeries.C (3*d) := by
    change φ numerator = _
    simp only [numerator,cubic,d,map_mul,map_add,map_pow,map_ofNat,hW]
  have hq : e (denominator : T₃) =
      PowerSeries.C (d^2) - PowerSeries.X * PowerSeries.C y := by
    change φ denominator = _
    simp only [denominator,cubic,d,y,map_pow,map_sub,map_mul,map_add,map_one,map_ofNat,hW,phi0]
  have hprod : e.symm (geom v y) * (denominator : T₃) = numerator := by
    apply e.injective
    rw [map_mul,AlgEquiv.apply_symm_apply,hp,hq]
    exact geom_equation d v y hd
  have hden : constantCoeff (denominator : T₃) ≠ 0 := by
    change MvPolynomial.constantCoeff denominator ≠ 0
    rw [denom_zero]
    norm_num
  have heq : (numerator : T₃)*(denominator : T₃)⁻¹ = e.symm (geom v y) := by
    rw [← hprod,mul_assoc,MvPowerSeries.mul_inv_cancel _ hden,mul_one]
  change PowerSeries.coeff n (e _) = _
  rw [heq,AlgEquiv.apply_symm_apply]
  simp [geom,v,y,lift_X,map_ofNat]

def univariate (n : ℕ) : PowerSeries ℚ := 3*(1+PowerSeries.X)^(9*n)*(d₁⁻¹)^(2*n+1)

theorem diagonal_univariate (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n)
      ((numerator : T₃)*(denominator : T₃)⁻¹) =
      (2*n).choose n * (27:ℚ)^n * PowerSeries.coeff (2*n) (univariate n) := by
  have hie : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) = (basis n n).cons n := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change n = basis n n i
      fin_cases i <;> simp [basis]
  rw [hie,← coeff_coeff_finSuccEquiv,coeffZ]
  simp only [liftW, PowerSeries.coe_substAlgHom]
  rw [coeff_subst_W]
  have hp : (3*d₁⁻¹*((27*(1+PowerSeries.X)^9)*(d₁⁻¹)^2)^n) =
      PowerSeries.C ((27:ℚ)^n) * univariate n := by
    simp only [univariate,map_pow,map_ofNat,mul_pow,←pow_mul,pow_succ]
    ring
  rw [hp,PowerSeries.coeff_C_mul]
  ring

def poch (x : ℚ) (n : ℕ) := (ascPochhammer ℚ n).eval x

theorem poch_succ (x : ℚ) (n : ℕ) : poch x (n+1) = poch x n * (x+n) :=
  ascPochhammer_succ_eval n x

theorem triplication (n : ℕ) :
    poch (1/3) (3*n) = 27^n*poch (1/9) n*poch (4/9) n*poch (7/9) n := by
  induction n with
  | zero => norm_num [poch]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,poch_succ,poch_succ,poch_succ,ih,pow_succ]
    rw [poch_succ,poch_succ,poch_succ]
    push_cast
    ring

theorem poch_add (x : ℚ) (n m : ℕ) :
    poch x n * poch (x+n) m = poch x (n+m) := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    rw [poch_succ,show n+(m+1)=n+m+1 by omega, poch_succ,←ih]
    push_cast
    ring

theorem coefficient_identity (n : ℕ) :
    (2*n).choose n * (27:ℚ)^n * Ring.choose (3*(n:ℚ)-2/3) (2*n) =
      OMA.S_oeis_a275452.a n := by
  have hbin := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ((1/3:ℚ)+n) (2*n)
  rw [Polynomial.ascPochhammer_smeval_eq_eval,nsmul_eq_mul] at hbin
  change ((2*n).factorial : ℚ)*Ring.multichoose (1/3+n : ℚ) (2*n) = poch _ _ at hbin
  have harg : 3*(n:ℚ)-2/3-(2*n : ℕ)+1 = 1/3+n := by push_cast; ring
  rw [Ring.choose,harg]
  have hn := Nat.add_choose_mul_factorial_mul_factorial n n
  have hfact : ((2*n).choose n:ℚ)*(n.factorial:ℚ)^2=(2*n).factorial := by
    rw [two_mul,pow_two,←mul_assoc]
    exact_mod_cast hn
  have hpos : ∀ k : ℕ, 0 < poch (1/3) k := by
    intro k
    induction k with
    | zero => norm_num [poch]
    | succ k ih => rw [poch_succ]; positivity
  have hstep := poch_add (1/3) n (2*n)
  rw [show n+2*n=3*n by omega,triplication] at hstep
  change _ = 729^n*poch (1/9) n*poch (4/9) n*poch (7/9) n /
    (poch (1/3) n*(n.factorial:ℚ)^2)
  apply (eq_div_iff (mul_ne_zero (hpos n).ne' (by positivity))).mpr
  have hpow : (729:ℚ)^n = 27^n*27^n := by rw [←mul_pow]; norm_num
  rw [hpow]
  calc
    _ = (27:ℚ)^n * poch (1/3) n *
        (((2*n).choose n * (n.factorial:ℚ)^2) * Ring.multichoose (1/3+n:ℚ) (2*n)) := by ring
    _ = 27^n * (poch (1/3) n * poch (1/3+n) (2*n)) := by rw [hfact,hbin]; ring
    _ = _ := by rw [hstep]; ring

end
end ChristolDiagonal

namespace A275452Residue

open PowerSeries Finset
noncomputable section

abbrev PS := PowerSeries ℚ


lemma coeff_X_derivative (f : PS) (n : ℕ) :
    coeff n (X * (PowerSeries.derivative ℚ) f) = (n:ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show (X : PS) = X^1 by simp, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

lemma residue_kernel (D : PS) (m : ℕ) :
    coeff m ((D⁻¹)^m + X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+1)) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m =>
    have hd : X * (PowerSeries.derivative ℚ) ((D⁻¹)^(m+1)) =
        -C ((m+1:ℕ):ℚ) * (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2)) := by
      rw [derivative_pow,derivative_inv']
      simp only [Nat.add_sub_cancel]
      rw [show ((m+1:ℕ):PS) = C ((m+1:ℕ):ℚ) by simp]
      rw [show m+2 = m+1+1 by omega, pow_succ, pow_succ]
      ring
    have he := congrArg (coeff (m+1)) hd
    rw [coeff_X_derivative] at he
    simp only [neg_mul, map_neg, coeff_C_mul] at he
    have hm : ((m+1:ℕ):ℚ) ≠ 0 := by positivity
    have hz : coeff (m+1) ((D⁻¹)^(m+1)) +
        coeff (m+1) (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2)) = 0 := by
      apply (mul_eq_zero.mp (show ((m+1:ℕ):ℚ) *
        (coeff (m+1) ((D⁻¹)^(m+1)) +
         coeff (m+1) (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2))) = 0 by linarith)).resolve_left hm
    simpa only [map_add, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false] using hz

lemma residue_monomial (D : PS) (hD : constantCoeff D ≠ 0) (k l : ℕ) :
    coeff (k+l) ((X*D)^k * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(k+l+1)) =
      if l = 0 then 1 else 0 := by
  have hDE := PowerSeries.mul_inv_cancel D hD
  have hp : D^k * (D⁻¹)^k = 1 := by rw [←mul_pow,hDE,one_pow]
  have he : (X*D)^k * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(k+l+1) =
      X^k * ((D⁻¹)^l + X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(l+1)) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    rw [mul_pow, show k+l+1 = k+(l+1) by omega, pow_add]
    calc
      _ = X^k * ((D^k*(D⁻¹)^k)*(D*D⁻¹)*(D⁻¹)^l +
          (D^k*(D⁻¹)^k)*X*(PowerSeries.derivative ℚ) D*(D⁻¹)^(l+1)) := by rw [pow_succ]; ring
      _ = _ := by rw [hp,hDE]; ring
  rw [he, Nat.add_comm k l, coeff_X_pow_mul]
  exact residue_kernel D l

theorem coefficient_change (f D : PS) (hD : constantCoeff D ≠ 0) (n : ℕ) :
    coeff n (f.subst (X*D) * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(n+1)) = coeff n f := by
  let U : PS := X*D
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  let J : PS := (PowerSeries.derivative ℚ) U * (D⁻¹)^(n+1)
  rw [mul_assoc]
  change coeff n (f.subst U * J) = coeff n f
  conv_lhs => rw [f.eq_X_pow_mul_shift_add_trunc (n+1)]
  rw [subst_add hU,subst_mul hU,
    subst_pow hU,subst_X hU,add_mul,map_add]
  have hhigh (g : PS) : coeff n (U^(n+1)*g*J) = 0 := by
    have he : U^(n+1)*g*J = X^(n+1)*(D^(n+1)*g*J) := by dsimp [U]; rw [mul_pow]; ring
    rw [he,coeff_X_pow_mul',if_neg (by omega)]
  rw [hhigh,zero_add]
  have ht : (trunc (n+1) f : PS).subst U =
      ∑ k ∈ range (n+1), C (coeff k f) * U^k := by
    rw [subst_coe hU]
    exact eval₂_trunc_eq_sum_range U C (n+1) f
  rw [ht,Finset.sum_mul,map_sum]
  rw [Finset.sum_eq_single n]
  · rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^n*J) = 1 := by
      simpa [U,J,mul_assoc] using residue_monomial D hD n 0
    rw [he,mul_one]
  · intro k hk hkn
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^k*J) = 0 := by
      have hl : n-k ≠ 0 := by omega
      have h := residue_monomial D hD k (n-k)
      simpa [U,J,Nat.add_sub_of_le hk',hl,mul_assoc] using h
    rw [he,mul_zero]
  · intro hn
    exact False.elim (hn (mem_range.mpr (Nat.lt_succ_self n)))

lemma cube_injective_at_one {f g : PS} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (hpow : f^3 = g^3) : f = g := by
  have hprod : (f-g)*(f^2+f*g+g^2) = 0 := by
    calc
      _ = f^3-g^3 := by ring
      _ = 0 := sub_eq_zero.mpr hpow
  have hnonzero : f^2+f*g+g^2 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [hf,hg] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnonzero)

lemma binomial_cube (r : ℚ) :
    (PowerSeries.binomialSeries ℚ r)^3 = PowerSeries.binomialSeries ℚ (3*r) := by
  rw [show 3*r = (r+r)+r by ring,binomialSeries_add,binomialSeries_add]
  ring

def cubicD : PS := 3+3*X+X^2

lemma cubic_substitution (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)).subst (X*cubicD) =
      (1+(X:PS))^(9*n-2) := by
  let U : PS := X*cubicD
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  let f : PS := PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have hone : (1:PS).subst U = 1 := by
      rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,hone,map_one] at h'
    exact sub_eq_zero.mp h'
  change f.subst U = (1+(X:PS))^(9*n-2)
  apply cube_injective_at_one hf (by simp)
  have hnat : 3*(3*(n:ℚ)-2/3) = ((9*n-2:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc : f^3 = (1+(X:PS))^(9*n-2) := by
    dsimp [f]
    rw [binomial_cube,hnat,binomialSeries_nat]
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,cubicD]; ring
  calc
    (f.subst U)^3 = (f^3).subst U := (subst_pow hU f 3).symm
    _ = ((1+(X:PS))^(9*n-2)).subst U := by rw [hc]
    _ = (1+U)^(9*n-2) := by
      rw [subst_pow hU,subst_add hU,subst_X hU]
      congr 2
      rw [←coe_substAlgHom hU,map_one]
    _ = ((1+(X:PS))^(9*n-2))^3 := by rw [hbase,←pow_mul,←pow_mul]; congr 1; omega

theorem rational_coefficient (n : ℕ) :
    coeff (2*n) (3*(1+(X:PS))^(9*n)*(cubicD⁻¹)^(2*n+1)) =
      Ring.choose (3*(n:ℚ)-2/3) (2*n) := by
  by_cases hn : n = 0
  · subst n
    norm_num [coeff_zero_eq_constantCoeff,cubicD,Ring.choose_zero_right,map_ofNat]
  have hn1 : 1 ≤ n := by omega
  have hD : constantCoeff cubicD ≠ 0 := by norm_num [cubicD,map_ofNat]
  have h := coefficient_change (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)) cubicD hD (2*n)
  rw [cubic_substitution n hn1] at h
  have hd3 : (PowerSeries.derivative ℚ) (3:PS) = 0 := ((PowerSeries.derivative ℚ)).map_natCast 3
  have hd : (PowerSeries.derivative ℚ) (X*cubicD) = 3*(1+(X:PS))^2 := by
    simp only [cubicD,Derivation.leibniz,derivative_X,derivative_pow,map_add,
      hd3,smul_eq_mul]
    norm_num
    ring
  rw [hd] at h
  have he : (1+(X:PS))^(9*n-2)*(3*(1+(X:PS))^2) = (3:PS)*(1+(X:PS))^(9*n) := by
    calc
      _ = 3*((1+(X:PS))^(9*n-2)*(1+(X:PS))^2) := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  simpa only [he,binomialSeries_coeff,smul_eq_mul,mul_one] using h

end
end A275452Residue

/-!
La fraction explicitement construite vaut 3D/(D²−27z(1+W)^9) pour
W=x+y et D=3+3W+W². Le jacobien de u=(1+v)^3−1 donne le coefficient
restant. Références et crédits des notes du Desk : @rantech-za, @sturdy4days,
https://arxiv.org/abs/1912.10259 et https://arxiv.org/abs/2008.12809.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a275452.main := by
  refine ⟨3, ChristolDiagonal.numerator, ChristolDiagonal.denominator, ?_, ?_⟩
  · rw [ChristolDiagonal.denom_zero]
    norm_num
  · intro n
    rw [ChristolDiagonal.diagonal_univariate]
    have h : PowerSeries.coeff (2*n) (ChristolDiagonal.univariate n) =
        Ring.choose (3*(n:ℚ)-2/3) (2*n) := A275452Residue.rational_coefficient n
    rw [h,ChristolDiagonal.coefficient_identity]
