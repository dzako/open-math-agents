import OMAStatements.S_mo_394485

open OMA.S_mo_394485

namespace OMA.P_mo_394485

lemma quad (g : ℤ → ℝ) (R : ℤ) (D : ℝ) (hR : 1 ≤ R)
    (h0 : g 1 + g (-1) = 2 * g 0 + 2 * D)
    (hs : ∀ i : ℤ, -R < i → i < R →
      g (i+1) + g (i-1) = 2 * g i + 2 * D) :
    ∀ i : ℤ, -R ≤ i → i ≤ R →
      g i = g 0 + (g 1 - g 0 - D) * (i : ℝ) + D * (i : ℝ)^2 := by
  let P (i : ℤ) : ℝ := g 0 + (g 1 - g 0 - D) * (i : ℝ) + D * (i : ℝ)^2
  have hp (i : ℤ) : P (i+1) + P (i-1) = 2 * P i + 2 * D := by
    dsimp [P]
    push_cast
    ring
  have hn (n : ℕ) : (n : ℤ) ≤ R → g (n : ℤ) = P (n : ℤ) ∧ g (-(n : ℤ)) = P (-(n : ℤ)) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [P]
    | one =>
      intro _
      constructor <;> norm_num [P] <;> linarith
    | more n ih₀ ih₁ =>
      intro h
      obtain ⟨ha, hb⟩ := ih₀ (by omega)
      obtain ⟨hc, hd⟩ := ih₁ (by omega)
      push_cast at hc hd ⊢
      have h₁ := hs ((n : ℤ)+1) (by omega) (by omega)
      have h₂ := hs (-(n : ℤ)-1) (by omega) (by omega)
      have p₁ := hp ((n : ℤ)+1)
      have p₂ := hp (-(n : ℤ)-1)
      rw [show (n : ℤ)+1-1 = n by omega, ha, hc] at h₁
      rw [show (n : ℤ)+1-1 = n by omega] at p₁
      rw [show -(n : ℤ)-1+1 = -(n : ℤ) by omega,
        show -(n : ℤ)-1 = -((n : ℤ)+1) by omega, hb, hd] at h₂
      rw [show -(n : ℤ)-1+1 = -(n : ℤ) by omega,
        show -(n : ℤ)-1 = -((n : ℤ)+1) by omega] at p₂
      constructor
      · rw [show (n : ℤ)+2 = (n : ℤ)+1+1 by omega]
        linarith
      · rw [show -((n : ℤ)+2) = -((n : ℤ)+1)-1 by omega]
        linarith
  intro i hi hj
  change g i = P i
  obtain h | h := Int.natAbs_eq i
  · rw [h]
    exact (hn i.natAbs (by omega)).1
  · rw [h]
    exact (hn i.natAbs (by omega)).2

lemma bound {i R : ℤ} (hR : 0 ≤ R) (h : i^2 ≤ R^2) : -R ≤ i ∧ i ≤ R := by
  rw [sq_le_sq, abs_of_nonneg hR, abs_le] at h
  exact h

end OMA.P_mo_394485

open OMA.P_mo_394485

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_394485.main := by
  intro R hR events he rate hr x hx
  classical
  let f (p : Velocity) := Real.log (x p)
  constructor
  · intro eqb
    have hf (q : Collision) (hq : q ∈ events) :
        q.change (fun p => -f p) =
          Real.log (x q.c * x q.d) - Real.log (x q.a * x q.b) := by
      obtain ⟨a,b,c,d,_,_⟩ := (he q).mp hq
      rw [Real.log_mul (hx _ c).ne' (hx _ d).ne', Real.log_mul (hx _ a).ne' (hx _ b).ne']
      dsimp [Collision.change, f]
      ring
    have hp (q : Collision) (hq : q ∈ events) :
        0 < x q.a * x q.b ∧ 0 < x q.c * x q.d := by
      obtain ⟨a,b,c,d,_,_⟩ := (he q).mp hq
      exact ⟨mul_pos (hx _ a) (hx _ b), mul_pos (hx _ c) (hx _ d)⟩
    have hn (q : Collision) (hq : q ∈ events) :
        0 ≤ rate q * q.flux x * q.change (fun p => -f p) := by
      rw [hf q hq, Collision.flux, mul_assoc]
      apply mul_nonneg (hr q hq).le
      obtain ⟨a,b⟩ := hp q hq
      rcases le_total (x q.a * x q.b) (x q.c * x q.d) with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log a h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.log_le_log b h))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (eqb (fun p => -f p))
    have inv (a b c d : Velocity) (ha : inBall R a) (hb : inBall R b)
        (hc : inBall R c) (hd : inBall R d) (hm : a+b=c+d)
        (hE : energy a + energy b = energy c + energy d) :
        f a + f b = f c + f d := by
      let q : Collision := ⟨a,b,c,d⟩
      have hq : q ∈ events := (he q).mpr ⟨ha,hb,hc,hd,hm,hE⟩
      have hzq := hz q hq
      rcases mul_eq_zero.mp hzq with hz₁ | hz₂
      · have hflux := (mul_eq_zero.mp hz₁).resolve_left (hr q hq).ne'
        change x c * x d - x a * x b = 0 at hflux
        have h := congrArg Real.log (sub_eq_zero.mp hflux)
        rw [Real.log_mul (hx _ hc).ne' (hx _ hd).ne', Real.log_mul (hx _ ha).ne' (hx _ hb).ne'] at h
        exact h.symm
      · change -f a + -f b - (-f c + -f d) = 0 at hz₂
        linarith
    have rect (i j : ℤ) (h : i^2+j^2 ≤ R^2) :
        f (i,j) + f (0,0) = f (i,0) + f (0,j) := by
      apply inv
      all_goals first | (simp [inBall, energy] <;> nlinarith) | (ext <;> simp) | (simp [energy] <;> ring)
    let D := (f (0,1) + f (0,-1) - 2*f (0,0))/2
    have diamond (i j : ℤ) (h₁ : (i+1)^2+j^2 ≤ R^2)
        (h₂ : (i-1)^2+j^2 ≤ R^2) (h₃ : i^2+(j+1)^2 ≤ R^2)
        (h₄ : i^2+(j-1)^2 ≤ R^2) :
        f (i+1,j) + f (i-1,j) = f (i,j+1) + f (i,j-1) := by
      apply inv
      all_goals first | (simpa [inBall, energy]) | (ext <;> simp <;> ring) | (simp [energy] <;> ring)
    have inner (i : ℤ) (ha : -R < i) (hb : i < R) : i^2 + 1 ≤ R^2 := by
      have h := sq_le_sq' (a := i) (b := R-1) (by omega) (by omega)
      nlinarith
    have stepX (i : ℤ) (ha : -R < i) (hb : i < R) :
        f (i+1,0) + f (i-1,0) = 2*f (i,0)+2*D := by
      have hi := inner i ha hb
      have h₁ := sq_le_sq' (a := i+1) (b := R) (by omega) (by omega)
      have h₂ := sq_le_sq' (a := i-1) (b := R) (by omega) (by omega)
      have h := diamond i 0 (by simpa) (by simpa) (by simpa) (by simpa using hi)
      norm_num at h
      have r₁ := rect i 1 (by simpa)
      have r₂ := rect i (-1) (by simpa using hi)
      dsimp [D]
      linarith
    have center := stepX 0 (by omega) (by omega)
    norm_num at center
    have stepY (j : ℤ) (ha : -R < j) (hb : j < R) :
        f (0,j+1) + f (0,j-1) = 2*f (0,j)+2*D := by
      have hj := inner j ha hb
      have h₁ := sq_le_sq' (a := j+1) (b := R) (by omega) (by omega)
      have h₂ := sq_le_sq' (a := j-1) (b := R) (by omega) (by omega)
      have h := diamond 0 j (by simp; linarith) (by norm_num; linarith) (by simpa) (by simpa)
      norm_num at h
      have r₁ := rect 1 j (by norm_num; linarith)
      have r₂ := rect (-1) j (by norm_num; linarith)
      linarith
    have centerY : f (0,1)+f (0,-1) = 2*f (0,0)+2*D := by dsimp [D]; ring
    have qX := quad (fun i => f (i,0)) R D hR center stepX
    have qY := quad (fun j => f (0,j)) R D hR centerY stepY
    refine ⟨f (0,0), f (1,0)-f (0,0)-D, f (0,1)-f (0,0)-D, D, ?_⟩
    rintro ⟨i,j⟩ hb
    have h : i^2+j^2 ≤ R^2 := hb
    obtain ⟨hi₁,hi₂⟩ := bound (i := i) (R := R) (by omega) (by nlinarith)
    obtain ⟨hj₁,hj₂⟩ := bound (i := j) (R := R) (by omega) (by nlinarith)
    have q := rect i j h
    have qi := qX i hi₁ hi₂
    have qj := qY j hj₁ hj₂
    rw [← Real.exp_log (hx _ hb)]
    congr 1
    change f (i,j) = _
    simp only [energy, Int.cast_add, Int.cast_pow, Prod.fst, Prod.snd]
    linarith
  · rintro ⟨α,β,γ,δ,hm⟩ φ
    apply Finset.sum_eq_zero
    intro q hq
    obtain ⟨ha,hb,hc,hd,hmom,hE⟩ := (he q).mp hq
    have h₁ : q.a.1 + q.b.1 = q.c.1 + q.d.1 := congrArg Prod.fst hmom
    have h₂ : q.a.2 + q.b.2 = q.c.2 + q.d.2 := congrArg Prod.snd hmom
    have h₁' : (q.a.1 : ℝ) + q.b.1 = q.c.1 + q.d.1 := by exact_mod_cast h₁
    have h₂' : (q.a.2 : ℝ) + q.b.2 = q.c.2 + q.d.2 := by exact_mod_cast h₂
    have hE' : (energy q.a : ℝ) + energy q.b = energy q.c + energy q.d := by exact_mod_cast hE
    have hf : q.flux x = 0 := by
      rw [Collision.flux, hm _ hc, hm _ hd, hm _ ha, hm _ hb, ← Real.exp_add, ← Real.exp_add]
      apply sub_eq_zero.mpr
      congr 1
      linear_combination -β*h₁' - γ*h₂' - δ*hE'
    rw [hf, mul_zero, zero_mul]
