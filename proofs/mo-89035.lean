import OMAStatements.S_mo_89035
namespace OMA.S_mo_89035
open Matrix Finset
noncomputable section
private theorem t_zero_lt : 0<t := by
  unfold t; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith [Real.sqrt_nonneg (5:ℝ)]
private theorem t_lt_one : t<1 := by
  unfold t; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith
private theorem t_eq : t^2=1-t := by
  unfold t; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith
private theorem tirr : Irrational t := by
  have h := (by decide : Nat.Prime 5).irrational_sqrt
  simpa [t] using (h.sub_ratCast 1).div_ratCast (by norm_num : (2:ℚ) ≠ 0)

private theorem in_ring (k : ℕ) : ∃ a b : ℤ,t^k=(a:ℝ)+b*t := by
  induction k with
  | zero => exact ⟨1,0,by simp⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨b,a-b,?_⟩
    rw [pow_succ,h]; push_cast
    linear_combination (b:ℝ)*t_eq

private theorem approximate (c ε : ℝ) (he : 0<ε) :
    ∃ a b : ℤ, |(a:ℝ)+b*t-c|<ε := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he t_lt_one
  have hp := pow_pos t_zero_lt k
  let z := ⌊c/(t^k)⌋
  have lo : (z:ℝ)*t^k≤c := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hi : c<((z:ℝ)+1)*t^k := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  obtain ⟨a,b,h⟩ := in_ring k
  refine ⟨z*a,z*b,?_⟩
  push_cast
  have e : (z:ℝ)*a+z*b*t=z*t^k := by rw [h];ring
  rw [e,abs_lt]; constructor <;> linarith

private theorem fraction_ne (a b m : ℤ) (hm : ¬3∣m) : (a:ℝ)+b*t≠m/3 := by
  intro e
  by_cases h : b=0
  · subst b
    have h3 : (m:ℝ)=3*a := by push_cast at e; linarith
    exact hm ⟨a,by exact_mod_cast h3⟩
  · apply tirr.ne_rat (((m:ℚ)/3-a)/b)
    push_cast
    apply (eq_div_iff (by exact_mod_cast h)).2
    linarith only [e]

private theorem line {n} (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (lift : ∀ a b : ℤ, ∃ I : Fin n → ℤ, ∀ i,imageInt H I i=((a:ℝ)+b*t)*u i)
    (miss : ∀ I : Fin n → ℤ, ∃ i, imageInt H I i≠u i/3) :
    unattained H (fun i => u i/3) := by
  constructor
  · intro I
    obtain ⟨i,hi⟩ := miss I
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))⟩
  · intro ε he
    let f (c:ℝ) := ∑ i, (u i/3-c*u i)^2
    have hF : Continuous f := by dsimp [f]; fun_prop
    have f0 : f (1/3)=0 := by simp [f,div_eq_mul_inv,mul_comm]
    obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x:=1/3)) ε he
    obtain ⟨a,b,hab⟩ := approximate (1/3) δ hd
    obtain ⟨I,hI⟩ := lift a b
    have hx := hδ (show dist ((a:ℝ)+b*t) (1/3)<δ by simpa [Real.dist_eq] using hab)
    rw [f0,Real.dist_0_eq_abs] at hx
    refine ⟨I,?_⟩
    simp only [err,hI]
    exact lt_of_le_of_lt (le_abs_self _) hx

private theorem toe_case : unattained toe (target toe) := by
  apply line toe (fun i => toe i 0)
  · intro a b
    refine ⟨![a,b],?_⟩
    intro i; fin_cases i <;> simp [imageInt,toe,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · intro I; refine ⟨1,?_⟩
    simpa [imageInt,toe,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using
      fraction_ne (I 0) (I 1) 1 (by decide)

private theorem circ_case : unattained circ (target circ) := by
  have matrix_eq : circ = !![2,t,-1-t,-1-t,t;
    t,2,t,-1-t,-1-t; -1-t,t,2,t,-1-t; -1-t,-1-t,t,2,t; t,-1-t,-1-t,t,2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  apply line circ (fun i => circ i 0)
  · intro a b
    refine ⟨![a,b,0,0,b],?_⟩
    intro i; fin_cases i <;> norm_num [imageInt,matrix_eq,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ] <;> nlinarith only [t_eq,congrArg (fun z : ℝ => (b:ℝ)*z) t_eq]
  · intro I; refine ⟨0,?_⟩
    have h := fraction_ne (2*I 0-I 2-I 3) (I 1-I 2-I 3+I 4) 2 (by decide)
    push_cast at h
    norm_num [imageInt,matrix_eq,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    intro e
    change 2*(I 0:ℝ)+(t*(I 1:ℝ)+((-1-t)*(I 2:ℝ)+((-1-t)*(I 3:ℝ)+t*(I 4:ℝ))))=2/3 at e
    apply h
    linear_combination e
end
end OMA.S_mo_89035

open OMA.S_mo_89035 in
theorem OMA.solution : type_of% @OMA.S_mo_89035.main := by
  refine ⟨?_,toe_case,circ_case⟩
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [toe]
