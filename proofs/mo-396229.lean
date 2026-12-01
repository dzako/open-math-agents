import OMAStatements.S_mo_396229

namespace OMA.TorusHitting
open OMA.S_mo_396229 Set MeasureTheory Filter
open scoped ENNReal BigOperators

private theorem slow_first {n : ℕ} (i : Fin n) (k : ℕ) {δ : ℝ} (hd : δ ≤ 1/8)
    (a : Angles n × Angles n) (ha : (a.1 i : ℝ) ≤ 1/(8*((k:ℝ)+1)))
    (ht : (3/8:ℝ) ≤ a.2 i) (hu : (a.2 i:ℝ) ≤ 5/8) : a ∈ survival n δ k := by
  intro m hm hit
  obtain ⟨z,hz⟩ := hit i
  have hle : (m:ℝ)*(a.1 i:ℝ) ≤ 1/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8*((k:ℝ)+1))).mp ha
    have hmk : (m:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hm.trans (Nat.le_succ k)
    nlinarith [mul_nonneg (sub_nonneg.mpr hmk) (a.1 i).property.1]
  obtain ⟨low,high⟩ := abs_le.mp hz
  rcases le_or_gt 0 z with h|h
  · have hz0 : (0:ℝ) ≤ z := by exact_mod_cast h
    linarith
  · have hz0 : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hx := mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (a.1 i).property.1
    linarith

private theorem tail_lower {n : ℕ} (i : Fin n) (k : ℕ) {δ : ℝ} (hd : δ ≤ 1/8) :
    1/(32*((k:ℝ)+1)) ≤ (volume (survival n δ k)).toReal := by
  let b : unitInterval := ⟨1/(8*((k:ℝ)+1)), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  let s : unitInterval := ⟨3/8,by constructor <;> norm_num⟩
  let t : unitInterval := ⟨5/8,by constructor <;> norm_num⟩
  let A : Set (Angles n) := (Function.eval i) ⁻¹' Icc 0 b
  let B : Set (Angles n) := (Function.eval i) ⁻¹' Icc s t
  have incl : A ×ˢ B ⊆ survival n δ k := by
    intro a ha
    exact slow_first i k hd a ha.1.2 ha.2.1 ha.2.2
  have mp : MeasurePreserving (Function.eval i) (volume : Measure (Angles n)) volume :=
    measurePreserving_eval (fun _ => (volume : Measure unitInterval)) i
  have mA : volume A = volume (Icc (0:unitInterval) b) :=
    mp.measure_preimage measurableSet_Icc.nullMeasurableSet
  have mB : volume B = volume (Icc s t) := mp.measure_preimage measurableSet_Icc.nullMeasurableSet
  have mono := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono incl)
  rw [Measure.volume_eq_prod,Measure.prod_prod,mA,mB,unitInterval.volume_Icc,unitInterval.volume_Icc,
    ENNReal.toReal_mul] at mono
  apply le_trans _ mono
  change _ ≤ (ENNReal.ofReal (1/(8*((k:ℝ)+1))-(0:ℝ))).toReal *
    (ENNReal.ofReal (5/8-3/8:ℝ)).toReal
  rw [sub_zero,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by norm_num)]
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 700000 in
private theorem infinite_mean {n : ℕ} (i : Fin n) {δ : ℝ} (hd : δ ≤ 1/8) : expectation n δ = ∞ := by
  by_contra h
  change (∑' k : ℕ, volume (survival n δ k)) ≠ ∞ at h
  have summ := ENNReal.summable_toReal h
  have hscaled : Summable (fun k : ℕ => 1/(32*((k:ℝ)+1))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => tail_lower i k hd) summ
  have hshift : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)) := by
    have heq : (fun k : ℕ => 1 / ((k:ℝ)+1)) =
        (fun k : ℕ => 32 * (1/(32*((k:ℝ)+1)))) := by
      funext k
      field_simp
    rw [heq]
    exact hscaled.mul_left 32
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa using hshift

private def good (x : ℝ) : Prop := Irrational x ∧ BddAbove {p : ℝ | LiouvilleWith p x}

private theorem generic_coordinates (a : ℝ) (ha : Irrational a) :
    ∃ t : ℝ, good t ∧ good (t+a) ∧ Independent ![t,t+a] := by
  let bad : Set ℝ := range (fun v : ℤ × ℤ × ℤ => ((v.1:ℝ)-(v.2.1:ℝ)*a)/(v.2.2:ℝ))
  have ag : ∀ᵐ t : ℝ, good t := by
    filter_upwards [ae_not_liouvilleWith,(countable_range ((↑) : ℚ → ℝ)).ae_notMem volume]
      with t hb hi
    exact ⟨hi,2,fun p hp => le_of_not_gt (fun h => hb p h hp)⟩
  have trans : ∀ᵐ t : ℝ, good (t+a) := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae ag
  have beyond : ∀ᵐ t : ℝ, t ∉ bad := (countable_range _).ae_notMem volume
  obtain ⟨t,ht,hta,hb⟩ := (ag.and (trans.and beyond)).exists
  refine ⟨t,ht,hta,?_⟩
  intro k z eqn
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at eqn
  by_cases hk : k 0 + k 1 = 0
  · have hzero : (k 0:ℝ)+(k 1:ℝ) = 0 := by exact_mod_cast hk
    have hprod : (k 1:ℝ)*a = z := by nlinarith [congrArg (· * t) hzero]
    have hk1 : k 1 = 0 := by
      by_contra hne
      exact (ha.ne_rational z (k 1)) ((eq_div_iff (by exact_mod_cast hne)).mpr (by linarith [mul_comm a (k 1:ℝ)]))
    intro i
    fin_cases i <;> simp_all
  · exfalso
    apply hb
    refine ⟨(z,k 1,k 0+k 1),?_⟩
    dsimp
    rw [div_eq_iff (by exact_mod_cast hk)]
    push_cast
    linarith only [eqn,show t*((k 0:ℝ)+(k 1:ℝ)) = (k 0:ℝ)*t + (k 1:ℝ)*(t+a) - (k 1:ℝ)*a by ring]

private theorem half_separated (z : ℤ) : (1/2:ℝ) ≤ |(z:ℝ)-1/2| := by
  rcases le_or_gt z 0 with h|h
  · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hz : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem approximants (K : ℕ) (B : ℝ) :
    ∃ q p : ℕ, Odd q ∧ B < (q:ℝ) ∧ 1 ≤ q ∧
      |(q:ℝ)*liouvilleNumber 3-p| < 1/(q:ℝ)^(K+1) := by
  obtain ⟨b,hb⟩ := exists_nat_gt B
  let n := max b (K+2)
  let q : ℕ := 3 ^ n.factorial
  have hn : K+2 ≤ n := le_max_right _ _
  have hq : n < q := (Nat.self_le_factorial n).trans_lt (Nat.lt_pow_self (by decide : 1 < 3))
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have qp : (0:ℝ) < q := by linarith
  obtain ⟨p,hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 3) (by decide) n
  refine ⟨q,p,(show Odd (3:ℕ) by decide).pow,?_,by omega,?_⟩
  · exact hb.trans_le (by exact_mod_cast (le_max_left b (K+2)).trans hq.le)
  have rr := LiouvilleNumber.remainder_lt n (m := 3) (by norm_num)
  have add := LiouvilleNumber.partialSum_add_remainder (m := 3) (by norm_num) n
  have pos := LiouvilleNumber.remainder_pos (m := 3) (by norm_num) n
  change LiouvilleNumber.partialSum 3 n = (p:ℝ) / q at hp
  have rq : (q:ℝ) = (3:ℝ)^n.factorial := by simp [q]
  rw [← rq] at rr
  rw [hp] at add
  have diff : (q:ℝ)*liouvilleNumber 3 - p = (q:ℝ)*LiouvilleNumber.remainder 3 n := by
    rw [← add]
    field_simp
    ring
  rw [diff,abs_of_pos (mul_pos qp pos)]
  calc
    _ < q * (1/(q:ℝ)^n) := mul_lt_mul_of_pos_left rr qp
    _ ≤ q * (1/(q:ℝ)^(K+2)) := by gcongr
    _ = _ := by rw [show K+2 = (K+1)+1 by omega,pow_succ]; field_simp

private theorem miss_half (t a : ℝ) (q p m : ℕ) (hq : 0 < (q:ℝ)) (odd : Odd q)
    (err : |(m:ℝ)*((q:ℝ)*a-p)| ≤ 1/8) :
    ¬ Hit ![t,t+a] ![(0:ℝ),1/2] (1/(16*q)) m := by
  intro hit
  obtain ⟨u,hu⟩ := hit 0
  obtain ⟨v,hv⟩ := hit 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero] at hu hv
  have small (x : ℝ) (h : |x| ≤ 1/(16*q)) : |(q:ℝ)*x| ≤ 1/16 := by
    rw [abs_mul,abs_of_pos hq]
    calc _ ≤ (q:ℝ)*(1/(16*q)) := mul_le_mul_of_nonneg_left h hq.le
         _ = _ := by field_simp
  have eu := abs_le.mp (small _ hu)
  have ev := abs_le.mp (small _ hv)
  have ee := abs_le.mp err
  obtain ⟨l,hl⟩ := odd
  let j : ℤ := (m:ℤ)*p - (q:ℤ)*(v-u) - l
  have formula : (j:ℝ)-1/2 =
      (q:ℝ)*((m:ℝ)*(t+a)-1/2-v) - (q:ℝ)*((m:ℝ)*t-u) - (m:ℝ)*((q:ℝ)*a-p) := by
    dsimp [j]
    push_cast
    rw [show (q:ℝ) = 2*(l:ℝ)+1 by exact_mod_cast hl]
    ring
  have gap := half_separated j
  rw [formula] at gap
  have smallGap : |(q:ℝ)*((m:ℝ)*(t+a)-1/2-v) - (q:ℝ)*((m:ℝ)*t-u) - (m:ℝ)*((q:ℝ)*a-p)| < 1/2 :=
    abs_lt.mpr ⟨by linarith [eu.1,eu.2,ev.1,ev.2,ee.1,ee.2],
      by linarith [eu.1,eu.2,ev.1,ev.2,ee.1,ee.2]⟩
  exact (not_lt_of_ge gap) smallGap

private theorem no_polynomial (t : ℝ) (E C d : ℝ) (cpos : 0 < C) (dpos : 0 < d)
    (order : ∀ δ : ℝ, 0 < δ → δ < d → ∃ m : ℕ,
      Hit ![t,t+liouvilleNumber 3] ![(0:ℝ),1/2] δ m ∧ (m:ℝ) ≤ C*(1/δ)^E) : False := by
  obtain ⟨K,hK⟩ := exists_nat_ge E
  obtain ⟨q,p,odd,hbig,hq1,approx⟩ :=
    approximants K (max (1/d) (8*C*16^K)+1)
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq1
  have qp : 0 < (q:ℝ) := by linarith
  have qd : 1/d < (q:ℝ) := by linarith [le_max_left (1/d) (8*C*16^K)]
  have qc : 8*C*16^K < (q:ℝ) := by linarith [le_max_right (1/d) (8*C*16^K)]
  have dsmall : 1/(16*(q:ℝ)) < d := by
    rw [div_lt_iff₀ (by positivity)]
    have hqd := (div_lt_iff₀ dpos).mp qd
    nlinarith [mul_pos dpos qp]
  obtain ⟨m,hit,mb⟩ := order (1/(16*q)) (by positivity) dsmall
  rw [one_div_div,div_one] at mb
  have hpow : (16*(q:ℝ))^E ≤ (16*(q:ℝ))^K := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 16*(q:ℝ)) hK
  have mmax : (m:ℝ) ≤ C*(16*(q:ℝ))^K := mb.trans (mul_le_mul_of_nonneg_left hpow cpos.le)
  apply miss_half t _ q p m qp odd _ hit
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
  calc
    _ ≤ (C*(16*(q:ℝ))^K)*(1/(q:ℝ)^(K+1)) :=
      mul_le_mul mmax approx.le (abs_nonneg _) (by positivity)
    _ = C*16^K/(q:ℝ) := by rw [mul_pow,pow_succ]; field_simp
    _ ≤ 1/8 := by rw [div_le_div_iff₀ qp (by norm_num)]; linarith

private theorem deterministic_false : ¬ Deterministic := by
  intro h
  have irr : Irrational (liouvilleNumber 3) :=
    (liouville_liouvilleNumber (m := 3) (by decide)).irrational
  obtain ⟨t,gt,ga,ind⟩ := generic_coordinates (liouvilleNumber 3) irr
  let α : Fin 2 → ℝ := ![t,t+liouvilleNumber 3]
  have each : ∀ i, good (α i) := by intro i; fin_cases i <;> assumption
  obtain ⟨C,hC,d,hd,order⟩ := h 2 (by decide) α ![(0:ℝ),1/2] ind each 1 (by norm_num)
  exact no_polynomial t _ C d hC hd order

private theorem averaged_false : ¬ Averaged := by
  intro h
  obtain ⟨c,hc,C,hC,d,hd,cond⟩ := h 1 (by decide)
  let δ := min (d/2) (1/8)
  have pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have sd : δ < d := (min_le_left _ _).trans_lt (by linarith)
  have bound := (cond δ pos sd).2
  rw [infinite_mean (0 : Fin 1) (min_le_right _ _)] at bound
  exact ENNReal.ofReal_ne_top (top_unique bound)

end OMA.TorusHitting

open OMA.TorusHitting in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396229.main) :=
  fun claim => claim.elim deterministic_false averaged_false
