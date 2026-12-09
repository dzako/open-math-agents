import OMAStatements.S_arxiv_2308_06563

namespace OMA.X_arxiv_2308_06563

open OMA.S_arxiv_2308_06563 Finset

private def P (n : ℕ) : ℕ := ∏ i ∈ range n, sylvester i

private theorem Ps (n : ℕ) : P (n+1) = P n * sylvester n := prod_range_succ _ _

private theorem seq (n : ℕ) : sylvester n = P n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sylvester,Ps,show sylvester n - 1 = P n by omega,mul_comm]

private theorem posP (n : ℕ) : 0 < P n := by
  unfold P
  apply prod_pos
  intro i _
  have := seq i
  omega

private theorem seq_dvd {i n : ℕ} (h : i < n) : sylvester i ∣ P n :=
  dvd_prod_of_mem _ (mem_range.mpr h)

private theorem inv_sum (n : ℕ) : (∑ i ∈ range n, (1:ℚ)/sylvester i) = 1 - 1/P n := by
  induction n with
  | zero => norm_num [P]
  | succ n ih =>
    rw [sum_range_succ,ih,Ps,seq n]
    push_cast
    have hp : ((P n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (posP n).ne'
    have hp' : ((P n : ℕ) : ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

private theorem scaled_sum (n k : ℕ) :
    (∑ i ∈ range n, k * P n / sylvester i) = k * (P n - 1) := by
  apply Nat.cast_injective (R := ℚ)
  push_cast [Nat.cast_sub (show 1 ≤ P n from posP n)]
  calc
    (∑ i ∈ range n, ((k * P n / sylvester i : ℕ) : ℚ)) =
        (k * P n : ℚ) * ∑ i ∈ range n, (1:ℚ)/sylvester i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hd : sylvester i ∣ k*P n := dvd_mul_of_dvd_right (seq_dvd (mem_range.mp hi)) k
      have hs : ((sylvester i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show sylvester i ≠ 0 by rw [seq]; omega)
      rw [Nat.cast_div hd hs]
      push_cast
      ring
    _ = _ := by
      rw [inv_sum]
      have hp : ((P n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (posP n).ne'
      field_simp

private theorem seq_coprime (i j : ℕ) (h : i ≠ j) : Nat.Coprime (sylvester i) (sylvester j) := by
  have step (a b : ℕ) (hab : a < b) : Nat.Coprime (sylvester a) (sylvester b) := by
    apply Nat.coprime_of_dvd
    intro q hq hqa hqb
    have hP := hqa.trans (seq_dvd hab)
    have he := Nat.dvd_sub hqb hP
    rw [seq b,Nat.add_sub_cancel_left] at he
    exact hq.not_dvd_one he
  rcases lt_or_gt_of_ne h with hl|hl
  · exact step i j hl
  · exact (step j i hl).symm

private theorem gcd_cofactors (n : ℕ) (hn : 0 < n) :
    (range n).gcd (fun i => P n / sylvester i) = 1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro q hq hD
  have hg (i : ℕ) (hi : i < n) : q ∣ P n / sylvester i :=
    hD.trans (gcd_dvd (mem_range.mpr hi))
  have hqP := (hg 0 hn).trans (Nat.div_dvd_of_dvd (seq_dvd hn))
  obtain ⟨i,hi,hqi⟩ : ∃ i ∈ range n, q ∣ sylvester i := by
    exact (Nat.prime_iff.mp hq).dvd_finsetProd_iff sylvester |>.mp hqP
  have hf : P n / sylvester i = ∏ j ∈ (range n).erase i, sylvester j := by
    rw [show P n = (∏ j ∈ (range n).erase i, sylvester j) * sylvester i
      from (prod_erase_mul _ _ hi).symm, Nat.mul_div_cancel _ (by rw [seq]; omega)]
  have hcop : Nat.Coprime (sylvester i) (P n/sylvester i) := by
    rw [hf,Nat.coprime_prod_right_iff]
    exact fun j hj => seq_coprime i j (Ne.symm (mem_erase.mp hj).1)
  exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqi (hg i (mem_range.mp hi)))

private theorem h39_eq (n : ℕ) : h39 n = P n := by
  simp [h39,seq]

private theorem weights39 (n : ℕ) (hn : 1 ≤ n) :
    (∀ i < n, sylvester i ∣ h39 n) ∧
    (∀ i ≤ n, w39 n i ∣ h39 n) ∧
    (∑ i ∈ range (n+1), w39 n i) = h39 n ∧
    ∀ j ≤ n, ((range (n+1)).erase j).gcd (w39 n) = 1 := by
  have hW (i : ℕ) (hi : i < n) : w39 n i = P n / sylvester i := by
    simp [w39,hi,h39_eq]
  have hnW : w39 n n = 1 := by simp [w39]
  refine ⟨fun i hi => by rw [h39_eq]; exact seq_dvd hi,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [hW i h,h39_eq]
      exact Nat.div_dvd_of_dvd (seq_dvd h)
    · rw [hnW]; exact one_dvd _
  · rw [sum_range_succ,hnW,h39_eq,sum_congr rfl (fun i hi => hW i (mem_range.mp hi))]
    have h := scaled_sum n 1
    simp only [one_mul] at h
    rw [h]
    have := posP n
    omega
  · intro j hj
    by_cases he : j = n
    · subst j
      rw [show (range (n+1)).erase n = range n by
        ext i; simp only [mem_erase,mem_range]; omega]
      rw [gcd_congr rfl (fun i hi => hW i (mem_range.mp hi))]
      exact gcd_cofactors n (by omega)
    · have h := gcd_dvd (s := (range (n+1)).erase j) (f := w39 n)
        (mem_erase.mpr ⟨Ne.symm he,mem_range.mpr (by omega)⟩ : n ∈ _)
      exact Nat.dvd_one.mp (hnW ▸ h)

private theorem weights32 (n : ℕ) (hn : 2 ≤ n) :
    (∀ i, i+2 ≤ n → sylvester i ∣ h32 n) ∧
    (∀ i < n, w32 n i ∣ h32 n) ∧
    (∑ i ∈ range (n+1), w32 n i) = h32 n ∧
    (∑ i ∈ range (n-1), w32 n i) = (2*sylvester (n-1)-3)*(sylvester (n-1)-2) ∧
    ∀ j ≤ n, ((range (n+1)).erase j).gcd (w32 n) = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let A := P m
  let k := 2*A - 1
  have hA : 0 < A := posP _
  have hm : 0 < m := by omega
  have hK : 2*sylvester (m.succ-1)-3 = k := by
    simp only [Nat.succ_sub_one,seq]
    dsimp [k,A]
    omega
  have hB : sylvester (m.succ-1)-2 = A-1 := by simp [seq,A]
  have hH : h32 (m+1) = k*A := by
    rw [h32,hK,Nat.add_sub_cancel,seq]
    simp [A,mul_comm]
  have hD (i : ℕ) (hi : i < m) : sylvester i ∣ h32 (m+1) :=
    hH.symm ▸ dvd_mul_of_dvd_right (seq_dvd hi) k
  have hW (i : ℕ) (hi : i < m) : w32 (m+1) i = k * (A/sylvester i) := by
    rw [w32,if_pos (by omega),hH,Nat.mul_div_assoc _ (seq_dvd hi)]
  have hM : w32 (m+1) m = A := by
    rw [w32,if_neg (by omega),if_pos rfl]
    simp [seq,A]
  have hN : w32 (m+1) (m+1) = A-1 := by
    rw [w32,if_neg (by omega),if_neg (by omega)]
    exact hB
  have hs : (∑ i ∈ range m, w32 (m+1) i) = k*(A-1) := by
    calc
      _ = ∑ i ∈ range m, k * P m / sylvester i := by
        apply sum_congr rfl
        intro i hi
        rw [hW i (mem_range.mp hi),Nat.mul_div_assoc _ (seq_dvd (mem_range.mp hi))]
      _ = _ := scaled_sum m k
  refine ⟨fun i hi => hD i (by omega),?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i < m
    · rw [hW i h,hH,← Nat.mul_div_assoc _ (seq_dvd h)]
      exact Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right (seq_dvd h) k)
    · have he : i = m := by omega
      subst i
      rw [hM,hH]
      exact dvd_mul_left _ _
  · rw [sum_range_succ,sum_range_succ,hM,hN,hs,hH]
    have hk1 : k*(A-1) = k*A-k := by rw [Nat.mul_sub,mul_one]
    rw [hk1]
    have hka : k ≤ k*A := by nlinarith
    dsimp [k] at *
    omega
  · rw [Nat.succ_sub_one,hs]
    exact congrArg₂ (·*·) hK.symm hB.symm
  · intro j hj
    let g := ((range (m+1+1)).erase j).gcd (w32 (m+1))
    change g = 1
    have dg (i : ℕ) (hi : i ≤ m+1) (hne : i ≠ j) : g ∣ w32 (m+1) i :=
      gcd_dvd (mem_erase.mpr ⟨hne,mem_range.mpr (by omega)⟩)
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro q hq hqg
    have qW (i : ℕ) (hi : i ≤ m+1) (hne : i ≠ j) : q ∣ w32 (m+1) i := hqg.trans (dg i hi hne)
    apply hq.not_dvd_one
    by_cases hj₁ : j=m+1
    · have hqA : q ∣ A := hM ▸ qW m (by omega) (by omega)
      have hG : q ∣ (range m).gcd (fun i => k*(A/sylvester i)) :=
        dvd_gcd fun i hi => (hW i (mem_range.mp hi)) ▸ qW i (by have := mem_range.mp hi; omega)
          (by have := mem_range.mp hi; omega)
      change q ∣ (range m).gcd (fun i => k*(P m/sylvester i)) at hG
      rw [Finset.gcd_mul_left,gcd_cofactors m hm,mul_one] at hG
      have hG' : q ∣ k := by simpa using hG
      convert Nat.dvd_sub (dvd_mul_of_dvd_right hqA 2) hG' using 1
      dsimp [k]
      omega
    have hqB : q ∣ A-1 := hN ▸ qW (m+1) (by omega) (Ne.symm hj₁)
    by_cases hj₂ : j=m
    · have hqH := (qW 0 (by omega) (by omega)).trans
        (show w32 (m+1) 0 ∣ h32 (m+1) by
          rw [hW 0 hm,hH,← Nat.mul_div_assoc _ (seq_dvd hm)]
          exact Nat.div_dvd_of_dvd (dvd_mul_of_dvd_right (seq_dvd hm) k))
      rw [hH] at hqH
      rcases hq.dvd_mul.mp hqH with hd|hd
      · convert Nat.dvd_sub hd (dvd_mul_of_dvd_right hqB 2) using 1
        dsimp [k]
        omega
      · convert Nat.dvd_sub hd hqB using 1
        omega
    · have hd : q ∣ A := hM ▸ qW m (by omega) (Ne.symm hj₂)
      convert Nat.dvd_sub hd hqB using 1
      omega

theorem result : type_of% @OMA.S_arxiv_2308_06563.main := by
  refine ⟨seq,?_,weights39,weights32,by decide,by decide,by decide⟩
  intro n
  rw [seq n,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact inv_sum n

end OMA.X_arxiv_2308_06563

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563.main := OMA.X_arxiv_2308_06563.result
