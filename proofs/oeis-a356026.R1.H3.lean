import OMAReductions.R_oeis_a356026_R1

namespace Dec02A356026
open OMA.S_oeis_a356026

private theorem tail (s : Bool) (k i : ℕ) (h : 2 * (k - 1) ≤ i) :
    row s k i = i + k + 1 := by
  induction k generalizing i with
  | zero => simp [row]
  | succ k ih =>
    have he : ¬ i < 2 * k := by omega
    rw [row, if_neg he, ih (i+1) (by omega)]
    omega

private theorem row_le (s : Bool) (k i : ℕ) (h : i ≤ 2*k) :
    row s k i ≤ 3*k+1 := by
  induction k generalizing i with
  | zero => simpa [row] using h
  | succ k ih =>
    by_cases hi : i < 2*k
    · rw [row,if_pos hi]
      split <;> (apply (ih _ (by omega)).trans; omega)
    · rw [tail s (k+1) i (by omega)]
      omega

private theorem right (s : Bool) (e r k i : ℕ) (he : e ≤ 1)
    (hs : s = decide (e = 1)) (hk : r+2 ≤ k)
    (hi : i + e + 2^(r+2) = 2*k+4) :
    row s k i = 3*(k-r)+1-e := by
  induction r generalizing k i with
  | zero =>
    norm_num at hi
    rw [tail s k i (by omega)]
    omega
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      have pow_pos : 0 < (2:ℕ)^(r+2) := by positivity
      have pow_ge : 4 ≤ (2:ℕ)^(r+2) := by
        have h : 0 < (2:ℕ)^r := by positivity
        rw [pow_add]
        norm_num
        omega
      have pow_even : (2:ℕ)^(r+2) % 2 = 0 := by
        rw [pow_add]; norm_num [Nat.mul_mod]
      rw [show r+1+2 = (r+2)+1 by omega, pow_succ] at hi
      have hb : i < 2*k := by omega
      have hpar : i%2 = e := by omega
      have hright : ¬ (i%2=0 ↔ s=true) := by
        rw [hpar, hs]
        interval_cases e <;> decide
      rw [row,if_pos hb,if_neg hright, ih k (k+1+i/2) (by omega) (by omega)]
      omega

private theorem envelope (s : Bool) (r k i : ℕ) (hk : r+1 ≤ k)
    (hi : i + 5*2^r ≤ 2*k+4) : row s k i ≤ 3*(k-r)+1 := by
  induction r generalizing k i with
  | zero =>
    norm_num at hi
    exact row_le s k i (by omega)
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ] at hi
      have hp : 0 < (2:ℕ)^r := by positivity
      have hb : i < 2*k := by omega
      rw [row, if_pos hb]
      split
      · exact (ih k _ (by omega) (by omega)).trans (by omega)
      · exact (ih k _ (by omega) (by omega)).trans (by omega)

private theorem source (e m : ℕ) (he : e ≤ 1) :
    let n := 2^(m+3)-4+e
    m ≤ n ∧ row (!decide (e=1)) n n < row (decide (e=1)) n n := by
  let P := 2^(m+1)
  have hP : P%2=0 := by dsimp [P]; rw [pow_succ]; norm_num [Nat.mul_mod]
  have hp0 : 0 < (2:ℕ)^m := by positivity
  have hpm : m+1 ≤ (2:ℕ)^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hPmin : 2*(m+1) ≤ P := by dsimp [P]; rw [pow_succ]; omega
  have hPdef : (2:ℕ)^(m+3)=4*P := by
    dsimp [P]; rw [show m+3=(m+1)+2 by omega, pow_add]; norm_num; omega
  let n := 2^(m+3)-4+e
  have hn : n=4*P-4+e := by simp only [n,hPdef]
  have hmod : n%2=e := by omega
  have hm : m+3 ≤ n := by omega
  have hp4 : (2:ℕ)^(m+1+2)=4*P := by convert hPdef using 1
  have hr := right (decide (e=1)) e (m+1) n n he rfl hm (by omega)
  have hl : row (!decide (e=1)) n n ≤ 3*(n-(m+2))+1 := by
    cases hnk : n with
    | zero => omega
    | succ k =>
      have hi : k+1 < 2*k := by omega
      have hleft : ((k+1)%2=0 ↔ (!decide (e=1)) = true) := by
        rw [← hnk, hmod]
        interval_cases e <;> decide
      change row (!decide (e=1)) (k+1) (k+1) ≤ 3*(k+1-(m+2))+1
      rw [row,if_pos hi,if_pos hleft]
      have hE := envelope (!decide (e=1)) (m+1) k (k-1-(k+1)/2)
        (by omega) (by change k-1-(k+1)/2 + 5*P ≤ 2*k+4; omega)
      exact hE.trans (by omega)
  change m ≤ n ∧ row (!decide (e=1)) n n < row (decide (e=1)) n n
  exact ⟨by omega, by rw [hr]; omega⟩

private theorem h3 : OMA.R_oeis_a356026_R1.H3 := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨hm,h⟩ := source 0 (m+1) (by decide)
  exact ⟨_, h, by omega⟩

end Dec02A356026

theorem OMA.solution : OMA.R_oeis_a356026_R1.H3 := Dec02A356026.h3
