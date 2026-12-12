import OMAReductions.R_oeis_a306526_R2

open OMA.S_oeis_a306526

private theorem next (k : ℕ) :
    Nat.primeCounting (k+1) =
    Nat.primeCounting k + if Nat.Prime (k+1) then 1 else 0 := by
  exact Nat.count_succ Nat.Prime (k+1)

theorem OMA.solution : OMA.R_oeis_a306526_R2.H1 := by
  intro b L U M hl lt low high linear
  let w (k : ℕ) := k+1 - Nat.primeCounting k
  have cap (k : ℕ) : Nat.primeCounting k ≤ k+1 := Nat.count_le Nat.Prime
  have step (k : ℕ) : w k ≤ w (k+1) ∧ w (k+1) ≤ w k + 1 ∧
      (w k = w (k+1) ↔ Nat.Prime (k+1)) := by
    unfold w
    have := cap k
    rw [next]
    by_cases h : Nat.Prime (k+1) <;> simp [h]
    omega
  have mono : Monotone w := monotone_nat_of_le_succ fun i => (step i).1
  have left : w L < M := by
    have := low L hl le_rfl
    have := linear L le_rfl lt.le
    have := cap L
    unfold w
    omega
  have right : M < w U := by
    have := high U le_rfl
    have := linear U lt.le le_rfl
    unfold w
    omega
  have inside (k : ℕ) (h : w k = M) : L < k ∧ k < U := by
    constructor
    · by_contra! no
      exact (mono no).not_gt (h.symm ▸ left : w L < w k)
    · by_contra! no
      have := mono no
      omega
  have equal (k : ℕ) (h : w k = M) : zeroDigitCount b k = Nat.primeCounting k := by
    obtain ⟨l,r⟩ := inside k h
    have := linear k l.le r.le
    have := cap k
    unfold w at h
    omega
  constructor
  · rintro ⟨j,fst,lst⟩ ⟨p,hp,he⟩
    have wp : w p = M := by unfold w; omega
    obtain ⟨pl,pu⟩ := inside p wp
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have wr := ((step r).2.2.mpr hp).trans wp
    have lower : j ≤ r := fst.2 (show r ∈ {k | 2 < k ∧ Nat.primeCounting k ≤ zeroDigitCount b k}
      from ⟨by have := (inside r wr).1; omega,(equal r wr).ge⟩)
    have upper : r+1 ≤ j := lst.2
      (show r+1 ∈ {k | zeroDigitCount b k ≤ Nat.primeCounting k} from (equal _ wp).le)
    omega
  · intro no
    have ex : ∃ k, M ≤ w k := ⟨U,right.le⟩
    let j := Nat.find ex
    have ge : M ≤ w j := Nat.find_spec ex
    have pre (i) (hi : i < j) : w i < M := lt_of_not_ge (Nat.find_min ex hi)
    have lj : L < j := lt_of_not_ge fun h => (mono h).not_gt (left.trans_le ge)
    have eq : w j = M := by
      have s := pre (j-1) (by omega)
      have t := (step (j-1)).2.1
      rw [show j-1+1 = j by omega] at t
      omega
    have post : M < w (j+1) := by
      have a := (step j).1
      by_contra! h
      have pr := (step j).2.2.mp (by omega)
      apply no
      refine ⟨j+1,pr,?_⟩
      have := cap (j+1)
      unfold w at a h eq
      omega
    have tie := equal j eq
    refine ⟨j,⟨⟨by omega,tie.ge⟩,?_⟩,⟨tie.le,?_⟩⟩
    · rintro i ⟨gt,le⟩
      by_contra! h
      have iu := (inside j eq).2
      by_cases iL : i ≤ L
      · exact le.not_gt (low i gt iL)
      have := linear i (by omega) (by omega)
      have t := pre i h
      unfold w at t
      omega
    · intro i hi
      change zeroDigitCount b i ≤ Nat.primeCounting i at hi
      by_contra! h
      by_cases ui : U ≤ i
      · exact hi.not_gt (high i ui)
      have := linear i (by omega) (by omega)
      have t := post.trans_le (mono h)
      have := cap i
      unfold w at t
      omega
