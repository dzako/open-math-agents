import OMAStatements.S_mo_282058
import Mathlib

open scoped Topology Classical
open Filter Set OMA.S_mo_282058

namespace MO282058Disproof

/-- Left shift by `k : ℤ` on `ℤ → Bool`. -/
def shift (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun n => x (n + k)

lemma shift_zero (x : ℤ → Bool) : shift 0 x = x := by
  ext n; simp [shift]

lemma shift_add (k l : ℤ) (x : ℤ → Bool) : shift (k + l) x = shift k (shift l x) := by
  ext n; simp [shift, add_assoc]

lemma continuous_shift (k : ℤ) : Continuous (shift k) := by
  refine continuous_pi fun n => ?_
  simpa [shift] using (continuous_apply (n + k) : Continuous fun x : ℤ → Bool => x (n + k))

/-- The six explicit orbits forming the compact Hausdorff shift space `CounterX`. -/
def c0 : ℤ → Bool := fun _ => false
def c1 : ℤ → Bool := fun _ => true
def step01 (m : ℤ) : ℤ → Bool := fun n => decide (m ≤ n)
def step10 (m : ℤ) : ℤ → Bool := fun n => decide (n < m)
def y1 : ℤ → Bool := fun n => decide (0 ≤ n) && decide (Nat.sqrt n.toNat % 2 = 0)
def y2 : ℤ → Bool := fun n => decide (0 ≤ n) && decide (Nat.sqrt n.toNat % 2 = 1)

lemma shift_c0 (k : ℤ) : shift k c0 = c0 := rfl
lemma shift_c1 (k : ℤ) : shift k c1 = c1 := rfl

lemma shift_step01 (k m : ℤ) : shift k (step01 m) = step01 (m - k) := by
  ext n; simp only [shift, step01, decide_eq_decide]; omega

lemma shift_step10 (k m : ℤ) : shift k (step10 m) = step10 (m - k) := by
  ext n; simp only [shift, step10, decide_eq_decide]; omega

lemma y1_neg {n : ℤ} (hn : n < 0) : y1 n = false := by
  simp [y1, not_le.mpr hn]

lemma y2_neg {n : ℤ} (hn : n < 0) : y2 n = false := by
  simp [y2, not_le.mpr hn]

lemma y2_eq_not_y1 {n : ℤ} (hn : 0 ≤ n) : y2 n = !(y1 n) := by
  simp only [y1, y2, decide_eq_true hn, Bool.true_and]
  have hmod : Nat.sqrt n.toNat % 2 = 0 ∨ Nat.sqrt n.toNat % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

lemma sqrt_eq_of_sq_le_lt {n k : ℕ} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hle : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr h1
  have hlt : Nat.sqrt n < k + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h2)
  omega

lemma y1_block {k : ℕ} {n : ℤ} (h1 : (k * k : ℤ) ≤ n) (h2 : n < ((k + 1) * (k + 1) : ℤ)) :
    y1 n = decide (k % 2 = 0) := by
  have hn0 : 0 ≤ n := le_trans (by positivity) h1
  have hsq : Nat.sqrt n.toNat = k := by
    apply sqrt_eq_of_sq_le_lt
    · zify; rw [Int.toNat_of_nonneg hn0]; exact h1
    · zify; rw [Int.toNat_of_nonneg hn0]; exact h2
  simp [y1, hn0, hsq]

lemma y2_block {k : ℕ} {n : ℤ} (h1 : (k * k : ℤ) ≤ n) (h2 : n < ((k + 1) * (k + 1) : ℤ)) :
    y2 n = decide (k % 2 = 1) := by
  have hn0 : 0 ≤ n := le_trans (by positivity) h1
  have hsq : Nat.sqrt n.toNat = k := by
    apply sqrt_eq_of_sq_le_lt
    · zify; rw [Int.toNat_of_nonneg hn0]; exact h1
    · zify; rw [Int.toNat_of_nonneg hn0]; exact h2
  simp [y2, hn0, hsq]

/-- Every transition `n` of `y1` or `y2` satisfies `n + 1 = s * s` for some `s : ℕ`. -/
lemma y1_trans_sq {n : ℤ} (h : y1 n ≠ y1 (n + 1)) : ∃ s : ℕ, n + 1 = (s * s : ℤ) := by
  by_cases hneg : n < -1
  · exfalso
    rw [y1_neg (by omega), y1_neg (by omega)] at h
    exact h rfl
  · by_cases hm1 : n = -1
    · exact ⟨0, by omega⟩
    · have hn0 : 0 ≤ n := by omega
      set k := Nat.sqrt n.toNat
      have hk1 : k * k ≤ n.toNat := Nat.sqrt_le n.toNat
      have hk2 : n.toNat < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n.toNat
      by_cases hlt : n.toNat + 1 < (k + 1) * (k + 1)
      · exfalso
        have h1 : y1 n = decide (k % 2 = 0) := y1_block
          (by have : ((k * k : ℕ) : ℤ) ≤ (n.toNat : ℤ) := Int.ofNat_le.mpr hk1
              rw [Int.toNat_of_nonneg hn0] at this; exact_mod_cast this)
          (by have : (n.toNat : ℤ) < (((k + 1) * (k + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hk2
              rw [Int.toNat_of_nonneg hn0] at this; exact_mod_cast this)
        have h2 : y1 (n + 1) = decide (k % 2 = 0) := y1_block
          (by have : ((k * k : ℕ) : ℤ) ≤ (n.toNat : ℤ) := Int.ofNat_le.mpr hk1
              rw [Int.toNat_of_nonneg hn0] at this; push_cast at this; linarith)
          (by have : ((n.toNat + 1 : ℕ) : ℤ) < (((k + 1) * (k + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
              push_cast at this; rw [Int.toNat_of_nonneg hn0] at this; exact this)
        exact h (h1.trans h2.symm)
      · refine ⟨k + 1, ?_⟩
        have heq : n.toNat + 1 = (k + 1) * (k + 1) := by omega
        have hcast : ((n.toNat + 1 : ℕ) : ℤ) = (((k + 1) * (k + 1) : ℕ) : ℤ) := by exact_mod_cast heq
        push_cast at hcast
        rw [Int.toNat_of_nonneg hn0] at hcast
        exact hcast

lemma y2_trans_sq {n : ℤ} (h : y2 n ≠ y2 (n + 1)) : ∃ s : ℕ, n + 1 = (s * s : ℤ) := by
  by_cases hneg : n < -1
  · exfalso
    rw [y2_neg (by omega), y2_neg (by omega)] at h
    exact h rfl
  · by_cases hm1 : n = -1
    · exact ⟨0, by omega⟩
    · have hn0 : 0 ≤ n := by omega
      set k := Nat.sqrt n.toNat
      have hk1 : k * k ≤ n.toNat := Nat.sqrt_le n.toNat
      have hk2 : n.toNat < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n.toNat
      by_cases hlt : n.toNat + 1 < (k + 1) * (k + 1)
      · exfalso
        have h1 : y2 n = decide (k % 2 = 1) := y2_block
          (by have : ((k * k : ℕ) : ℤ) ≤ (n.toNat : ℤ) := Int.ofNat_le.mpr hk1
              rw [Int.toNat_of_nonneg hn0] at this; exact_mod_cast this)
          (by have : (n.toNat : ℤ) < (((k + 1) * (k + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hk2
              rw [Int.toNat_of_nonneg hn0] at this; exact_mod_cast this)
        have h2 : y2 (n + 1) = decide (k % 2 = 1) := y2_block
          (by have : ((k * k : ℕ) : ℤ) ≤ (n.toNat : ℤ) := Int.ofNat_le.mpr hk1
              rw [Int.toNat_of_nonneg hn0] at this; push_cast at this; linarith)
          (by have : ((n.toNat + 1 : ℕ) : ℤ) < (((k + 1) * (k + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr hlt
              push_cast at this; rw [Int.toNat_of_nonneg hn0] at this; exact this)
        exact h (h1.trans h2.symm)
      · refine ⟨k + 1, ?_⟩
        have heq : n.toNat + 1 = (k + 1) * (k + 1) := by omega
        have hcast : ((n.toNat + 1 : ℕ) : ℤ) = (((k + 1) * (k + 1) : ℕ) : ℤ) := by exact_mod_cast heq
        push_cast at hcast
        rw [Int.toNat_of_nonneg hn0] at hcast
        exact hcast

lemma two_sq_bound {a b : ℤ} {s₁ s₂ : ℕ} (hab : a < b)
    (h1 : a + 1 = (s₁ * s₁ : ℤ)) (h2 : b + 1 = (s₂ * s₂ : ℤ)) :
    -1 ≤ a ∧ a ≤ (b - a) ^ 2 := by
  have hs : s₁ < s₂ := by nlinarith
  have hdiff : (2 * s₁ + 1 : ℤ) ≤ b - a := by nlinarith
  have hsle : (s₁ : ℤ) ≤ b - a := by omega
  constructor <;> nlinarith

/-- If `shift m y1` has two transitions `a < b`, then `m` lies in `[-1 - a, (b - a)^2 - a]`. -/
lemma shift_y1_two_trans_bound {m a b : ℤ} (hab : a < b)
    (ha : shift m y1 a ≠ shift m y1 (a + 1))
    (hb : shift m y1 b ≠ shift m y1 (b + 1)) :
    -1 - a ≤ m ∧ m ≤ (b - a) ^ 2 - a := by
  simp only [shift] at ha hb
  have ha' : y1 (a + m) ≠ y1 ((a + m) + 1) := by simpa [add_right_comm] using ha
  have hb' : y1 (b + m) ≠ y1 ((b + m) + 1) := by simpa [add_right_comm] using hb
  obtain ⟨s₁, hs₁⟩ := y1_trans_sq ha'
  obtain ⟨s₂, hs₂⟩ := y1_trans_sq hb'
  have h := two_sq_bound (a := a + m) (b := b + m) (by omega) hs₁ hs₂
  have hba : (b + m) - (a + m) = b - a := by ring
  rw [hba] at h
  omega

lemma shift_y2_two_trans_bound {m a b : ℤ} (hab : a < b)
    (ha : shift m y2 a ≠ shift m y2 (a + 1))
    (hb : shift m y2 b ≠ shift m y2 (b + 1)) :
    -1 - a ≤ m ∧ m ≤ (b - a) ^ 2 - a := by
  simp only [shift] at ha hb
  have ha' : y2 (a + m) ≠ y2 ((a + m) + 1) := by simpa [add_right_comm] using ha
  have hb' : y2 (b + m) ≠ y2 ((b + m) + 1) := by simpa [add_right_comm] using hb
  obtain ⟨s₁, hs₁⟩ := y2_trans_sq ha'
  obtain ⟨s₂, hs₂⟩ := y2_trans_sq hb'
  have h := two_sq_bound (a := a + m) (b := b + m) (by omega) hs₁ hs₂
  have hba : (b + m) - (a + m) = b - a := by ring
  rw [hba] at h
  omega

/-- The underlying set of our compact Hausdorff shift space `CounterX`. -/
def Xset : Set (ℤ → Bool) :=
  {c0, c1} ∪ Set.range step01 ∪ Set.range step10 ∪
    Set.range (fun m => shift m y1) ∪ Set.range (fun m => shift m y2)

lemma c0_mem_Xset : c0 ∈ Xset := by simp [Xset]
lemma c1_mem_Xset : c1 ∈ Xset := by simp [Xset]
lemma step01_mem_Xset (m : ℤ) : step01 m ∈ Xset := by simp [Xset]
lemma step10_mem_Xset (m : ℤ) : step10 m ∈ Xset := by simp [Xset]
lemma shift_y1_mem_Xset (m : ℤ) : shift m y1 ∈ Xset := by simp [Xset]
lemma shift_y2_mem_Xset (m : ℤ) : shift m y2 ∈ Xset := by simp [Xset]

lemma shift_mem_Xset (k : ℤ) {x : ℤ → Bool} (hx : x ∈ Xset) : shift k x ∈ Xset := by
  rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact c0_mem_Xset
  · exact c1_mem_Xset
  · rw [shift_step01]; exact step01_mem_Xset (m - k)
  · rw [shift_step10]; exact step10_mem_Xset (m - k)
  · rw [← shift_add]; exact shift_y1_mem_Xset (k + m)
  · rw [← shift_add]; exact shift_y2_mem_Xset (k + m)

/-- Constant characterization for sequences without transitions. -/
lemma eq_const_of_no_trans {x : ℤ → Bool} (h : ∀ n : ℤ, x n = x (n + 1)) :
    ∀ n : ℤ, x n = x 0 := by
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [← h k, ih]
  | pred k ih =>
    have h1 := h (-↑k - 1)
    have h2 : (-↑k - 1 : ℤ) + 1 = -↑k := by omega
    rw [h2] at h1
    rw [h1, ih]

/-- Single-transition characterization: a sequence with exactly one transition is `step01` or `step10`. -/
lemma eq_step_of_unique_trans {x : ℤ → Bool} {n₀ : ℤ}
    (ht : x n₀ ≠ x (n₀ + 1)) (huniq : ∀ n : ℤ, x n ≠ x (n + 1) → n = n₀) :
    x = step01 (n₀ + 1) ∨ x = step10 (n₀ + 1) := by
  have hle : ∀ n : ℤ, n ≤ n₀ → x n = x n₀ := by
    intro n hn
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = n₀ - d := ⟨(n₀ - n).toNat, by omega⟩
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hne : n₀ - ↑(d + 1) ≠ n₀ := by omega
      have heq : x (n₀ - ↑(d + 1)) = x (n₀ - ↑(d + 1) + 1) := by
        by_contra hcon
        exact hne (huniq _ hcon)
      have harg : (n₀ - ↑(d + 1) + 1 : ℤ) = n₀ - ↑d := by omega
      rw [harg] at heq
      rw [heq, ih (by omega)]
  have hgt : ∀ n : ℤ, n₀ + 1 ≤ n → x n = x (n₀ + 1) := by
    intro n hn
    obtain ⟨d, hd⟩ : ∃ d : ℕ, n = (n₀ + 1) + d := ⟨(n - (n₀ + 1)).toNat, by omega⟩
    subst hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hne : (n₀ + 1) + ↑d ≠ n₀ := by omega
      have heq : x ((n₀ + 1) + ↑d) = x ((n₀ + 1) + ↑d + 1) := by
        by_contra hcon
        exact hne (huniq _ hcon)
      have harg : (n₀ + 1 + ↑(d + 1) : ℤ) = (n₀ + 1) + ↑d + 1 := by omega
      rw [harg, ← heq, ih (by omega)]
  cases h0 : x n₀
  · left
    have h1 : x (n₀ + 1) = true := by
      cases h1' : x (n₀ + 1)
      · exfalso; exact ht (h0.trans h1'.symm)
      · rfl
    ext n
    by_cases hn : n₀ + 1 ≤ n
    · rw [hgt n hn, h1]; simp [step01, hn]
    · rw [hle n (by omega), h0]; simp [step01, hn]
  · right
    have h1 : x (n₀ + 1) = false := by
      cases h1' : x (n₀ + 1)
      · rfl
      · exfalso; exact ht (h0.trans h1'.symm)
    ext n
    by_cases hn : n < n₀ + 1
    · rw [hle n (by omega), h0]; simp [step10, hn]
    · rw [hgt n (by omega), h1]; simp [step10, hn]

lemma step01_trans_unique {m n : ℤ} (h : step01 m n ≠ step01 m (n + 1)) : n = m - 1 := by
  simp only [step01] at h
  by_cases h1 : m ≤ n
  · exfalso
    have h2 : m ≤ n + 1 := by omega
    simp [h1, h2] at h
  · by_cases h2 : m ≤ n + 1
    · omega
    · exfalso; simp [h1, h2] at h

lemma step10_trans_unique {m n : ℤ} (h : step10 m n ≠ step10 m (n + 1)) : n = m - 1 := by
  simp only [step10] at h
  by_cases h1 : n < m
  · by_cases h2 : n + 1 < m
    · exfalso; simp [h1, h2] at h
    · omega
  · exfalso
    have h2 : ¬ (n + 1 < m) := by omega
    simp [h1, h2] at h

lemma isOpen_coord_eq (i : ℤ) (b : Bool) : IsOpen {z : ℤ → Bool | z i = b} :=
  (isOpen_discrete {b}).preimage (f := fun z : ℤ → Bool => z i) (continuous_apply i)

/-- `Xset` is closed in `ℤ → Bool`, hence compact Hausdorff. -/
lemma isClosed_Xset : IsClosed Xset := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_cases hnotrans : ∀ n : ℤ, x n = x (n + 1)
  · cases h0 : x 0
    · have : x = c0 := by ext n; rw [eq_const_of_no_trans hnotrans n, h0]; rfl
      rw [this]; exact c0_mem_Xset
    · have : x = c1 := by ext n; rw [eq_const_of_no_trans hnotrans n, h0]; rfl
      rw [this]; exact c1_mem_Xset
  · push Not at hnotrans
    obtain ⟨n₀, hn₀⟩ := hnotrans
    by_cases huniq : ∀ n : ℤ, x n ≠ x (n + 1) → n = n₀
    · rcases eq_step_of_unique_trans hn₀ huniq with rfl | rfl
      · exact step01_mem_Xset (n₀ + 1)
      · exact step10_mem_Xset (n₀ + 1)
    · push Not at huniq
      obtain ⟨n₁, hn₁, hne⟩ := huniq
      obtain ⟨a, b, hab, ha, hb⟩ :
          ∃ a b : ℤ, a < b ∧ x a ≠ x (a + 1) ∧ x b ≠ x (b + 1) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨n₁, n₀, hlt, hn₁, hn₀⟩
        · exact ⟨n₀, n₁, hgt, hn₀, hn₁⟩
      let M : Finset ℤ := Finset.Icc (-1 - a) ((b - a) ^ 2 - a)
      let Sfin : Finset (ℤ → Bool) :=
        M.image (fun m => shift m y1) ∪ M.image (fun m => shift m y2)
      let U : Set (ℤ → Bool) :=
        {z | z a = x a} ∩ ({z | z (a + 1) = x (a + 1)} ∩
          ({z | z b = x b} ∩ {z | z (b + 1) = x (b + 1)}))
      have hU_open : IsOpen U :=
        (isOpen_coord_eq a (x a)).inter
          ((isOpen_coord_eq (a + 1) (x (a + 1))).inter
            ((isOpen_coord_eq b (x b)).inter (isOpen_coord_eq (b + 1) (x (b + 1)))))
      have hxU : x ∈ U := ⟨rfl, rfl, rfl, rfl⟩
      have hsub : U ∩ Xset ⊆ (Sfin : Set (ℤ → Bool)) := by
        intro q ⟨hqU, hqX⟩
        have hqa : q a ≠ q (a + 1) := by rw [hqU.1, hqU.2.1]; exact ha
        have hqb : q b ≠ q (b + 1) := by rw [hqU.2.2.1, hqU.2.2.2]; exact hb
        rcases hqX with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
        · exact absurd rfl hqa
        · exact absurd rfl hqa
        · have ea := step01_trans_unique hqa
          have eb := step01_trans_unique hqb
          omega
        · have ea := step10_trans_unique hqa
          have eb := step10_trans_unique hqb
          omega
        · have hm := shift_y1_two_trans_bound hab hqa hqb
          exact Finset.mem_coe.mpr (Finset.mem_union_left (M.image fun m => shift m y2)
            (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr hm, rfl⟩))
        · have hm := shift_y2_two_trans_bound hab hqa hqb
          exact Finset.mem_coe.mpr (Finset.mem_union_right (M.image fun m => shift m y1)
            (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr hm, rfl⟩))
      have hx_cl : x ∈ closure (Sfin : Set (ℤ → Bool)) := by
        rw [mem_closure_iff]
        intro V hV hxV
        obtain ⟨q, hqVU, hqX⟩ := (mem_closure_iff.mp hx) (V ∩ U) (hV.inter hU_open) ⟨hxV, hxU⟩
        exact ⟨q, hqVU.1, hsub ⟨hqVU.2, hqX⟩⟩
      rw [Sfin.finite_toSet.isClosed.closure_eq] at hx_cl
      have hSsub : (Sfin : Set (ℤ → Bool)) ⊆ Xset := by
        intro q hq
        have hq' : q ∈ M.image (fun m => shift m y1) ∪ M.image (fun m => shift m y2) :=
          Finset.mem_coe.mp hq
        rcases Finset.mem_union.mp hq' with h1 | h2
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1; exact shift_y1_mem_Xset m
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h2; exact shift_y2_mem_Xset m
      exact hSsub hx_cl

/-- The compact Hausdorff space `CounterX` for our counterexample. -/
abbrev CounterX := {x : ℤ → Bool // x ∈ Xset}

instance : CompactSpace CounterX :=
  isCompact_iff_compactSpace.mp isClosed_Xset.isCompact

/-- Concrete elements of `CounterX`. -/
def xc0 : CounterX := ⟨c0, c0_mem_Xset⟩
def xc1 : CounterX := ⟨c1, c1_mem_Xset⟩
def xstep01 (m : ℤ) : CounterX := ⟨step01 m, step01_mem_Xset m⟩
def xstep10 (m : ℤ) : CounterX := ⟨step10 m, step10_mem_Xset m⟩
def xy1 (m : ℤ) : CounterX := ⟨shift m y1, shift_y1_mem_Xset m⟩
def xy2 (m : ℤ) : CounterX := ⟨shift m y2, shift_y2_mem_Xset m⟩

/-- Action of `Multiplicative ℤ` on `CounterX` by shifts. -/
def shiftAct (k : ℤ) (x : CounterX) : CounterX := ⟨shift k x.1, shift_mem_Xset k x.2⟩

instance : MulAction (Multiplicative ℤ) CounterX where
  smul t x := shiftAct (Multiplicative.toAdd t) x
  one_smul x := Subtype.ext (shift_zero x.1)
  mul_smul t₁ t₂ x := Subtype.ext (shift_add (Multiplicative.toAdd t₁) (Multiplicative.toAdd t₂) x.1)

instance : ContinuousConstSMul (Multiplicative ℤ) CounterX where
  continuous_const_smul t :=
    ((continuous_shift (Multiplicative.toAdd t)).comp continuous_subtype_val).subtype_mk _

lemma step01_injective : Function.Injective step01 := by
  intro m₁ m₂ h
  have h1 : step01 m₂ m₁ = step01 m₁ m₁ := (congrFun h m₁).symm
  have h2 : step01 m₁ m₂ = step01 m₂ m₂ := congrFun h m₂
  simp only [step01, le_refl, decide_true, decide_eq_true_eq] at h1 h2
  omega

instance : FaithfulSMul (Multiplicative ℤ) CounterX where
  eq_of_smul_eq_smul {t₁ t₂} h := by
    have h0 := congrArg Subtype.val (h (xstep01 0))
    change shift (Multiplicative.toAdd t₁) (step01 0) =
      shift (Multiplicative.toAdd t₂) (step01 0) at h0
    rw [shift_step01, shift_step01] at h0
    have heq := step01_injective h0
    exact Multiplicative.toAdd.injective (by omega)

/-- Pairwise disjointness lemmas among the six orbits of `Xset`. -/
lemma y1_eval_0 : y1 0 = true := by simpa using y1_block (k := 0) (n := 0) (by omega) (by omega)
lemma y1_eval_1 : y1 1 = false := by simpa using y1_block (k := 1) (n := 1) (by omega) (by omega)
lemma y2_eval_0 : y2 0 = false := by simpa using y2_block (k := 0) (n := 0) (by omega) (by omega)
lemma y2_eval_1 : y2 1 = true := by simpa using y2_block (k := 1) (n := 1) (by omega) (by omega)
lemma y2_eval_2 : y2 2 = true := by simpa using y2_block (k := 1) (n := 2) (by omega) (by omega)
lemma y2_eval_3 : y2 3 = true := by simpa using y2_block (k := 1) (n := 3) (by omega) (by omega)
lemma y2_eval_4 : y2 4 = false := by simpa using y2_block (k := 2) (n := 4) (by omega) (by omega)

lemma c0_ne_c1 : c0 ≠ c1 := fun h => by simpa [c0, c1] using congrFun h 0
lemma xc0_ne_xc1 : xc0 ≠ xc1 := fun h => c0_ne_c1 (congrArg Subtype.val h)

lemma c1_ne_step01 (m : ℤ) : c1 ≠ step01 m := fun h => by
  have := congrFun h (m - 1); simp [c1, step01] at this

lemma c1_ne_step10 (m : ℤ) : c1 ≠ step10 m := fun h => by
  have := congrFun h m; simp [c1, step10] at this

lemma c1_ne_shift_y1 (m : ℤ) : c1 ≠ shift m y1 := fun h => by
  have h1 := congrFun h (-1 - m)
  have harg : (-1 - m) + m = -1 := by omega
  simp only [c1, shift, harg, y1_neg (show (-1 : ℤ) < 0 by omega)] at h1
  exact Bool.false_ne_true h1.symm

lemma c1_ne_shift_y2 (m : ℤ) : c1 ≠ shift m y2 := fun h => by
  have h1 := congrFun h (-1 - m)
  have harg : (-1 - m) + m = -1 := by omega
  simp only [c1, shift, harg, y2_neg (show (-1 : ℤ) < 0 by omega)] at h1
  exact Bool.false_ne_true h1.symm

lemma c0_ne_step01 (m : ℤ) : c0 ≠ step01 m := fun h => by
  have := congrFun h m; simp [c0, step01] at this

lemma c0_ne_step10 (m : ℤ) : c0 ≠ step10 m := fun h => by
  have := congrFun h (m - 1); simp [c0, step10] at this

lemma c0_ne_shift_y1 (m : ℤ) : c0 ≠ shift m y1 := fun h => by
  have := congrFun h (-m); simp [c0, shift, y1_eval_0] at this

lemma c0_ne_shift_y2 (m : ℤ) : c0 ≠ shift m y2 := fun h => by
  have := congrFun h (1 - m); simp [c0, shift, y2_eval_1] at this

lemma step01_ne_step10 (m₁ m₂ : ℤ) : step01 m₁ ≠ step10 m₂ := fun h => by
  have := congrFun h (max m₁ m₂)
  simp [step01, step10] at this

lemma step01_ne_shift_y1 (m₁ m₂ : ℤ) : step01 m₁ ≠ shift m₂ y1 := fun h => by
  have h0 := congrFun h (-m₂)
  have h1 := congrFun h (1 - m₂)
  simp [step01, shift, y1_eval_0, y1_eval_1] at h0 h1
  omega

lemma step01_ne_shift_y2 (m₁ m₂ : ℤ) : step01 m₁ ≠ shift m₂ y2 := fun h => by
  have h1 := congrFun h (1 - m₂)
  have h4 := congrFun h (4 - m₂)
  simp [step01, shift, y2_eval_1, y2_eval_4] at h1 h4
  omega

lemma step10_ne_shift_y1 (m₁ m₂ : ℤ) : step10 m₁ ≠ shift m₂ y1 := fun h => by
  have hm := congrFun h (-1 - m₂)
  have h0 := congrFun h (-m₂)
  have hneg : y1 (-1) = false := y1_neg (by omega)
  simp [step10, shift, hneg, y1_eval_0] at hm h0
  omega

lemma step10_ne_shift_y2 (m₁ m₂ : ℤ) : step10 m₁ ≠ shift m₂ y2 := fun h => by
  have h0 := congrFun h (-m₂)
  have h1 := congrFun h (1 - m₂)
  simp [step10, shift, y2_eval_0, y2_eval_1] at h0 h1
  omega

lemma shift_y1_ne_shift_y2 (m₁ m₂ : ℤ) : shift m₁ y1 ≠ shift m₂ y2 := fun h => by
  have h1 := congrFun h (-m₁)
  simp [shift, y1_eval_0] at h1
  have hge1 : 1 ≤ -m₁ + m₂ := by
    by_contra hlt
    push Not at hlt
    have : (-m₁ + m₂ < 0) ∨ (-m₁ + m₂ = 0) := by omega
    rcases this with hn | hz
    · rw [y2_neg hn] at h1; exact Bool.false_ne_true h1
    · rw [hz, y2_eval_0] at h1; exact Bool.false_ne_true h1
  have h2 := congrFun h (1 - m₂)
  simp [shift, y2_eval_1] at h2
  have hge0 : 0 ≤ 1 - m₂ + m₁ := by
    by_contra hlt
    push Not at hlt
    rw [y1_neg hlt] at h2
    exact Bool.false_ne_true h2
  have heq : m₂ - m₁ = 1 := by omega
  have h3 := congrFun h (1 - m₁)
  have harg : (1 - m₁) + m₂ = 2 := by omega
  simp [shift, y1_eval_1, harg, y2_eval_2] at h3

/-- The three minimal idempotents `u, v, w : CounterX → CounterX`. -/
noncomputable def uMap (x : CounterX) : CounterX :=
  if x.1 = c1 ∨ ∃ m, x.1 = step10 m then xc1 else xc0

noncomputable def vMap (x : CounterX) : CounterX :=
  if x.1 = c1 ∨ (∃ m, x.1 = step01 m) ∨ (∃ m, x.1 = shift m y1) then xc1 else xc0

noncomputable def wMap (x : CounterX) : CounterX :=
  if x.1 = c1 ∨ (∃ m, x.1 = step01 m) ∨ (∃ m, x.1 = shift m y2) then xc1 else xc0

lemma uMap_c0 : uMap xc0 = xc0 := by
  unfold uMap
  rw [if_neg]
  rintro (h | ⟨m, h⟩)
  · exact c0_ne_c1 h
  · exact c0_ne_step10 m h

lemma uMap_c1 : uMap xc1 = xc1 := by
  unfold uMap; exact if_pos (Or.inl rfl)

lemma uMap_step01 (m : ℤ) : uMap (xstep01 m) = xc0 := by
  unfold uMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩)
  · exact c1_ne_step01 m h.symm
  · exact step01_ne_step10 m m' h

lemma uMap_step10 (m : ℤ) : uMap (xstep10 m) = xc1 := by
  unfold uMap; exact if_pos (Or.inr ⟨m, rfl⟩)

lemma uMap_y1 (m : ℤ) : uMap (xy1 m) = xc0 := by
  unfold uMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩)
  · exact c1_ne_shift_y1 m h.symm
  · exact step10_ne_shift_y1 m' m h.symm

lemma uMap_y2 (m : ℤ) : uMap (xy2 m) = xc0 := by
  unfold uMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩)
  · exact c1_ne_shift_y2 m h.symm
  · exact step10_ne_shift_y2 m' m h.symm

lemma vMap_c0 : vMap xc0 = xc0 := by
  unfold vMap
  rw [if_neg]
  rintro (h | ⟨m, h⟩ | ⟨m, h⟩)
  · exact c0_ne_c1 h
  · exact c0_ne_step01 m h
  · exact c0_ne_shift_y1 m h

lemma vMap_c1 : vMap xc1 = xc1 := by
  unfold vMap; exact if_pos (Or.inl rfl)

lemma vMap_step01 (m : ℤ) : vMap (xstep01 m) = xc1 := by
  unfold vMap; exact if_pos (Or.inr (Or.inl ⟨m, rfl⟩))

lemma vMap_step10 (m : ℤ) : vMap (xstep10 m) = xc0 := by
  unfold vMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩ | ⟨m', h⟩)
  · exact c1_ne_step10 m h.symm
  · exact step01_ne_step10 m' m h.symm
  · exact step10_ne_shift_y1 m m' h

lemma vMap_y1 (m : ℤ) : vMap (xy1 m) = xc1 := by
  unfold vMap; exact if_pos (Or.inr (Or.inr ⟨m, rfl⟩))

lemma vMap_y2 (m : ℤ) : vMap (xy2 m) = xc0 := by
  unfold vMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩ | ⟨m', h⟩)
  · exact c1_ne_shift_y2 m h.symm
  · exact step01_ne_shift_y2 m' m h.symm
  · exact shift_y1_ne_shift_y2 m' m h.symm

lemma wMap_c0 : wMap xc0 = xc0 := by
  unfold wMap
  rw [if_neg]
  rintro (h | ⟨m, h⟩ | ⟨m, h⟩)
  · exact c0_ne_c1 h
  · exact c0_ne_step01 m h
  · exact c0_ne_shift_y2 m h

lemma wMap_c1 : wMap xc1 = xc1 := by
  unfold wMap; exact if_pos (Or.inl rfl)

lemma wMap_step01 (m : ℤ) : wMap (xstep01 m) = xc1 := by
  unfold wMap; exact if_pos (Or.inr (Or.inl ⟨m, rfl⟩))

lemma wMap_step10 (m : ℤ) : wMap (xstep10 m) = xc0 := by
  unfold wMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩ | ⟨m', h⟩)
  · exact c1_ne_step10 m h.symm
  · exact step01_ne_step10 m' m h.symm
  · exact step10_ne_shift_y2 m m' h

lemma wMap_y1 (m : ℤ) : wMap (xy1 m) = xc0 := by
  unfold wMap
  rw [if_neg]
  rintro (h | ⟨m', h⟩ | ⟨m', h⟩)
  · exact c1_ne_shift_y1 m h.symm
  · exact step01_ne_shift_y1 m' m h.symm
  · exact shift_y1_ne_shift_y2 m m' h

lemma wMap_y2 (m : ℤ) : wMap (xy2 m) = xc1 := by
  unfold wMap; exact if_pos (Or.inr (Or.inr ⟨m, rfl⟩))

lemma uMap_mem_pair (x : CounterX) : uMap x = xc0 ∨ uMap x = xc1 := by
  unfold uMap; split_ifs <;> simp

lemma vMap_mem_pair (x : CounterX) : vMap x = xc0 ∨ vMap x = xc1 := by
  unfold vMap; split_ifs <;> simp

lemma wMap_mem_pair (x : CounterX) : wMap x = xc0 ∨ wMap x = xc1 := by
  unfold wMap; split_ifs <;> simp

lemma uMap_ne_vMap : uMap ≠ vMap := fun h => by
  have := congrFun h (xy1 0)
  rw [uMap_y1, vMap_y1] at this
  exact xc0_ne_xc1 this

lemma vMap_ne_wMap : vMap ≠ wMap := fun h => by
  have := congrFun h (xy1 0)
  rw [vMap_y1, wMap_y1] at this
  exact xc0_ne_xc1 this.symm

lemma uMap_ne_wMap : uMap ≠ wMap := fun h => by
  have := congrFun h (xy2 0)
  rw [uMap_y2, wMap_y2] at this
  exact xc0_ne_xc1 this

/-- Helper to prove a map `p : CounterX → CounterX` belongs to the Ellis semigroup
via a sequence of shifts `k : ℕ → ℤ`. -/
lemma mem_ellis_of_seq {p : CounterX → CounterX} (k : ℕ → ℤ)
    (h : ∀ (x : CounterX) (n : ℤ), ∀ᶠ j in atTop, shift (k j) x.1 n = (p x).1 n) :
    p ∈ EllisSemigroup CounterX (Multiplicative ℤ) := by
  apply mem_closure_of_tendsto (f := fun j : ℕ => shiftAct (k j)) (b := atTop)
  · rw [tendsto_pi_nhds]
    intro x
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro n
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h x n)
    exact tendsto_atTop_of_eventually_const (i₀ := N) hN
  · exact Eventually.of_forall fun j => ⟨Multiplicative.ofAdd (k j), by
      ext x n; rfl⟩

lemma uMap_mem_ellis : uMap ∈ EllisSemigroup CounterX (Multiplicative ℤ) := by
  refine mem_ellis_of_seq (fun j : ℕ => -(j : ℤ)) fun ⟨x, hx⟩ n => ?_
  rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact Eventually.of_forall fun _ => by
      rw [shift_c0]; exact (congrFun (congrArg Subtype.val uMap_c0) n).symm
  · exact Eventually.of_forall fun _ => by
      rw [shift_c1]; exact (congrFun (congrArg Subtype.val uMap_c1) n).symm
  · filter_upwards [eventually_ge_atTop (n - m + 1).toNat] with j hj
    have hlt : n + -(j : ℤ) < m := by omega
    change step01 m (n + -(j : ℤ)) = (uMap (xstep01 m)).1 n
    rw [uMap_step01]; simp [step01, xc0, c0, not_le.mpr hlt]
  · filter_upwards [eventually_ge_atTop (n - m + 1).toNat] with j hj
    have hlt : n + -(j : ℤ) < m := by omega
    change step10 m (n + -(j : ℤ)) = (uMap (xstep10 m)).1 n
    rw [uMap_step10]; simp [step10, xc1, c1, hlt]
  · filter_upwards [eventually_ge_atTop (n + m + 1).toNat] with j hj
    have hlt : n + -(j : ℤ) + m < 0 := by omega
    change y1 (n + -(j : ℤ) + m) = (uMap (xy1 m)).1 n
    rw [uMap_y1, y1_neg hlt]; rfl
  · filter_upwards [eventually_ge_atTop (n + m + 1).toNat] with j hj
    have hlt : n + -(j : ℤ) + m < 0 := by omega
    change y2 (n + -(j : ℤ) + m) = (uMap (xy2 m)).1 n
    rw [uMap_y2, y2_neg hlt]; rfl

lemma vMap_mem_ellis : vMap ∈ EllisSemigroup CounterX (Multiplicative ℤ) := by
  refine mem_ellis_of_seq (fun j : ℕ => ((2 * j) * (2 * j) + j : ℤ)) fun ⟨x, hx⟩ n => ?_
  rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact Eventually.of_forall fun _ => by
      rw [shift_c0]; exact (congrFun (congrArg Subtype.val vMap_c0) n).symm
  · exact Eventually.of_forall fun _ => by
      rw [shift_c1]; exact (congrFun (congrArg Subtype.val vMap_c1) n).symm
  · filter_upwards [eventually_ge_atTop (m - n + 1).toNat] with j hj
    have hj' : m - n + 1 ≤ (j : ℤ) := by omega
    have hle : m ≤ n + ((2 * j) * (2 * j) + j : ℤ) := by nlinarith
    change step01 m (n + ((2 * j) * (2 * j) + j : ℤ)) = (vMap (xstep01 m)).1 n
    rw [vMap_step01]; simp [step01, xc1, c1, hle]
  · filter_upwards [eventually_ge_atTop (m - n + 1).toNat] with j hj
    have hj' : m - n + 1 ≤ (j : ℤ) := by omega
    have hle : m ≤ n + ((2 * j) * (2 * j) + j : ℤ) := by nlinarith
    change step10 m (n + ((2 * j) * (2 * j) + j : ℤ)) = (vMap (xstep10 m)).1 n
    rw [vMap_step10]; simp [step10, xc0, c0, not_lt.mpr hle]
  · filter_upwards [eventually_ge_atTop ((|n + m| + 1).toNat)] with j hj
    have hj' : |n + m| + 1 ≤ (j : ℤ) := by omega
    have h1 : ((2 * j : ℕ) * (2 * j : ℕ) : ℤ) ≤ n + ((2 * j) * (2 * j) + j : ℤ) + m := by
      have := neg_abs_le (n + m); push_cast; linarith
    have h2 : n + ((2 * j) * (2 * j) + j : ℤ) + m <
        (((2 * j : ℕ) + 1) * ((2 * j : ℕ) + 1) : ℤ) := by
      have := le_abs_self (n + m); push_cast; nlinarith
    change y1 (n + ((2 * j) * (2 * j) + j : ℤ) + m) = (vMap (xy1 m)).1 n
    rw [vMap_y1, y1_block h1 h2]
    simp [xc1, c1]
  · filter_upwards [eventually_ge_atTop ((|n + m| + 1).toNat)] with j hj
    have hj' : |n + m| + 1 ≤ (j : ℤ) := by omega
    have h1 : ((2 * j : ℕ) * (2 * j : ℕ) : ℤ) ≤ n + ((2 * j) * (2 * j) + j : ℤ) + m := by
      have := neg_abs_le (n + m); push_cast; linarith
    have h2 : n + ((2 * j) * (2 * j) + j : ℤ) + m <
        (((2 * j : ℕ) + 1) * ((2 * j : ℕ) + 1) : ℤ) := by
      have := le_abs_self (n + m); push_cast; nlinarith
    change y2 (n + ((2 * j) * (2 * j) + j : ℤ) + m) = (vMap (xy2 m)).1 n
    rw [vMap_y2, y2_block h1 h2]
    simp [xc0, c0]

lemma wMap_mem_ellis : wMap ∈ EllisSemigroup CounterX (Multiplicative ℤ) := by
  refine mem_ellis_of_seq (fun j : ℕ => ((2 * j + 1) * (2 * j + 1) + j : ℤ)) fun ⟨x, hx⟩ n => ?_
  rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact Eventually.of_forall fun _ => by
      rw [shift_c0]; exact (congrFun (congrArg Subtype.val wMap_c0) n).symm
  · exact Eventually.of_forall fun _ => by
      rw [shift_c1]; exact (congrFun (congrArg Subtype.val wMap_c1) n).symm
  · filter_upwards [eventually_ge_atTop (m - n + 1).toNat] with j hj
    have hj' : m - n + 1 ≤ (j : ℤ) := by omega
    have hle : m ≤ n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) := by nlinarith
    change step01 m (n + ((2 * j + 1) * (2 * j + 1) + j : ℤ)) = (wMap (xstep01 m)).1 n
    rw [wMap_step01]; simp [step01, xc1, c1, hle]
  · filter_upwards [eventually_ge_atTop (m - n + 1).toNat] with j hj
    have hj' : m - n + 1 ≤ (j : ℤ) := by omega
    have hle : m ≤ n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) := by nlinarith
    change step10 m (n + ((2 * j + 1) * (2 * j + 1) + j : ℤ)) = (wMap (xstep10 m)).1 n
    rw [wMap_step10]; simp [step10, xc0, c0, not_lt.mpr hle]
  · filter_upwards [eventually_ge_atTop ((|n + m| + 1).toNat)] with j hj
    have hj' : |n + m| + 1 ≤ (j : ℤ) := by omega
    have h1 : ((2 * j + 1 : ℕ) * (2 * j + 1 : ℕ) : ℤ) ≤
        n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m := by
      have := neg_abs_le (n + m); push_cast; linarith
    have h2 : n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m <
        (((2 * j + 1 : ℕ) + 1) * ((2 * j + 1 : ℕ) + 1) : ℤ) := by
      have := le_abs_self (n + m); push_cast; nlinarith
    change y1 (n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m) = (wMap (xy1 m)).1 n
    rw [wMap_y1, y1_block h1 h2]
    simp [xc0, c0]
  · filter_upwards [eventually_ge_atTop ((|n + m| + 1).toNat)] with j hj
    have hj' : |n + m| + 1 ≤ (j : ℤ) := by omega
    have h1 : ((2 * j + 1 : ℕ) * (2 * j + 1 : ℕ) : ℤ) ≤
        n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m := by
      have := neg_abs_le (n + m); push_cast; linarith
    have h2 : n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m <
        (((2 * j + 1 : ℕ) + 1) * ((2 * j + 1 : ℕ) + 1) : ℤ) := by
      have := le_abs_self (n + m); push_cast; nlinarith
    change y2 (n + ((2 * j + 1) * (2 * j + 1) + j : ℤ) + m) = (wMap (xy2 m)).1 n
    rw [wMap_y2, y2_block h1 h2]
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    simp [xc1, c1, hmod]

/-- Finite-coordinate approximation property of elements of the Ellis semigroup. -/
lemma ellis_approx {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ))
    (pts : Finset (CounterX × ℤ)) :
    ∃ k : ℤ, ∀ p ∈ pts, shift k p.1.1 p.2 = (f p.1).1 p.2 := by
  let U : Set (CounterX → CounterX) :=
    ⋂ p ∈ pts, {g : CounterX → CounterX | (g p.1).1 p.2 = (f p.1).1 p.2}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun p _ => ?_
    have hcont : Continuous fun g : CounterX → CounterX => (g p.1).1 p.2 :=
      (continuous_apply p.2 : Continuous fun z : ℤ → Bool => z p.2).comp
        (continuous_subtype_val.comp (continuous_apply p.1))
    exact (isOpen_discrete {(f p.1).1 p.2}).preimage hcont
  have hfU : f ∈ U := by simp [U]
  obtain ⟨g, hgU, t, rfl⟩ := (mem_closure_iff.mp hf) U hU_open hfU
  refine ⟨Multiplicative.toAdd t, fun p hp => ?_⟩
  exact Set.mem_iInter₂.mp hgU p hp

/-- Every element of `E(CounterX)` fixes `xc0` and `xc1`, and commutes with shifts. -/
lemma ellis_fix_c0 {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) : f xc0 = xc0 := by
  ext n
  obtain ⟨k, hk⟩ := ellis_approx hf {(xc0, n)}
  have h := hk (xc0, n) (by simp)
  simpa [shift, xc0, c0] using h.symm

lemma ellis_fix_c1 {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) : f xc1 = xc1 := by
  ext n
  obtain ⟨k, hk⟩ := ellis_approx hf {(xc1, n)}
  have h := hk (xc1, n) (by simp)
  simpa [shift, xc1, c1] using h.symm

lemma ellis_comm_shift {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) (m : ℤ) (x : CounterX) :
    f (shiftAct m x) = shiftAct m (f x) := by
  ext n
  obtain ⟨k, hk⟩ := ellis_approx hf {(shiftAct m x, n), (x, n + m)}
  have h1 := hk (shiftAct m x, n) (by simp)
  have h2 := hk (x, n + m) (by simp)
  change (f (shiftAct m x)).1 n = (f x).1 (n + m)
  rw [← h1, ← h2]
  simp [shiftAct, shift, add_assoc, add_comm k m]

lemma comp_uMap_eq {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) : f ∘ uMap = uMap := by
  ext x n
  rcases uMap_mem_pair x with h | h <;> simp [h, ellis_fix_c0 hf, ellis_fix_c1 hf]

lemma comp_vMap_eq {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) : f ∘ vMap = vMap := by
  ext x n
  rcases vMap_mem_pair x with h | h <;> simp [h, ellis_fix_c0 hf, ellis_fix_c1 hf]

lemma comp_wMap_eq {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) : f ∘ wMap = wMap := by
  ext x n
  rcases wMap_mem_pair x with h | h <;> simp [h, ellis_fix_c0 hf, ellis_fix_c1 hf]

lemma uMap_comp_shiftAct (k : ℤ) : uMap ∘ shiftAct k = uMap := by
  ext ⟨x, hx⟩ n
  rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · change (uMap xc0).1 n = (uMap xc0).1 n; rfl
  · change (uMap xc1).1 n = (uMap xc1).1 n; rfl
  · have h1 : shiftAct k (xstep01 m) = xstep01 (m - k) := Subtype.ext (shift_step01 k m)
    change (uMap (shiftAct k (xstep01 m))).1 n = (uMap (xstep01 m)).1 n
    rw [h1, uMap_step01, uMap_step01]
  · have h1 : shiftAct k (xstep10 m) = xstep10 (m - k) := Subtype.ext (shift_step10 k m)
    change (uMap (shiftAct k (xstep10 m))).1 n = (uMap (xstep10 m)).1 n
    rw [h1, uMap_step10, uMap_step10]
  · have h1 : shiftAct k (xy1 m) = xy1 (k + m) := Subtype.ext (shift_add k m y1).symm
    change (uMap (shiftAct k (xy1 m))).1 n = (uMap (xy1 m)).1 n
    rw [h1, uMap_y1, uMap_y1]
  · have h1 : shiftAct k (xy2 m) = xy2 (k + m) := Subtype.ext (shift_add k m y2).symm
    change (uMap (shiftAct k (xy2 m))).1 n = (uMap (xy2 m)).1 n
    rw [h1, uMap_y2, uMap_y2]

/-- Core classification: for every `f ∈ E(CounterX)`, `uMap ∘ f ∈ {uMap, vMap, wMap}`. -/
lemma uMap_comp_ellis {f : CounterX → CounterX}
    (hf : f ∈ EllisSemigroup CounterX (Multiplicative ℤ)) :
    uMap ∘ f = uMap ∨ uMap ∘ f = vMap ∨ uMap ∘ f = wMap := by
  have hmono : ∀ i j : ℤ, i ≤ j → (f (xstep01 0)).1 i = true → (f (xstep01 0)).1 j = true := by
    intro i j hij hi
    obtain ⟨k, hk⟩ := ellis_approx hf {(xstep01 0, i), (xstep01 0, j)}
    have h1 := hk (xstep01 0, i) (by simp)
    have h2 := hk (xstep01 0, j) (by simp)
    rw [hi] at h1
    simp only [shift, xstep01, step01, decide_eq_true_eq] at h1
    rw [← h2]
    change decide (0 ≤ j + k) = true
    exact decide_eq_true (by omega)
  have h0_cases : (f (xstep01 0)).1 = c0 ∨ (f (xstep01 0)).1 = c1 ∨
      ∃ r : ℤ, (f (xstep01 0)).1 = step01 r := by
    rcases (f (xstep01 0)).2 with ((((h | h) | ⟨r, h⟩) | ⟨r, h⟩) | ⟨m, h⟩) | ⟨m, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, h.symm⟩)
    · exfalso
      have h1 := hmono (r - 1) r (by omega) (by rw [← h]; simp [step10])
      rw [← h] at h1; simp [step10] at h1
    · exfalso
      have h1 := hmono (-m) (1 - m) (by omega) (by rw [← h]; simp [shift, y1_eval_0])
      rw [← h] at h1; simp [shift, y1_eval_1] at h1
    · exfalso
      have h1 := hmono (1 - m) (4 - m) (by omega) (by rw [← h]; simp [shift, y2_eval_1])
      rw [← h] at h1; simp [shift, y2_eval_4] at h1
  rcases h0_cases with hc0 | hc1 | ⟨r, hr⟩
  · -- Case 1: f (xstep01 0) = c0 => f = uMap => uMap ∘ f = uMap
    left
    have hfu : f = uMap := by
      ext ⟨x, hx⟩ n
      have happrox_neg : ∀ B : ℤ, ∃ k : ℤ, k < -B ∧ shift k x n = (f ⟨x, hx⟩).1 n := by
        intro B
        obtain ⟨k, hk⟩ := ellis_approx hf {(xstep01 0, B), (⟨x, hx⟩, n)}
        have h1 := hk (xstep01 0, B) (by simp)
        have h2 := hk (⟨x, hx⟩, n) (by simp)
        rw [hc0] at h1
        simp only [shift, xstep01, step01, c0, decide_eq_false_iff_not, not_le] at h1
        exact ⟨k, by omega, h2⟩
      rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · change (f xc0).1 n = (uMap xc0).1 n; rw [ellis_fix_c0 hf, uMap_c0]
      · change (f xc1).1 n = (uMap xc1).1 n; rw [ellis_fix_c1 hf, uMap_c1]
      · obtain ⟨k, hk, heq⟩ := happrox_neg (n - m)
        rw [← heq]; change step01 m (n + k) = (uMap (xstep01 m)).1 n
        rw [uMap_step01]; simp [step01, xc0, c0, not_le.mpr (show n + k < m by omega)]
      · obtain ⟨k, hk, heq⟩ := happrox_neg (n - m)
        rw [← heq]; change step10 m (n + k) = (uMap (xstep10 m)).1 n
        rw [uMap_step10]; simp [step10, xc1, c1, show n + k < m by omega]
      · obtain ⟨k, hk, heq⟩ := happrox_neg (n + m)
        rw [← heq]; change y1 (n + k + m) = (uMap (xy1 m)).1 n
        rw [uMap_y1, y1_neg (by omega)]; rfl
      · obtain ⟨k, hk, heq⟩ := happrox_neg (n + m)
        rw [← heq]; change y2 (n + k + m) = (uMap (xy2 m)).1 n
        rw [uMap_y2, y2_neg (by omega)]; rfl
    rw [hfu, comp_uMap_eq uMap_mem_ellis]
  · -- Case 2: f (xstep01 0) = c1 => large positive k approximate f
    have happrox_pos : ∀ (M : ℤ) (pts : Finset (CounterX × ℤ)),
        ∃ k : ℤ, M ≤ k ∧ ∀ p ∈ pts, shift k p.1.1 p.2 = (f p.1).1 p.2 := by
      intro M pts
      obtain ⟨k, hk⟩ := ellis_approx hf (insert (xstep01 0, -M) pts)
      have h1 := hk (xstep01 0, -M) (by simp)
      rw [hc1] at h1
      simp only [shift, xstep01, step01, c1, decide_eq_true_eq] at h1
      exact ⟨k, by omega, fun p hp => hk p (Finset.mem_insert_of_mem hp)⟩
    have hf_step01 : ∀ m : ℤ, f (xstep01 m) = xc1 := by
      intro m; ext n
      obtain ⟨k, hk, heq⟩ := happrox_pos (m - n) {(xstep01 m, n)}
      have h := heq (xstep01 m, n) (by simp)
      rw [← h]; simp [shift, xstep01, step01, xc1, c1]; omega
    have hf_step10 : ∀ m : ℤ, f (xstep10 m) = xc0 := by
      intro m; ext n
      obtain ⟨k, hk, heq⟩ := happrox_pos (m - n) {(xstep10 m, n)}
      have h := heq (xstep10 m, n) (by simp)
      rw [← h]; simp [shift, xstep10, step10, xc0, c0]; omega
    have hf_y2_eq_not : ∀ n : ℤ, (f (xy2 0)).1 n = !((f (xy1 0)).1 n) := by
      intro n
      obtain ⟨k, hk, heq⟩ := happrox_pos (-n) {(xy1 0, n), (xy2 0, n)}
      have h1 := heq (xy1 0, n) (by simp)
      have h2 := heq (xy2 0, n) (by simp)
      rw [← h1, ← h2]
      simpa [shift, xy1, xy2] using y2_eq_not_y1 (show 0 ≤ n + k by omega)
    have hno_two_trans : ∀ a b : ℤ, a < b →
        ¬ ((f (xy1 0)).1 a ≠ (f (xy1 0)).1 (a + 1) ∧
           (f (xy1 0)).1 b ≠ (f (xy1 0)).1 (b + 1)) := by
      intro a b hab ⟨ha, hb⟩
      obtain ⟨k, hk, heq⟩ := happrox_pos ((b - a) ^ 2 - a + 1)
        {(xy1 0, a), (xy1 0, a + 1), (xy1 0, b), (xy1 0, b + 1)}
      have hka : shift k y1 a ≠ shift k y1 (a + 1) := by
        have h1 : shift k (shift 0 y1) a = (f (xy1 0)).1 a := heq (xy1 0, a) (by simp)
        have h2 : shift k (shift 0 y1) (a + 1) = (f (xy1 0)).1 (a + 1) := heq (xy1 0, a + 1) (by simp)
        rw [shift_zero] at h1 h2
        rw [h1, h2]; exact ha
      have hkb : shift k y1 b ≠ shift k y1 (b + 1) := by
        have h1 : shift k (shift 0 y1) b = (f (xy1 0)).1 b := heq (xy1 0, b) (by simp)
        have h2 : shift k (shift 0 y1) (b + 1) = (f (xy1 0)).1 (b + 1) := heq (xy1 0, b + 1) (by simp)
        rw [shift_zero] at h1 h2
        rw [h1, h2]; exact hb
      have hbd := shift_y1_two_trans_bound hab hka hkb
      omega
    have hy1_cases : (f (xy1 0)).1 = c0 ∨ (f (xy1 0)).1 = c1 ∨
        (∃ r : ℤ, (f (xy1 0)).1 = step01 r) ∨ (∃ r : ℤ, (f (xy1 0)).1 = step10 r) := by
      rcases (f (xy1 0)).2 with ((((h | h) | ⟨r, h⟩) | ⟨r, h⟩) | ⟨m, h⟩) | ⟨m, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨r, h.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨r, h.symm⟩))
      · exfalso
        refine hno_two_trans (-1 - m) (-m) (by omega) ⟨?_, ?_⟩
        · rw [← h]; simp [shift, y1_neg (show (-1 : ℤ) < 0 by omega),
            show (-1 - m + 1) + m = 0 by omega, y1_eval_0]
        · rw [← h]; simp [shift, y1_eval_0, show (-m + 1) + m = 1 by omega, y1_eval_1]
      · exfalso
        refine hno_two_trans (-m) (3 - m) (by omega) ⟨?_, ?_⟩
        · rw [← h]; simp [shift, y2_eval_0, show (-m + 1) + m = 1 by omega, y2_eval_1]
        · rw [← h]; simp [shift, show (3 - m) + m = 3 by omega, y2_eval_3,
            show (3 - m + 1) + m = 4 by omega, y2_eval_4]
    have hshift_y1 : ∀ m : ℤ, f (xy1 m) = shiftAct m (f (xy1 0)) := fun m => by
      have hm : xy1 m = shiftAct m (xy1 0) := Subtype.ext (by simp [xy1, shiftAct, shift_zero])
      rw [hm, ellis_comm_shift hf]
    have hshift_y2 : ∀ m : ℤ, f (xy2 m) = shiftAct m (f (xy2 0)) := fun m => by
      have hm : xy2 m = shiftAct m (xy2 0) := Subtype.ext (by simp [xy2, shiftAct, shift_zero])
      rw [hm, ellis_comm_shift hf]
    rcases hy1_cases with hyc0 | hyc1 | ⟨r, hy01⟩ | ⟨r, hy10⟩
    · right; right
      have hy1 : f (xy1 0) = xc0 := Subtype.ext hyc0
      have hy2 : f (xy2 0) = xc1 := Subtype.ext (by ext n; rw [hf_y2_eq_not, hyc0]; rfl)
      ext ⟨x, hx⟩ n
      rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · change (uMap (f xc0)).1 n = (wMap xc0).1 n; rw [ellis_fix_c0 hf, uMap_c0, wMap_c0]
      · change (uMap (f xc1)).1 n = (wMap xc1).1 n; rw [ellis_fix_c1 hf, uMap_c1, wMap_c1]
      · change (uMap (f (xstep01 m))).1 n = (wMap (xstep01 m)).1 n
        rw [hf_step01, uMap_c1, wMap_step01]
      · change (uMap (f (xstep10 m))).1 n = (wMap (xstep10 m)).1 n
        rw [hf_step10, uMap_c0, wMap_step10]
      · change (uMap (f (xy1 m))).1 n = (wMap (xy1 m)).1 n
        rw [hshift_y1, hy1]; change (uMap xc0).1 n = (wMap (xy1 m)).1 n
        rw [uMap_c0, wMap_y1]
      · change (uMap (f (xy2 m))).1 n = (wMap (xy2 m)).1 n
        rw [hshift_y2, hy2]; change (uMap xc1).1 n = (wMap (xy2 m)).1 n
        rw [uMap_c1, wMap_y2]
    · right; left
      have hy1 : f (xy1 0) = xc1 := Subtype.ext hyc1
      have hy2 : f (xy2 0) = xc0 := Subtype.ext (by ext n; rw [hf_y2_eq_not, hyc1]; rfl)
      ext ⟨x, hx⟩ n
      rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · change (uMap (f xc0)).1 n = (vMap xc0).1 n; rw [ellis_fix_c0 hf, uMap_c0, vMap_c0]
      · change (uMap (f xc1)).1 n = (vMap xc1).1 n; rw [ellis_fix_c1 hf, uMap_c1, vMap_c1]
      · change (uMap (f (xstep01 m))).1 n = (vMap (xstep01 m)).1 n
        rw [hf_step01, uMap_c1, vMap_step01]
      · change (uMap (f (xstep10 m))).1 n = (vMap (xstep10 m)).1 n
        rw [hf_step10, uMap_c0, vMap_step10]
      · change (uMap (f (xy1 m))).1 n = (vMap (xy1 m)).1 n
        rw [hshift_y1, hy1]; change (uMap xc1).1 n = (vMap (xy1 m)).1 n
        rw [uMap_c1, vMap_y1]
      · change (uMap (f (xy2 m))).1 n = (vMap (xy2 m)).1 n
        rw [hshift_y2, hy2]; change (uMap xc0).1 n = (vMap (xy2 m)).1 n
        rw [uMap_c0, vMap_y2]
    · right; right
      have hy1 : f (xy1 0) = xstep01 r := Subtype.ext hy01
      have hy2 : f (xy2 0) = xstep10 r := Subtype.ext (by
        ext n; rw [hf_y2_eq_not, hy01]; change (!step01 r n) = step10 r n
        by_cases h : r ≤ n
        · simp [step01, step10, h, not_lt.mpr h]
        · simp [step01, step10, h, not_le.mp h])
      ext ⟨x, hx⟩ n
      rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · change (uMap (f xc0)).1 n = (wMap xc0).1 n; rw [ellis_fix_c0 hf, uMap_c0, wMap_c0]
      · change (uMap (f xc1)).1 n = (wMap xc1).1 n; rw [ellis_fix_c1 hf, uMap_c1, wMap_c1]
      · change (uMap (f (xstep01 m))).1 n = (wMap (xstep01 m)).1 n
        rw [hf_step01, uMap_c1, wMap_step01]
      · change (uMap (f (xstep10 m))).1 n = (wMap (xstep10 m)).1 n
        rw [hf_step10, uMap_c0, wMap_step10]
      · change (uMap (f (xy1 m))).1 n = (wMap (xy1 m)).1 n
        rw [hshift_y1, hy1]
        have hs : shiftAct m (xstep01 r) = xstep01 (r - m) := Subtype.ext (shift_step01 m r)
        rw [hs, uMap_step01, wMap_y1]
      · change (uMap (f (xy2 m))).1 n = (wMap (xy2 m)).1 n
        rw [hshift_y2, hy2]
        have hs : shiftAct m (xstep10 r) = xstep10 (r - m) := Subtype.ext (shift_step10 m r)
        rw [hs, uMap_step10, wMap_y2]
    · right; left
      have hy1 : f (xy1 0) = xstep10 r := Subtype.ext hy10
      have hy2 : f (xy2 0) = xstep01 r := Subtype.ext (by
        ext n; rw [hf_y2_eq_not, hy10]; change (!step10 r n) = step01 r n
        by_cases h : n < r
        · simp [step01, step10, h, not_le.mpr h]
        · simp [step01, step10, h, not_lt.mp h])
      ext ⟨x, hx⟩ n
      rcases hx with ((((rfl | rfl) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · change (uMap (f xc0)).1 n = (vMap xc0).1 n; rw [ellis_fix_c0 hf, uMap_c0, vMap_c0]
      · change (uMap (f xc1)).1 n = (vMap xc1).1 n; rw [ellis_fix_c1 hf, uMap_c1, vMap_c1]
      · change (uMap (f (xstep01 m))).1 n = (vMap (xstep01 m)).1 n
        rw [hf_step01, uMap_c1, vMap_step01]
      · change (uMap (f (xstep10 m))).1 n = (vMap (xstep10 m)).1 n
        rw [hf_step10, uMap_c0, vMap_step10]
      · change (uMap (f (xy1 m))).1 n = (vMap (xy1 m)).1 n
        rw [hshift_y1, hy1]
        have hs : shiftAct m (xstep10 r) = xstep10 (r - m) := Subtype.ext (shift_step10 m r)
        rw [hs, uMap_step10, vMap_y1]
      · change (uMap (f (xy2 m))).1 n = (vMap (xy2 m)).1 n
        rw [hshift_y2, hy2]
        have hs : shiftAct m (xstep01 r) = xstep01 (r - m) := Subtype.ext (shift_step01 m r)
        rw [hs, uMap_step01, vMap_y2]
  · -- Case 3: f (xstep01 0) = step01 r => f = shiftAct (-r) => uMap ∘ f = uMap
    left
    have hfs : f = shiftAct (-r) := by
      ext x n
      obtain ⟨k, hk⟩ := ellis_approx hf {(xstep01 0, r - 1), (xstep01 0, r), (x, n)}
      have h1 := hk (xstep01 0, r - 1) (by simp)
      have h2 := hk (xstep01 0, r) (by simp)
      have h3 := hk (x, n) (by simp)
      rw [hr] at h1 h2
      simp only [shift, xstep01, step01] at h1 h2
      have hk1 : r - 1 + k < 0 := by
        have : ¬ (0 ≤ r - 1 + k) := by
          intro hle; simp [hle] at h1
        omega
      have hk2 : 0 ≤ r + k := by
        have : decide (0 ≤ r + k) = true := by simpa using h2
        exact of_decide_eq_true this
      have hkr : k = -r := by omega
      rw [← h3, hkr]; rfl
    rw [hfs, uMap_comp_shiftAct]

/-- Minimal left ideal characterization for `E(CounterX)`. -/
lemma isMinimalLeftIdeal_singleton {p : CounterX → CounterX}
    (hp : p ∈ EllisSemigroup CounterX (Multiplicative ℤ))
    (hfix : ∀ f ∈ EllisSemigroup CounterX (Multiplicative ℤ), f ∘ p = p) :
    IsMinimalLeftIdeal (EllisSemigroup CounterX (Multiplicative ℤ)) {p} := by
  refine ⟨⟨⟨p, rfl⟩, Set.singleton_subset_iff.mpr hp, ?_⟩, ?_⟩
  · intro f hf g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, hfix f hf]
  · intro J ⟨⟨g, hg⟩, _, _⟩ hsub
    have hgp : g = p := Set.mem_singleton_iff.mp (hsub hg)
    exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hgp ▸ hg))

lemma minimalLeftIdeals_eq :
    ∀ I : Set (CounterX → CounterX),
      IsMinimalLeftIdeal (EllisSemigroup CounterX (Multiplicative ℤ)) I →
      I = {uMap} ∨ I = {vMap} ∨ I = {wMap} := by
  intro I ⟨⟨⟨g, hg⟩, hIsub, hIleft⟩, hImin⟩
  have hgu : uMap ∘ g ∈ I := hIleft uMap uMap_mem_ellis g hg
  rcases uMap_comp_ellis (hIsub hg) with hu | hv | hw
  · left
    rw [hu] at hgu
    exact (hImin {uMap} (isMinimalLeftIdeal_singleton uMap_mem_ellis (fun _ => comp_uMap_eq)).1
      (Set.singleton_subset_iff.mpr hgu)).symm
  · right; left
    rw [hv] at hgu
    exact (hImin {vMap} (isMinimalLeftIdeal_singleton vMap_mem_ellis (fun _ => comp_vMap_eq)).1
      (Set.singleton_subset_iff.mpr hgu)).symm
  · right; right
    rw [hw] at hgu
    exact (hImin {wMap} (isMinimalLeftIdeal_singleton wMap_mem_ellis (fun _ => comp_wMap_eq)).1
      (Set.singleton_subset_iff.mpr hgu)).symm

end MO282058Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282058.main) := by
  intro hmain
  have hI₁ : IsMinimalLeftIdeal
      (EllisSemigroup MO282058Disproof.CounterX (Multiplicative ℤ))
      {MO282058Disproof.uMap} :=
    MO282058Disproof.isMinimalLeftIdeal_singleton
      MO282058Disproof.uMap_mem_ellis (fun _ => MO282058Disproof.comp_uMap_eq)
  have hI₂ : IsMinimalLeftIdeal
      (EllisSemigroup MO282058Disproof.CounterX (Multiplicative ℤ))
      {MO282058Disproof.vMap} :=
    MO282058Disproof.isMinimalLeftIdeal_singleton
      MO282058Disproof.vMap_mem_ellis (fun _ => MO282058Disproof.comp_vMap_eq)
  have hI₃ : IsMinimalLeftIdeal
      (EllisSemigroup MO282058Disproof.CounterX (Multiplicative ℤ))
      {MO282058Disproof.wMap} :=
    MO282058Disproof.isMinimalLeftIdeal_singleton
      MO282058Disproof.wMap_mem_ellis (fun _ => MO282058Disproof.comp_wMap_eq)
  have hne12 : ({MO282058Disproof.uMap} : Set _) ≠ {MO282058Disproof.vMap} :=
    fun h => MO282058Disproof.uMap_ne_vMap (Set.singleton_eq_singleton_iff.mp h)
  have hne23 : ({MO282058Disproof.vMap} : Set _) ≠ {MO282058Disproof.wMap} :=
    fun h => MO282058Disproof.vMap_ne_wMap (Set.singleton_eq_singleton_iff.mp h)
  have hne13 : ({MO282058Disproof.uMap} : Set _) ≠ {MO282058Disproof.wMap} :=
    fun h => MO282058Disproof.uMap_ne_wMap (Set.singleton_eq_singleton_iff.mp h)
  have heq_uv : EquivIdempotents MO282058Disproof.uMap MO282058Disproof.vMap :=
    ⟨MO282058Disproof.comp_uMap_eq MO282058Disproof.uMap_mem_ellis,
     MO282058Disproof.comp_vMap_eq MO282058Disproof.vMap_mem_ellis,
     MO282058Disproof.comp_vMap_eq MO282058Disproof.uMap_mem_ellis,
     MO282058Disproof.comp_uMap_eq MO282058Disproof.vMap_mem_ellis⟩
  have heq_vw : EquivIdempotents MO282058Disproof.vMap MO282058Disproof.wMap :=
    ⟨MO282058Disproof.comp_vMap_eq MO282058Disproof.vMap_mem_ellis,
     MO282058Disproof.comp_wMap_eq MO282058Disproof.wMap_mem_ellis,
     MO282058Disproof.comp_wMap_eq MO282058Disproof.vMap_mem_ellis,
     MO282058Disproof.comp_vMap_eq MO282058Disproof.wMap_mem_ellis⟩
  have heq_uw : EquivIdempotents MO282058Disproof.uMap MO282058Disproof.wMap :=
    ⟨MO282058Disproof.comp_uMap_eq MO282058Disproof.uMap_mem_ellis,
     MO282058Disproof.comp_wMap_eq MO282058Disproof.wMap_mem_ellis,
     MO282058Disproof.comp_wMap_eq MO282058Disproof.uMap_mem_ellis,
     MO282058Disproof.comp_uMap_eq MO282058Disproof.wMap_mem_ellis⟩
  obtain ⟨x, huv, hvw, huw⟩ := hmain
    MO282058Disproof.CounterX (Multiplicative ℤ)
    {MO282058Disproof.uMap} {MO282058Disproof.vMap} {MO282058Disproof.wMap}
    MO282058Disproof.uMap MO282058Disproof.vMap MO282058Disproof.wMap
    hI₁ hI₂ hI₃ hne12 hne23 hne13
    MO282058Disproof.minimalLeftIdeals_eq
    rfl rfl rfl
    MO282058Disproof.uMap_ne_vMap MO282058Disproof.vMap_ne_wMap MO282058Disproof.uMap_ne_wMap
    heq_uv heq_vw heq_uw
  rcases MO282058Disproof.uMap_mem_pair x with hu | hu <;>
  rcases MO282058Disproof.vMap_mem_pair x with hv | hv <;>
  rcases MO282058Disproof.wMap_mem_pair x with hw | hw
  · exact huv (hu.trans hv.symm)
  · exact huv (hu.trans hv.symm)
  · exact huw (hu.trans hw.symm)
  · exact hvw (hv.trans hw.symm)
  · exact hvw (hv.trans hw.symm)
  · exact huw (hu.trans hw.symm)
  · exact huv (hu.trans hv.symm)
  · exact huv (hu.trans hv.symm)
