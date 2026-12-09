import OMAStatements.S_mo_153059
import Mathlib

namespace OMA.P_mo_153059

def V {n : ℕ} (d : Fin n → ℤ) : ℤ := ∑ i, d i * 3 ^ (i : ℕ)

theorem Vsucc {n : ℕ} (d : Fin (n + 1) → ℤ) :
    V d = d 0 + 3 * V (fun i : Fin n => d i.succ) := by
  unfold V
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

def D {n : ℕ} (d : Fin n → ℤ) : Prop := ∀ i, 0 ≤ d i ∧ d i ≤ 2

theorem bound : ∀ (n : ℕ) (d : Fin n → ℤ), D d → 0 ≤ V d ∧ V d < 3 ^ n := by
  intro n
  induction n with
  | zero => intro d _; simp [V]
  | succ n ih =>
    intro d hd
    have h := ih (fun i => d i.succ) (fun i => hd i.succ)
    rw [Vsucc, pow_succ]
    have := hd 0
    constructor <;> nlinarith [h.1, h.2, this.1, this.2]

theorem inj : ∀ (n : ℕ) (d e : Fin n → ℤ), D d → D e → V d = V e → d = e := by
  intro n
  induction n with
  | zero => intro d e _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro d e hd he hv
    rw [Vsucc, Vsucc] at hv
    have h0 := hd 0
    have h0' := he 0
    have hb := bound n (fun i => d i.succ) (fun i => hd i.succ)
    have hb' := bound n (fun i => e i.succ) (fun i => he i.succ)
    have e0 : d 0 = e 0 := by omega
    have et : V (fun i : Fin n => d i.succ) = V (fun i : Fin n => e i.succ) := by omega
    have ht := ih _ _ (fun i => hd i.succ) (fun i => he i.succ) et
    funext i
    refine Fin.cases e0 (fun j => ?_) i
    exact congrFun ht j

theorem surj : ∀ (n : ℕ) (x : ℤ), 0 ≤ x → x < 3 ^ n → ∃ d : Fin n → ℤ, D d ∧ V d = x := by
  intro n
  induction n with
  | zero =>
    intro x h0 h1
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp [V]; simp at h1; omega
  | succ n ih =>
    intro x h0 h1
    rw [pow_succ] at h1
    obtain ⟨d', hd', hv'⟩ := ih (x / 3) (by omega) (by omega)
    refine ⟨Fin.cons (x % 3) d', fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_succ]; exact hd' j
    · rw [Vsucc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (fun i : Fin n => d' i) = d' from rfl, hv']
      omega

end OMA.P_mo_153059

open OMA.P_mo_153059 in
theorem OMA.solution : type_of% @OMA.S_mo_153059.main := by
  intro n
  have hf : ∀ c : Fin n → ℤ, ∑ i, c i * 3 ^ (i : ℕ) + ∑ i : Fin n, (3 : ℤ) ^ (i : ℕ) =
      V (fun i => c i + 1) := by
    intro c; unfold V; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hD : ∀ c : Fin n → ℤ, c ∈ {c : Fin n → ℤ | ∀ i, c i ∈ ({-1, 0, 1} : Set ℤ)} ↔
      D (fun i => c i + 1) := by
    intro c
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, D]
    constructor
    · intro h i; have := h i; omega
    · intro h i; have := h i; omega
  refine ⟨fun c hc => ?_, fun c hc c' hc' h => ?_, fun x hx => ?_⟩
  · simp only [Set.mem_Ico]
    rw [hf]
    exact bound n _ ((hD c).mp hc)
  · simp only at h
    rw [hf, hf] at h
    have := inj n _ _ ((hD c).mp hc) ((hD c').mp hc') h
    funext i
    have := congrFun this i
    omega
  · simp only [Set.mem_Ico] at hx
    obtain ⟨d, hd, hv⟩ := surj n x hx.1 hx.2
    refine ⟨fun i => d i - 1, (hD _).mpr ?_, ?_⟩
    · intro i; have := hd i; simp only [sub_add_cancel]; exact this
    · simp only
      rw [hf]
      simp only [sub_add_cancel]
      exact hv
