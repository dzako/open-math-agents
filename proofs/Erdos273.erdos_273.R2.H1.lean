import OMAReductions.R_Erdos273_erdos_273_R2

private def coverPrimes : List ℕ := [5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 181, 241]

private def periodOf (p : ℕ) : ℕ := (p - 1) / 2

private def residue : ℕ → ℕ
  | 7 => 2
  | 11 => 4
  | 13 => 3
  | 17 => 5
  | 19 => 4
  | 31 => 13
  | 37 => 1
  | 41 => 1
  | 61 => 1
  | 73 => 7
  | 181 => 7
  | 241 => 25
  | _ => 0

set_option maxRecDepth 8192 in
private theorem admissible (p : ℕ) (hp : p ∈ coverPrimes) :
    p.Prime ∧ 5 ≤ p ∧ periodOf p ∣ 360 := by
  simp only [coverPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem coverPeriod : ∀ m : Fin 360,
    coverPrimes.any (fun p => decide (m.val % periodOf p = residue p % periodOf p)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R2.H1 := by
  refine ⟨coverPrimes.toFinset, residue, ⟨5, by decide⟩, ?_, ?_⟩
  · intro p hp
    exact ⟨(admissible p (List.mem_toFinset.mp hp)).1, (admissible p (List.mem_toFinset.mp hp)).2.1⟩
  · intro m _
    have h := coverPeriod ⟨m % 360, Nat.mod_lt _ (by decide)⟩
    rw [List.any_eq_true] at h
    obtain ⟨p, hp, he⟩ := h
    have he' : (m % 360) % periodOf p = residue p % periodOf p := of_decide_eq_true he
    rw [Nat.mod_mod_of_dvd _ (admissible p hp).2.2] at he'
    exact ⟨p, List.mem_toFinset.mpr hp, he'⟩
