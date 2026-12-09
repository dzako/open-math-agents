import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2
import Mathlib

theorem aux (S : Finset ℕ) : ∀ (r d : ℕ), (∀ q ∈ S, q.Prime) → r ∣ d * (∏ q ∈ S, q) →
    ∃ u : ℕ, u ∣ d ∧ ∃ T ⊆ S, r = u * (∏ q ∈ T, q) := by
  induction S using Finset.induction_on with
  | empty =>
    intro r d _ h
    exact ⟨r, by simpa using h, ∅, by simp, by simp⟩
  | insert a S ha ih =>
    intro r d hp h
    rw [Finset.prod_insert ha] at h
    have h' : r ∣ (d * a) * ∏ q ∈ S, q := by
      have : d * a * ∏ q ∈ S, q = d * (a * ∏ q ∈ S, q) := by ring
      rwa [this]
    obtain ⟨u, hu, T, hT, hr⟩ := ih r (d * a) (fun q hq => hp q (Finset.mem_insert_of_mem hq)) h'
    obtain ⟨u1, u2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hu
    have hap : a.Prime := hp a (Finset.mem_insert_self _ _)
    rcases (Nat.dvd_prime hap).mp h2 with h3 | h3
    · rw [h3] at hr
      exact ⟨u1, h1, T, hT.trans (Finset.subset_insert _ _), by simpa using hr⟩
    · rw [h3] at hr
      have haT : a ∉ T := fun h => ha (hT h)
      refine ⟨u1, h1, insert a T, Finset.insert_subset_insert _ hT, ?_⟩
      rw [Finset.prod_insert haT, hr]; ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2.H1 := by
  intro r d S hp h
  exact aux S r d hp h
