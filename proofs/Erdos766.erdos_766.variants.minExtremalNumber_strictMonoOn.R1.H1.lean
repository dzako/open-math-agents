import OMAReductions.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1.H1 := by
  intro hcore k
  by_cases hk : 5 ≤ k
  · obtain ⟨N₀, hN₀⟩ := hcore k hk
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hadj : ∀ l : ℕ, k < l → l + 1 ≤ k ^ 2 / 4 →
        Erdos766.minExtremalNumber n k l < Erdos766.minExtremalNumber n k (l + 1) := by
      intro l hkl hl1
      obtain ⟨G₁, hG₁, hlt⟩ := hN₀ n hn l hkl hl1
      have hle1 : Erdos766.minExtremalNumber n k l ≤ (SimpleGraph.extremalNumber n G₁ : ℕ∞) :=
        Erdos766.minExtremalNumber_le n G₁ hG₁
      have hle2 : ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) ≤
          Erdos766.minExtremalNumber n k (l + 1) := by
        unfold Erdos766.minExtremalNumber
        refine le_iInf₂ fun G₂ hG₂ => ?_
        have hstep : SimpleGraph.extremalNumber n G₁ + 1 ≤ SimpleGraph.extremalNumber n G₂ :=
          hlt G₂ hG₂
        exact_mod_cast hstep
      have hstrict : (SimpleGraph.extremalNumber n G₁ : ℕ∞) <
          ((SimpleGraph.extremalNumber n G₁ + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self (SimpleGraph.extremalNumber n G₁)
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hstrict hle2)
    intro a ha b hb hab
    have ha1 : k < a := ha.1
    have hb2 : b ≤ k ^ 2 / 4 := hb.2
    induction b, hab using Nat.le_induction with
    | base =>
      exact hadj a ha1 hb2
    | succ m hm ih =>
      have h1 : Erdos766.minExtremalNumber n k a < Erdos766.minExtremalNumber n k m :=
        ih ⟨by omega, by omega⟩ (by omega)
      have h2 : Erdos766.minExtremalNumber n k m < Erdos766.minExtremalNumber n k (m + 1) :=
        hadj m (by omega) hb2
      exact lt_trans h1 h2
  · refine Eventually.of_forall fun n a ha b _ _ => ?_
    have ha1 : k < a := ha.1
    have ha2 : a ≤ k ^ 2 / 4 := ha.2
    have hle : k ^ 2 / 4 ≤ k := by
      interval_cases k <;> omega
    omega
