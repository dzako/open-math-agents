import OMAStatements.S_arxiv_2208_09060

namespace OMA.Proof_arxiv_2208_09060

open OMA.S_arxiv_2208_09060 Set Matrix

private lemma toral_two_le {k : ℕ} {P : Order k} (h : Toral k P) : 2 ≤ k := by
  induction h with
  | @start n' P' h =>
    have hcard : (extreme P').ncard = 2 ∨ (extreme P').ncard = 3 := by
      rcases h with h | h
      · exact h.1
      · exact h.1
    have hle : (extreme P').ncard ≤ n' := by
      calc (extreme P').ncard ≤ (Set.univ : Set (Fin n')).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _)
        _ = n' := by rw [Set.ncard_univ, Nat.card_fin]
    omega
  | @extend n' m' k' Q' S' P' _ _ hg ih =>
    rcases hg with ⟨f, _, _, _, _, _, _⟩
    have hle : Fintype.card (Fin n') ≤ Fintype.card (Fin k') :=
      Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hle
    omega

private def P3 : Order 3 where
  le x y := x = y ∨ (x = 1 ∧ y = 2)
  lt x y := x = 1 ∧ y = 2
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd h (by decide)
  lt_iff_le_not_ge x y := by
    fin_cases x <;> fin_cases y <;> decide
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · rfl
    · rcases hyx with h | ⟨h, _⟩
      · exact h.symm
      · exact absurd h (by decide)

private def phi3 : Form 3 where
  toFun X := X 0 0 + X 1 2
  map_add' X Y := by simp only [Matrix.add_apply]; ring
  map_smul' c X := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def B3 : Mat 3 :=
  fun i j => if i = j then (if i = 0 then 2 else -1) else 0

private lemma B3_typeA : typeA P3 B3 := by
  refine ⟨fun i j h => ?_, ?_⟩
  · have hne : i ≠ j := fun hij => h (by subst hij; exact Or.inl rfl)
    simp [B3, hne]
  · simp [B3, Matrix.trace, Fin.sum_univ_three]
    ring

private def E12 : Mat 3 :=
  fun i j => if i = 1 ∧ j = 2 then 1 else 0

private def D2 : Mat 3 :=
  fun i j => if i = j then (if i = 1 then 1 else if i = 2 then -1 else 0) else 0

private lemma P3_contact : contact P3 := by
  refine ⟨phi3, B3, B3_typeA, ?_, fun X => ⟨?_, ?_⟩⟩
  · simp [phi3, B3]
  · rintro ⟨⟨hinc, htr⟩, hrad⟩
    have hY1 : typeA P3 E12 := by
      refine ⟨fun i j h => ?_, ?_⟩
      · dsimp [E12]
        split_ifs with hij
        · exfalso; apply h; exact Or.inr hij
        · rfl
      · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, E12]
    have h1 := hrad _ hY1
    have h11_22 : X 1 1 = X 2 2 := by
      have : phi3 (bracket X E12) = X 1 1 - X 2 2 := by
        simp [phi3, bracket, Matrix.mul_apply, E12, Fin.sum_univ_three]
      rw [this] at h1
      exact sub_eq_zero.mp h1
    have hY2 : typeA P3 D2 := by
      refine ⟨fun i j h => ?_, ?_⟩
      · have hne : i ≠ j := fun hij => h (by subst hij; exact Or.inl rfl)
        simp [D2, hne]
      · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, D2]
    have h2 := hrad _ hY2
    have h12 : X 1 2 = 0 := by
      have : phi3 (bracket X D2) = -2 * X 1 2 := by
        simp [phi3, bracket, Matrix.mul_apply, D2, Fin.sum_univ_three]
        ring
      rw [this] at h2
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    refine ⟨-X 1 1, ?_⟩
    ext i j
    have htr' : X 0 0 + X 1 1 + X 2 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using htr
    fin_cases i <;> fin_cases j <;> simp [B3]
    · linear_combination htr' + h11_22
    · exact hinc 0 1 (fun h => by rcases h with h | ⟨h1, h2'⟩; exact absurd h (by decide); exact absurd h1 (by decide))
    · exact hinc 0 2 (fun h => by rcases h with h | ⟨h1, h2'⟩; exact absurd h (by decide); exact absurd h1 (by decide))
    · exact hinc 1 0 (fun h => by rcases h with h | ⟨h1, h2'⟩; exact absurd h (by decide); exact absurd h2' (by decide))
    · exact h12
    · exact hinc 2 0 (fun h => by rcases h with h | ⟨h1, h2'⟩; exact absurd h (by decide); exact absurd h1 (by decide))
    · exact hinc 2 1 (fun h => by rcases h with h | ⟨h1, h2'⟩; exact absurd h (by decide); exact absurd h1 (by decide))
    · exact h11_22.symm
  · rintro ⟨c, rfl⟩
    refine ⟨⟨fun i j h => ?_, ?_⟩, fun Y _ => ?_⟩
    · simp [B3_typeA.1 i j h]
    · simp [Matrix.trace_smul, B3_typeA.2]
    · simp only [bracket, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul, smul_eq_mul]
      have h0 : phi3 (B3 * Y - Y * B3) = 0 := by
        simp [phi3, Matrix.mul_apply, B3, Fin.sum_univ_three]
        ring
      rw [h0, mul_zero]

end OMA.Proof_arxiv_2208_09060

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09060.main) := by
  intro h
  rcases h with ⟨_, h2⟩
  have hP3 : 0 < 3 := by omega
  have hnat : OMA.S_arxiv_2208_09060.naturallyLabeled OMA.Proof_arxiv_2208_09060.P3 := by
    intro a b hab
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact le_rfl
    · decide
  have hdisconn : ¬ (OMA.S_arxiv_2208_09060.comparabilityGraph OMA.Proof_arxiv_2208_09060.P3).Connected := by
    intro hconn
    have hreach := hconn.preconnected (0 : Fin 3) 1
    rcases hreach with ⟨w⟩
    cases w with
    | cons hadj _ =>
      rcases hadj with ⟨hne, hcmp⟩
      rcases hcmp with hle | hle <;> rcases hle with h0 | ⟨h1, h2'⟩
      · exact hne h0
      · exact absurd h1 (by decide)
      · exact hne h0.symm
      · exact absurd h2' (by decide)
  have hiff := h2 3 OMA.Proof_arxiv_2208_09060.P3 hP3 hnat hdisconn
  rcases hiff.mp OMA.Proof_arxiv_2208_09060.P3_contact with ⟨a, b, A, B, _, hTa, _, hTb, e, _⟩
  have ha := OMA.Proof_arxiv_2208_09060.toral_two_le hTa
  have hb := OMA.Proof_arxiv_2208_09060.toral_two_le hTb
  have hcard : a + b = 3 := by
    have := Fintype.card_congr e
    simpa [Fintype.card_sum, Fintype.card_fin] using this
  omega
