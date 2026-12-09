import OMAStatements.S_arxiv_2509_00227
import Mathlib

open OMA.S_arxiv_2509_00227

lemma OMA.S2509.bounds {m n q : ℕ} (G : Matrix (Fin m) (Fin n) ℕ)
    (A : Matrix (Fin m) (Fin q) ℕ) (B : Matrix (Fin q) (Fin n) ℕ) (hAB : A * B = G)
    (hA : NoIsolatedVertices A) (hB : NoIsolatedVertices B) :
    q ≤ ∑ i, ∑ j, G i j ∧ (∀ i k, A i k ≤ ∑ i, ∑ j, G i j) ∧
      (∀ k j, B k j ≤ ∑ i, ∑ j, G i j) := by
  set T := ∑ i, ∑ j, G i j with hT
  have hG : ∀ i j, G i j ≤ T := by
    intro i j
    rw [hT]
    exact le_trans (Finset.single_le_sum (f := fun j => G i j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, G i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hentry : ∀ i k j, A i k * B k j ≤ G i j := by
    intro i k j
    rw [← hAB, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun k => A i k * B k j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  refine ⟨?_, fun i k => ?_, fun k j => ?_⟩
  · choose ik hik using hA.2
    choose jk hjk using hB.1
    have h1 : ∀ k, 1 ≤ A (ik k) k * B k (jk k) := fun k => Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (hik k).ne' (hjk k).ne')
    calc q = ∑ _k : Fin q, 1 := by simp
      _ ≤ ∑ k, A (ik k) k * B k (jk k) := Finset.sum_le_sum (fun k _ => h1 k)
      _ ≤ ∑ k, ∑ i, ∑ j, A i k * B k j := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact le_trans (Finset.single_le_sum (f := fun j => A (ik k) k * B k j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (jk k)))
            (Finset.single_le_sum (f := fun i => ∑ j, A i k * B k j)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ (ik k)))
      _ = T := by
          rw [hT, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← hAB, Matrix.mul_apply]
  · obtain ⟨j, hj⟩ := hB.1 k
    calc A i k ≤ A i k * B k j := Nat.le_mul_of_pos_right _ hj
      _ ≤ G i j := hentry i k j
      _ ≤ T := hG i j
  · obtain ⟨i, hi⟩ := hA.2 k
    calc B k j ≤ A i k * B k j := Nat.le_mul_of_pos_left _ hi
      _ ≤ G i j := hentry i k j
      _ ≤ T := hG i j

lemma OMA.S2509.finMat (a b T : ℕ) :
    Set.Finite {A : Matrix (Fin a) (Fin b) ℕ | ∀ i k, A i k ≤ T} := by
  refine (Set.finite_range (fun f : Fin a → Fin b → Fin (T + 1) =>
    (Matrix.of fun i k => ((f i k : ℕ)) : Matrix (Fin a) (Fin b) ℕ))).subset ?_
  intro A hA
  refine ⟨fun i k => ⟨A i k, Nat.lt_succ_of_le (hA i k)⟩, ?_⟩
  ext i k
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  set T := ∑ i, ∑ j, G i j with hT
  have hfin : ∀ q : ℕ, Set.Finite {p : Matrix (Fin m) (Fin q) ℕ × Matrix (Fin q) (Fin n) ℕ |
      (∀ i k, p.1 i k ≤ T) ∧ (∀ k j, p.2 k j ≤ T)} := fun q =>
    ((OMA.S2509.finMat m q T).prod (OMA.S2509.finMat q n T)).subset (fun p hp => ⟨hp.1, hp.2⟩)
  refine (Set.Finite.biUnion (Set.finite_Iic T) (fun q _ => (hfin q).image (Sigma.mk q))).subset ?_
  rintro ⟨q, A, B⟩ ⟨hAB, hA, hB⟩
  obtain ⟨hq, hAb, hBb⟩ := OMA.S2509.bounds G A B hAB hA hB
  exact Set.mem_iUnion₂.2 ⟨q, hq, (A, B), ⟨hAb, hBb⟩, rfl⟩
