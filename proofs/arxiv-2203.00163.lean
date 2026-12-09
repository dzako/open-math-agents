import OMAStatements.S_arxiv_2203_00163
import Mathlib

namespace W183

open OMA.S_arxiv_2203_00163

lemma interaction_neg (s t : ℝ) : interaction s (-t) = - interaction s t := by
  unfold interaction; rw [Real.sin_neg, Real.cos_neg]; ring

lemma interaction_add_two_pi (s t : ℝ) :
    interaction s (t + 2 * Real.pi) = interaction s t := by
  unfold interaction; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]

lemma key (s a b : ℝ)
    (h : a + b = 0 ∨ a + b = 2 * Real.pi ∨ a + b = -(2 * Real.pi)) :
    interaction s a + interaction s b = 0 := by
  rcases h with h | h | h
  · have : b = -a := by linarith
    rw [this, interaction_neg]; ring
  · have : b = -a + 2 * Real.pi := by linarith
    rw [this, interaction_add_two_pi, interaction_neg]; ring
  · have : -a = b + 2 * Real.pi := by linarith
    have h2 := interaction_neg s a
    rw [this, interaction_add_two_pi] at h2
    linarith

end W183

open W183 in
open OMA.S_arxiv_2203_00163 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163.main := by
  intro N hN hE s hs
  obtain ⟨n, hn⟩ := hE
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi := Real.pi_pos
  obtain ⟨p, hp, hp0⟩ : ∃ p : ℝ, p * N = Real.pi ∧ 0 < p :=
    ⟨Real.pi / N, by field_simp, by positivity⟩
  let θ : Fin N → ℝ := fun k => -Real.pi + (2 * ((k:ℕ):ℝ) + 1) * p
  let m : Fin N → ℝ := fun k => if (k:ℕ) % 2 = 0 then 1 else 2
  refine ⟨θ, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have : ((a:ℕ):ℝ) < (b:ℕ) := by exact_mod_cast hab
    show -Real.pi + (2 * ((a:ℕ):ℝ) + 1) * p < -Real.pi + (2 * ((b:ℕ):ℝ) + 1) * p
    nlinarith
  · intro k
    have hk : ((k:ℕ):ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    have hk0 : (0:ℝ) ≤ ((k:ℕ):ℝ) := by positivity
    show -Real.pi + (2 * ((k:ℕ):ℝ) + 1) * p ∈ Set.Ioo (-Real.pi) Real.pi
    constructor <;> nlinarith
  · intro k
    have hk := k.isLt
    constructor
    · show -Real.pi + (2 * (((Fin.rev k):ℕ):ℝ) + 1) * p = -(-Real.pi + (2 * ((k:ℕ):ℝ) + 1) * p)
      have e : (((Fin.rev k):ℕ):ℝ) + ((k:ℕ):ℝ) + 1 = N := by
        have : ((Fin.rev k):ℕ) + (k:ℕ) + 1 = N := by rw [Fin.val_rev]; omega
        exact_mod_cast this
      linear_combination (2 * p) * e + 2 * hp
    · intro h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
  · intro k; show 0 < (if (k:ℕ) % 2 = 0 then (1:ℝ) else 2); split_ifs <;> norm_num
  · refine ⟨⟨0, by omega⟩, ?_⟩
    show (if ((Fin.rev (⟨0, by omega⟩ : Fin N)):ℕ) % 2 = 0 then (1:ℝ) else 2) ≠
      (if (0:ℕ) % 2 = 0 then 1 else 2)
    rw [Fin.val_rev]
    have : (N - (0 + 1)) % 2 = 1 := by omega
    rw [this]; norm_num
  · intro i
    have hi := i.isLt
    let g : Fin N → Fin N := fun j => ⟨if 2 * (i:ℕ) + N - (j:ℕ) < N then 2 * (i:ℕ) + N - (j:ℕ)
        else if 2 * (i:ℕ) + N - (j:ℕ) < 2 * N then 2 * (i:ℕ) + N - (j:ℕ) - N
        else 2 * (i:ℕ) + N - (j:ℕ) - 2 * N, by
          have := j.isLt
          split_ifs <;> omega⟩
    have hg : ∀ j : Fin N, ((g j:ℕ) + j = 2 * i + N ∨ (g j:ℕ) + j + N = 2 * i + N ∨
        (g j:ℕ) + j + 2 * N = 2 * i + N) := by
      intro j
      have := j.isLt
      have hv : (g j : ℕ) = (if 2 * (i:ℕ) + N - (j:ℕ) < N then 2 * (i:ℕ) + N - (j:ℕ)
        else if 2 * (i:ℕ) + N - (j:ℕ) < 2 * N then 2 * (i:ℕ) + N - (j:ℕ) - N
        else 2 * (i:ℕ) + N - (j:ℕ) - 2 * N) := rfl
      rw [hv]
      split_ifs <;> omega
    have hpair : ∀ j : Fin N, (if i = j then (0:ℝ) else interaction s (θ i - θ j)) * m j +
        (if i = g j then (0:ℝ) else interaction s (θ i - θ (g j))) * m (g j) = 0 := by
      intro j
      have hj := j.isLt
      have hgj := (g j).isLt
      have h := hg j
      by_cases hij : i = j
      · have : g j = i := by
          apply Fin.ext; subst hij; omega
        rw [this, if_pos hij, if_pos rfl]; ring
      · have hne : i ≠ g j := by
          intro e
          apply hij; apply Fin.ext
          have := congrArg Fin.val e
          omega
        rw [if_neg hij, if_neg hne]
        have hm : m (g j) = m j := by
          show (if ((g j):ℕ) % 2 = 0 then (1:ℝ) else 2) = (if (j:ℕ) % 2 = 0 then 1 else 2)
          have : ((g j):ℕ) % 2 = (j:ℕ) % 2 := by omega
          rw [this]
        rw [hm, ← add_mul]
        have hk := key s (θ i - θ j) (θ i - θ (g j)) (by
          show (-Real.pi + (2 * ((i:ℕ):ℝ) + 1) * p) - (-Real.pi + (2 * ((j:ℕ):ℝ) + 1) * p) +
            ((-Real.pi + (2 * ((i:ℕ):ℝ) + 1) * p) - (-Real.pi + (2 * (((g j):ℕ):ℝ) + 1) * p)) = 0 ∨ _ ∨ _
          rcases h with h | h | h
          · right; right
            have e : (((g j):ℕ):ℝ) + ((j:ℕ):ℝ) = 2 * ((i:ℕ):ℝ) + N := by exact_mod_cast h
            linear_combination (-2 * p) * e - 2 * hp
          · left
            have e : (((g j):ℕ):ℝ) + ((j:ℕ):ℝ) + N = 2 * ((i:ℕ):ℝ) + N := by exact_mod_cast h
            linear_combination (-2 * p) * e
          · right; left
            have e : (((g j):ℕ):ℝ) + ((j:ℕ):ℝ) + 2 * N = 2 * ((i:ℕ):ℝ) + N := by exact_mod_cast h
            linear_combination (-2 * p) * e + 2 * hp)
        rw [hk]; ring
    refine Finset.sum_involution (fun j _ => g j) (fun j _ => hpair j) ?_ (fun j _ => Finset.mem_univ _) ?_
    · intro j _ hT heq
      apply hT
      have := hpair j
      rw [heq] at this
      linarith
    · intro j _
      apply Fin.ext
      have h1 := hg j
      have h2 := hg (g j)
      have := j.isLt
      have := (g j).isLt
      have := (g (g j)).isLt
      omega
