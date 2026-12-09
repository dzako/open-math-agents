import OMAStatements.S_arxiv_2309_09918
import Mathlib

namespace OMA.P_arxiv_2309_09918

open OMA.S_arxiv_2309_09918

lemma cf2 (a b : ℤ) : cf [a, b] = (a : ℚ) + 1 / (b : ℚ) := rfl

lemma cf3 (a b c : ℤ) (hc : (c : ℚ) ≠ 0) :
    cf [a, b, c] = (a : ℚ) + (c : ℚ) / ((b : ℚ) * c + 1) := by
  show (a : ℚ) + 1 / ((b : ℚ) + 1 / (c : ℚ)) = _
  congr 1
  rw [show (b : ℚ) + 1 / (c : ℚ) = ((b : ℚ) * c + 1) / c by field_simp]
  rw [one_div_div]

lemma cf4 (a b c d : ℤ) (hd : (d : ℚ) ≠ 0) (h : (c : ℚ) * d + 1 ≠ 0) :
    cf [a, b, c, d] = (a : ℚ) + ((c : ℚ) * d + 1) / ((b : ℚ) * ((c : ℚ) * d + 1) + d) := by
  show (a : ℚ) + 1 / cf [b, c, d] = _
  rw [cf3 b c d hd]
  congr 1
  rw [show (b : ℚ) + (d : ℚ) / ((c : ℚ) * d + 1)
      = ((b : ℚ) * ((c : ℚ) * d + 1) + d) / ((c : ℚ) * d + 1) by rw [add_div' _ _ _ h]]
  rw [one_div_div]

lemma cf5 (a b c d e : ℤ) (he : (e : ℚ) ≠ 0) (h : (d : ℚ) * e + 1 ≠ 0)
    (h2 : (c : ℚ) * ((d : ℚ) * e + 1) + e ≠ 0) :
    cf [a, b, c, d, e] = (a : ℚ) + ((c : ℚ) * ((d : ℚ) * e + 1) + e) /
      ((b : ℚ) * ((c : ℚ) * ((d : ℚ) * e + 1) + e) + ((d : ℚ) * e + 1)) := by
  show (a : ℚ) + 1 / cf [b, c, d, e] = _
  rw [cf4 b c d e he h]
  congr 1
  rw [show (b : ℚ) + ((d : ℚ) * e + 1) / ((c : ℚ) * ((d : ℚ) * e + 1) + e)
      = ((b : ℚ) * ((c : ℚ) * ((d : ℚ) * e + 1) + e) + ((d : ℚ) * e + 1)) /
        ((c : ℚ) * ((d : ℚ) * e + 1) + e) by rw [add_div' _ _ _ h2]]
  rw [one_div_div]

lemma key (a p q a' p' q' : ℚ) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (h : (a * q + p) * q' = (a' * q' + p') * q) : a + p / q = a' + p' / q' := by
  rw [add_div' _ _ _ hq, add_div' _ _ _ hq', div_eq_div_iff hq hq']
  exact h

theorem solution_main : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u h
  have hw1 : 1 ≤ w := by
    rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hw2 : u ≠ -1 → 2 ≤ w := by
    intro hu
    rcases h with ⟨_, h1, _⟩ | ⟨h1, h2, _⟩
    · exact absurd h1 hu
    · exact h1
  have hw4 : u = -1 → w = 1 := by
    intro hu
    rcases h with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
    · exact h1
    · rw [hu] at h2; norm_num at h2
  have hu0 : u ≠ 0 := by
    rcases h with ⟨_, h1, _⟩ | ⟨_, h2, _⟩
    · omega
    · intro h0; rw [h0] at h2; simp at h2
  have hW : (1:ℚ) ≤ w := by exact_mod_cast hw1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨?_, ?_⟩
    · rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    subst hv
    have hU : (u:ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) 1 (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf2]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hu
    obtain rfl := hw4 rfl
    have hV : (2:ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*1) v (2*(-1)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf3 2 (v-1) 2 (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    have hV : (2:ℚ) ≤ v := by exact_mod_cast hv
    have hU : (u:ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) v (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf4 (2*w) (v-1) 1 (-2*u-1) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    subst hv
    have hU : (2:ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) (-1) (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf3 (2*w-2) 1 (2*u-2) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    subst hv
    have hU : (2:ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) (-2) (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf3 (2*w-1) 2 (2*u-1) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    have hV : (v:ℚ) ≤ -3 := by exact_mod_cast hv
    have hU : (2:ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) v (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf5 (2*w-1) 1 (-v-2) 1 (2*u-1) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    subst hv
    have hU : (u:ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) (-1) (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf2]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    subst hu
    obtain rfl := hw4 rfl
    have hV : (v:ℚ) ≤ -2 := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*1) v (2*(-1)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf4 1 1 (-v-1) 2 (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · intro hv hu
    have hw3 := hw2 (by omega)
    have hW2 : (2:ℚ) ≤ w := by exact_mod_cast hw3
    have hV : (v:ℚ) ≤ -2 := by exact_mod_cast hv
    have hU : (u:ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · rw [cf3 (2*w) v (2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)), cf4 (2*w-1) 1 (-v-1) (-2*u) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)) (by push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith))]
      refine key _ _ _ _ _ _ ?_ ?_ ?_
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; first | (apply ne_of_gt; nlinarith) | (apply ne_of_lt; nlinarith)
      · push_cast; ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega

end OMA.P_arxiv_2309_09918

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main :=
  OMA.P_arxiv_2309_09918.solution_main
