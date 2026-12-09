import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1

theorem cleared_denominator_bridge : H1 := by
  intro h m hm
  obtain ⟨N, hN⟩ := h m hm
  refine ⟨N, fun n hn => ?_⟩
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun d => Nat.Prime (n - d)
  let P : ℕ := ∏ d ∈ S, d
  let L : ℕ := Nat.log 2 (Nat.log 2 n)
  have hnat : m * (∑ d ∈ S, P / d) ≤ L * P := hN n hn
  have hdpos : ∀ d ∈ S, 0 < d := by
    intro d hd
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hPposN : 0 < P := Finset.prod_pos hdpos
  have hPpos : 0 < (P : ℚ) := by exact_mod_cast hPposN
  have hterm : ∀ d ∈ S, ((P / d : ℕ) : ℚ) = (P : ℚ) / (d : ℚ) := by
    intro d hd
    apply Nat.cast_div
    · exact Finset.dvd_prod_of_mem (fun x : ℕ => x) hd
    · exact_mod_cast (ne_of_gt (hdpos d hd))
  have hsum : ((∑ d ∈ S, P / d : ℕ) : ℚ) =
      (P : ℚ) * (∑ d ∈ S, (1 : ℚ) / (d : ℚ)) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hterm d hd]
    ring
  have hnatQ : (m : ℚ) * ((∑ d ∈ S, P / d : ℕ) : ℚ) ≤ (L : ℚ) * (P : ℚ) := by
    exact_mod_cast hnat
  rw [hsum] at hnatQ
  have hmul : ((m : ℚ) * (∑ d ∈ S, (1 : ℚ) / (d : ℚ))) * (P : ℚ) ≤
      (L : ℚ) * (P : ℚ) := by
    calc
      ((m : ℚ) * (∑ d ∈ S, (1 : ℚ) / (d : ℚ))) * (P : ℚ) =
          (m : ℚ) * ((P : ℚ) * (∑ d ∈ S, (1 : ℚ) / (d : ℚ))) := by ring
      _ ≤ (L : ℚ) * (P : ℚ) := hnatQ
  exact le_of_mul_le_mul_right hmul hPpos

end OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1.H1 :=
  OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1.cleared_denominator_bridge
