import OMAStatements.S_mo_434721
import Mathlib

namespace OMA.Aux434721

open OMA.S_mo_434721

lemma two_pow_pred (i : ℕ) (hi : 1 ≤ i) : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
  have h : 2 ^ i = 2 * 2 ^ (i - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

lemma bound (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : ∀ i, i ≤ r → a i ≤ 2 ^ i := by
  obtain ⟨h0, hr, hinc, hadd⟩ := h
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [h0]
      simp
    · obtain ⟨j, k, hkj, hji, hsum⟩ := hadd i hpos hi
      have hj := ih j hji (by omega)
      have hk := ih k (by omega) (by omega)
      have h1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 := two_pow_pred i hpos
      omega

lemma part1 (n r : ℕ) (a : ℕ → ℕ) (h : IsAddChain n r a) : Nat.log 2 n ≤ r := by
  have hb := bound n r a h r le_rfl
  rw [h.2.1] at hb
  have h1 := Nat.log_mono_right (b := 2) hb
  rwa [Nat.log_pow (by norm_num)] at h1

lemma chain_exists (n : ℕ) (hn : 1 ≤ n) : IsAddChain n (n - 1) (fun i => i + 1) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show n - 1 + 1 = n
    omega
  · intro i _
    show i + 1 < i + 1 + 1
    omega
  · intro i h1 h2
    refine ⟨i - 1, 0, by omega, by omega, ?_⟩
    show i + 1 = (i - 1 + 1) + (0 + 1)
    omega

lemma pow_chain (e : ℕ) : IsAddChain (2 ^ e) e (fun i => 2 ^ i) := by
  refine ⟨by simp, rfl, fun i _ => Nat.pow_lt_pow_right (by norm_num) (by omega),
    fun i h1 h2 => ⟨i - 1, i - 1, le_refl _, by omega, ?_⟩⟩
  exact two_pow_pred i h1

lemma chain3 (e f : ℕ) (hf : f < e) :
    IsAddChain (2 ^ e + 2 ^ f) (e + 1) (fun i => if i ≤ e then 2 ^ i else 2 ^ e + 2 ^ f) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro i hi
    by_cases h : i < e
    · have h1 : i ≤ e := by omega
      have h2 : i + 1 ≤ e := by omega
      simp only [if_pos h1, if_pos h2]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    · have h1 : i = e := by omega
      subst h1
      have h2 : ¬ (i + 1 ≤ i) := by omega
      simp only [if_pos (le_refl i), if_neg h2]
      have h3 : 0 < 2 ^ f := by positivity
      omega
  · intro i h1 h2
    by_cases h : i ≤ e
    · refine ⟨i - 1, i - 1, le_refl _, by omega, ?_⟩
      have h3 : i - 1 ≤ e := by omega
      simp only [if_pos h, if_pos h3]
      exact two_pow_pred i h1
    · have h3 : i = e + 1 := by omega
      subst h3
      refine ⟨e, f, by omega, by omega, ?_⟩
      have h4 : f ≤ e := by omega
      simp only [if_neg h, if_pos (le_refl e), if_pos h4]

end OMA.Aux434721

open OMA.S_mo_434721 OMA.Aux434721 in
theorem OMA.solution : type_of% @OMA.S_mo_434721.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro n hn
    constructor
    · intro h
      have hne : {r | ∃ a, IsAddChain n r a}.Nonempty := ⟨n - 1, _, chain_exists n hn⟩
      have hmem := Nat.sInf_mem hne
      have hcl : sInf {r | ∃ a, IsAddChain n r a} = Nat.log 2 n := h
      rw [hcl] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hb := bound n _ a ha (Nat.log 2 n) le_rfl
      rw [ha.2.1] at hb
      have hlow := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      exact ⟨Nat.log 2 n, le_antisymm hb hlow⟩
    · rintro ⟨e, rfl⟩
      rw [Nat.log_pow (by norm_num)]
      show sInf {r | ∃ a, IsAddChain (2 ^ e) r a} = e
      apply le_antisymm
      · exact Nat.sInf_le (show e ∈ {r | ∃ a, IsAddChain (2 ^ e) r a} from ⟨_, pow_chain e⟩)
      · apply le_csInf
          (show {r | ∃ a, IsAddChain (2 ^ e) r a}.Nonempty from ⟨e, _, pow_chain e⟩)
        rintro r ⟨a, ha⟩
        have h1 := part1 _ r a ha
        rwa [Nat.log_pow (by norm_num)] at h1
  · intro e f hf
    have hpos : 0 < 2 ^ f := by positivity
    have hlt : 2 ^ f < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) hf
    have hlog : Nat.log 2 (2 ^ e + 2 ^ f) = e := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · omega
      · rw [pow_succ]
        omega
    rw [hlog]
    show sInf {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} = e + 1
    apply le_antisymm
    · exact Nat.sInf_le
        (show e + 1 ∈ {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a} from ⟨_, chain3 e f hf⟩)
    · apply le_csInf
        (show {r | ∃ a, IsAddChain (2 ^ e + 2 ^ f) r a}.Nonempty from ⟨e + 1, _, chain3 e f hf⟩)
      rintro r ⟨a, ha⟩
      have h1 := part1 _ r a ha
      rw [hlog] at h1
      by_contra hcon
      have h2 : r = e := by omega
      subst h2
      have hb := bound _ r a ha r le_rfl
      rw [ha.2.1] at hb
      omega
