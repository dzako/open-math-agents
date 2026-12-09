import OMAReductions.R_oeis_a352568_R1
import Mathlib.Data.List.Sort

-- Step oeis-a352568.R1.H1: hypothesis H1 of reduction oeis-a352568.R1

open OMA.S_oeis_a352568

private def modBad (d : ℕ) : List ℕ → ℕ
  | u :: v :: t => (if u % d = v % d then 1 else 0) + modBad d (v :: t)
  | _ => 0

private lemma dvd_dist_of_dvd_edgeType {n u v d : ℕ} (hdn : d ∣ n) (hu : u < n) (hv : v < n)
    (hd : d ∣ edgeType n u v) : u % d = v % d := by
  have hdist_lt : Nat.dist u v < n := by unfold Nat.dist; omega
  have hdv : d ∣ Nat.dist u v := by
    unfold edgeType at hd
    rcases le_total (Nat.dist u v) (n - Nat.dist u v) with hle | hle
    · rwa [min_eq_left hle] at hd
    · rw [min_eq_right hle] at hd
      have := Nat.dvd_sub hdn hd
      rwa [Nat.sub_sub_self hdist_lt.le] at this
  rcases le_total u v with huv | hvu
  · have hdvu : Nat.dist u v = v - u := by unfold Nat.dist; omega
    rw [hdvu] at hdv
    obtain ⟨k, hk⟩ := hdv
    have hveq : v = u + d * k := by omega
    rw [hveq, Nat.add_mul_mod_self_left]
  · have hduv : Nat.dist u v = u - v := by unfold Nat.dist; omega
    rw [hduv] at hdv
    obtain ⟨k, hk⟩ := hdv
    have hueq : u = v + d * k := by omega
    rw [hueq, Nat.add_mul_mod_self_left]

private lemma steps_filter_le_modBad {n d : ℕ} (hdn : d ∣ n) :
    ∀ w : List ℕ, (∀ x ∈ w, x < n) →
      ((steps n w).filter (fun s => decide (d ∣ s))).length ≤ modBad d w
  | [], _ => by simp [steps, modBad]
  | [_], _ => by simp [steps, modBad]
  | u :: v :: t, hw => by
    have hu : u < n := hw u (by simp)
    have hv : v < n := hw v (by simp)
    have ih := steps_filter_le_modBad hdn (v :: t) (fun x hx => hw x (by simp [hx]))
    simp only [steps, List.filter_cons, modBad]
    by_cases hde : d ∣ edgeType n u v
    · have hmod := dvd_dist_of_dvd_edgeType hdn hu hv hde
      simp [hde, hmod]; omega
    · simp [hde]; omega

private lemma modBad_add_res_le (d : ℕ) :
    ∀ w : List ℕ, modBad d w + (w.map (· % d)).toFinset.card ≤ w.length
  | [] => by simp [modBad]
  | [u] => by simp [modBad]
  | u :: v :: t => by
    have ih := modBad_add_res_le d (v :: t)
    have hto : ((u :: v :: t).map (· % d)).toFinset = insert (u % d) (((v :: t).map (· % d)).toFinset) := by
      simp
    have hlen : (u :: v :: t).length = (v :: t).length + 1 := rfl
    rw [hto, hlen]
    change (if u % d = v % d then 1 else 0) + modBad d (v :: t) +
        (insert (u % d) (((v :: t).map (· % d)).toFinset)).card ≤ (v :: t).length + 1
    by_cases hmem : u % d ∈ ((v :: t).map (· % d)).toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      split_ifs <;> omega
    · have hne : u % d ≠ v % d := fun heq => hmem (by simp [heq])
      rw [Finset.card_insert_of_notMem hmem]
      simp only [List.map_cons, List.toFinset_cons, List.length_cons] at ih
      simp [hne]; omega

private lemma realizable_imp_div {n : ℕ} (hn : 0 < n) {L : Multiset ℕ}
    (hreal : realizable n L) : divisorCondition n L := by
  obtain ⟨w, hperm, rfl⟩ := hreal
  intro d hd0 hdn
  have hlen : w.length = n := by simpa using hperm.length_eq
  have hw : ∀ x ∈ w, x < n := fun x hx => List.mem_range.mp (hperm.mem_iff.mp hx)
  have hfilt : ((↑(steps n w) : Multiset ℕ).filter (fun s => d ∣ s)).card =
      ((steps n w).filter (fun s => decide (d ∣ s))).length := by
    rw [Multiset.filter_coe, Multiset.coe_card]
  have hsub : Finset.range d ⊆ (w.map (· % d)).toFinset := by
    intro r hr
    have hrd : r < d := Finset.mem_range.mp hr
    have hdn_le : d ≤ n := Nat.le_of_dvd hn hdn
    have hrw : r ∈ w := hperm.symm.mem_iff.mp (List.mem_range.mpr (lt_of_lt_of_le hrd hdn_le))
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨r, hrw, Nat.mod_eq_of_lt hrd⟩
  have hcard : d ≤ (w.map (· % d)).toFinset.card := by
    simpa using Finset.card_le_card hsub
  have hmb := modBad_add_res_le d w
  have hsf := steps_filter_le_modBad hdn w hw
  omega

private def allNondec (lo hi : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range' lo (hi + 1 - lo)).flatMap fun x => (allNondec x hi k).map (x :: ·)

private lemma mem_allNondec : ∀ (L : List ℕ) (lo hi : ℕ),
    L.Pairwise (· ≤ ·) → (∀ x ∈ L, lo ≤ x ∧ x ≤ hi) → L ∈ allNondec lo hi L.length
  | [], _, _, _, _ => by simp [allNondec]
  | a :: t, lo, hi, hpw, hb => by
    simp only [List.length_cons, allNondec, List.mem_flatMap, List.mem_range', List.mem_map]
    have ha := hb a (by simp)
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    refine ⟨a, ⟨a - lo, by omega, by omega⟩, t, ?_, rfl⟩
    exact mem_allNondec t a hi htail fun x hx => ⟨hhead x hx, (hb x (by simp [hx])).2⟩

private def divCondB (n : ℕ) (L : List ℕ) : Bool :=
  (List.range' 1 n).all fun d =>
    !(decide (d ∣ n)) || decide ((L.filter (fun s => decide (d ∣ s))).length ≤ n - d)

private def witnesses : List (ℕ × List ℕ × List ℕ) := [
  (1, [], [0]),
  (2, [1], [0, 1]),
  (3, [1, 1], [0, 1, 2]),
  (4, [1, 1, 1], [0, 1, 2, 3]),
  (4, [1, 1, 2], [0, 1, 3, 2]),
  (4, [1, 2, 2], [0, 2, 1, 3]),
  (5, [1, 1, 1, 1], [0, 1, 2, 3, 4]),
  (5, [1, 1, 1, 2], [0, 1, 2, 4, 3]),
  (5, [1, 1, 2, 2], [0, 1, 3, 2, 4]),
  (5, [1, 2, 2, 2], [0, 2, 3, 1, 4]),
  (5, [2, 2, 2, 2], [0, 2, 4, 1, 3]),
  (6, [1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5]),
  (6, [1, 1, 1, 1, 2], [0, 1, 2, 3, 5, 4]),
  (6, [1, 1, 1, 1, 3], [0, 1, 2, 5, 4, 3]),
  (6, [1, 1, 1, 2, 2], [0, 1, 2, 4, 3, 5]),
  (6, [1, 1, 1, 2, 3], [0, 1, 2, 5, 3, 4]),
  (6, [1, 1, 1, 3, 3], [0, 1, 4, 3, 2, 5]),
  (6, [1, 1, 2, 2, 2], [0, 1, 3, 5, 4, 2]),
  (6, [1, 1, 2, 2, 3], [0, 1, 3, 4, 2, 5]),
  (6, [1, 1, 2, 3, 3], [0, 1, 4, 3, 5, 2]),
  (6, [1, 1, 3, 3, 3], [0, 3, 2, 5, 4, 1]),
  (6, [1, 2, 2, 2, 2], [0, 2, 4, 3, 1, 5]),
  (6, [1, 2, 2, 2, 3], [0, 1, 3, 5, 2, 4]),
  (6, [1, 2, 2, 3, 3], [0, 1, 4, 2, 5, 3]),
  (6, [1, 2, 3, 3, 3], [0, 3, 1, 4, 5, 2]),
  (6, [2, 2, 2, 2, 3], [0, 2, 4, 1, 3, 5]),
  (6, [2, 2, 2, 3, 3], [0, 2, 5, 3, 1, 4]),
  (6, [2, 2, 3, 3, 3], [0, 3, 1, 4, 2, 5]),
  (7, [1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6]),
  (7, [1, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4, 6, 5]),
  (7, [1, 1, 1, 1, 1, 3], [0, 1, 2, 3, 6, 5, 4]),
  (7, [1, 1, 1, 1, 2, 2], [0, 1, 2, 3, 5, 4, 6]),
  (7, [1, 1, 1, 1, 2, 3], [0, 1, 2, 3, 6, 4, 5]),
  (7, [1, 1, 1, 1, 3, 3], [0, 1, 2, 5, 4, 3, 6]),
  (7, [1, 1, 1, 2, 2, 2], [0, 1, 2, 4, 6, 5, 3]),
  (7, [1, 1, 1, 2, 2, 3], [0, 1, 2, 4, 5, 3, 6]),
  (7, [1, 1, 1, 2, 3, 3], [0, 1, 2, 5, 4, 6, 3]),
  (7, [1, 1, 1, 3, 3, 3], [0, 1, 4, 3, 6, 5, 2]),
  (7, [1, 1, 2, 2, 2, 2], [0, 1, 3, 5, 6, 4, 2]),
  (7, [1, 1, 2, 2, 2, 3], [0, 1, 2, 4, 6, 3, 5]),
  (7, [1, 1, 2, 2, 3, 3], [0, 1, 2, 5, 3, 6, 4]),
  (7, [1, 1, 2, 3, 3, 3], [0, 1, 3, 6, 2, 5, 4]),
  (7, [1, 1, 3, 3, 3, 3], [0, 1, 4, 3, 6, 2, 5]),
  (7, [1, 2, 2, 2, 2, 2], [0, 2, 4, 5, 3, 1, 6]),
  (7, [1, 2, 2, 2, 2, 3], [0, 1, 3, 5, 2, 4, 6]),
  (7, [1, 2, 2, 2, 3, 3], [0, 1, 3, 5, 2, 6, 4]),
  (7, [1, 2, 2, 3, 3, 3], [0, 1, 4, 2, 5, 3, 6]),
  (7, [1, 2, 3, 3, 3, 3], [0, 2, 5, 1, 4, 3, 6]),
  (7, [1, 3, 3, 3, 3, 3], [0, 3, 4, 1, 5, 2, 6]),
  (7, [2, 2, 2, 2, 2, 2], [0, 2, 4, 6, 1, 3, 5]),
  (7, [2, 2, 2, 2, 2, 3], [0, 2, 4, 6, 1, 5, 3]),
  (7, [2, 2, 2, 2, 3, 3], [0, 2, 4, 1, 6, 3, 5]),
  (7, [2, 2, 2, 3, 3, 3], [0, 2, 4, 1, 5, 3, 6]),
  (7, [2, 2, 3, 3, 3, 3], [0, 2, 5, 1, 4, 6, 3]),
  (7, [2, 3, 3, 3, 3, 3], [0, 3, 6, 2, 4, 1, 5]),
  (7, [3, 3, 3, 3, 3, 3], [0, 3, 6, 2, 5, 1, 4]),
  (8, [1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6, 7]),
  (8, [1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
  (8, [1, 1, 1, 1, 1, 1, 3], [0, 1, 2, 3, 4, 7, 6, 5]),
  (8, [1, 1, 1, 1, 1, 1, 4], [0, 1, 2, 3, 7, 6, 5, 4]),
  (8, [1, 1, 1, 1, 1, 2, 2], [0, 1, 2, 3, 4, 6, 5, 7]),
  (8, [1, 1, 1, 1, 1, 2, 3], [0, 1, 2, 3, 4, 7, 5, 6]),
  (8, [1, 1, 1, 1, 1, 2, 4], [0, 1, 2, 3, 7, 6, 4, 5]),
  (8, [1, 1, 1, 1, 1, 3, 3], [0, 1, 2, 3, 6, 5, 4, 7]),
  (8, [1, 1, 1, 1, 1, 3, 4], [0, 1, 2, 3, 7, 4, 5, 6]),
  (8, [1, 1, 1, 1, 1, 4, 4], [0, 1, 2, 6, 5, 4, 3, 7]),
  (8, [1, 1, 1, 1, 2, 2, 2], [0, 1, 2, 3, 5, 7, 6, 4]),
  (8, [1, 1, 1, 1, 2, 2, 3], [0, 1, 2, 3, 5, 6, 4, 7]),
  (8, [1, 1, 1, 1, 2, 2, 4], [0, 1, 2, 3, 7, 5, 4, 6]),
  (8, [1, 1, 1, 1, 2, 3, 3], [0, 1, 2, 3, 6, 5, 7, 4]),
  (8, [1, 1, 1, 1, 2, 3, 4], [0, 1, 2, 3, 7, 4, 6, 5]),
  (8, [1, 1, 1, 1, 2, 4, 4], [0, 1, 2, 6, 5, 7, 3, 4]),
  (8, [1, 1, 1, 1, 3, 3, 3], [0, 1, 2, 5, 4, 7, 6, 3]),
  (8, [1, 1, 1, 1, 3, 3, 4], [0, 1, 2, 7, 3, 6, 5, 4]),
  (8, [1, 1, 1, 1, 3, 4, 4], [0, 1, 2, 6, 5, 4, 7, 3]),
  (8, [1, 1, 1, 1, 4, 4, 4], [0, 1, 5, 4, 3, 7, 6, 2]),
  (8, [1, 1, 1, 2, 2, 2, 2], [0, 1, 2, 4, 6, 7, 5, 3]),
  (8, [1, 1, 1, 2, 2, 2, 3], [0, 1, 2, 3, 5, 7, 4, 6]),
  (8, [1, 1, 1, 2, 2, 2, 4], [0, 1, 2, 4, 6, 5, 3, 7]),
  (8, [1, 1, 1, 2, 2, 3, 3], [0, 1, 2, 3, 6, 4, 7, 5]),
  (8, [1, 1, 1, 2, 2, 3, 4], [0, 1, 2, 4, 5, 7, 3, 6]),
  (8, [1, 1, 1, 2, 2, 4, 4], [0, 1, 2, 6, 4, 3, 7, 5]),
  (8, [1, 1, 1, 2, 3, 3, 3], [0, 1, 2, 5, 3, 6, 7, 4]),
  (8, [1, 1, 1, 2, 3, 3, 4], [0, 1, 2, 4, 7, 3, 6, 5]),
  (8, [1, 1, 1, 2, 3, 4, 4], [0, 1, 2, 6, 3, 7, 5, 4]),
  (8, [1, 1, 1, 2, 4, 4, 4], [0, 1, 5, 4, 2, 6, 7, 3]),
  (8, [1, 1, 1, 3, 3, 3, 3], [0, 1, 4, 3, 6, 5, 2, 7]),
  (8, [1, 1, 1, 3, 3, 3, 4], [0, 1, 2, 5, 4, 7, 3, 6]),
  (8, [1, 1, 1, 3, 3, 4, 4], [0, 1, 2, 6, 3, 7, 4, 5]),
  (8, [1, 1, 1, 3, 4, 4, 4], [0, 1, 5, 2, 6, 7, 3, 4]),
  (8, [1, 1, 1, 4, 4, 4, 4], [0, 4, 3, 7, 6, 2, 1, 5]),
  (8, [1, 1, 2, 2, 2, 2, 2], [0, 1, 3, 5, 7, 6, 4, 2]),
  (8, [1, 1, 2, 2, 2, 2, 3], [0, 1, 2, 4, 6, 3, 5, 7]),
  (8, [1, 1, 2, 2, 2, 2, 4], [0, 1, 3, 5, 7, 6, 2, 4]),
  (8, [1, 1, 2, 2, 2, 3, 3], [0, 1, 2, 4, 7, 5, 3, 6]),
  (8, [1, 1, 2, 2, 2, 3, 4], [0, 1, 2, 4, 6, 3, 7, 5]),
  (8, [1, 1, 2, 2, 2, 4, 4], [0, 1, 3, 7, 5, 4, 2, 6]),
  (8, [1, 1, 2, 2, 3, 3, 3], [0, 1, 2, 5, 3, 6, 4, 7]),
  (8, [1, 1, 2, 2, 3, 3, 4], [0, 1, 2, 5, 3, 7, 4, 6]),
  (8, [1, 1, 2, 2, 3, 4, 4], [0, 1, 2, 6, 4, 7, 3, 5]),
  (8, [1, 1, 2, 2, 4, 4, 4], [0, 1, 5, 3, 7, 6, 2, 4]),
  (8, [1, 1, 2, 3, 3, 3, 3], [0, 1, 3, 6, 5, 2, 7, 4]),
  (8, [1, 1, 2, 3, 3, 3, 4], [0, 1, 3, 6, 2, 5, 4, 7]),
  (8, [1, 1, 2, 3, 3, 4, 4], [0, 1, 3, 7, 4, 5, 2, 6]),
  (8, [1, 1, 2, 3, 4, 4, 4], [0, 1, 5, 2, 6, 4, 3, 7]),
  (8, [1, 1, 2, 4, 4, 4, 4], [0, 4, 3, 7, 1, 5, 6, 2]),
  (8, [1, 1, 3, 3, 3, 3, 3], [0, 1, 4, 7, 2, 5, 6, 3]),
  (8, [1, 1, 3, 3, 3, 3, 4], [0, 1, 4, 5, 2, 7, 3, 6]),
  (8, [1, 1, 3, 3, 3, 4, 4], [0, 1, 4, 5, 2, 6, 3, 7]),
  (8, [1, 1, 3, 3, 4, 4, 4], [0, 1, 5, 4, 7, 3, 6, 2]),
  (8, [1, 1, 3, 4, 4, 4, 4], [0, 4, 1, 5, 6, 2, 3, 7]),
  (8, [1, 2, 2, 2, 2, 2, 2], [0, 2, 4, 6, 5, 3, 1, 7]),
  (8, [1, 2, 2, 2, 2, 2, 3], [0, 1, 3, 5, 7, 2, 4, 6]),
  (8, [1, 2, 2, 2, 2, 2, 4], [0, 2, 4, 6, 5, 3, 7, 1]),
  (8, [1, 2, 2, 2, 2, 3, 3], [0, 1, 3, 6, 4, 2, 5, 7]),
  (8, [1, 2, 2, 2, 2, 3, 4], [0, 1, 3, 5, 7, 2, 6, 4]),
  (8, [1, 2, 2, 2, 2, 4, 4], [0, 2, 4, 6, 5, 1, 3, 7]),
  (8, [1, 2, 2, 2, 3, 3, 3], [0, 1, 3, 5, 2, 7, 4, 6]),
  (8, [1, 2, 2, 2, 3, 3, 4], [0, 1, 3, 5, 2, 6, 4, 7]),
  (8, [1, 2, 2, 2, 3, 4, 4], [0, 1, 3, 7, 5, 2, 6, 4]),
  (8, [1, 2, 2, 2, 4, 4, 4], [0, 2, 6, 4, 3, 7, 1, 5]),
  (8, [1, 2, 2, 3, 3, 3, 3], [0, 1, 3, 6, 4, 7, 2, 5]),
  (8, [1, 2, 2, 3, 3, 3, 4], [0, 1, 3, 6, 2, 5, 7, 4]),
  (8, [1, 2, 2, 3, 3, 4, 4], [0, 1, 3, 7, 4, 6, 2, 5]),
  (8, [1, 2, 2, 3, 4, 4, 4], [0, 1, 5, 3, 7, 2, 6, 4]),
  (8, [1, 2, 2, 4, 4, 4, 4], [0, 4, 2, 6, 5, 1, 3, 7]),
  (8, [1, 2, 3, 3, 3, 3, 3], [0, 1, 4, 7, 2, 5, 3, 6]),
  (8, [1, 2, 3, 3, 3, 3, 4], [0, 1, 4, 6, 3, 7, 2, 5]),
  (8, [1, 2, 3, 3, 3, 4, 4], [0, 1, 4, 7, 3, 5, 2, 6]),
  (8, [1, 2, 3, 3, 4, 4, 4], [0, 1, 5, 2, 6, 4, 7, 3]),
  (8, [1, 2, 3, 4, 4, 4, 4], [0, 4, 1, 5, 3, 7, 6, 2]),
  (8, [1, 3, 3, 3, 3, 3, 3], [0, 3, 6, 1, 4, 5, 2, 7]),
  (8, [1, 3, 3, 3, 3, 3, 4], [0, 3, 4, 7, 2, 5, 1, 6]),
  (8, [1, 3, 3, 3, 3, 4, 4], [0, 1, 4, 7, 3, 6, 2, 5]),
  (8, [1, 3, 3, 3, 4, 4, 4], [0, 1, 5, 2, 6, 3, 7, 4]),
  (8, [1, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 2, 6, 7, 3]),
  (8, [2, 2, 2, 2, 2, 2, 3], [0, 2, 4, 6, 1, 3, 5, 7]),
  (8, [2, 2, 2, 2, 2, 3, 3], [0, 2, 4, 1, 7, 5, 3, 6]),
  (8, [2, 2, 2, 2, 2, 3, 4], [0, 2, 4, 6, 1, 3, 7, 5]),
  (8, [2, 2, 2, 2, 3, 3, 3], [0, 2, 4, 1, 6, 3, 5, 7]),
  (8, [2, 2, 2, 2, 3, 3, 4], [0, 2, 4, 7, 1, 5, 3, 6]),
  (8, [2, 2, 2, 2, 3, 4, 4], [0, 2, 4, 6, 1, 5, 3, 7]),
  (8, [2, 2, 2, 3, 3, 3, 3], [0, 2, 5, 3, 6, 1, 7, 4]),
  (8, [2, 2, 2, 3, 3, 3, 4], [0, 2, 4, 1, 6, 3, 7, 5]),
  (8, [2, 2, 2, 3, 3, 4, 4], [0, 2, 4, 1, 5, 7, 3, 6]),
  (8, [2, 2, 2, 3, 4, 4, 4], [0, 2, 6, 4, 1, 5, 3, 7]),
  (8, [2, 2, 3, 3, 3, 3, 3], [0, 2, 5, 3, 6, 1, 4, 7]),
  (8, [2, 2, 3, 3, 3, 3, 4], [0, 2, 5, 3, 7, 4, 1, 6]),
  (8, [2, 2, 3, 3, 3, 4, 4], [0, 2, 4, 7, 3, 6, 1, 5]),
  (8, [2, 2, 3, 3, 4, 4, 4], [0, 2, 6, 1, 5, 3, 7, 4]),
  (8, [2, 2, 3, 4, 4, 4, 4], [0, 4, 2, 6, 1, 5, 3, 7]),
  (8, [2, 3, 3, 3, 3, 3, 3], [0, 3, 5, 2, 7, 4, 1, 6]),
  (8, [2, 3, 3, 3, 3, 3, 4], [0, 3, 5, 2, 6, 1, 4, 7]),
  (8, [2, 3, 3, 3, 3, 4, 4], [0, 2, 5, 1, 4, 7, 3, 6]),
  (8, [2, 3, 3, 3, 4, 4, 4], [0, 2, 6, 3, 7, 4, 1, 5]),
  (8, [2, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 3, 7, 2, 6]),
  (8, [3, 3, 3, 3, 3, 3, 3], [0, 3, 6, 1, 4, 7, 2, 5]),
  (8, [3, 3, 3, 3, 3, 3, 4], [0, 3, 6, 1, 5, 2, 7, 4]),
  (8, [3, 3, 3, 3, 3, 4, 4], [0, 3, 6, 2, 5, 1, 4, 7]),
  (8, [3, 3, 3, 3, 4, 4, 4], [0, 3, 7, 4, 1, 5, 2, 6]),
  (8, [3, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 2, 6, 3, 7])
]

private lemma witnesses_ok :
    witnesses.all (fun t =>
      (t.2.2.insertionSort (· ≤ ·) == List.range t.1) &&
      ((steps t.1 t.2.2).insertionSort (· ≤ ·) == t.2.1)) = true := by decide +kernel

private lemma cover_ok :
    (List.range' 1 8).all (fun n =>
      (allNondec 1 (n / 2) (n - 1)).all fun sL =>
        !(divCondB n sL) || witnesses.any (fun t => t.1 == n && t.2.1 == sL)) = true := by decide +kernel

private lemma div_imp_realizable {n : ℕ} (hn1 : 0 < n) (hn8 : n ≤ 8)
    {L : Multiset ℕ} (hcard : L.card = n - 1) (hb : ∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2)
    (hdiv : divisorCondition n L) : realizable n L := by
  let sL := L.sort (· ≤ ·)
  have hsL_pw : sL.Pairwise (· ≤ ·) := Multiset.pairwise_sort L (· ≤ ·)
  have hsL_coe : (↑sL : Multiset ℕ) = L := Multiset.sort_eq L (· ≤ ·)
  have hsL_len : sL.length = n - 1 := by
    rw [← Multiset.coe_card, hsL_coe, hcard]
  have hsL_b : ∀ x ∈ sL, 1 ≤ x ∧ x ≤ n / 2 := by
    intro x hx; apply hb; rw [← hsL_coe]; exact Multiset.mem_coe.mpr hx
  have hsL_mem : sL ∈ allNondec 1 (n / 2) (n - 1) := by
    rw [← hsL_len]; exact mem_allNondec sL 1 (n / 2) hsL_pw hsL_b
  have hdivB : divCondB n sL = true := by
    rw [divCondB, List.all_eq_true]
    intro d hd
    rcases List.mem_range'.mp hd with ⟨di, hdi, rfl⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hdn : (1 + 1 * di) ∣ n
    · right
      have hdL := hdiv (1 + 1 * di) (by omega) hdn
      rw [← hsL_coe, Multiset.filter_coe, Multiset.coe_card] at hdL
      simpa using hdL
    · exact Or.inl hdn
  have hc1 := List.all_eq_true.mp cover_ok n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  have hc2 := List.all_eq_true.mp hc1 sL hsL_mem
  simp only [hdivB, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hc2
  obtain ⟨⟨n', sL', w⟩, hmem, hn', hsL'⟩ := hc2
  dsimp only at hn' hsL'
  subst hn' hsL'
  have hw := List.all_eq_true.mp witnesses_ok (n', sL, w) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hw
  refine ⟨w, ?_, ?_⟩
  · exact (List.perm_insertionSort (· ≤ ·) w).symm.trans (hw.1 ▸ List.Perm.refl _)
  · have hperm : (steps n' w).Perm sL := (List.perm_insertionSort (· ≤ ·) (steps n' w)).symm.trans (hw.2 ▸ List.Perm.refl _)
    rw [← hsL_coe]
    exact Quot.sound hperm

theorem OMA.solution : OMA.R_oeis_a352568_R1.H1 := by
  intro n hn1 hn8 L hcard hb
  exact ⟨realizable_imp_div hn1, div_imp_realizable hn1 hn8 hcard hb⟩
