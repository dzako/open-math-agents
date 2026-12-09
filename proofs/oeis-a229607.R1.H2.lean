import OMAReductions.R_oeis_a229607_R1
namespace A229607Bounds
open OMA.S_oeis_a229607

private def gap (b : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ d < b + 1 ∧ (b + 1) % d = 0) && gap (b + 1) ds

private theorem gap_ok (ds : List ℕ) (b : ℕ) (h : gap b ds = true) :
    ∀ n : ℕ, b < n → n ≤ b + ds.length → ¬ n.Prime := by
  induction ds generalizing b with
  | nil => simp; omega
  | cons d ds ih =>
    simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hnb hn hnP
    by_cases he : n = b+1
    · subst n
      rcases hnP.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.1.2.2) with hh | hh <;> omega
    · exact ih (b+1) h.2 n (by omega) (by simp only [List.length_cons] at hn; omega) hnP

private theorem upper_step (a b : ℕ) (ds : List ℕ) (hlen : 2*a-1 ≤ b+ds.length)
    (hg : gap b ds = true) : step a ≤ b := by
  change Nat.findGreatest Nat.Prime (2*a-1) ≤ b
  by_contra! h
  have hw := Nat.findGreatest_le (P := Nat.Prime) (2*a-1)
  exact gap_ok ds b hg _ h (hw.trans hlen) (Nat.findGreatest_of_ne_zero rfl (by omega))

private theorem lower_step (a b : ℕ) (hle : b ≤ 2*a-1) (hp : b.Prime) : b ≤ step a :=
  Nat.le_findGreatest hle hp

private theorem step_mono : Monotone step := by
  intro a b hab
  exact Nat.findGreatest_mono_right Nat.Prime (by omega)

private theorem prime_iter (p : ℕ) (hp : p.Prime) : ∀ k, (step^[k] p).Prime
  | 0 => hp
  | k+1 => by
    rw [Function.iterate_succ_apply']
    have ht := prime_iter p hp k
    exact Nat.findGreatest_spec (P := Nat.Prime) (m := step^[k] p) (by have := ht.two_le; omega) ht

private theorem iter_time (p : ℕ) (hp : p.Prime) : Monotone (fun k : ℕ => step^[k] p) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  have ht := prime_iter p hp k
  exact lower_step _ _ (by have := ht.two_le; omega) ht

private theorem start_eq (ss : List ℕ) (p : ℕ)
    (hp : p.Prime) (hfresh : ∀ s ∈ ss, ∀ k, p ≠ step^[k] s)
    (hused : ∀ n < p, n.Prime → ∃ s ∈ ss, ∃ k, n = step^[k] s) :
    sInf {n : ℕ | n.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, n ≠ step^[k] s} = p := by
  let S := {n : ℕ | n.Prime ∧ ∀ s ∈ ss, ∀ k : ℕ, n ≠ step^[k] s}
  have hmem : p ∈ S := ⟨hp, hfresh⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨p,hmem⟩ ?_)
  rintro n ⟨hnp, hnot⟩
  by_contra! hlt
  obtain ⟨s,hs,k,hk⟩ := hused n hlt hnp
  exact hnot s hs k hk

private theorem no_late (s p k j : ℕ) (hs : s.Prime) (h : p < step^[k] s)
    (hkj : k ≤ j) : p ≠ step^[j] s := (h.trans_le (iter_time s hs hkj)).ne


private theorem up2 : step 2 ≤ 3 := upper_step 2 3 [] (by decide) (by decide)
private theorem eq2 : step 2 = 3 := le_antisymm up2 (lower_step 2 3 (by decide) (by norm_num))
private theorem up3 : step 3 ≤ 5 := upper_step 3 5 [] (by decide) (by decide)
private theorem eq3 : step 3 = 5 := le_antisymm up3 (lower_step 3 5 (by decide) (by norm_num))
private theorem up5 : step 5 ≤ 7 := upper_step 5 7 [2, 3] (by decide) (by decide)
private theorem eq5 : step 5 = 7 := le_antisymm up5 (lower_step 5 7 (by decide) (by norm_num))
private theorem up7 : step 7 ≤ 13 := upper_step 7 13 [] (by decide) (by decide)
private theorem eq7 : step 7 = 13 := le_antisymm up7 (lower_step 7 13 (by decide) (by norm_num))
private theorem up13 : step 13 ≤ 23 := upper_step 13 23 [2, 5] (by decide) (by decide)
private theorem eq13 : step 13 = 23 := le_antisymm up13 (lower_step 13 23 (by decide) (by norm_num))
private theorem up23 : step 23 ≤ 43 := upper_step 23 43 [2, 3] (by decide) (by decide)
private theorem eq23 : step 23 = 43 := le_antisymm up23 (lower_step 23 43 (by decide) (by norm_num))
private theorem up43 : step 43 ≤ 83 := upper_step 43 83 [2, 5] (by decide) (by decide)
private theorem up83 : step 83 ≤ 163 := upper_step 83 163 [2, 3] (by decide) (by decide)
private theorem up163 : step 163 ≤ 317 := upper_step 163 317 [2, 11, 2, 3, 2, 17, 2, 5] (by decide) (by decide)
private theorem up317 : step 317 ≤ 631 := upper_step 317 631 [2, 3] (by decide) (by decide)
private theorem up631 : step 631 ≤ 1259 := upper_step 631 1259 [2, 13] (by decide) (by decide)
private theorem up1259 : step 1259 ≤ 2503 := upper_step 1259 2503 [2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3] (by decide) (by decide)
private theorem up2503 : step 2503 ≤ 5003 := upper_step 2503 5003 [2, 5] (by decide) (by decide)
private theorem up5003 : step 5003 ≤ 9973 := upper_step 5003 9973 [2, 3, 2, 11, 2, 17, 2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3] (by decide) (by decide)
private theorem up9973 : step 9973 ≤ 19937 := upper_step 9973 19937 [2, 127, 2, 3, 2, 7, 2, 5] (by decide) (by decide)
private theorem up19937 : step 19937 ≤ 39869 := upper_step 19937 39869 [2, 13, 2, 3] (by decide) (by decide)
private theorem up39869 : step 39869 ≤ 79699 := upper_step 39869 79699 [2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 79, 2, 3, 2, 5, 2, 11, 2, 3, 2, 29, 2, 7, 2, 3, 2, 61, 2, 13, 2, 3, 2, 71, 2, 5, 2, 3] (by decide) (by decide)
private theorem up79699 : step 79699 ≤ 159389 := upper_step 79699 159389 [2, 19, 2, 3, 2, 5, 2, 7] (by decide) (by decide)
private theorem up159389 : step 159389 ≤ 318751 := upper_step 159389 318751 [2, 3, 2, 5, 2, 23, 2, 3, 2, 151, 2, 19, 2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3] (by decide) (by decide)
private theorem up318751 : step 318751 ≤ 637499 := upper_step 318751 637499 [2, 769] (by decide) (by decide)
private theorem up637499 : step 637499 ≤ 1274989 := upper_step 637499 1274989 [2, 3, 2, 43, 2, 5, 2, 3] (by decide) (by decide)
private theorem up1274989 : step 1274989 ≤ 2549951 := upper_step 1274989 2549951 [2, 7, 2, 3, 2, 1307, 2, 401, 2, 3, 2, 13, 2, 5, 2, 3, 2, 1093, 2, 19, 2, 3, 2, 5, 2, 359] (by decide) (by decide)
private theorem up2549951 : step 2549951 ≤ 5099893 := upper_step 2549951 5099893 [2, 3, 2, 11, 2, 7, 2, 3] (by decide) (by decide)
private theorem up5099893 : step 5099893 ≤ 10199767 := upper_step 5099893 10199767 [2, 3, 2, 2887, 2, 571, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 5] (by decide) (by decide)
private theorem up11 : step 11 ≤ 19 := upper_step 11 19 [2, 3] (by decide) (by decide)
private theorem eq11 : step 11 = 19 := le_antisymm up11 (lower_step 11 19 (by decide) (by norm_num))
private theorem up19 : step 19 ≤ 37 := upper_step 19 37 [] (by decide) (by decide)
private theorem eq19 : step 19 = 37 := le_antisymm up19 (lower_step 19 37 (by decide) (by norm_num))
private theorem up37 : step 37 ≤ 73 := upper_step 37 73 [] (by decide) (by decide)
private theorem up73 : step 73 ≤ 139 := upper_step 73 139 [2, 3, 2, 11, 2, 5] (by decide) (by decide)
private theorem up139 : step 139 ≤ 277 := upper_step 139 277 [] (by decide) (by decide)
private theorem up277 : step 277 ≤ 547 := upper_step 277 547 [2, 3, 2, 19, 2, 7] (by decide) (by decide)
private theorem up547 : step 547 ≤ 1093 := upper_step 547 1093 [] (by decide) (by decide)
private theorem up1093 : step 1093 ≤ 2179 := upper_step 1093 2179 [2, 3, 2, 37, 2, 5] (by decide) (by decide)
private theorem up2179 : step 2179 ≤ 4357 := upper_step 2179 4357 [] (by decide) (by decide)
private theorem up4357 : step 4357 ≤ 8713 := upper_step 4357 8713 [] (by decide) (by decide)
private theorem up8713 : step 8713 ≤ 17419 := upper_step 8713 17419 [2, 3, 2, 7, 2, 5] (by decide) (by decide)
private theorem up17419 : step 17419 ≤ 34819 := upper_step 17419 34819 [2, 3, 2, 97, 2, 5, 2, 3, 2, 29, 2, 61, 2, 3, 2, 5, 2, 11] (by decide) (by decide)
private theorem up34819 : step 34819 ≤ 69623 := upper_step 34819 69623 [2, 5, 2, 3, 2, 7, 2, 179, 2, 3, 2, 5, 2, 83] (by decide) (by decide)
private theorem up69623 : step 69623 ≤ 139241 := upper_step 69623 139241 [2, 13, 2, 3] (by decide) (by decide)
private theorem up139241 : step 139241 ≤ 278479 := upper_step 139241 278479 [2, 3] (by decide) (by decide)
private theorem up278479 : step 278479 ≤ 556957 := upper_step 278479 556957 [] (by decide) (by decide)
private theorem up556957 : step 556957 ≤ 1113899 := upper_step 556957 1113899 [2, 53, 2, 3, 2, 5, 2, 73, 2, 3, 2, 1021, 2, 19] (by decide) (by decide)
private theorem up1113899 : step 1113899 ≤ 2227789 := upper_step 1113899 2227789 [2, 3, 2, 769, 2, 5, 2, 3] (by decide) (by decide)
private theorem up2227789 : step 2227789 ≤ 4455569 := upper_step 2227789 4455569 [2, 499, 2, 3, 2, 5, 2, 7] (by decide) (by decide)
private theorem up4455569 : step 4455569 ≤ 8911103 := upper_step 4455569 8911103 [2, 5, 2, 3, 2, 569, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 79, 2, 13, 2, 3, 2, 367, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3] (by decide) (by decide)
private theorem up8911103 : step 8911103 ≤ 17822183 := upper_step 8911103 17822183 [2, 5, 2, 3, 2, 7, 2, 241, 2, 3, 2, 5, 2, 37, 2, 3, 2, 67, 2, 7, 2, 3] (by decide) (by decide)
private theorem up17822183 : step 17822183 ≤ 35644363 := upper_step 17822183 35644363 [2, 3] (by decide) (by decide)
private theorem up35644363 : step 35644363 ≤ 71288717 := upper_step 35644363 71288717 [2, 179, 2, 3, 2, 11, 2, 5] (by decide) (by decide)
private theorem up71288717 : step 71288717 ≤ 142577423 := upper_step 71288717 142577423 [2, 5, 2, 3, 2, 7537, 2, 173, 2, 3] (by decide) (by decide)
private theorem up142577423 : step 142577423 ≤ 285154817 := upper_step 142577423 285154817 [2, 37, 2, 3, 2, 5987, 2, 5, 2, 3, 2, 1409, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 23549, 2, 89, 2, 3] (by decide) (by decide)
private theorem up17 : step 17 ≤ 31 := upper_step 17 31 [2, 3] (by decide) (by decide)
private theorem eq17 : step 17 = 31 := le_antisymm up17 (lower_step 17 31 (by decide) (by norm_num))
private theorem up31 : step 31 ≤ 61 := upper_step 31 61 [] (by decide) (by decide)
private theorem up61 : step 61 ≤ 113 := upper_step 61 113 [2, 5, 2, 3, 2, 7, 2, 11] (by decide) (by decide)
private theorem up113 : step 113 ≤ 223 := upper_step 113 223 [2, 3] (by decide) (by decide)
private theorem up223 : step 223 ≤ 443 := upper_step 223 443 [2, 5] (by decide) (by decide)
private theorem up443 : step 443 ≤ 883 := upper_step 443 883 [2, 3] (by decide) (by decide)
private theorem up883 : step 883 ≤ 1759 := upper_step 883 1759 [2, 3, 2, 41, 2, 5] (by decide) (by decide)
private theorem up1759 : step 1759 ≤ 3517 := upper_step 1759 3517 [] (by decide) (by decide)
private theorem up3517 : step 3517 ≤ 7027 := upper_step 3517 7027 [2, 3, 2, 79, 2, 13] (by decide) (by decide)
private theorem up7027 : step 7027 ≤ 14051 := upper_step 7027 14051 [2, 13] (by decide) (by decide)
private theorem up14051 : step 14051 ≤ 28099 := upper_step 14051 28099 [2, 3] (by decide) (by decide)
private theorem up28099 : step 28099 ≤ 56197 := upper_step 28099 56197 [] (by decide) (by decide)
private theorem up56197 : step 56197 ≤ 112363 := upper_step 56197 112363 [2, 3, 2, 313, 2, 37, 2, 3, 2, 103, 2, 5, 2, 3, 2, 109, 2, 41, 2, 3, 2, 5, 2, 11, 2, 3, 2, 167, 2, 71] (by decide) (by decide)
private theorem up112363 : step 112363 ≤ 224717 := upper_step 112363 224717 [2, 11, 2, 3, 2, 17, 2, 5] (by decide) (by decide)
private theorem up224717 : step 224717 ≤ 449419 := upper_step 224717 449419 [2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 79, 2, 3] (by decide) (by decide)
private theorem up449419 : step 449419 ≤ 898823 := upper_step 449419 898823 [2, 5, 2, 3, 2, 43, 2, 251, 2, 3, 2, 5, 2, 907] (by decide) (by decide)
private theorem up898823 : step 898823 ≤ 1797641 := upper_step 898823 1797641 [2, 173, 2, 3] (by decide) (by decide)
private theorem up1797641 : step 1797641 ≤ 3595271 := upper_step 1797641 3595271 [2, 11, 2, 3, 2, 7, 2, 17, 2, 3] (by decide) (by decide)
private theorem up3595271 : step 3595271 ≤ 7190537 := upper_step 3595271 7190537 [2, 41, 2, 3] (by decide) (by decide)
private theorem up7190537 : step 7190537 ≤ 14381041 := upper_step 7190537 14381041 [2, 3, 2, 5, 2, 223, 2, 3, 2, 1171, 2, 1627, 2, 3, 2, 1319, 2, 7, 2, 3, 2, 401, 2, 5, 2, 3, 2, 769, 2, 29, 2, 3] (by decide) (by decide)
private theorem up14381041 : step 14381041 ≤ 28762081 := upper_step 14381041 28762081 [] (by decide) (by decide)
private theorem up28762081 : step 28762081 ≤ 57524111 := upper_step 28762081 57524111 [2, 229, 2, 3, 2, 7, 2, 113, 2, 3, 2, 67, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 4049, 2, 3, 2, 1933, 2, 263, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 103] (by decide) (by decide)
private theorem up57524111 : step 57524111 ≤ 115048217 := upper_step 57524111 115048217 [2, 11, 2, 3] (by decide) (by decide)
private theorem up115048217 : step 115048217 ≤ 230096423 := upper_step 115048217 230096423 [2, 5, 2, 3, 2, 1109, 2, 181, 2, 3] (by decide) (by decide)
private theorem up29 : step 29 ≤ 53 := upper_step 29 53 [2, 5, 2, 3] (by decide) (by decide)
private theorem eq29 : step 29 = 53 := le_antisymm up29 (lower_step 29 53 (by decide) (by norm_num))
private theorem up53 : step 53 ≤ 103 := upper_step 53 103 [2, 3] (by decide) (by decide)
private theorem up103 : step 103 ≤ 199 := upper_step 103 199 [2, 3, 2, 7, 2, 5] (by decide) (by decide)
private theorem up199 : step 199 ≤ 397 := upper_step 199 397 [] (by decide) (by decide)
private theorem up397 : step 397 ≤ 787 := upper_step 397 787 [2, 3, 2, 7, 2, 13] (by decide) (by decide)
private theorem up787 : step 787 ≤ 1571 := upper_step 787 1571 [2, 11] (by decide) (by decide)
private theorem up1571 : step 1571 ≤ 3137 := upper_step 1571 3137 [2, 43, 2, 3] (by decide) (by decide)
private theorem up3137 : step 3137 ≤ 6271 := upper_step 3137 6271 [2, 3] (by decide) (by decide)
private theorem up6271 : step 6271 ≤ 12541 := upper_step 6271 12541 [] (by decide) (by decide)
private theorem up12541 : step 12541 ≤ 25073 := upper_step 12541 25073 [2, 5, 2, 3, 2, 31, 2, 7] (by decide) (by decide)
private theorem up25073 : step 25073 ≤ 50131 := upper_step 25073 50131 [2, 3, 2, 5, 2, 181, 2, 3, 2, 7, 2, 41, 2, 3] (by decide) (by decide)
private theorem up50131 : step 50131 ≤ 100237 := upper_step 50131 100237 [2, 3, 2, 59, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 29, 2, 5, 2, 3, 2, 107, 2, 7] (by decide) (by decide)
private theorem up100237 : step 100237 ≤ 200467 := upper_step 100237 200467 [2, 3, 2, 307, 2, 7] (by decide) (by decide)
private theorem up200467 : step 200467 ≤ 400931 := upper_step 200467 400931 [2, 13] (by decide) (by decide)
private theorem up400931 : step 400931 ≤ 801859 := upper_step 400931 801859 [2, 3] (by decide) (by decide)
private theorem up801859 : step 801859 ≤ 1603711 := upper_step 801859 1603711 [2, 3, 2, 5, 2, 109] (by decide) (by decide)
private theorem up1603711 : step 1603711 ≤ 3207397 := upper_step 1603711 3207397 [2, 3, 2, 53, 2, 1061, 2, 3, 2, 7, 2, 19, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7] (by decide) (by decide)
private theorem up3207397 : step 3207397 ≤ 6414787 := upper_step 3207397 6414787 [2, 3, 2, 1999, 2, 7] (by decide) (by decide)
private theorem up6414787 : step 6414787 ≤ 12829573 := upper_step 6414787 12829573 [] (by decide) (by decide)
private theorem up12829573 : step 12829573 ≤ 25659107 := upper_step 12829573 25659107 [2, 7, 2, 3, 2, 29, 2, 5, 2, 3, 2, 97, 2, 79, 2, 3, 2, 5, 2, 13, 2, 3, 2, 191, 2, 47, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1571, 2, 5] (by decide) (by decide)
private theorem up25659107 : step 25659107 ≤ 51318209 := upper_step 25659107 51318209 [2, 7, 2, 3] (by decide) (by decide)
private theorem up51318209 : step 51318209 ≤ 102636403 := upper_step 51318209 102636403 [2, 3, 2, 41, 2, 37, 2, 3, 2, 11, 2, 5, 2, 3] (by decide) (by decide)
private theorem up102636403 : step 102636403 ≤ 205272803 := upper_step 102636403 205272803 [2, 5] (by decide) (by decide)
private theorem up205272803 : step 205272803 ≤ 410545549 := upper_step 205272803 410545549 [2, 3, 2, 11, 2, 5, 2, 3, 2, 19, 2, 23, 2, 3, 2, 5, 2, 4273, 2, 3, 2, 137, 2, 13831, 2, 3, 2, 13, 2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2, 331, 2, 1489, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1013, 2, 13, 2, 3] (by decide) (by decide)
private theorem pick0 : sInf {n : ℕ | n.Prime ∧ ∀ t ∈ [], ∀ k : ℕ, n ≠ step^[k] t} = 2 := by
  apply start_eq [] 2 (by norm_num)
  · simp
  · intro n hn hp
    have := hp.two_le
    omega
private theorem starts1 : starts 1 = [2] := by
  rw [show 1 = 0+1 by rfl, starts, starts, pick0]
  rfl
private theorem seed0 : start 0 = 2 := by
  unfold start; rw [starts1]; rfl
private theorem b0_0 : T 0 0 ≤ 2 := by
  change start 0 ≤ 2
  rw [seed0]
private theorem b0_1 : T 0 1 ≤ 3 := by
  change step^[0+1] (start 0) ≤ 3
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_0).trans up2
private theorem b0_2 : T 0 2 ≤ 5 := by
  change step^[1+1] (start 0) ≤ 5
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_1).trans up3
private theorem b0_3 : T 0 3 ≤ 7 := by
  change step^[2+1] (start 0) ≤ 7
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_2).trans up5
private theorem b0_4 : T 0 4 ≤ 13 := by
  change step^[3+1] (start 0) ≤ 13
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_3).trans up7
private theorem b0_5 : T 0 5 ≤ 23 := by
  change step^[4+1] (start 0) ≤ 23
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_4).trans up13
private theorem b0_6 : T 0 6 ≤ 43 := by
  change step^[5+1] (start 0) ≤ 43
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_5).trans up23
private theorem b0_7 : T 0 7 ≤ 83 := by
  change step^[6+1] (start 0) ≤ 83
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_6).trans up43
private theorem b0_8 : T 0 8 ≤ 163 := by
  change step^[7+1] (start 0) ≤ 163
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_7).trans up83
private theorem b0_9 : T 0 9 ≤ 317 := by
  change step^[8+1] (start 0) ≤ 317
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_8).trans up163
private theorem b0_10 : T 0 10 ≤ 631 := by
  change step^[9+1] (start 0) ≤ 631
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_9).trans up317
private theorem b0_11 : T 0 11 ≤ 1259 := by
  change step^[10+1] (start 0) ≤ 1259
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_10).trans up631
private theorem b0_12 : T 0 12 ≤ 2503 := by
  change step^[11+1] (start 0) ≤ 2503
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_11).trans up1259
private theorem b0_13 : T 0 13 ≤ 5003 := by
  change step^[12+1] (start 0) ≤ 5003
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_12).trans up2503
private theorem b0_14 : T 0 14 ≤ 9973 := by
  change step^[13+1] (start 0) ≤ 9973
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_13).trans up5003
private theorem b0_15 : T 0 15 ≤ 19937 := by
  change step^[14+1] (start 0) ≤ 19937
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_14).trans up9973
private theorem b0_16 : T 0 16 ≤ 39869 := by
  change step^[15+1] (start 0) ≤ 39869
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_15).trans up19937
private theorem b0_17 : T 0 17 ≤ 79699 := by
  change step^[16+1] (start 0) ≤ 79699
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_16).trans up39869
private theorem b0_18 : T 0 18 ≤ 159389 := by
  change step^[17+1] (start 0) ≤ 159389
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_17).trans up79699
private theorem b0_19 : T 0 19 ≤ 318751 := by
  change step^[18+1] (start 0) ≤ 318751
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_18).trans up159389
private theorem b0_20 : T 0 20 ≤ 637499 := by
  change step^[19+1] (start 0) ≤ 637499
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_19).trans up318751
private theorem b0_21 : T 0 21 ≤ 1274989 := by
  change step^[20+1] (start 0) ≤ 1274989
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_20).trans up637499
private theorem b0_22 : T 0 22 ≤ 2549951 := by
  change step^[21+1] (start 0) ≤ 2549951
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_21).trans up1274989
private theorem b0_23 : T 0 23 ≤ 5099893 := by
  change step^[22+1] (start 0) ≤ 5099893
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_22).trans up2549951
private theorem b0_24 : T 0 24 ≤ 10199767 := by
  change step^[23+1] (start 0) ≤ 10199767
  rw [Function.iterate_succ_apply']
  exact (step_mono b0_23).trans up5099893
private theorem row0 : (T 0 36 : ℝ) / 2^37 < (303977 : ℝ) / 1000000 := by
  have h := OMA.R_oeis_a229607_R1.ratio_antitone 0 (show 24 ≤ 36 by decide)
  have hb : (T 0 24 : ℝ) ≤ 10199767 := by exact_mod_cast b0_24
  have aux : (T 0 24 : ℝ) / 2^(24+1) < (303977 : ℝ) / 1000000 :=
    ((div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^(24+1))).trans_lt (by norm_num))
  exact h.trans_lt aux
private theorem pre1_0_0 : step^[0] 2 = 2 := by
  rfl
private theorem pre1_0_1 : step^[1] 2 = 3 := by
  rw [Function.iterate_succ_apply', pre1_0_0, eq2]
private theorem pre1_0_2 : step^[2] 2 = 5 := by
  rw [Function.iterate_succ_apply', pre1_0_1, eq3]
private theorem pre1_0_3 : step^[3] 2 = 7 := by
  rw [Function.iterate_succ_apply', pre1_0_2, eq5]
private theorem pre1_0_4 : step^[4] 2 = 13 := by
  rw [Function.iterate_succ_apply', pre1_0_3, eq7]
private theorem fresh1_0 : ∀ k : ℕ, 11 ≠ step^[k] 2 := by
  intro k
  by_cases hk : 4 ≤ k
  · exact no_late 2 11 4 k (by norm_num) (by rw [pre1_0_4]; decide) hk
  · interval_cases k
    · rw [pre1_0_0]; decide
    · rw [pre1_0_1]; decide
    · rw [pre1_0_2]; decide
    · rw [pre1_0_3]; decide
private theorem pick1 : sInf {n : ℕ | n.Prime ∧ ∀ t ∈ [2], ∀ k : ℕ, n ≠ step^[k] t} = 11 := by
  apply start_eq [2] 11 (by norm_num)
  · intro t ht k
    simp at ht
    subst t; exact fresh1_0 k
  · intro n hn hp
    have := hp.two_le
    interval_cases n <;> norm_num at hp
    · exact ⟨2, by decide, 0, pre1_0_0.symm⟩
    · exact ⟨2, by decide, 1, pre1_0_1.symm⟩
    · exact ⟨2, by decide, 2, pre1_0_2.symm⟩
    · exact ⟨2, by decide, 3, pre1_0_3.symm⟩
private theorem starts2 : starts 2 = [2, 11] := by
  rw [show 2 = 1+1 by rfl, starts, starts1, pick1]
  rfl
private theorem seed1 : start 1 = 11 := by
  unfold start; rw [starts2]; rfl
private theorem b1_0 : T 1 0 ≤ 11 := by
  change start 1 ≤ 11
  rw [seed1]
private theorem b1_1 : T 1 1 ≤ 19 := by
  change step^[0+1] (start 1) ≤ 19
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_0).trans up11
private theorem b1_2 : T 1 2 ≤ 37 := by
  change step^[1+1] (start 1) ≤ 37
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_1).trans up19
private theorem b1_3 : T 1 3 ≤ 73 := by
  change step^[2+1] (start 1) ≤ 73
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_2).trans up37
private theorem b1_4 : T 1 4 ≤ 139 := by
  change step^[3+1] (start 1) ≤ 139
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_3).trans up73
private theorem b1_5 : T 1 5 ≤ 277 := by
  change step^[4+1] (start 1) ≤ 277
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_4).trans up139
private theorem b1_6 : T 1 6 ≤ 547 := by
  change step^[5+1] (start 1) ≤ 547
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_5).trans up277
private theorem b1_7 : T 1 7 ≤ 1093 := by
  change step^[6+1] (start 1) ≤ 1093
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_6).trans up547
private theorem b1_8 : T 1 8 ≤ 2179 := by
  change step^[7+1] (start 1) ≤ 2179
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_7).trans up1093
private theorem b1_9 : T 1 9 ≤ 4357 := by
  change step^[8+1] (start 1) ≤ 4357
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_8).trans up2179
private theorem b1_10 : T 1 10 ≤ 8713 := by
  change step^[9+1] (start 1) ≤ 8713
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_9).trans up4357
private theorem b1_11 : T 1 11 ≤ 17419 := by
  change step^[10+1] (start 1) ≤ 17419
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_10).trans up8713
private theorem b1_12 : T 1 12 ≤ 34819 := by
  change step^[11+1] (start 1) ≤ 34819
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_11).trans up17419
private theorem b1_13 : T 1 13 ≤ 69623 := by
  change step^[12+1] (start 1) ≤ 69623
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_12).trans up34819
private theorem b1_14 : T 1 14 ≤ 139241 := by
  change step^[13+1] (start 1) ≤ 139241
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_13).trans up69623
private theorem b1_15 : T 1 15 ≤ 278479 := by
  change step^[14+1] (start 1) ≤ 278479
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_14).trans up139241
private theorem b1_16 : T 1 16 ≤ 556957 := by
  change step^[15+1] (start 1) ≤ 556957
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_15).trans up278479
private theorem b1_17 : T 1 17 ≤ 1113899 := by
  change step^[16+1] (start 1) ≤ 1113899
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_16).trans up556957
private theorem b1_18 : T 1 18 ≤ 2227789 := by
  change step^[17+1] (start 1) ≤ 2227789
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_17).trans up1113899
private theorem b1_19 : T 1 19 ≤ 4455569 := by
  change step^[18+1] (start 1) ≤ 4455569
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_18).trans up2227789
private theorem b1_20 : T 1 20 ≤ 8911103 := by
  change step^[19+1] (start 1) ≤ 8911103
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_19).trans up4455569
private theorem b1_21 : T 1 21 ≤ 17822183 := by
  change step^[20+1] (start 1) ≤ 17822183
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_20).trans up8911103
private theorem b1_22 : T 1 22 ≤ 35644363 := by
  change step^[21+1] (start 1) ≤ 35644363
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_21).trans up17822183
private theorem b1_23 : T 1 23 ≤ 71288717 := by
  change step^[22+1] (start 1) ≤ 71288717
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_22).trans up35644363
private theorem b1_24 : T 1 24 ≤ 142577423 := by
  change step^[23+1] (start 1) ≤ 142577423
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_23).trans up71288717
private theorem b1_25 : T 1 25 ≤ 285154817 := by
  change step^[24+1] (start 1) ≤ 285154817
  rw [Function.iterate_succ_apply']
  exact (step_mono b1_24).trans up142577423
private theorem row1 : (T 1 36 : ℝ) / 2^37 < (2124569 : ℝ) / 500000 := by
  have h := OMA.R_oeis_a229607_R1.ratio_antitone 1 (show 25 ≤ 36 by decide)
  have hb : (T 1 25 : ℝ) ≤ 285154817 := by exact_mod_cast b1_25
  have aux : (T 1 25 : ℝ) / 2^(25+1) < (2124569 : ℝ) / 500000 :=
    ((div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^(25+1))).trans_lt (by norm_num))
  exact h.trans_lt aux
private theorem pre2_0_0 : step^[0] 2 = 2 := by
  rfl
private theorem pre2_0_1 : step^[1] 2 = 3 := by
  rw [Function.iterate_succ_apply', pre2_0_0, eq2]
private theorem pre2_0_2 : step^[2] 2 = 5 := by
  rw [Function.iterate_succ_apply', pre2_0_1, eq3]
private theorem pre2_0_3 : step^[3] 2 = 7 := by
  rw [Function.iterate_succ_apply', pre2_0_2, eq5]
private theorem pre2_0_4 : step^[4] 2 = 13 := by
  rw [Function.iterate_succ_apply', pre2_0_3, eq7]
private theorem pre2_0_5 : step^[5] 2 = 23 := by
  rw [Function.iterate_succ_apply', pre2_0_4, eq13]
private theorem fresh2_0 : ∀ k : ℕ, 17 ≠ step^[k] 2 := by
  intro k
  by_cases hk : 5 ≤ k
  · exact no_late 2 17 5 k (by norm_num) (by rw [pre2_0_5]; decide) hk
  · interval_cases k
    · rw [pre2_0_0]; decide
    · rw [pre2_0_1]; decide
    · rw [pre2_0_2]; decide
    · rw [pre2_0_3]; decide
    · rw [pre2_0_4]; decide
private theorem pre2_1_0 : step^[0] 11 = 11 := by
  rfl
private theorem pre2_1_1 : step^[1] 11 = 19 := by
  rw [Function.iterate_succ_apply', pre2_1_0, eq11]
private theorem fresh2_1 : ∀ k : ℕ, 17 ≠ step^[k] 11 := by
  intro k
  by_cases hk : 1 ≤ k
  · exact no_late 11 17 1 k (by norm_num) (by rw [pre2_1_1]; decide) hk
  · interval_cases k
    · rw [pre2_1_0]; decide
private theorem pick2 : sInf {n : ℕ | n.Prime ∧ ∀ t ∈ [2, 11], ∀ k : ℕ, n ≠ step^[k] t} = 17 := by
  apply start_eq [2, 11] 17 (by norm_num)
  · intro t ht k
    simp at ht
    rcases ht with rfl | rfl
    · exact fresh2_0 k
    · exact fresh2_1 k
  · intro n hn hp
    have := hp.two_le
    interval_cases n <;> norm_num at hp
    · exact ⟨2, by decide, 0, pre2_0_0.symm⟩
    · exact ⟨2, by decide, 1, pre2_0_1.symm⟩
    · exact ⟨2, by decide, 2, pre2_0_2.symm⟩
    · exact ⟨2, by decide, 3, pre2_0_3.symm⟩
    · exact ⟨11, by decide, 0, pre2_1_0.symm⟩
    · exact ⟨2, by decide, 4, pre2_0_4.symm⟩
private theorem starts3 : starts 3 = [2, 11, 17] := by
  rw [show 3 = 2+1 by rfl, starts, starts2, pick2]
  rfl
private theorem seed2 : start 2 = 17 := by
  unfold start; rw [starts3]; rfl
private theorem b2_0 : T 2 0 ≤ 17 := by
  change start 2 ≤ 17
  rw [seed2]
private theorem b2_1 : T 2 1 ≤ 31 := by
  change step^[0+1] (start 2) ≤ 31
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_0).trans up17
private theorem b2_2 : T 2 2 ≤ 61 := by
  change step^[1+1] (start 2) ≤ 61
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_1).trans up31
private theorem b2_3 : T 2 3 ≤ 113 := by
  change step^[2+1] (start 2) ≤ 113
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_2).trans up61
private theorem b2_4 : T 2 4 ≤ 223 := by
  change step^[3+1] (start 2) ≤ 223
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_3).trans up113
private theorem b2_5 : T 2 5 ≤ 443 := by
  change step^[4+1] (start 2) ≤ 443
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_4).trans up223
private theorem b2_6 : T 2 6 ≤ 883 := by
  change step^[5+1] (start 2) ≤ 883
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_5).trans up443
private theorem b2_7 : T 2 7 ≤ 1759 := by
  change step^[6+1] (start 2) ≤ 1759
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_6).trans up883
private theorem b2_8 : T 2 8 ≤ 3517 := by
  change step^[7+1] (start 2) ≤ 3517
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_7).trans up1759
private theorem b2_9 : T 2 9 ≤ 7027 := by
  change step^[8+1] (start 2) ≤ 7027
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_8).trans up3517
private theorem b2_10 : T 2 10 ≤ 14051 := by
  change step^[9+1] (start 2) ≤ 14051
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_9).trans up7027
private theorem b2_11 : T 2 11 ≤ 28099 := by
  change step^[10+1] (start 2) ≤ 28099
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_10).trans up14051
private theorem b2_12 : T 2 12 ≤ 56197 := by
  change step^[11+1] (start 2) ≤ 56197
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_11).trans up28099
private theorem b2_13 : T 2 13 ≤ 112363 := by
  change step^[12+1] (start 2) ≤ 112363
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_12).trans up56197
private theorem b2_14 : T 2 14 ≤ 224717 := by
  change step^[13+1] (start 2) ≤ 224717
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_13).trans up112363
private theorem b2_15 : T 2 15 ≤ 449419 := by
  change step^[14+1] (start 2) ≤ 449419
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_14).trans up224717
private theorem b2_16 : T 2 16 ≤ 898823 := by
  change step^[15+1] (start 2) ≤ 898823
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_15).trans up449419
private theorem b2_17 : T 2 17 ≤ 1797641 := by
  change step^[16+1] (start 2) ≤ 1797641
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_16).trans up898823
private theorem b2_18 : T 2 18 ≤ 3595271 := by
  change step^[17+1] (start 2) ≤ 3595271
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_17).trans up1797641
private theorem b2_19 : T 2 19 ≤ 7190537 := by
  change step^[18+1] (start 2) ≤ 7190537
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_18).trans up3595271
private theorem b2_20 : T 2 20 ≤ 14381041 := by
  change step^[19+1] (start 2) ≤ 14381041
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_19).trans up7190537
private theorem b2_21 : T 2 21 ≤ 28762081 := by
  change step^[20+1] (start 2) ≤ 28762081
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_20).trans up14381041
private theorem b2_22 : T 2 22 ≤ 57524111 := by
  change step^[21+1] (start 2) ≤ 57524111
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_21).trans up28762081
private theorem b2_23 : T 2 23 ≤ 115048217 := by
  change step^[22+1] (start 2) ≤ 115048217
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_22).trans up57524111
private theorem b2_24 : T 2 24 ≤ 230096423 := by
  change step^[23+1] (start 2) ≤ 230096423
  rw [Function.iterate_succ_apply']
  exact (step_mono b2_23).trans up115048217
private theorem row2 : (T 2 36 : ℝ) / 2^37 < (107147 : ℝ) / 15625 := by
  have h := OMA.R_oeis_a229607_R1.ratio_antitone 2 (show 24 ≤ 36 by decide)
  have hb : (T 2 24 : ℝ) ≤ 230096423 := by exact_mod_cast b2_24
  have aux : (T 2 24 : ℝ) / 2^(24+1) < (107147 : ℝ) / 15625 :=
    ((div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^(24+1))).trans_lt (by norm_num))
  exact h.trans_lt aux
private theorem pre3_0_0 : step^[0] 2 = 2 := by
  rfl
private theorem pre3_0_1 : step^[1] 2 = 3 := by
  rw [Function.iterate_succ_apply', pre3_0_0, eq2]
private theorem pre3_0_2 : step^[2] 2 = 5 := by
  rw [Function.iterate_succ_apply', pre3_0_1, eq3]
private theorem pre3_0_3 : step^[3] 2 = 7 := by
  rw [Function.iterate_succ_apply', pre3_0_2, eq5]
private theorem pre3_0_4 : step^[4] 2 = 13 := by
  rw [Function.iterate_succ_apply', pre3_0_3, eq7]
private theorem pre3_0_5 : step^[5] 2 = 23 := by
  rw [Function.iterate_succ_apply', pre3_0_4, eq13]
private theorem pre3_0_6 : step^[6] 2 = 43 := by
  rw [Function.iterate_succ_apply', pre3_0_5, eq23]
private theorem fresh3_0 : ∀ k : ℕ, 29 ≠ step^[k] 2 := by
  intro k
  by_cases hk : 6 ≤ k
  · exact no_late 2 29 6 k (by norm_num) (by rw [pre3_0_6]; decide) hk
  · interval_cases k
    · rw [pre3_0_0]; decide
    · rw [pre3_0_1]; decide
    · rw [pre3_0_2]; decide
    · rw [pre3_0_3]; decide
    · rw [pre3_0_4]; decide
    · rw [pre3_0_5]; decide
private theorem pre3_1_0 : step^[0] 11 = 11 := by
  rfl
private theorem pre3_1_1 : step^[1] 11 = 19 := by
  rw [Function.iterate_succ_apply', pre3_1_0, eq11]
private theorem pre3_1_2 : step^[2] 11 = 37 := by
  rw [Function.iterate_succ_apply', pre3_1_1, eq19]
private theorem fresh3_1 : ∀ k : ℕ, 29 ≠ step^[k] 11 := by
  intro k
  by_cases hk : 2 ≤ k
  · exact no_late 11 29 2 k (by norm_num) (by rw [pre3_1_2]; decide) hk
  · interval_cases k
    · rw [pre3_1_0]; decide
    · rw [pre3_1_1]; decide
private theorem pre3_2_0 : step^[0] 17 = 17 := by
  rfl
private theorem pre3_2_1 : step^[1] 17 = 31 := by
  rw [Function.iterate_succ_apply', pre3_2_0, eq17]
private theorem fresh3_2 : ∀ k : ℕ, 29 ≠ step^[k] 17 := by
  intro k
  by_cases hk : 1 ≤ k
  · exact no_late 17 29 1 k (by norm_num) (by rw [pre3_2_1]; decide) hk
  · interval_cases k
    · rw [pre3_2_0]; decide
private theorem pick3 : sInf {n : ℕ | n.Prime ∧ ∀ t ∈ [2, 11, 17], ∀ k : ℕ, n ≠ step^[k] t} = 29 := by
  apply start_eq [2, 11, 17] 29 (by norm_num)
  · intro t ht k
    simp at ht
    rcases ht with rfl | rfl | rfl
    · exact fresh3_0 k
    · exact fresh3_1 k
    · exact fresh3_2 k
  · intro n hn hp
    have := hp.two_le
    interval_cases n <;> norm_num at hp
    · exact ⟨2, by decide, 0, pre3_0_0.symm⟩
    · exact ⟨2, by decide, 1, pre3_0_1.symm⟩
    · exact ⟨2, by decide, 2, pre3_0_2.symm⟩
    · exact ⟨2, by decide, 3, pre3_0_3.symm⟩
    · exact ⟨11, by decide, 0, pre3_1_0.symm⟩
    · exact ⟨2, by decide, 4, pre3_0_4.symm⟩
    · exact ⟨17, by decide, 0, pre3_2_0.symm⟩
    · exact ⟨11, by decide, 1, pre3_1_1.symm⟩
    · exact ⟨2, by decide, 5, pre3_0_5.symm⟩
private theorem starts4 : starts 4 = [2, 11, 17, 29] := by
  rw [show 4 = 3+1 by rfl, starts, starts3, pick3]
  rfl
private theorem seed3 : start 3 = 29 := by
  unfold start; rw [starts4]; rfl
private theorem b3_0 : T 3 0 ≤ 29 := by
  change start 3 ≤ 29
  rw [seed3]
private theorem b3_1 : T 3 1 ≤ 53 := by
  change step^[0+1] (start 3) ≤ 53
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_0).trans up29
private theorem b3_2 : T 3 2 ≤ 103 := by
  change step^[1+1] (start 3) ≤ 103
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_1).trans up53
private theorem b3_3 : T 3 3 ≤ 199 := by
  change step^[2+1] (start 3) ≤ 199
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_2).trans up103
private theorem b3_4 : T 3 4 ≤ 397 := by
  change step^[3+1] (start 3) ≤ 397
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_3).trans up199
private theorem b3_5 : T 3 5 ≤ 787 := by
  change step^[4+1] (start 3) ≤ 787
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_4).trans up397
private theorem b3_6 : T 3 6 ≤ 1571 := by
  change step^[5+1] (start 3) ≤ 1571
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_5).trans up787
private theorem b3_7 : T 3 7 ≤ 3137 := by
  change step^[6+1] (start 3) ≤ 3137
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_6).trans up1571
private theorem b3_8 : T 3 8 ≤ 6271 := by
  change step^[7+1] (start 3) ≤ 6271
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_7).trans up3137
private theorem b3_9 : T 3 9 ≤ 12541 := by
  change step^[8+1] (start 3) ≤ 12541
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_8).trans up6271
private theorem b3_10 : T 3 10 ≤ 25073 := by
  change step^[9+1] (start 3) ≤ 25073
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_9).trans up12541
private theorem b3_11 : T 3 11 ≤ 50131 := by
  change step^[10+1] (start 3) ≤ 50131
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_10).trans up25073
private theorem b3_12 : T 3 12 ≤ 100237 := by
  change step^[11+1] (start 3) ≤ 100237
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_11).trans up50131
private theorem b3_13 : T 3 13 ≤ 200467 := by
  change step^[12+1] (start 3) ≤ 200467
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_12).trans up100237
private theorem b3_14 : T 3 14 ≤ 400931 := by
  change step^[13+1] (start 3) ≤ 400931
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_13).trans up200467
private theorem b3_15 : T 3 15 ≤ 801859 := by
  change step^[14+1] (start 3) ≤ 801859
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_14).trans up400931
private theorem b3_16 : T 3 16 ≤ 1603711 := by
  change step^[15+1] (start 3) ≤ 1603711
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_15).trans up801859
private theorem b3_17 : T 3 17 ≤ 3207397 := by
  change step^[16+1] (start 3) ≤ 3207397
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_16).trans up1603711
private theorem b3_18 : T 3 18 ≤ 6414787 := by
  change step^[17+1] (start 3) ≤ 6414787
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_17).trans up3207397
private theorem b3_19 : T 3 19 ≤ 12829573 := by
  change step^[18+1] (start 3) ≤ 12829573
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_18).trans up6414787
private theorem b3_20 : T 3 20 ≤ 25659107 := by
  change step^[19+1] (start 3) ≤ 25659107
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_19).trans up12829573
private theorem b3_21 : T 3 21 ≤ 51318209 := by
  change step^[20+1] (start 3) ≤ 51318209
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_20).trans up25659107
private theorem b3_22 : T 3 22 ≤ 102636403 := by
  change step^[21+1] (start 3) ≤ 102636403
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_21).trans up51318209
private theorem b3_23 : T 3 23 ≤ 205272803 := by
  change step^[22+1] (start 3) ≤ 205272803
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_22).trans up102636403
private theorem b3_24 : T 3 24 ≤ 410545549 := by
  change step^[23+1] (start 3) ≤ 410545549
  rw [Function.iterate_succ_apply']
  exact (step_mono b3_23).trans up205272803
private theorem row3 : (T 3 36 : ℝ) / 2^37 < (12235211 : ℝ) / 1000000 := by
  have h := OMA.R_oeis_a229607_R1.ratio_antitone 3 (show 24 ≤ 36 by decide)
  have hb : (T 3 24 : ℝ) ≤ 410545549 := by exact_mod_cast b3_24
  have aux : (T 3 24 : ℝ) / 2^(24+1) < (12235211 : ℝ) / 1000000 :=
    ((div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^(24+1))).trans_lt (by norm_num))
  exact h.trans_lt aux
end A229607Bounds
open A229607Bounds
theorem OMA.solution : OMA.R_oeis_a229607_R1.H2 := by
  intro i
  fin_cases i
  · convert row0 using 1; norm_num
  · convert row1 using 1; norm_num
  · convert row2 using 1; norm_num
  · convert row3 using 1; norm_num
