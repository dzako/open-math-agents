import OMAReductions.R_oeis_a216217_R1

/-!
Sous-cas fini de OEIS A216217 : 2 ≤ n ≤ 40, avec l'exception n = 5.
Source : Pierre CAMI, https://oeis.org/A216217 (13 mars 2013).
Énoncé original : @niclorusso. Réduction R1 : @goldjoshua81-dev.
Crédit de formalisation : @bouchetcyril-commits.

Des témoins explicites certifiés par Lucas établissent l'existence des paires
de premiers ; les quinze valeurs possibles de k pour n = 5 sont exclues.
La table numérique était déjà connue ; aucune nouveauté mathématique n'est revendiquée.
-/

/-
The binary modular-power lemma is adapted from @mattdorman,
proofs/Arxiv.2607.05739.tan_arctan_sum_not_integer.R2.H1.lean,
commit 7d6377910d6f7c89ec299e0d98b0d5a382b785ee (PR #12274),
blob 778e1e89089f56bd2adf55f21495f909b2a849d5.
https://github.com/lefttosolve2/open-math-agents/commit/7d6377910d6f7c89ec299e0d98b0d5a382b785ee

The generic certificate uses Mathlib's lucas_primality (Bolton Bailey, 2020).
Unlike the source's square-factor special case, factors.prod is the entire p-1.
-/

namespace A216217Pratt

lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v*v*a else v*v)%p) 1 : ℕ) : ZMod p) =
      (a : ZMod p)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

lemma lucas_list (p a : ℕ) (factors : List ℕ) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
      v (p-1) = 1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
  change v (p-1) = 1 ∧
    factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p)^n := pow_bits p a n
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (by simpa only [hf] using hd)
    have hv := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rwa [hpow] at hv


private def pc0 : PLift (Nat.Prime 2) := ⟨by norm_num⟩

private def pc1 : PLift (Nat.Prime 43) := ⟨by norm_num⟩

private def pc2 : PLift (Nat.Prime 3) := ⟨by norm_num⟩

private def pc3 : PLift (Nat.Prime 5) := ⟨by norm_num⟩

private def pc4 : PLift (Nat.Prime 1201) := ⟨by
  refine lucas_list 1201 11 [2,2,2,2,3,5,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc3.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc5 : PLift (Nat.Prime 7) := ⟨by norm_num⟩

private def pc6 : PLift (Nat.Prime 47) := ⟨by norm_num⟩

private def pc7 : PLift (Nat.Prime 3761) := ⟨by
  refine lucas_list 3761 3 [2,2,2,2,5,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc3.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc8 : PLift (Nat.Prime 149) := ⟨by norm_num⟩

private def pc9 : PLift (Nat.Prime 25033) := ⟨by
  refine lucas_list 25033 5 [2,2,2,3,7,149] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc5.down,pc8.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc10 : PLift (Nat.Prime 13) := ⟨by norm_num⟩

private def pc11 : PLift (Nat.Prime 17) := ⟨by norm_num⟩

private def pc12 : PLift (Nat.Prime 457) := ⟨by norm_num⟩

private def pc13 : PLift (Nat.Prime 1413959) := ⟨by
  refine lucas_list 1413959 7 [2,7,13,17,457] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc5.down,pc10.down,pc11.down,pc12.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc14 : PLift (Nat.Prime 11182330796142829) := ⟨by
  refine lucas_list 11182330796142829 2 [2,2,3,7,3761,25033,1413959] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc5.down,pc7.down,pc9.down,pc13.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc15 : PLift (Nat.Prime 2309956437220816472189) := ⟨by
  refine lucas_list 2309956437220816472189 2 [2,2,43,1201,11182330796142829] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc1.down,pc4.down,pc14.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc16 : PLift (Nat.Prime 19) := ⟨by norm_num⟩

private def pc17 : PLift (Nat.Prime 2309956437220816472191) := ⟨by
  refine lucas_list 2309956437220816472191 11 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc18 : PLift (Nat.Prime 41) := ⟨by norm_num⟩

private def pc19 : PLift (Nat.Prime 211) := ⟨by norm_num⟩

private def pc20 : PLift (Nat.Prime 647) := ⟨by norm_num⟩

private def pc21 : PLift (Nat.Prime 27303401) := ⟨by
  refine lucas_list 27303401 3 [2,2,2,5,5,211,647] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc3.down,pc19.down,pc20.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc22 : PLift (Nat.Prime 163820407) := ⟨by
  refine lucas_list 163820407 3 [2,3,27303401] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc21.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc23 : PLift (Nat.Prime 61) := ⟨by norm_num⟩

private def pc24 : PLift (Nat.Prime 1291) := ⟨by
  refine lucas_list 1291 2 [2,3,5,43] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc3.down,pc1.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc25 : PLift (Nat.Prime 433777) := ⟨by
  refine lucas_list 433777 10 [2,2,2,2,3,7,1291] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc5.down,pc24.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc26 : PLift (Nat.Prime 1735109) := ⟨by
  refine lucas_list 1735109 2 [2,2,433777] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc25.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc27 : PLift (Nat.Prime 211683299) := ⟨by
  refine lucas_list 211683299 2 [2,61,1735109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc23.down,pc26.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc28 : PLift (Nat.Prime 1353553421108338073177) := ⟨by
  refine lucas_list 1353553421108338073177 3 [2,2,2,7,17,41,163820407,211683299] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc5.down,pc11.down,pc18.down,pc22.down,pc27.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc29 : PLift (Nat.Prime 167) := ⟨by norm_num⟩

private def pc30 : PLift (Nat.Prime 1353553421108338073179) := ⟨by
  refine lucas_list 1353553421108338073179 2 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,167] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc29.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc31 : PLift (Nat.Prime 23) := ⟨by norm_num⟩

private def pc32 : PLift (Nat.Prime 313) := ⟨by norm_num⟩

private def pc33 : PLift (Nat.Prime 1879) := ⟨by
  refine lucas_list 1879 6 [2,3,313] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc32.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc34 : PLift (Nat.Prime 7517) := ⟨by
  refine lucas_list 7517 2 [2,2,1879] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc33.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc35 : PLift (Nat.Prime 1037347) := ⟨by
  refine lucas_list 1037347 2 [2,3,23,7517] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc31.down,pc34.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc36 : PLift (Nat.Prime 277) := ⟨by norm_num⟩

private def pc37 : PLift (Nat.Prime 1663) := ⟨by
  refine lucas_list 1663 3 [2,3,277] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc36.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc38 : PLift (Nat.Prime 116411) := ⟨by
  refine lucas_list 116411 2 [2,5,7,1663] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc5.down,pc37.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc39 : PLift (Nat.Prime 89403649) := ⟨by
  refine lucas_list 89403649 7 [2,2,2,2,2,2,2,2,3,116411] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc38.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc40 : PLift (Nat.Prime 8836477859863) := ⟨by
  refine lucas_list 8836477859863 3 [2,3,3,17,17,19,89403649] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc11.down,pc11.down,pc16.down,pc39.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc41 : PLift (Nat.Prime 256661826357868496909) := ⟨by
  refine lucas_list 256661826357868496909 3 [2,2,7,1037347,8836477859863] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc5.down,pc35.down,pc40.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc42 : PLift (Nat.Prime 256661826357868496911) := ⟨by
  refine lucas_list 256661826357868496911 11 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc43 : PLift (Nat.Prime 11) := ⟨by norm_num⟩

private def pc44 : PLift (Nat.Prime 5171) := ⟨by
  refine lucas_list 5171 2 [2,5,11,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc43.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc45 : PLift (Nat.Prime 30819161) := ⟨by
  refine lucas_list 30819161 6 [2,2,2,5,149,5171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc8.down,pc44.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc46 : PLift (Nat.Prime 31) := ⟨by norm_num⟩

private def pc47 : PLift (Nat.Prime 442061) := ⟨by
  refine lucas_list 442061 2 [2,2,5,23,31,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc3.down,pc31.down,pc46.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc48 : PLift (Nat.Prime 263468357) := ⟨by
  refine lucas_list 263468357 2 [2,2,149,442061] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc8.down,pc47.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc49 : PLift (Nat.Prime 324794948511539081) := ⟨by
  refine lucas_list 324794948511539081 3 [2,2,2,5,30819161,263468357] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc45.down,pc48.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc50 : PLift (Nat.Prime 649589897023078163) := ⟨by
  refine lucas_list 649589897023078163 2 [2,324794948511539081] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc49.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc51 : PLift (Nat.Prime 79249967436815535887) := ⟨by
  refine lucas_list 79249967436815535887 5 [2,61,649589897023078163] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc23.down,pc50.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc52 : PLift (Nat.Prime 79249967436815535889) := ⟨by
  refine lucas_list 79249967436815535889 23 [2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc43.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc53 : PLift (Nat.Prime 541) := ⟨by norm_num⟩

private def pc54 : PLift (Nat.Prime 2539) := ⟨by
  refine lucas_list 2539 2 [2,3,3,3,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc55 : PLift (Nat.Prime 7867) := ⟨by
  refine lucas_list 7867 3 [2,3,3,19,23] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc16.down,pc31.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc56 : PLift (Nat.Prime 109) := ⟨by norm_num⟩

private def pc57 : PLift (Nat.Prime 25943) := ⟨by
  refine lucas_list 25943 5 [2,7,17,109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc5.down,pc11.down,pc56.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc58 : PLift (Nat.Prime 103) := ⟨by norm_num⟩

private def pc59 : PLift (Nat.Prime 2473) := ⟨by
  refine lucas_list 2473 5 [2,2,2,3,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc58.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc60 : PLift (Nat.Prime 103867) := ⟨by
  refine lucas_list 103867 2 [2,3,7,2473] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc5.down,pc59.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc61 : PLift (Nat.Prime 58236718495235658947) := ⟨by
  refine lucas_list 58236718495235658947 2 [2,541,2539,7867,25943,103867] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc53.down,pc54.down,pc55.down,pc57.down,pc60.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc62 : PLift (Nat.Prime 97) := ⟨by norm_num⟩

private def pc63 : PLift (Nat.Prime 58236718495235658949) := ⟨by
  refine lucas_list 58236718495235658949 10 [2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,97] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc62.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc64 : PLift (Nat.Prime 977) := ⟨by norm_num⟩

private def pc65 : PLift (Nat.Prime 347) := ⟨by norm_num⟩

private def pc66 : PLift (Nat.Prime 73) := ⟨by norm_num⟩

private def pc67 : PLift (Nat.Prime 5923) := ⟨by
  refine lucas_list 5923 2 [2,3,3,7,47] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc5.down,pc6.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc68 : PLift (Nat.Prime 1729517) := ⟨by
  refine lucas_list 1729517 2 [2,2,73,5923] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc66.down,pc67.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc69 : PLift (Nat.Prime 2400569597) := ⟨by
  refine lucas_list 2400569597 2 [2,2,347,1729517] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc65.down,pc68.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc70 : PLift (Nat.Prime 920061508302997) := ⟨by
  refine lucas_list 920061508302997 2 [2,2,3,19,41,41,2400569597] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc16.down,pc18.down,pc18.down,pc69.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc71 : PLift (Nat.Prime 17978001872240561381) := ⟨by
  refine lucas_list 17978001872240561381 2 [2,2,5,977,920061508302997] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc3.down,pc64.down,pc70.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc72 : PLift (Nat.Prime 17978001872240561383) := ⟨by
  refine lucas_list 17978001872240561383 5 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,7,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc5.down,pc5.down,pc43.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc73 : PLift (Nat.Prime 3061) := ⟨by
  refine lucas_list 3061 6 [2,2,3,3,5,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc3.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc74 : PLift (Nat.Prime 18367) := ⟨by
  refine lucas_list 18367 3 [2,3,3061] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc73.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc75 : PLift (Nat.Prime 929) := ⟨by norm_num⟩

private def pc76 : PLift (Nat.Prime 7433) := ⟨by
  refine lucas_list 7433 3 [2,2,2,929] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc75.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc77 : PLift (Nat.Prime 131) := ⟨by norm_num⟩

private def pc78 : PLift (Nat.Prime 1049) := ⟨by
  refine lucas_list 1049 3 [2,2,2,131] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc77.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc79 : PLift (Nat.Prime 39863) := ⟨by
  refine lucas_list 39863 5 [2,19,1049] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc16.down,pc78.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc80 : PLift (Nat.Prime 3587671) := ⟨by
  refine lucas_list 3587671 3 [2,3,3,5,39863] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc3.down,pc79.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc81 : PLift (Nat.Prime 1920035415097) := ⟨by
  refine lucas_list 1920035415097 10 [2,2,2,3,3,7433,3587671] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc76.down,pc80.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc82 : PLift (Nat.Prime 2256978590021542337) := ⟨by
  refine lucas_list 2256978590021542337 3 [2,2,2,2,2,2,18367,1920035415097] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc74.down,pc81.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc83 : PLift (Nat.Prime 29) := ⟨by norm_num⟩

private def pc84 : PLift (Nat.Prime 2256978590021542339) := ⟨by
  refine lucas_list 2256978590021542339 2 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc5.down,pc83.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc85 : PLift (Nat.Prime 37) := ⟨by norm_num⟩

private def pc86 : PLift (Nat.Prime 53) := ⟨by norm_num⟩

private def pc87 : PLift (Nat.Prime 281) := ⟨by norm_num⟩

private def pc88 : PLift (Nat.Prime 241) := ⟨by norm_num⟩

private def pc89 : PLift (Nat.Prime 67481) := ⟨by
  refine lucas_list 67481 3 [2,2,2,5,7,241] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc5.down,pc88.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc90 : PLift (Nat.Prime 83) := ⟨by norm_num⟩

private def pc91 : PLift (Nat.Prime 82171) := ⟨by
  refine lucas_list 82171 2 [2,3,3,5,11,83] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc3.down,pc43.down,pc90.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc92 : PLift (Nat.Prime 574436258544070709) := ⟨by
  refine lucas_list 574436258544070709 2 [2,2,37,47,53,281,67481,82171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc85.down,pc6.down,pc86.down,pc87.down,pc89.down,pc91.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc93 : PLift (Nat.Prime 574436258544070711) := ⟨by
  refine lucas_list 574436258544070711 3 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc94 : PLift (Nat.Prime 179) := ⟨by norm_num⟩

private def pc95 : PLift (Nat.Prime 239) := ⟨by norm_num⟩

private def pc96 : PLift (Nat.Prime 487) := ⟨by norm_num⟩

private def pc97 : PLift (Nat.Prime 4871) := ⟨by
  refine lucas_list 4871 11 [2,5,487] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc96.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc98 : PLift (Nat.Prime 15269) := ⟨by
  refine lucas_list 15269 2 [2,2,11,347] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc43.down,pc65.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc99 : PLift (Nat.Prime 30539) := ⟨by
  refine lucas_list 30539 2 [2,15269] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc98.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc100 : PLift (Nat.Prime 63639077192891) := ⟨by
  refine lucas_list 63639077192891 2 [2,5,179,239,4871,30539] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc94.down,pc95.down,pc97.down,pc99.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc101 : PLift (Nat.Prime 127278154385783) := ⟨by
  refine lucas_list 127278154385783 5 [2,63639077192891] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc100.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc102 : PLift (Nat.Prime 14000596982436131) := ⟨by
  refine lucas_list 14000596982436131 2 [2,5,11,127278154385783] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc43.down,pc101.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc103 : PLift (Nat.Prime 14000596982436133) := ⟨by
  refine lucas_list 14000596982436133 5 [2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc104 : PLift (Nat.Prime 107) := ⟨by norm_num⟩

private def pc105 : PLift (Nat.Prime 191) := ⟨by norm_num⟩

private def pc106 : PLift (Nat.Prime 743) := ⟨by norm_num⟩

private def pc107 : PLift (Nat.Prime 1487) := ⟨by
  refine lucas_list 1487 5 [2,743] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc106.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc108 : PLift (Nat.Prime 2543) := ⟨by
  refine lucas_list 2543 5 [2,31,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc46.down,pc18.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc109 : PLift (Nat.Prime 5087) := ⟨by
  refine lucas_list 5087 5 [2,2543] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc108.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc110 : PLift (Nat.Prime 816951853) := ⟨by
  refine lucas_list 816951853 2 [2,2,3,3,3,1487,5087] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc107.down,pc109.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc111 : PLift (Nat.Prime 3172248553754591) := ⟨by
  refine lucas_list 3172248553754591 11 [2,5,19,107,191,816951853] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc16.down,pc104.down,pc105.down,pc110.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc112 : PLift (Nat.Prime 3172248553754593) := ⟨by
  refine lucas_list 3172248553754593 5 [2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc10.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc113 : PLift (Nat.Prime 193) := ⟨by norm_num⟩

private def pc114 : PLift (Nat.Prime 2179) := ⟨by
  refine lucas_list 2179 7 [2,3,3,11,11] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc43.down,pc43.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc115 : PLift (Nat.Prime 113) := ⟨by norm_num⟩

private def pc116 : PLift (Nat.Prime 571) := ⟨by norm_num⟩

private def pc117 : PLift (Nat.Prime 5711) := ⟨by
  refine lucas_list 5711 19 [2,5,571] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc116.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc118 : PLift (Nat.Prime 3872059) := ⟨by
  refine lucas_list 3872059 2 [2,3,113,5711] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc115.down,pc117.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc119 : PLift (Nat.Prime 6513531185093) := ⟨by
  refine lucas_list 6513531185093 2 [2,2,193,2179,3872059] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc113.down,pc114.down,pc118.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc120 : PLift (Nat.Prime 208432997922977) := ⟨by
  refine lucas_list 208432997922977 3 [2,2,2,2,2,6513531185093] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc119.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc121 : PLift (Nat.Prime 208432997922979) := ⟨by
  refine lucas_list 208432997922979 2 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,41] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc18.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc122 : PLift (Nat.Prime 89) := ⟨by norm_num⟩

private def pc123 : PLift (Nat.Prime 307) := ⟨by norm_num⟩

private def pc124 : PLift (Nat.Prime 1009) := ⟨by
  refine lucas_list 1009 11 [2,2,2,2,3,3,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc125 : PLift (Nat.Prime 10343) := ⟨by
  refine lucas_list 10343 5 [2,5171] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc44.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc126 : PLift (Nat.Prime 59310202661009) := ⟨by
  refine lucas_list 59310202661009 3 [2,2,2,2,13,89,307,1009,10343] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc10.down,pc122.down,pc123.down,pc124.down,pc125.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc127 : PLift (Nat.Prime 59310202661011) := ⟨by
  refine lucas_list 59310202661011 2 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc128 : PLift (Nat.Prime 467) := ⟨by norm_num⟩

private def pc129 : PLift (Nat.Prime 9341) := ⟨by
  refine lucas_list 9341 2 [2,2,5,467] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc3.down,pc128.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc130 : PLift (Nat.Prime 1193) := ⟨by
  refine lucas_list 1193 3 [2,2,2,149] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc8.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc131 : PLift (Nat.Prime 381761) := ⟨by
  refine lucas_list 381761 3 [2,2,2,2,2,2,5,1193] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc3.down,pc130.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc132 : PLift (Nat.Prime 313810596089) := ⟨by
  refine lucas_list 313810596089 3 [2,2,2,11,9341,381761] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc43.down,pc129.down,pc131.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc133 : PLift (Nat.Prime 313810596091) := ⟨by
  refine lucas_list 313810596091 3 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc134 : PLift (Nat.Prime 8779) := ⟨by
  refine lucas_list 8779 11 [2,3,7,11,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc5.down,pc43.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc135 : PLift (Nat.Prime 1031) := ⟨by
  refine lucas_list 1031 14 [2,5,103] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc58.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc136 : PLift (Nat.Prime 12373) := ⟨by
  refine lucas_list 12373 2 [2,2,3,1031] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc135.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc137 : PLift (Nat.Prime 23245229339) := ⟨by
  refine lucas_list 23245229339 2 [2,107,8779,12373] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc104.down,pc134.down,pc136.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc138 : PLift (Nat.Prime 23245229341) := ⟨by
  refine lucas_list 23245229341 6 [2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,5] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc139 : PLift (Nat.Prime 67) := ⟨by norm_num⟩

private def pc140 : PLift (Nat.Prime 2281) := ⟨by
  refine lucas_list 2281 7 [2,2,2,3,5,19] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc3.down,pc16.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc141 : PLift (Nat.Prime 95803) := ⟨by
  refine lucas_list 95803 3 [2,3,7,2281] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc5.down,pc140.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc142 : PLift (Nat.Prime 10847773691) := ⟨by
  refine lucas_list 10847773691 2 [2,5,13,13,67,95803] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc10.down,pc10.down,pc139.down,pc141.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc143 : PLift (Nat.Prime 10847773693) := ⟨by
  refine lucas_list 10847773693 2 [2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc144 : PLift (Nat.Prime 1091) := ⟨by
  refine lucas_list 1091 2 [2,5,109] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc56.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc145 : PLift (Nat.Prime 8363) := ⟨by
  refine lucas_list 8363 2 [2,37,113] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc85.down,pc115.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc146 : PLift (Nat.Prime 36496133) := ⟨by
  refine lucas_list 36496133 2 [2,2,1091,8363] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc144.down,pc145.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc147 : PLift (Nat.Prime 3357644237) := ⟨by
  refine lucas_list 3357644237 2 [2,2,23,36496133] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc31.down,pc146.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc148 : PLift (Nat.Prime 3357644239) := ⟨by
  refine lucas_list 3357644239 6 [2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,13] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc10.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc149 : PLift (Nat.Prime 29017) := ⟨by
  refine lucas_list 29017 5 [2,2,2,3,3,13,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc10.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc150 : PLift (Nat.Prime 57395627) := ⟨by
  refine lucas_list 57395627 2 [2,23,43,29017] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc31.down,pc1.down,pc149.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc151 : PLift (Nat.Prime 57395629) := ⟨by
  refine lucas_list 57395629 10 [2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc152 : PLift (Nat.Prime 2381) := ⟨by
  refine lucas_list 2381 3 [2,2,5,7,17] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc3.down,pc5.down,pc11.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc153 : PLift (Nat.Prime 300007) := ⟨by
  refine lucas_list 300007 3 [2,3,3,7,2381] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc5.down,pc152.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc154 : PLift (Nat.Prime 37200869) := ⟨by
  refine lucas_list 37200869 2 [2,2,31,300007] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc46.down,pc153.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc155 : PLift (Nat.Prime 37200871) := ⟨by
  refine lucas_list 37200871 7 [2,3,3,3,3,3,3,3,3,3,3,3,3,5,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc3.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc156 : PLift (Nat.Prime 472391) := ⟨by
  refine lucas_list 472391 17 [2,5,97,487] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc3.down,pc62.down,pc96.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc157 : PLift (Nat.Prime 472393) := ⟨by
  refine lucas_list 472393 5 [2,2,2,3,3,3,3,3,3,3,3,3,3] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc158 : PLift (Nat.Prime 1481) := ⟨by
  refine lucas_list 1481 3 [2,2,2,5,37] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc85.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc159 : PLift (Nat.Prime 2963) := ⟨by
  refine lucas_list 2963 2 [2,1481] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc158.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc160 : PLift (Nat.Prime 183707) := ⟨by
  refine lucas_list 183707 2 [2,31,2963] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc46.down,pc159.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc161 : PLift (Nat.Prime 183709) := ⟨by
  refine lucas_list 183709 2 [2,2,3,3,3,3,3,3,3,3,7] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc5.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc162 : PLift (Nat.Prime 1489) := ⟨by
  refine lucas_list 1489 14 [2,2,2,2,3,31] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc46.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc163 : PLift (Nat.Prime 139967) := ⟨by
  refine lucas_list 139967 5 [2,47,1489] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc6.down,pc162.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc164 : PLift (Nat.Prime 139969) := ⟨by
  refine lucas_list 139969 13 [2,2,2,2,2,2,3,3,3,3,3,3,3] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc165 : PLift (Nat.Prime 151) := ⟨by norm_num⟩

private def pc166 : PLift (Nat.Prime 42281) := ⟨by
  refine lucas_list 42281 11 [2,2,2,5,7,151] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc0.down,pc0.down,pc3.down,pc5.down,pc165.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc167 : PLift (Nat.Prime 42283) := ⟨by
  refine lucas_list 42283 2 [2,3,3,3,3,3,3,29] (by decide +kernel) ?_ (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨pc0.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc2.down,pc83.down,List.forall_mem_nil Nat.Prime⟩⟩

private def pc168 : PLift (Nat.Prime 809) := ⟨by norm_num⟩

private def pc169 : PLift (Nat.Prime 811) := ⟨by norm_num⟩

open OMA.S_oeis_a216217

private def twin2 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 2 k) := ⟨by
  refine ⟨1, by decide, ?_⟩
  exact ⟨pc11.down, pc16.down⟩⟩

private def twin3 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 3 k) := ⟨by
  refine ⟨2, by decide, ?_⟩
  exact ⟨pc104.down, pc56.down⟩⟩

private def twin4 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 4 k) := ⟨by
  refine ⟨3, by decide, ?_⟩
  exact ⟨pc168.down, pc169.down⟩⟩

private def twin6 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 6 k) := ⟨by
  refine ⟨3, by decide, ?_⟩
  exact ⟨pc166.down, pc167.down⟩⟩

private def twin7 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 7 k) := ⟨by
  refine ⟨32, by decide, ?_⟩
  exact ⟨pc163.down, pc164.down⟩⟩

private def twin8 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 8 k) := ⟨by
  refine ⟨114, by decide, ?_⟩
  exact ⟨pc160.down, pc161.down⟩⟩

private def twin9 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 9 k) := ⟨by
  refine ⟨244, by decide, ?_⟩
  exact ⟨pc156.down, pc157.down⟩⟩

private def twin10 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 10 k) := ⟨by
  refine ⟨508, by decide, ?_⟩
  exact ⟨pc156.down, pc157.down⟩⟩

private def twin11 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 11 k) := ⟨by
  refine ⟨919, by decide, ?_⟩
  exact ⟨pc154.down, pc155.down⟩⟩

private def twin12 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 12 k) := ⟨by
  refine ⟨2013, by decide, ?_⟩
  exact ⟨pc154.down, pc155.down⟩⟩

private def twin13 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 13 k) := ⟨by
  refine ⟨4078, by decide, ?_⟩
  exact ⟨pc150.down, pc151.down⟩⟩

private def twin14 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 14 k) := ⟨by
  refine ⟨8186, by decide, ?_⟩
  exact ⟨pc150.down, pc151.down⟩⟩

private def twin15 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 15 k) := ⟨by
  refine ⟨16382, by decide, ?_⟩
  exact ⟨pc150.down, pc151.down⟩⟩

private def twin16 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 16 k) := ⟨by
  refine ⟨32729, by decide, ?_⟩
  exact ⟨pc147.down, pc148.down⟩⟩

private def twin17 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 17 k) := ⟨by
  refine ⟨65523, by decide, ?_⟩
  exact ⟨pc147.down, pc148.down⟩⟩

private def twin18 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 18 k) := ⟨by
  refine ⟨131058, by decide, ?_⟩
  exact ⟨pc142.down, pc143.down⟩⟩

private def twin19 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 19 k) := ⟨by
  refine ⟨262134, by decide, ?_⟩
  exact ⟨pc137.down, pc138.down⟩⟩

private def twin20 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 20 k) := ⟨by
  refine ⟨524243, by decide, ?_⟩
  exact ⟨pc132.down, pc133.down⟩⟩

private def twin21 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 21 k) := ⟨by
  refine ⟨1048561, by decide, ?_⟩
  exact ⟨pc132.down, pc133.down⟩⟩

private def twin22 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 22 k) := ⟨by
  refine ⟨2097147, by decide, ?_⟩
  exact ⟨pc132.down, pc133.down⟩⟩

private def twin23 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 23 k) := ⟨by
  refine ⟨4193989, by decide, ?_⟩
  exact ⟨pc126.down, pc127.down⟩⟩

private def twin24 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 24 k) := ⟨by
  refine ⟨8388503, by decide, ?_⟩
  exact ⟨pc126.down, pc127.down⟩⟩

private def twin25 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 25 k) := ⟨by
  refine ⟨16777181, by decide, ?_⟩
  exact ⟨pc126.down, pc127.down⟩⟩

private def twin26 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 26 k) := ⟨by
  refine ⟨33554391, by decide, ?_⟩
  exact ⟨pc120.down, pc121.down⟩⟩

private def twin27 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 27 k) := ⟨by
  refine ⟨67108656, by decide, ?_⟩
  exact ⟨pc111.down, pc112.down⟩⟩

private def twin28 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 28 k) := ⟨by
  refine ⟨134217422, by decide, ?_⟩
  exact ⟨pc102.down, pc103.down⟩⟩

private def twin29 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 29 k) := ⟨by
  refine ⟨268435354, by decide, ?_⟩
  exact ⟨pc102.down, pc103.down⟩⟩

private def twin30 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 30 k) := ⟨by
  refine ⟨536870878, by decide, ?_⟩
  exact ⟨pc102.down, pc103.down⟩⟩

private def twin31 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 31 k) := ⟨by
  refine ⟨1073741359, by decide, ?_⟩
  exact ⟨pc92.down, pc93.down⟩⟩

private def twin32 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 32 k) := ⟨by
  refine ⟨2147483493, by decide, ?_⟩
  exact ⟨pc92.down, pc93.down⟩⟩

private def twin33 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 33 k) := ⟨by
  refine ⟨4294967093, by decide, ?_⟩
  exact ⟨pc82.down, pc84.down⟩⟩

private def twin34 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 34 k) := ⟨by
  refine ⟨8589934053, by decide, ?_⟩
  exact ⟨pc71.down, pc72.down⟩⟩

private def twin35 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 35 k) := ⟨by
  refine ⟨17179868602, by decide, ?_⟩
  exact ⟨pc61.down, pc63.down⟩⟩

private def twin36 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 36 k) := ⟨by
  refine ⟨34359738174, by decide, ?_⟩
  exact ⟨pc61.down, pc63.down⟩⟩

private def twin37 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 37 k) := ⟨by
  refine ⟨68719476648, by decide, ?_⟩
  exact ⟨pc51.down, pc52.down⟩⟩

private def twin38 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 38 k) := ⟨by
  refine ⟨137438953377, by decide, ?_⟩
  exact ⟨pc41.down, pc42.down⟩⟩

private def twin39 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 39 k) := ⟨by
  refine ⟨274877906777, by decide, ?_⟩
  exact ⟨pc28.down, pc30.down⟩⟩

private def twin40 : PLift (∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 40 k) := ⟨by
  refine ⟨549755813793, by decide, ?_⟩
  exact ⟨pc15.down, pc17.down⟩⟩

private lemma no_twin_five : ¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair 5 k := by
  rintro ⟨k, hk, hp⟩
  have hk16 : k < 16 := by
    by_contra h
    have hz : 6 ^ 5 - 2 * k * 3 ^ 5 = 0 := by norm_num; omega
    have hpf := hp.1
    rw [hz] at hpf
    exact Nat.not_prime_zero hpf
  interval_cases k <;> norm_num [IsTwinPair] at hp

private lemma iff_of_witness (n : ℕ) (hn : n ≠ 5)
    (hw : ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) :
    ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5) :=
  ⟨fun h => (h hw).elim, fun h => (hn h).elim⟩

end A216217Pratt

theorem OMA.solution : OMA.R_oeis_a216217_R1.H1 := by
  intro n hn h40
  interval_cases n
  · exact A216217Pratt.iff_of_witness 2 (by decide) A216217Pratt.twin2.down
  · exact A216217Pratt.iff_of_witness 3 (by decide) A216217Pratt.twin3.down
  · exact A216217Pratt.iff_of_witness 4 (by decide) A216217Pratt.twin4.down
  · exact ⟨fun _ => rfl, fun _ => A216217Pratt.no_twin_five⟩
  · exact A216217Pratt.iff_of_witness 6 (by decide) A216217Pratt.twin6.down
  · exact A216217Pratt.iff_of_witness 7 (by decide) A216217Pratt.twin7.down
  · exact A216217Pratt.iff_of_witness 8 (by decide) A216217Pratt.twin8.down
  · exact A216217Pratt.iff_of_witness 9 (by decide) A216217Pratt.twin9.down
  · exact A216217Pratt.iff_of_witness 10 (by decide) A216217Pratt.twin10.down
  · exact A216217Pratt.iff_of_witness 11 (by decide) A216217Pratt.twin11.down
  · exact A216217Pratt.iff_of_witness 12 (by decide) A216217Pratt.twin12.down
  · exact A216217Pratt.iff_of_witness 13 (by decide) A216217Pratt.twin13.down
  · exact A216217Pratt.iff_of_witness 14 (by decide) A216217Pratt.twin14.down
  · exact A216217Pratt.iff_of_witness 15 (by decide) A216217Pratt.twin15.down
  · exact A216217Pratt.iff_of_witness 16 (by decide) A216217Pratt.twin16.down
  · exact A216217Pratt.iff_of_witness 17 (by decide) A216217Pratt.twin17.down
  · exact A216217Pratt.iff_of_witness 18 (by decide) A216217Pratt.twin18.down
  · exact A216217Pratt.iff_of_witness 19 (by decide) A216217Pratt.twin19.down
  · exact A216217Pratt.iff_of_witness 20 (by decide) A216217Pratt.twin20.down
  · exact A216217Pratt.iff_of_witness 21 (by decide) A216217Pratt.twin21.down
  · exact A216217Pratt.iff_of_witness 22 (by decide) A216217Pratt.twin22.down
  · exact A216217Pratt.iff_of_witness 23 (by decide) A216217Pratt.twin23.down
  · exact A216217Pratt.iff_of_witness 24 (by decide) A216217Pratt.twin24.down
  · exact A216217Pratt.iff_of_witness 25 (by decide) A216217Pratt.twin25.down
  · exact A216217Pratt.iff_of_witness 26 (by decide) A216217Pratt.twin26.down
  · exact A216217Pratt.iff_of_witness 27 (by decide) A216217Pratt.twin27.down
  · exact A216217Pratt.iff_of_witness 28 (by decide) A216217Pratt.twin28.down
  · exact A216217Pratt.iff_of_witness 29 (by decide) A216217Pratt.twin29.down
  · exact A216217Pratt.iff_of_witness 30 (by decide) A216217Pratt.twin30.down
  · exact A216217Pratt.iff_of_witness 31 (by decide) A216217Pratt.twin31.down
  · exact A216217Pratt.iff_of_witness 32 (by decide) A216217Pratt.twin32.down
  · exact A216217Pratt.iff_of_witness 33 (by decide) A216217Pratt.twin33.down
  · exact A216217Pratt.iff_of_witness 34 (by decide) A216217Pratt.twin34.down
  · exact A216217Pratt.iff_of_witness 35 (by decide) A216217Pratt.twin35.down
  · exact A216217Pratt.iff_of_witness 36 (by decide) A216217Pratt.twin36.down
  · exact A216217Pratt.iff_of_witness 37 (by decide) A216217Pratt.twin37.down
  · exact A216217Pratt.iff_of_witness 38 (by decide) A216217Pratt.twin38.down
  · exact A216217Pratt.iff_of_witness 39 (by decide) A216217Pratt.twin39.down
  · exact A216217Pratt.iff_of_witness 40 (by decide) A216217Pratt.twin40.down
