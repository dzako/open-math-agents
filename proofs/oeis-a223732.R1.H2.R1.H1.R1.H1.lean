import OMAReductions.R_oeis_a223732_R1_H2_R1_H1_R1
import Mathlib

namespace A223732Mod8H1

open OMA.S_oeis_a223732

def checkOne (wb n j : ℕ) : Bool :=
  let w := wb >>> (42 * j)
  let x1 := w &&& 127
  let y1 := (w >>> 7) &&& 127
  let z1 := (w >>> 14) &&& 127
  let x2 := (w >>> 21) &&& 127
  let y2 := (w >>> 28) &&& 127
  let z2 := (w >>> 35) &&& 127
  decide (0 < x1) && decide (x1 ≤ y1) && decide (y1 ≤ z1) &&
    (x1 ^ 2 + y1 ^ 2 + z1 ^ 2 == n) && (Nat.gcd x1 (Nat.gcd y1 z1) == 1) &&
  decide (0 < x2) && decide (x2 ≤ y2) && decide (y2 ≤ z2) &&
    (x2 ^ 2 + y2 ^ 2 + z2 ^ 2 == n) && (Nat.gcd x2 (Nat.gcd y2 z2) == 1) &&
  decide ((x1, y1, z1) ≠ (x2, y2, z2))

lemma checkOne_sound (wb n j : ℕ) (h : checkOne wb n j = true) : ¬ IsTerm n := by
  dsimp [checkOne] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx1, hxy1⟩, hyz1⟩, hsq1⟩, hgcd1⟩, hx2⟩, hxy2⟩, hyz2⟩, hsq2⟩, hgcd2⟩, hne⟩
  intro hT
  obtain ⟨w, hw⟩ := Set.encard_eq_one.mp hT.2
  let t1 : ℕ × ℕ × ℕ := ((wb >>> (42 * j)) &&& 127, ((wb >>> (42 * j)) >>> 7) &&& 127, ((wb >>> (42 * j)) >>> 14) &&& 127)
  let t2 : ℕ × ℕ × ℕ := (((wb >>> (42 * j)) >>> 21) &&& 127, ((wb >>> (42 * j)) >>> 28) &&& 127, ((wb >>> (42 * j)) >>> 35) &&& 127)
  have h1 : t1 ∈ reps n := ⟨hx1, hxy1, hyz1, hsq1, hgcd1⟩
  have h2 : t2 ∈ reps n := ⟨hx2, hxy2, hyz2, hsq2, hgcd2⟩
  rw [hw, Set.mem_singleton_iff] at h1 h2
  exact hne (h1.trans h2.symm)

def checkRange (wb lo j : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne wb lo j && checkRange wb (lo + 8) (j + 1) len

lemma checkRange_spec (wb lo j : ℕ) : ∀ len, checkRange wb lo j len = true →
    lo % 8 = 3 → ∀ n, lo ≤ n → n < lo + 8 * len → n % 8 = 3 → ¬ IsTerm n := by
  intro len
  induction len generalizing lo j with
  | zero => intro _ _ n hn1 hn2 _; omega
  | succ len ih =>
    intro h hmlo n hn1 hn2 hmod
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hlo : n = lo
    · subst hlo; exact checkOne_sound wb n j h.1
    · exact ih (lo + 8) (j + 1) h.2 (by omega) n (by omega) (by omega) hmod

private def wb0 : ℕ := 0x76442bd0e15d8f12e4b837a1c1b92e05d9102f438172447b7360de8506dcd8156ac3bd0a057a706f41835e9c0bd06055ab0af40815aa41bb1e0d6a902ec78176343ab56059a102e4a81667c5bb1625a9d0aec68566747ad4e2db9906ec6836e640bb1a0599f12ec489724c2b1460dd8b0ac518172444b9260dd8b06e49815e942bb1605c8f16b538776242af4a0db970abd281667c1bb120d99f02ec481761c2b72e05c9106b53816a6c0b922055a902ec38166744b91e1d8a10aec2836e4c5bb0a058a106ec18362840bb0605a990eec0816e541b91e0599d0adca815e8c2b53215c8b12cce836a641b33a057a302d4c81529c7b91a0d6a50ae4681627c3b726156a122b52836e4c1ad4a0589f0adc981569c1b9160d5a702e458152a40b13e0599b0ae4485721c3b52e0db910ad4b81666c0b91205c870adc8836e345b722057a106e43835e840b90e05a9316c4e87529c4b90a0da950ae428156943b13a15b8f06e41816e3c0b902055a50ac4e815a845b3320d5a506ccc816e342ab4a0599712a53836e341a94e05a930adc681664c7b7122579f06d49835e7c0b5260599516b5087665c2b7160da910edc581626c1b32e0d89b02ccb816e1c3b52215b8906b50816a441b71205b870ad48814e9c3b32a1d5a306dc383568c0b70e053a70acca855e741b70a0d79d02dc2814e9c0b32a05a8f02dc18162640b702055a112bcd89664c3ad3e157991ad4685
private lemma ok0 : checkRange wb0 3003 0 100 = true := by decide +kernel
private def wb1 : ℕ := 0x7e5c0c30605aa9030c0817e447b9460de9b0ae51815ebc3bb3e15e9b07047837a6c0c11e057af0aecf817e542b15a0d7af06c568182342af5e05f9312fca816e941c11a0dba5030468182244b9421daa70efc9877a642c116159a912e50857a641c1160de9903045817e4c1b94205aa702fc981821c3bb3a057ad130448366a42c11205e970f04385766c4b3520e08706cd4817a5c2c10e05c9b22fc88382141bf2205e9703042815eb41c1060d7ad03041816a943c10205c9f06ecd83727c0bb3605e9316d52856e844bf1e05e950ad52835eac5b54a059a70ef4a837e342bd2a05aa316ecc87669c2bf1a0dba10afc6817a4c3bb3215ba106cd38176641b74205e930aecc8172741bf160dc9d02fc58162a40bd26056a72efc4856e7c4af560daa30abd5815ab40bf1205f870ad51837a442b54605c9b0efc3837a441bf0e05d9702f4881726c2bf0a0db9f06fc2816e745b73e05c9b02fc18166940bf0205d9316f458b72644bd1e0dd950af47815ea43bd1a1d8a706eca83629c0bb2a057a90af4685668c4b5420de8d06d50815ea40bd1a056ab06e4c835aac0b93205e8b0adce8172546b92e25d9306f4583764c0bd1605b9b12cd1837a242b34605d910ef43875e9c4bd120dc970af4481
private lemma ok1 : checkRange wb1 3803 0 88 = true := by decide +kernel

end A223732Mod8H1

open A223732Mod8H1 in
theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R1_H1_R1.H1 := by
  intro n hnlo hnhi hmod
  by_cases h0 : n < 3803
  · exact checkRange_spec wb0 3003 0 100 ok0 (by decide) n (by omega) h0 hmod
  exact checkRange_spec wb1 3803 0 88 ok1 (by decide) n (by omega) (by omega) hmod
