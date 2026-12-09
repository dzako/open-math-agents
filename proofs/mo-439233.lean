import OMAStatements.S_mo_439233
import Mathlib

namespace E13C439233
open OMA.S_mo_439233

def pt : Fin 13 → (Fin 3 → ZMod 3) :=
  ![![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, 2], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
    ![1, 1, 1], ![1, 1, 2], ![1, 2, 0], ![1, 2, 1], ![1, 2, 2]]

theorem pt_inj : Function.Injective pt := by
  intro i j h
  have : ∀ i j : Fin 13, pt i = pt j → i = j := by decide +kernel
  exact this i j h

theorem pt_mem : ∀ i, pt i ∈ points := by decide +kernel

theorem pt_surj : ∀ v ∈ points, ∃ i, pt i = v := by decide +kernel

def incT (i j : Fin 13) : Bool := Nat.testBit 389515209005992732313513829080319019620122288333970 (13 * i.val + j.val)

theorem inc_iff : ∀ i j : Fin 13, OnLine (pt i) (pt j) ↔ incT i j = true := by decide +kernel

def lineT (a b : Fin 13) : Fin 13 :=
  ⟨(8084013907091943205023797047580581441221267232922332490419794877751115399548866508215490828400209468053228897223234725772061819653891969393374024503991816358884260311162349600152401758120 / 13 ^ (13 * a.val + b.val)) % 13, Nat.mod_lt _ (by norm_num)⟩

theorem line_ok : ∀ a b : Fin 13, a ≠ b → incT a (lineT a b) = true ∧ incT b (lineT a b) = true := by
  decide +kernel

def colT (a b c : Fin 13) : Bool := decide (a = b) || decide (a = c) || decide (b = c) || incT c (lineT a b)

theorem core : ∀ a b c : Fin 13, colT a b c = false → ∀ d : Fin 13, colT a b d = false →
    colT a c d = false → colT b c d = false → ∀ e : Fin 13, colT a b e = false →
    colT a c e = false → colT a d e = false → colT b c e = false → colT b d e = false →
    colT c d e = false → False := by
  decide +kernel

theorem no3 (A : Finset (Fin 3 → ZMod 3))
    (hline : ∀ w ∈ points, (A.filter (fun v => OnLine v w)).card ≤ 2)
    (x y z : Fin 13) (hx : pt x ∈ A) (hy : pt y ∈ A) (hz : pt z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : colT x y z = false := by
  by_contra h
  have h1 : incT z (lineT x y) = true := by
    simpa [colT, hxy, hxz, hyz] using h
  obtain ⟨h2, h3⟩ := line_ok x y hxy
  have hsub : ({pt x, pt y, pt z} : Finset (Fin 3 → ZMod 3)) ⊆
      A.filter (fun v => OnLine v (pt (lineT x y))) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hx, (inc_iff _ _).mpr h2⟩
    · exact Finset.mem_filter.mpr ⟨hy, (inc_iff _ _).mpr h3⟩
    · exact Finset.mem_filter.mpr ⟨hz, (inc_iff _ _).mpr h1⟩
  have h3c : ({pt x, pt y, pt z} : Finset (Fin 3 → ZMod 3)).card = 3 :=
    Finset.card_eq_three.mpr ⟨pt x, pt y, pt z, pt_inj.ne hxy, pt_inj.ne hxz, pt_inj.ne hyz, rfl⟩
  have := Finset.card_le_card hsub
  have := hline _ (pt_mem (lineT x y))
  omega

theorem main_aux : ∀ A : Finset (Fin 3 → ZMod 3), IsArc A → A.card ≤ 4 := by
  intro A ⟨hsub, hline⟩
  by_contra hc
  push Not at hc
  set S := (Finset.univ : Finset (Fin 13)).filter (fun i => pt i ∈ A) with hS
  have hA : A = S.image pt := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, rfl⟩ := pt_surj v (hsub hv)
      exact Finset.mem_image.mpr ⟨i, by simp [hS, hv], rfl⟩
    · intro hv
      simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨i, hi, rfl⟩ := hv
      exact hi
  have hcard : S.card = A.card := by
    rw [hA, Finset.card_image_of_injective _ pt_inj]
  have memS : ∀ i ∈ S, pt i ∈ A := by
    intro i hi
    simp only [hS, Finset.mem_filter] at hi
    exact hi.2
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp hT
  obtain ⟨b, t2, hbt, rfl, ht2⟩ := Finset.card_eq_succ.mp ht
  obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.mp ht2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat hbt
  obtain ⟨hab, hac, had, hae⟩ := hat
  obtain ⟨hbc, hbd, hbe⟩ := hbt
  have ha := memS a (hTS (by simp))
  have hb := memS b (hTS (by simp))
  have hc1 := memS c (hTS (by simp))
  have hd := memS d (hTS (by simp))
  have he := memS e (hTS (by simp))
  exact core a b c (no3 A hline _ _ _ ha hb hc1 hab hac hbc) d
    (no3 A hline _ _ _ ha hb hd hab had hbd) (no3 A hline _ _ _ ha hc1 hd hac had hcd)
    (no3 A hline _ _ _ hb hc1 hd hbc hbd hcd) e
    (no3 A hline _ _ _ ha hb he hab hae hbe) (no3 A hline _ _ _ ha hc1 he hac hae hce)
    (no3 A hline _ _ _ ha hd he had hae hde) (no3 A hline _ _ _ hb hc1 he hbc hbe hce)
    (no3 A hline _ _ _ hb hd he hbd hbe hde) (no3 A hline _ _ _ hc1 hd he hcd hce hde)

end E13C439233

theorem OMA.solution : type_of% @OMA.S_mo_439233.main := E13C439233.main_aux
