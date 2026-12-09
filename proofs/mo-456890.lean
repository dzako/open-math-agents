import OMAStatements.S_mo_456890
import Mathlib

open OMA.S_mo_456890

namespace MO456890L

def hl (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

lemma hl_isLine (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : IsLine (hl a b c) := ⟨a, b, c, h, rfl⟩

lemma line_unique {l l' : Set (ℝ × ℝ)} (hl : IsLine l) (hl' : IsLine l') {x y : ℝ × ℝ}
    (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) (hx' : x ∈ l') (hy' : y ∈ l') : l = l' := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  obtain ⟨a', b', c', hab', rfl⟩ := hl'
  simp only [Set.mem_setOf_eq] at hx hy hx' hy'
  have h1 : a * (x.1 - y.1) + b * (x.2 - y.2) = 0 := by linarith
  have h2 : a' * (x.1 - y.1) + b' * (x.2 - y.2) = 0 := by linarith
  have hd : x.1 - y.1 ≠ 0 ∨ x.2 - y.2 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hxy
    exact Prod.ext (by linarith [hcon.1]) (by linarith [hcon.2])
  have hcross : a * b' - a' * b = 0 := by
    rcases hd with hd | hd
    · have : (a * b' - a' * b) * (x.1 - y.1) = 0 := by
        have e1 : a * (x.1 - y.1) = - (b * (x.2 - y.2)) := by linarith
        have e2 : a' * (x.1 - y.1) = - (b' * (x.2 - y.2)) := by linarith
        calc (a * b' - a' * b) * (x.1 - y.1) = b' * (a * (x.1 - y.1)) - b * (a' * (x.1 - y.1)) := by ring
          _ = 0 := by rw [e1, e2]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hd
    · have : (a * b' - a' * b) * (x.2 - y.2) = 0 := by
        have e1 : b * (x.2 - y.2) = - (a * (x.1 - y.1)) := by linarith
        have e2 : b' * (x.2 - y.2) = - (a' * (x.1 - y.1)) := by linarith
        calc (a * b' - a' * b) * (x.2 - y.2) = a * (b' * (x.2 - y.2)) - a' * (b * (x.2 - y.2)) := by ring
          _ = 0 := by rw [e1, e2]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hd
  have key : ∀ (a b c a' b' c' : ℝ), (a ≠ 0 ∨ b ≠ 0) → a * b' - a' * b = 0 →
      a * x.1 + b * x.2 = c → a' * x.1 + b' * x.2 = c' →
      ∀ p : ℝ × ℝ, a * p.1 + b * p.2 = c → a' * p.1 + b' * p.2 = c' := by
    intro a b c a' b' c' hab hc ha hb p hp
    have hu : a * (p.1 - x.1) + b * (p.2 - x.2) = 0 := by linarith
    have : a' * (p.1 - x.1) + b' * (p.2 - x.2) = 0 := by
      rcases hab with h | h
      · have : a * (a' * (p.1 - x.1) + b' * (p.2 - x.2)) = 0 := by
          calc a * (a' * (p.1 - x.1) + b' * (p.2 - x.2))
              = a' * (a * (p.1 - x.1) + b * (p.2 - x.2)) + (a * b' - a' * b) * (p.2 - x.2) := by ring
            _ = 0 := by rw [hu, hc]; ring
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h
        · exact h'
      · have : b * (a' * (p.1 - x.1) + b' * (p.2 - x.2)) = 0 := by
          calc b * (a' * (p.1 - x.1) + b' * (p.2 - x.2))
              = b' * (a * (p.1 - x.1) + b * (p.2 - x.2)) - (a * b' - a' * b) * (p.1 - x.1) := by ring
            _ = 0 := by rw [hu, hc]; ring
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' h
        · exact h'
    linarith
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · exact key a b c a' b' c' hab hcross hx hx' p
  · refine key a' b' c' a b c hab' (by linarith) hx' hx p

lemma phi_mono {L L' : Set (Set (ℝ × ℝ))} (h : L ⊆ L') : phi L ⊆ phi L' := by
  intro l hl
  obtain ⟨hl1, x, hx, y, hy, hne, hxl, hyl⟩ := hl
  refine ⟨hl1, x, ?_, y, ?_, hne, hxl, hyl⟩
  · obtain ⟨l₁, h1, l₂, h2, h3, h4, h5⟩ := hx
    exact ⟨l₁, h h1, l₂, h h2, h3, h4, h5⟩
  · obtain ⟨l₁, h1, l₂, h2, h3, h4, h5⟩ := hy
    exact ⟨l₁, h h1, l₂, h h2, h3, h4, h5⟩

lemma mem_pts {S : Set (Set (ℝ × ℝ))} {l₁ l₂ : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h1 : l₁ ∈ S) (h2 : l₂ ∈ S) (hne : l₁ ≠ l₂) (hp1 : p ∈ l₁) (hp2 : p ∈ l₂) : p ∈ pts S :=
  ⟨l₁, h1, l₂, h2, hne, hp1, hp2⟩

lemma mem_phi {S : Set (Set (ℝ × ℝ))} {l : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hl : IsLine l)
    (hx : x ∈ pts S) (hy : y ∈ pts S) (hne : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l) : l ∈ phi S :=
  ⟨hl, x, hx, y, hy, hne, hxl, hyl⟩

lemma ne_of_pt {A B : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hA : p ∈ A) (hB : p ∉ B) : A ≠ B :=
  fun h => hB (h ▸ hA)

lemma fin_pts {F : Set (Set (ℝ × ℝ))} (hF : F.Finite) (hL : ∀ l ∈ F, IsLine l) : (pts F).Finite := by
  have : pts F ⊆ ⋃ l₁ ∈ F, ⋃ l₂ ∈ F, {p | l₁ ≠ l₂ ∧ p ∈ l₁ ∧ p ∈ l₂} := by
    intro p ⟨l₁, h1, l₂, h2, h3, h4, h5⟩
    simp only [Set.mem_iUnion]
    exact ⟨l₁, h1, l₂, h2, h3, h4, h5⟩
  refine Set.Finite.subset ?_ this
  refine hF.biUnion (fun l₁ h1 => hF.biUnion (fun l₂ h2 => ?_))
  apply Set.Subsingleton.finite
  intro p hp q hq
  by_contra hpq
  exact hp.1 (line_unique (hL l₁ h1) (hL l₂ h2) hpq hp.2.1 hq.2.1 hp.2.2 hq.2.2)

lemma fin_lns {E : Set (ℝ × ℝ)} (hE : E.Finite) : (lns E).Finite := by
  classical
  let f : (ℝ × ℝ) × (ℝ × ℝ) → Set (ℝ × ℝ) := fun xy =>
    if h : ∃ l, IsLine l ∧ xy.1 ∈ l ∧ xy.2 ∈ l then h.choose else ∅
  have : lns E ⊆ f '' (E ×ˢ E) := by
    intro l ⟨hl, x, hx, y, hy, hne, hxl, hyl⟩
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    have h : ∃ l, IsLine l ∧ (x, y).1 ∈ l ∧ (x, y).2 ∈ l := ⟨l, hl, hxl, hyl⟩
    simp only [f, dif_pos h]
    have hs := h.choose_spec
    exact line_unique hs.1 hl hne hs.2.1 hs.2.2 hxl hyl
  exact Set.Finite.subset (Set.Finite.image _ (hE.prod hE)) this

lemma fin_phi {F : Set (Set (ℝ × ℝ))} (hF : F.Finite) (hL : ∀ l ∈ F, IsLine l) : (phi F).Finite :=
  fin_lns (fin_pts hF hL)

lemma iter_prop (L : Set (Set (ℝ × ℝ))) (hF : L.Finite) (hL : ∀ l ∈ L, IsLine l) (k : ℕ) :
    (phi^[k] L).Finite ∧ ∀ l ∈ phi^[k] L, IsLine l := by
  induction k with
  | zero => exact ⟨hF, hL⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fin_phi ih.1 ih.2, fun l hl => hl.1⟩

def V (m : ℕ) : Set (ℝ × ℝ) := hl 1 0 (m : ℝ)
def H (j : ℝ) : Set (ℝ × ℝ) := hl 0 1 j

lemma V_inj : Function.Injective V := by
  intro m m' h
  have : ((m : ℝ), (0 : ℝ)) ∈ V m' := by
    rw [← h]; simp [V, hl]
  simp [V, hl] at this
  exact_mod_cast this

lemma V_isLine (m : ℕ) : IsLine (V m) := hl_isLine _ _ _ (Or.inl one_ne_zero)
lemma H_isLine (j : ℝ) : IsLine (H j) := hl_isLine _ _ _ (Or.inr one_ne_zero)

def L0 : Set (Set (ℝ × ℝ)) := {H 0, H 1, H 2, V 0, V 1}

lemma V_ne_H (m : ℕ) (j : ℝ) : V m ≠ H j := by
  by_cases h : j = 0
  · exact ne_of_pt (p := ((m : ℝ), 1)) (by simp [V, hl]) (by simp [H, hl, h])
  · exact ne_of_pt (p := ((m : ℝ), 0)) (by simp [V, hl]) (by simp [H, hl]; exact fun e => h e.symm)

lemma H_ne (j j' : ℝ) (h : j ≠ j') : H j ≠ H j' :=
  ne_of_pt (p := (0, j)) (by simp [H, hl]) (by simp [H, hl]; exact h)

lemma V_ne (m m' : ℕ) (h : m ≠ m') : V m ≠ V m' := fun e => h (V_inj e)

lemma L0_sub : L0 ⊆ phi L0 := by
  have hV0 : V 0 ∈ L0 := by simp [L0]
  have hV1 : V 1 ∈ L0 := by simp [L0]
  have hH0 : H 0 ∈ L0 := by simp [L0]
  have hH1 : H 1 ∈ L0 := by simp [L0]
  have hH2 : H 2 ∈ L0 := by simp [L0]
  have pt : ∀ (i : ℕ) (j : ℝ), V i ∈ L0 → H j ∈ L0 → ((i : ℝ), j) ∈ pts L0 := by
    intro i j hi hj
    exact mem_pts hi hj (V_ne_H i j) (by simp [V, hl]) (by simp [H, hl])
  intro l hl
  simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact mem_phi (H_isLine 0) (pt 0 0 hV0 hH0) (pt 1 0 hV1 hH0) (by simp) (by simp [H, hl]) (by simp [H, hl])
  · exact mem_phi (H_isLine 1) (pt 0 1 hV0 hH1) (pt 1 1 hV1 hH1) (by simp) (by simp [H, hl]) (by simp [H, hl])
  · exact mem_phi (H_isLine 2) (pt 0 2 hV0 hH2) (pt 1 2 hV1 hH2) (by simp) (by simp [H, hl]) (by simp [H, hl])
  · exact mem_phi (V_isLine 0) (pt 0 0 hV0 hH0) (pt 0 1 hV0 hH1) (by simp) (by simp [V, hl]) (by simp [V, hl])
  · exact mem_phi (V_isLine 1) (pt 1 0 hV1 hH0) (pt 1 1 hV1 hH1) (by simp) (by simp [V, hl]) (by simp [V, hl])

lemma iter_sub (k : ℕ) : L0 ⊆ phi^[k] L0 := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact L0_sub.trans (phi_mono ih)

lemma step (S : Set (Set (ℝ × ℝ))) (hS : phi S ⊆ S) (h0 : H 0 ∈ S) (h1 : H 1 ∈ S) (h2 : H 2 ∈ S)
    (m : ℕ) (hm : V m ∈ S) (hm1 : V (m + 1) ∈ S) : V (m + 2) ∈ S := by
  set mf : ℝ := (m : ℝ) with hmf
  have hVm : ∀ j : ℝ, H j ∈ S → (mf, j) ∈ pts S := fun j hj =>
    mem_pts hm hj (V_ne_H m j) (by simp [V, hl, hmf]) (by simp [H, hl])
  have hVm1 : ∀ j : ℝ, H j ∈ S → (mf + 1, j) ∈ pts S := fun j hj =>
    mem_pts hm1 hj (V_ne_H (m+1) j) (by simp [V, hl, hmf]) (by simp [H, hl])
  -- line y = x - m
  set m1 : Set (ℝ × ℝ) := hl (-1) 1 (-mf) with hm1d
  have m1S : m1 ∈ S := hS (mem_phi (hl_isLine _ _ _ (Or.inl (by norm_num))) (hVm 0 h0) (hVm1 1 h1)
    (by simp) (by simp [hm1d, hl]) (by simp [hm1d, hl]; try ring))
  set m2 : Set (ℝ × ℝ) := hl 1 1 (mf + 2) with hm2d
  have m2S : m2 ∈ S := hS (mem_phi (hl_isLine _ _ _ (Or.inl (by norm_num))) (hVm1 1 h1) (hVm 2 h2)
    (by simp) (by simp [hm2d, hl]; try ring) (by simp [hm2d, hl]; try ring))
  have p2 : (mf + 2, (2 : ℝ)) ∈ pts S := by
    refine mem_pts m1S h2 ?_ (by simp [hm1d, hl]; try ring) (by simp [H, hl])
    exact ne_of_pt (p := (mf, 0)) (by simp [hm1d, hl]) (by simp [H, hl])
  have p0 : (mf + 2, (0 : ℝ)) ∈ pts S := by
    refine mem_pts m2S h0 ?_ (by simp [hm2d, hl]) (by simp [H, hl])
    exact ne_of_pt (p := (mf + 1, 1)) (by simp [hm2d, hl]; try ring) (by simp [H, hl])
  refine hS (mem_phi (V_isLine (m+2)) p2 p0 (by simp) ?_ ?_)
  · simp [V, hl, hmf]
  · simp [V, hl, hmf]

end MO456890L

open MO456890L in
theorem OMA.solution : type_of% @OMA.S_mo_456890.main := by
  have hfin : L0.Finite := ((((Set.finite_singleton _).insert _).insert _).insert _).insert _
  have hlines : ∀ l ∈ L0, IsLine l := by
    intro l hl
    simp only [L0, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact H_isLine _
    · exact H_isLine _
    · exact H_isLine _
    · exact V_isLine _
    · exact V_isLine _
  refine ⟨L0, hfin, hlines, ?_⟩
  rintro ⟨K, hK⟩
  set S := phi^[K] L0 with hSd
  have hfix : phi S = S := by
    have := hK (K + 1) (Nat.le_succ K)
    rwa [Function.iterate_succ_apply'] at this
  have hsub : L0 ⊆ S := iter_sub K
  have h0 : H 0 ∈ S := hsub (by simp [L0])
  have h1 : H 1 ∈ S := hsub (by simp [L0])
  have h2 : H 2 ∈ S := hsub (by simp [L0])
  have hall : ∀ m : ℕ, V m ∈ S ∧ V (m + 1) ∈ S := by
    intro m
    induction m with
    | zero => exact ⟨hsub (by simp [L0]), hsub (by simp [L0])⟩
    | succ m ih => exact ⟨ih.2, step S hfix.le h0 h1 h2 m ih.1 ih.2⟩
  have hfS : S.Finite := (iter_prop L0 hfin hlines K).1
  have hinf : (Set.range V).Infinite := Set.infinite_range_of_injective V_inj
  exact hinf (hfS.subset (by rintro _ ⟨m, rfl⟩; exact (hall m).1))
