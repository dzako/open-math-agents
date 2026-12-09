import OMAStatements.S_oeis_a380962

namespace A380962Proof

-- ============================================================================
-- Part 1: Reduction from Fin 8 placements to 4 corner parameters and 8 * a n
-- ============================================================================

abbrev Vec4 := ℕ × ℕ × ℕ × ℕ
abbrev Vec5 := ℤ × ℤ × ℤ × ℤ × ℤ

def Valid (n : ℕ) (c : Vec4) : Prop :=
  0 < c.1 ∧ 0 < c.2.1 ∧ 0 < c.2.2.1 ∧ 0 < c.2.2.2 ∧
  c.1 + c.2.1 < n ∧ c.2.1 + c.2.2.1 < n ∧ c.2.2.1 + c.2.2.2 < n ∧ c.2.2.2 + c.1 < n

instance (n : ℕ) (c : Vec4) : Decidable (Valid n c) := by
  unfold Valid; infer_instance

def toPlacement (n : ℕ) (c : Vec4) (i : Fin 8) : ℕ :=
  match i.val with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | 3 => c.2.2.2
  | 4 => n - c.1 - c.2.1
  | 5 => n - c.2.1 - c.2.2.1
  | 6 => n - c.2.2.1 - c.2.2.2
  | _ => n - c.2.2.2 - c.1

def Box (n : ℕ) : Finset Vec4 :=
  (Finset.Ioo 0 n ×ˢ (Finset.Ioo 0 n ×ˢ (Finset.Ioo 0 n ×ˢ Finset.Ioo 0 n))).filter (fun c => Valid n c)

lemma mem_Box {n : ℕ} {c : Vec4} : c ∈ Box n ↔ Valid n c := by
  rcases c with ⟨c0, c1, c2, c3⟩
  simp only [Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
  unfold Valid; dsimp only
  constructor <;> intro h <;> omega

def Good (n : ℕ) : Finset Vec4 :=
  (Box n).filter (fun c => Function.Injective (toPlacement n c))

lemma mem_Good {n : ℕ} {c : Vec4} : c ∈ Good n ↔ Valid n c ∧ Function.Injective (toPlacement n c) := by
  simp only [Good, Finset.mem_filter, mem_Box]

lemma ncard_eq_card_Good (n : ℕ) :
    {f : Fin 8 → ℕ | OMA.S_oeis_a380962.IsPlacement n f}.ncard = (Good n).card := by
  have himg : (Good n : Set Vec4).image (toPlacement n) =
      {f : Fin 8 → ℕ | OMA.S_oeis_a380962.IsPlacement n f} := by
    ext f
    simp only [Set.mem_image, Finset.mem_coe, mem_Good, Set.mem_setOf_eq,
      OMA.S_oeis_a380962.IsPlacement]
    constructor
    · rintro ⟨⟨c0, c1, c2, c3⟩, ⟨hc, hinj⟩, rfl⟩
      dsimp only [Valid] at hc
      refine ⟨?_, hinj, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [toPlacement] <;> omega
      · simp [toPlacement]; omega
      · simp [toPlacement]; omega
      · simp [toPlacement]; omega
      · simp [toPlacement]; omega
    · rintro ⟨hpos, hinj, h0, h1, h2, h3⟩
      refine ⟨(f 0, f 1, f 2, f 3), ⟨?_, ?_⟩, ?_⟩
      · have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2; have p3 := hpos 3
        have p4 := hpos 4; have p5 := hpos 5; have p6 := hpos 6; have p7 := hpos 7
        dsimp only [Valid]; omega
      · have heq : toPlacement n (f 0, f 1, f 2, f 3) = f := by
          funext i; fin_cases i <;> simp [toPlacement] <;> omega
        rw [heq]; exact hinj
      · funext i; fin_cases i <;> simp [toPlacement] <;> omega
  have hinjOn : Set.InjOn (toPlacement n) (Good n : Set Vec4) := by
    intro c₁ _ c₂ _ h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1
    have h2 := congr_fun h 2; have h3 := congr_fun h 3
    simp only [toPlacement] at h0 h1 h2 h3
    rcases c₁ with ⟨a0, a1, a2, a3⟩; rcases c₂ with ⟨b0, b1, b2, b3⟩
    simp_all
  rw [← himg, Set.ncard_image_of_injOn hinjOn, Set.ncard_coe_finset]

def d4Vec (g : Fin 8) (c : Vec4) : Vec4 :=
  match g.val with
  | 0 => (c.1, c.2.1, c.2.2.1, c.2.2.2)
  | 1 => (c.2.1, c.2.2.1, c.2.2.2, c.1)
  | 2 => (c.2.2.1, c.2.2.2, c.1, c.2.1)
  | 3 => (c.2.2.2, c.1, c.2.1, c.2.2.1)
  | 4 => (c.1, c.2.2.2, c.2.2.1, c.2.1)
  | 5 => (c.2.2.2, c.2.2.1, c.2.1, c.1)
  | 6 => (c.2.2.1, c.2.1, c.1, c.2.2.2)
  | _ => (c.2.1, c.1, c.2.2.2, c.2.2.1)

def d4Vec5 (g : Fin 8) (x : Vec5) : Vec5 :=
  match g.val with
  | 0 => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
  | 1 => (x.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.2.2.2)
  | 2 => (x.2.2.1, x.2.2.2.1, x.1, x.2.1, x.2.2.2.2)
  | 3 => (x.2.2.2.1, x.1, x.2.1, x.2.2.1, x.2.2.2.2)
  | 4 => (x.1, x.2.2.2.1, x.2.2.1, x.2.1, x.2.2.2.2)
  | 5 => (x.2.2.2.1, x.2.2.1, x.2.1, x.1, x.2.2.2.2)
  | 6 => (x.2.2.1, x.2.1, x.1, x.2.2.2.1, x.2.2.2.2)
  | _ => (x.2.1, x.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)

def d4Row (g : Fin 8) (r : Vec5) : Vec5 :=
  match g.val with
  | 0 => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)
  | 1 => (r.2.2.2.1, r.1, r.2.1, r.2.2.1, r.2.2.2.2)
  | 2 => (r.2.2.1, r.2.2.2.1, r.1, r.2.1, r.2.2.2.2)
  | 3 => (r.2.1, r.2.2.1, r.2.2.2.1, r.1, r.2.2.2.2)
  | 4 => (r.1, r.2.2.2.1, r.2.2.1, r.2.1, r.2.2.2.2)
  | 5 => (r.2.2.2.1, r.2.2.1, r.2.1, r.1, r.2.2.2.2)
  | 6 => (r.2.2.1, r.2.1, r.1, r.2.2.2.1, r.2.2.2.2)
  | _ => (r.2.1, r.1, r.2.2.2.1, r.2.2.1, r.2.2.2.2)

def d4Inv (g : Fin 8) : Fin 8 :=
  match g.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | _ => ⟨7, by decide⟩

def d4Mul (g1 g2 : Fin 8) : Fin 8 :=
  match g1.val, g2.val with
  | 0, 0 => ⟨0, by decide⟩
  | 0, 1 => ⟨1, by decide⟩
  | 0, 2 => ⟨2, by decide⟩
  | 0, 3 => ⟨3, by decide⟩
  | 0, 4 => ⟨4, by decide⟩
  | 0, 5 => ⟨5, by decide⟩
  | 0, 6 => ⟨6, by decide⟩
  | 0, _ => ⟨7, by decide⟩
  | 1, 0 => ⟨1, by decide⟩
  | 1, 1 => ⟨2, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨0, by decide⟩
  | 1, 4 => ⟨5, by decide⟩
  | 1, 5 => ⟨6, by decide⟩
  | 1, 6 => ⟨7, by decide⟩
  | 1, _ => ⟨4, by decide⟩
  | 2, 0 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 2, 4 => ⟨6, by decide⟩
  | 2, 5 => ⟨7, by decide⟩
  | 2, 6 => ⟨4, by decide⟩
  | 2, _ => ⟨5, by decide⟩
  | 3, 0 => ⟨3, by decide⟩
  | 3, 1 => ⟨0, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨2, by decide⟩
  | 3, 4 => ⟨7, by decide⟩
  | 3, 5 => ⟨4, by decide⟩
  | 3, 6 => ⟨5, by decide⟩
  | 3, _ => ⟨6, by decide⟩
  | 4, 0 => ⟨4, by decide⟩
  | 4, 1 => ⟨7, by decide⟩
  | 4, 2 => ⟨6, by decide⟩
  | 4, 3 => ⟨5, by decide⟩
  | 4, 4 => ⟨0, by decide⟩
  | 4, 5 => ⟨3, by decide⟩
  | 4, 6 => ⟨2, by decide⟩
  | 4, _ => ⟨1, by decide⟩
  | 5, 0 => ⟨5, by decide⟩
  | 5, 1 => ⟨4, by decide⟩
  | 5, 2 => ⟨7, by decide⟩
  | 5, 3 => ⟨6, by decide⟩
  | 5, 4 => ⟨1, by decide⟩
  | 5, 5 => ⟨0, by decide⟩
  | 5, 6 => ⟨3, by decide⟩
  | 5, _ => ⟨2, by decide⟩
  | 6, 0 => ⟨6, by decide⟩
  | 6, 1 => ⟨5, by decide⟩
  | 6, 2 => ⟨4, by decide⟩
  | 6, 3 => ⟨7, by decide⟩
  | 6, 4 => ⟨2, by decide⟩
  | 6, 5 => ⟨1, by decide⟩
  | 6, 6 => ⟨0, by decide⟩
  | 6, _ => ⟨3, by decide⟩
  | _, 0 => ⟨7, by decide⟩
  | _, 1 => ⟨6, by decide⟩
  | _, 2 => ⟨5, by decide⟩
  | _, 3 => ⟨4, by decide⟩
  | _, 4 => ⟨3, by decide⟩
  | _, 5 => ⟨2, by decide⟩
  | _, 6 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

def d4Perm8 (g : Fin 8) (i : Fin 8) : Fin 8 :=
  match g.val, i.val with
  | 0, 0 => ⟨0, by decide⟩
  | 0, 1 => ⟨1, by decide⟩
  | 0, 2 => ⟨2, by decide⟩
  | 0, 3 => ⟨3, by decide⟩
  | 0, 4 => ⟨4, by decide⟩
  | 0, 5 => ⟨5, by decide⟩
  | 0, 6 => ⟨6, by decide⟩
  | 0, _ => ⟨7, by decide⟩
  | 1, 0 => ⟨1, by decide⟩
  | 1, 1 => ⟨2, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨0, by decide⟩
  | 1, 4 => ⟨5, by decide⟩
  | 1, 5 => ⟨6, by decide⟩
  | 1, 6 => ⟨7, by decide⟩
  | 1, _ => ⟨4, by decide⟩
  | 2, 0 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 2, 4 => ⟨6, by decide⟩
  | 2, 5 => ⟨7, by decide⟩
  | 2, 6 => ⟨4, by decide⟩
  | 2, _ => ⟨5, by decide⟩
  | 3, 0 => ⟨3, by decide⟩
  | 3, 1 => ⟨0, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | 3, 3 => ⟨2, by decide⟩
  | 3, 4 => ⟨7, by decide⟩
  | 3, 5 => ⟨4, by decide⟩
  | 3, 6 => ⟨5, by decide⟩
  | 3, _ => ⟨6, by decide⟩
  | 4, 0 => ⟨0, by decide⟩
  | 4, 1 => ⟨3, by decide⟩
  | 4, 2 => ⟨2, by decide⟩
  | 4, 3 => ⟨1, by decide⟩
  | 4, 4 => ⟨7, by decide⟩
  | 4, 5 => ⟨6, by decide⟩
  | 4, 6 => ⟨5, by decide⟩
  | 4, _ => ⟨4, by decide⟩
  | 5, 0 => ⟨3, by decide⟩
  | 5, 1 => ⟨2, by decide⟩
  | 5, 2 => ⟨1, by decide⟩
  | 5, 3 => ⟨0, by decide⟩
  | 5, 4 => ⟨6, by decide⟩
  | 5, 5 => ⟨5, by decide⟩
  | 5, 6 => ⟨4, by decide⟩
  | 5, _ => ⟨7, by decide⟩
  | 6, 0 => ⟨2, by decide⟩
  | 6, 1 => ⟨1, by decide⟩
  | 6, 2 => ⟨0, by decide⟩
  | 6, 3 => ⟨3, by decide⟩
  | 6, 4 => ⟨5, by decide⟩
  | 6, 5 => ⟨4, by decide⟩
  | 6, 6 => ⟨7, by decide⟩
  | 6, _ => ⟨6, by decide⟩
  | _, 0 => ⟨1, by decide⟩
  | _, 1 => ⟨0, by decide⟩
  | _, 2 => ⟨3, by decide⟩
  | _, 3 => ⟨2, by decide⟩
  | _, 4 => ⟨4, by decide⟩
  | _, 5 => ⟨7, by decide⟩
  | _, 6 => ⟨6, by decide⟩
  | _, _ => ⟨5, by decide⟩

lemma d4Vec_inv (g : Fin 8) (c : Vec4) : d4Vec (d4Inv g) (d4Vec g c) = c := by
  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl

lemma d4Vec_inv' (g : Fin 8) (c : Vec4) : d4Vec g (d4Vec (d4Inv g) c) = c := by
  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl

lemma d4Vec_valid {n : ℕ} (g : Fin 8) {c : Vec4} (hc : Valid n c) : Valid n (d4Vec g c) := by
  rcases c with ⟨c0, c1, c2, c3⟩; dsimp only [Valid] at hc ⊢
  fin_cases g <;> simp [d4Vec] <;> omega

lemma toPlacement_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) (i : Fin 8) :
    toPlacement n (d4Vec g c) i = toPlacement n c (d4Perm8 g i) := by
  rcases c with ⟨c0, c1, c2, c3⟩
  fin_cases g <;> fin_cases i <;> first | rfl | exact Nat.sub_right_comm ..

lemma d4Perm8_inv (g : Fin 8) (i : Fin 8) : d4Perm8 (d4Inv g) (d4Perm8 g i) = i := by
  revert g i; decide

lemma d4Perm8_inj (g : Fin 8) : Function.Injective (d4Perm8 g) := by
  intro i j h; have := congr_arg (d4Perm8 (d4Inv g)) h; simpa [d4Perm8_inv] using this

lemma d4Vec_mem_Good {n : ℕ} (g : Fin 8) {c : Vec4} (hc : c ∈ Good n) : d4Vec g c ∈ Good n := by
  rw [mem_Good] at hc ⊢
  refine ⟨d4Vec_valid g hc.1, ?_⟩
  intro i j h
  rw [toPlacement_d4Vec, toPlacement_d4Vec] at h
  exact d4Perm8_inj g (hc.2 h)

def CanonGood (n : ℕ) : Finset Vec4 :=
  (Good n).filter (fun c => c.1 < c.2.1 ∧ c.1 < c.2.2.1 ∧ c.1 < c.2.2.2 ∧ c.2.1 < c.2.2.2)

lemma card_Good_eq_eight_mul (n : ℕ) : (Good n).card = 8 * (CanonGood n).card := by
  have hbij : ((Finset.univ : Finset (Fin 8)) ×ˢ CanonGood n).card = (Good n).card := by
    apply Finset.card_bij (fun p _ => d4Vec p.1 p.2)
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter] at hp
      exact d4Vec_mem_Good p.1 hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter] at hp₁ hp₂
      rcases p₁ with ⟨g₁, ⟨a0, a1, a2, a3⟩⟩; rcases p₂ with ⟨g₂, ⟨b0, b1, b2, b3⟩⟩
      have h1 := hp₁.2; have h2 := hp₂.2; dsimp only at h1 h2
      have hg : g₁ = g₂ := by
        fin_cases g₁ <;> fin_cases g₂ <;> simp only [d4Vec, Prod.mk.injEq] at heq <;> first | rfl | omega
      subst hg
      have hc : (a0, a1, a2, a3) = (b0, b1, b2, b3) := by
        have := congr_arg (d4Vec (d4Inv g₁)) heq
        simpa [d4Vec_inv] using this
      exact Prod.ext rfl hc
    · intro c hc
      have hinj := (mem_Good.mp hc).2
      have h01 : c.1 ≠ c.2.1 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨1, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have h02 : c.1 ≠ c.2.2.1 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨2, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have h03 : c.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨0, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have h12 : c.2.1 ≠ c.2.2.1 := fun h => by have := hinj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨2, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have h13 : c.2.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨1, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have h23 : c.2.2.1 ≠ c.2.2.2 := fun h => by have := hinj (a₁ := ⟨2, by decide⟩) (a₂ := ⟨3, by decide⟩) (by simpa [toPlacement] using h); simp at this
      have hex : ∃ g : Fin 8, (d4Vec g c).1 < (d4Vec g c).2.1 ∧ (d4Vec g c).1 < (d4Vec g c).2.2.1 ∧
          (d4Vec g c).1 < (d4Vec g c).2.2.2 ∧ (d4Vec g c).2.1 < (d4Vec g c).2.2.2 := by
        rcases c with ⟨c0, c1, c2, c3⟩; dsimp only at h01 h02 h03 h12 h13 h23 ⊢
        by_cases c01 : c0 < c1 <;> by_cases c02 : c0 < c2 <;> by_cases c03 : c0 < c3 <;>
          by_cases c12 : c1 < c2 <;> by_cases c13 : c1 < c3 <;> by_cases c23 : c2 < c3
        all_goals first
          | exact ⟨⟨0, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨1, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨2, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨3, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨4, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨5, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨6, by decide⟩, by simp [d4Vec]; omega⟩
          | exact ⟨⟨7, by decide⟩, by simp [d4Vec]; omega⟩
          | omega
      rcases hex with ⟨g, hg⟩
      refine ⟨(d4Inv g, d4Vec g c), ?_, d4Vec_inv g c⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, CanonGood, Finset.mem_filter]
      exact ⟨d4Vec_mem_Good g hc, hg⟩
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

lemma eight_mul_a (n : ℕ) : (8 : ℤ) * OMA.S_oeis_a380962.a n = ((Good n).card : ℤ) := by
  unfold OMA.S_oeis_a380962.a
  rw [ncard_eq_card_Good, card_Good_eq_eight_mul, Nat.mul_div_cancel_left _ (by omega : 0 < 8)]
  push_cast; ring

-- ============================================================================
-- Part 2: Inclusion-Exclusion over 206 Flats & Collapse to 42 D_4 Orbits
-- ============================================================================

def dot5 (r x : Vec5) : ℤ :=
  r.1 * x.1 + r.2.1 * x.2.1 + r.2.2.1 * x.2.2.1 + r.2.2.2.1 * x.2.2.2.1 + r.2.2.2.2 * x.2.2.2.2

def toVec5 (n : ℕ) (c : Vec4) : Vec5 :=
  ((c.1 : ℤ), (c.2.1 : ℤ), (c.2.2.1 : ℤ), (c.2.2.2 : ℤ), (n : ℤ))

lemma toVec5_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) : toVec5 n (d4Vec g c) = d4Vec5 g (toVec5 n c) := by
  rcases c with ⟨c0, c1, c2, c3⟩; fin_cases g <;> rfl

lemma dot5_d4Row (g : Fin 8) (r x : Vec5) : dot5 (d4Row g r) x = dot5 r (d4Vec5 g x) := by
  rcases r with ⟨r0, r1, r2, r3, r4⟩; rcases x with ⟨x0, x1, x2, x3, x4⟩
  fin_cases g <;> simp [d4Row, d4Vec5, dot5] <;> ring

def pairVec (e : Fin 28) : Vec5 :=
  match e.val with
  | 0 => (1, -1, 0, 0, 0)
  | 1 => (1, 0, -1, 0, 0)
  | 2 => (1, 0, 0, -1, 0)
  | 3 => (2, 1, 0, 0, -1)
  | 4 => (1, 1, 1, 0, -1)
  | 5 => (1, 0, 1, 1, -1)
  | 6 => (2, 0, 0, 1, -1)
  | 7 => (0, 1, -1, 0, 0)
  | 8 => (0, 1, 0, -1, 0)
  | 9 => (1, 2, 0, 0, -1)
  | 10 => (0, 2, 1, 0, -1)
  | 11 => (0, 1, 1, 1, -1)
  | 12 => (1, 1, 0, 1, -1)
  | 13 => (0, 0, 1, -1, 0)
  | 14 => (1, 1, 1, 0, -1)
  | 15 => (0, 1, 2, 0, -1)
  | 16 => (0, 0, 2, 1, -1)
  | 17 => (1, 0, 1, 1, -1)
  | 18 => (1, 1, 0, 1, -1)
  | 19 => (0, 1, 1, 1, -1)
  | 20 => (0, 0, 1, 2, -1)
  | 21 => (1, 0, 0, 2, -1)
  | 22 => (-1, 0, 1, 0, 0)
  | 23 => (-1, -1, 1, 1, 0)
  | 24 => (0, -1, 0, 1, 0)
  | 25 => (0, -1, 0, 1, 0)
  | 26 => (1, -1, -1, 1, 0)
  | _ => (1, 0, -1, 0, 0)

def pairEndpoints (e : Fin 28) : Fin 8 × Fin 8 :=
  match e.val with
  | 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | 2 => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | 3 => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | 4 => (⟨0, by decide⟩, ⟨5, by decide⟩)
  | 5 => (⟨0, by decide⟩, ⟨6, by decide⟩)
  | 6 => (⟨0, by decide⟩, ⟨7, by decide⟩)
  | 7 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 8 => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | 9 => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨5, by decide⟩)
  | 11 => (⟨1, by decide⟩, ⟨6, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨7, by decide⟩)
  | 13 => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | 14 => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | 15 => (⟨2, by decide⟩, ⟨5, by decide⟩)
  | 16 => (⟨2, by decide⟩, ⟨6, by decide⟩)
  | 17 => (⟨2, by decide⟩, ⟨7, by decide⟩)
  | 18 => (⟨3, by decide⟩, ⟨4, by decide⟩)
  | 19 => (⟨3, by decide⟩, ⟨5, by decide⟩)
  | 20 => (⟨3, by decide⟩, ⟨6, by decide⟩)
  | 21 => (⟨3, by decide⟩, ⟨7, by decide⟩)
  | 22 => (⟨4, by decide⟩, ⟨5, by decide⟩)
  | 23 => (⟨4, by decide⟩, ⟨6, by decide⟩)
  | 24 => (⟨4, by decide⟩, ⟨7, by decide⟩)
  | 25 => (⟨5, by decide⟩, ⟨6, by decide⟩)
  | 26 => (⟨5, by decide⟩, ⟨7, by decide⟩)
  | _ => (⟨6, by decide⟩, ⟨7, by decide⟩)

def actPair (g : Fin 8) (e : Fin 28) : Fin 28 :=
  match g.val, e.val with
  | 0, 0 => ⟨0, by decide⟩
  | 0, 1 => ⟨1, by decide⟩
  | 0, 2 => ⟨2, by decide⟩
  | 0, 3 => ⟨3, by decide⟩
  | 0, 4 => ⟨4, by decide⟩
  | 0, 5 => ⟨5, by decide⟩
  | 0, 6 => ⟨6, by decide⟩
  | 0, 7 => ⟨7, by decide⟩
  | 0, 8 => ⟨8, by decide⟩
  | 0, 9 => ⟨9, by decide⟩
  | 0, 10 => ⟨10, by decide⟩
  | 0, 11 => ⟨11, by decide⟩
  | 0, 12 => ⟨12, by decide⟩
  | 0, 13 => ⟨13, by decide⟩
  | 0, 14 => ⟨14, by decide⟩
  | 0, 15 => ⟨15, by decide⟩
  | 0, 16 => ⟨16, by decide⟩
  | 0, 17 => ⟨17, by decide⟩
  | 0, 18 => ⟨18, by decide⟩
  | 0, 19 => ⟨19, by decide⟩
  | 0, 20 => ⟨20, by decide⟩
  | 0, 21 => ⟨21, by decide⟩
  | 0, 22 => ⟨22, by decide⟩
  | 0, 23 => ⟨23, by decide⟩
  | 0, 24 => ⟨24, by decide⟩
  | 0, 25 => ⟨25, by decide⟩
  | 0, 26 => ⟨26, by decide⟩
  | 0, _ => ⟨27, by decide⟩
  | 1, 0 => ⟨7, by decide⟩
  | 1, 1 => ⟨8, by decide⟩
  | 1, 2 => ⟨0, by decide⟩
  | 1, 3 => ⟨10, by decide⟩
  | 1, 4 => ⟨11, by decide⟩
  | 1, 5 => ⟨12, by decide⟩
  | 1, 6 => ⟨9, by decide⟩
  | 1, 7 => ⟨13, by decide⟩
  | 1, 8 => ⟨1, by decide⟩
  | 1, 9 => ⟨15, by decide⟩
  | 1, 10 => ⟨16, by decide⟩
  | 1, 11 => ⟨17, by decide⟩
  | 1, 12 => ⟨14, by decide⟩
  | 1, 13 => ⟨2, by decide⟩
  | 1, 14 => ⟨19, by decide⟩
  | 1, 15 => ⟨20, by decide⟩
  | 1, 16 => ⟨21, by decide⟩
  | 1, 17 => ⟨18, by decide⟩
  | 1, 18 => ⟨4, by decide⟩
  | 1, 19 => ⟨5, by decide⟩
  | 1, 20 => ⟨6, by decide⟩
  | 1, 21 => ⟨3, by decide⟩
  | 1, 22 => ⟨25, by decide⟩
  | 1, 23 => ⟨26, by decide⟩
  | 1, 24 => ⟨22, by decide⟩
  | 1, 25 => ⟨27, by decide⟩
  | 1, 26 => ⟨23, by decide⟩
  | 1, _ => ⟨24, by decide⟩
  | 2, 0 => ⟨13, by decide⟩
  | 2, 1 => ⟨1, by decide⟩
  | 2, 2 => ⟨7, by decide⟩
  | 2, 3 => ⟨16, by decide⟩
  | 2, 4 => ⟨17, by decide⟩
  | 2, 5 => ⟨14, by decide⟩
  | 2, 6 => ⟨15, by decide⟩
  | 2, 7 => ⟨2, by decide⟩
  | 2, 8 => ⟨8, by decide⟩
  | 2, 9 => ⟨20, by decide⟩
  | 2, 10 => ⟨21, by decide⟩
  | 2, 11 => ⟨18, by decide⟩
  | 2, 12 => ⟨19, by decide⟩
  | 2, 13 => ⟨0, by decide⟩
  | 2, 14 => ⟨5, by decide⟩
  | 2, 15 => ⟨6, by decide⟩
  | 2, 16 => ⟨3, by decide⟩
  | 2, 17 => ⟨4, by decide⟩
  | 2, 18 => ⟨11, by decide⟩
  | 2, 19 => ⟨12, by decide⟩
  | 2, 20 => ⟨9, by decide⟩
  | 2, 21 => ⟨10, by decide⟩
  | 2, 22 => ⟨27, by decide⟩
  | 2, 23 => ⟨23, by decide⟩
  | 2, 24 => ⟨25, by decide⟩
  | 2, 25 => ⟨24, by decide⟩
  | 2, 26 => ⟨26, by decide⟩
  | 2, _ => ⟨22, by decide⟩
  | 3, 0 => ⟨2, by decide⟩
  | 3, 1 => ⟨8, by decide⟩
  | 3, 2 => ⟨13, by decide⟩
  | 3, 3 => ⟨21, by decide⟩
  | 3, 4 => ⟨18, by decide⟩
  | 3, 5 => ⟨19, by decide⟩
  | 3, 6 => ⟨20, by decide⟩
  | 3, 7 => ⟨0, by decide⟩
  | 3, 8 => ⟨1, by decide⟩
  | 3, 9 => ⟨6, by decide⟩
  | 3, 10 => ⟨3, by decide⟩
  | 3, 11 => ⟨4, by decide⟩
  | 3, 12 => ⟨5, by decide⟩
  | 3, 13 => ⟨7, by decide⟩
  | 3, 14 => ⟨12, by decide⟩
  | 3, 15 => ⟨9, by decide⟩
  | 3, 16 => ⟨10, by decide⟩
  | 3, 17 => ⟨11, by decide⟩
  | 3, 18 => ⟨17, by decide⟩
  | 3, 19 => ⟨14, by decide⟩
  | 3, 20 => ⟨15, by decide⟩
  | 3, 21 => ⟨16, by decide⟩
  | 3, 22 => ⟨24, by decide⟩
  | 3, 23 => ⟨26, by decide⟩
  | 3, 24 => ⟨27, by decide⟩
  | 3, 25 => ⟨22, by decide⟩
  | 3, 26 => ⟨23, by decide⟩
  | 3, _ => ⟨25, by decide⟩
  | 4, 0 => ⟨2, by decide⟩
  | 4, 1 => ⟨1, by decide⟩
  | 4, 2 => ⟨0, by decide⟩
  | 4, 3 => ⟨6, by decide⟩
  | 4, 4 => ⟨5, by decide⟩
  | 4, 5 => ⟨4, by decide⟩
  | 4, 6 => ⟨3, by decide⟩
  | 4, 7 => ⟨13, by decide⟩
  | 4, 8 => ⟨8, by decide⟩
  | 4, 9 => ⟨21, by decide⟩
  | 4, 10 => ⟨20, by decide⟩
  | 4, 11 => ⟨19, by decide⟩
  | 4, 12 => ⟨18, by decide⟩
  | 4, 13 => ⟨7, by decide⟩
  | 4, 14 => ⟨17, by decide⟩
  | 4, 15 => ⟨16, by decide⟩
  | 4, 16 => ⟨15, by decide⟩
  | 4, 17 => ⟨14, by decide⟩
  | 4, 18 => ⟨12, by decide⟩
  | 4, 19 => ⟨11, by decide⟩
  | 4, 20 => ⟨10, by decide⟩
  | 4, 21 => ⟨9, by decide⟩
  | 4, 22 => ⟨27, by decide⟩
  | 4, 23 => ⟨26, by decide⟩
  | 4, 24 => ⟨24, by decide⟩
  | 4, 25 => ⟨25, by decide⟩
  | 4, 26 => ⟨23, by decide⟩
  | 4, _ => ⟨22, by decide⟩
  | 5, 0 => ⟨13, by decide⟩
  | 5, 1 => ⟨8, by decide⟩
  | 5, 2 => ⟨2, by decide⟩
  | 5, 3 => ⟨20, by decide⟩
  | 5, 4 => ⟨19, by decide⟩
  | 5, 5 => ⟨18, by decide⟩
  | 5, 6 => ⟨21, by decide⟩
  | 5, 7 => ⟨7, by decide⟩
  | 5, 8 => ⟨1, by decide⟩
  | 5, 9 => ⟨16, by decide⟩
  | 5, 10 => ⟨15, by decide⟩
  | 5, 11 => ⟨14, by decide⟩
  | 5, 12 => ⟨17, by decide⟩
  | 5, 13 => ⟨0, by decide⟩
  | 5, 14 => ⟨11, by decide⟩
  | 5, 15 => ⟨10, by decide⟩
  | 5, 16 => ⟨9, by decide⟩
  | 5, 17 => ⟨12, by decide⟩
  | 5, 18 => ⟨5, by decide⟩
  | 5, 19 => ⟨4, by decide⟩
  | 5, 20 => ⟨3, by decide⟩
  | 5, 21 => ⟨6, by decide⟩
  | 5, 22 => ⟨25, by decide⟩
  | 5, 23 => ⟨23, by decide⟩
  | 5, 24 => ⟨27, by decide⟩
  | 5, 25 => ⟨22, by decide⟩
  | 5, 26 => ⟨26, by decide⟩
  | 5, _ => ⟨24, by decide⟩
  | 6, 0 => ⟨7, by decide⟩
  | 6, 1 => ⟨1, by decide⟩
  | 6, 2 => ⟨13, by decide⟩
  | 6, 3 => ⟨15, by decide⟩
  | 6, 4 => ⟨14, by decide⟩
  | 6, 5 => ⟨17, by decide⟩
  | 6, 6 => ⟨16, by decide⟩
  | 6, 7 => ⟨0, by decide⟩
  | 6, 8 => ⟨8, by decide⟩
  | 6, 9 => ⟨10, by decide⟩
  | 6, 10 => ⟨9, by decide⟩
  | 6, 11 => ⟨12, by decide⟩
  | 6, 12 => ⟨11, by decide⟩
  | 6, 13 => ⟨2, by decide⟩
  | 6, 14 => ⟨4, by decide⟩
  | 6, 15 => ⟨3, by decide⟩
  | 6, 16 => ⟨6, by decide⟩
  | 6, 17 => ⟨5, by decide⟩
  | 6, 18 => ⟨19, by decide⟩
  | 6, 19 => ⟨18, by decide⟩
  | 6, 20 => ⟨21, by decide⟩
  | 6, 21 => ⟨20, by decide⟩
  | 6, 22 => ⟨22, by decide⟩
  | 6, 23 => ⟨26, by decide⟩
  | 6, 24 => ⟨25, by decide⟩
  | 6, 25 => ⟨24, by decide⟩
  | 6, 26 => ⟨23, by decide⟩
  | 6, _ => ⟨27, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | _, 1 => ⟨8, by decide⟩
  | _, 2 => ⟨7, by decide⟩
  | _, 3 => ⟨9, by decide⟩
  | _, 4 => ⟨12, by decide⟩
  | _, 5 => ⟨11, by decide⟩
  | _, 6 => ⟨10, by decide⟩
  | _, 7 => ⟨2, by decide⟩
  | _, 8 => ⟨1, by decide⟩
  | _, 9 => ⟨3, by decide⟩
  | _, 10 => ⟨6, by decide⟩
  | _, 11 => ⟨5, by decide⟩
  | _, 12 => ⟨4, by decide⟩
  | _, 13 => ⟨13, by decide⟩
  | _, 14 => ⟨18, by decide⟩
  | _, 15 => ⟨21, by decide⟩
  | _, 16 => ⟨20, by decide⟩
  | _, 17 => ⟨19, by decide⟩
  | _, 18 => ⟨14, by decide⟩
  | _, 19 => ⟨17, by decide⟩
  | _, 20 => ⟨16, by decide⟩
  | _, 21 => ⟨15, by decide⟩
  | _, 22 => ⟨24, by decide⟩
  | _, 23 => ⟨23, by decide⟩
  | _, 24 => ⟨22, by decide⟩
  | _, 25 => ⟨27, by decide⟩
  | _, 26 => ⟨26, by decide⟩
  | _, _ => ⟨25, by decide⟩

lemma dot5_pairVec_iff {n : ℕ} {c : Vec4} (hc : Valid n c) (e : Fin 28) :
    dot5 (pairVec e) (toVec5 n c) = 0 ↔
      toPlacement n c (pairEndpoints e).1 = toPlacement n c (pairEndpoints e).2 := by
  rcases c with ⟨c0, c1, c2, c3⟩; dsimp only [Valid] at hc
  fin_cases e <;> simp [pairVec, pairEndpoints, dot5, toVec5, toPlacement] <;> omega

lemma dot5_pairVec_d4 (g : Fin 8) (e : Fin 28) (x : Vec5) :
    dot5 (pairVec e) (d4Vec5 g x) = 0 ↔ dot5 (pairVec (actPair g e)) x = 0 := by
  have h : d4Row g (pairVec e) = pairVec (actPair g e) ∨
      d4Row g (pairVec e) = (-(pairVec (actPair g e)).1, -(pairVec (actPair g e)).2.1,
        -(pairVec (actPair g e)).2.2.1, -(pairVec (actPair g e)).2.2.2.1, -(pairVec (actPair g e)).2.2.2.2) := by
    revert g e; decide
  rw [← dot5_d4Row]
  rcases h with h | h
  · rw [h]
  · rw [h]
    have hneg : dot5 (-(pairVec (actPair g e)).1, -(pairVec (actPair g e)).2.1,
        -(pairVec (actPair g e)).2.2.1, -(pairVec (actPair g e)).2.2.2.1, -(pairVec (actPair g e)).2.2.2.2) x =
        - dot5 (pairVec (actPair g e)) x := by unfold dot5; ring
    rw [hneg]; omega

-- Custom BitVec 28 builder (pure, fast kernel decide)
def mkMaskAux (f : Fin 28 → Bool) : ℕ → BitVec 28
  | 0 => 0
  | k + 1 =>
    let rest := mkMaskAux f k
    if h : k < 28 then
      if f ⟨k, h⟩ then rest ||| (BitVec.ofNat 28 1 <<< k) else rest
    else rest

def mkMask (f : Fin 28 → Bool) : BitVec 28 := mkMaskAux f 28

lemma shift_one_bit (k' i' : Fin 28) :
    (BitVec.ofNat 28 1 <<< k'.val)[i'.val] = decide (i'.val = k'.val) := by
  revert k' i'; decide

lemma getElem_mkMaskAux (f : Fin 28 → Bool) (m : ℕ) (i : ℕ) (hi : i < 28) :
    (mkMaskAux f m)[i] = if i < m then f ⟨i, hi⟩ else false := by
  induction m with
  | zero => simp [mkMaskAux]
  | succ k ih =>
    simp only [mkMaskAux]
    by_cases hk : k < 28
    · simp only [hk, dite_true]
      by_cases hfk : f ⟨k, hk⟩ = true
      · simp only [hfk, ite_true, BitVec.getElem_or, ih]
        have hshift : (BitVec.ofNat 28 1 <<< k)[i] = decide (i = k) := shift_one_bit ⟨k, hk⟩ ⟨i, hi⟩
        rw [hshift]
        by_cases hik : i = k
        · subst hik; simp [hfk]
        · have hlt : (i < k + 1) ↔ (i < k) := by omega
          simp [hik, hlt]
      · have hfk' : f ⟨k, hk⟩ = false := by cases hb : f ⟨k, hk⟩ <;> simp_all
        simp only [hfk', Bool.false_eq_true, ite_false, ih]
        by_cases hik : i = k
        · subst hik; simp [hfk']
        · have hlt : (i < k + 1) ↔ (i < k) := by omega
          simp [hlt]
    · simp only [hk, dite_false, ih]
      have h1 : i < k := by omega
      have h2 : i < k + 1 := by omega
      simp [h1, h2]

lemma getElem_mkMask (f : Fin 28 → Bool) (i : ℕ) (hi : i < 28) :
    (mkMask f)[i] = f ⟨i, hi⟩ := by
  simpa [mkMask, hi] using getElem_mkMaskAux f 28 i hi

lemma getElem_fin_mkMask (f : Fin 28 → Bool) (e : Fin 28) :
    (mkMask f)[e] = f e := getElem_mkMask f e.val e.isLt

def eqMask (n : ℕ) (c : Vec4) : BitVec 28 :=
  mkMask (fun e : Fin 28 => decide (dot5 (pairVec e) (toVec5 n c) = 0))

def actMask (g : Fin 8) (m : BitVec 28) : BitVec 28 :=
  mkMask (fun e : Fin 28 => m[actPair g e])

lemma eqMask_d4Vec (n : ℕ) (g : Fin 8) (c : Vec4) : eqMask n (d4Vec g c) = actMask g (eqMask n c) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [eqMask, actMask, getElem_mkMask, getElem_fin_mkMask, toVec5_d4Vec]
  exact decide_eq_decide.mpr (dot5_pairVec_d4 g ⟨i, hi⟩ (toVec5 n c))

lemma actPair_inv (g : Fin 8) (e : Fin 28) : actPair g (actPair (d4Inv g) e) = e := by
  revert g e; decide

lemma actPair_mul (a b : Fin 8) (e : Fin 28) : actPair b (actPair a e) = actPair (d4Mul a b) e := by
  revert a b e; decide

lemma actPair_zero (e : Fin 28) : actPair ⟨0, by decide⟩ e = e := by
  revert e; decide

lemma d4Mul_inv (g : Fin 8) : d4Mul g (d4Inv g) = ⟨0, by decide⟩ := by
  revert g; decide

lemma actMask_inv (g : Fin 8) (m : BitVec 28) : actMask (d4Inv g) (actMask g m) = m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [actMask, getElem_mkMask, getElem_fin_mkMask]
  exact congr_arg (fun e : Fin 28 => m[e]) (actPair_inv g ⟨i, hi⟩)

lemma actMask_mul (g1 g2 : Fin 8) (m : BitVec 28) : actMask g1 (actMask g2 m) = actMask (d4Mul g1 g2) m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [actMask, getElem_mkMask, getElem_fin_mkMask]
  exact congr_arg (fun e : Fin 28 => m[e]) (actPair_mul g1 g2 ⟨i, hi⟩)

lemma bitvec_sub_iff (a b : BitVec 28) :
    (a &&& b = a) ↔ ∀ e : Fin 28, a[e] = true → b[e] = true := by
  constructor
  · intro h e he
    have h1 : (a &&& b)[e.val] = a[e.val] := by rw [h]
    simp only [BitVec.getElem_and] at h1
    change a[e.val] = true at he
    change b[e.val] = true
    rw [he] at h1; simpa using h1
  · intro h
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and]
    cases ha : a[i] with
    | false => simp
    | true =>
      have hb : b[i] = true := h ⟨i, hi⟩ ha
      simp [hb]

lemma eqMask_eq_zero_iff {n : ℕ} {c : Vec4} (hc : Valid n c) :
    eqMask n c = 0 ↔ Function.Injective (toPlacement n c) := by
  constructor
  · intro hz i j hij
    by_contra hne
    have hpair : ∀ (a b : Fin 8), a ≠ b → ∃ e : Fin 28, pairEndpoints e = (a, b) ∨ pairEndpoints e = (b, a) := by decide
    rcases hpair i j hne with ⟨e, he | he⟩
    · have h0 : dot5 (pairVec e) (toVec5 n c) = 0 := (dot5_pairVec_iff hc e).mpr (by rw [he]; exact hij)
      have hb : (eqMask n c)[e.val] = true := by simp [eqMask, getElem_mkMask, h0]
      rw [hz] at hb; simp at hb
    · have h0 : dot5 (pairVec e) (toVec5 n c) = 0 := (dot5_pairVec_iff hc e).mpr (by rw [he]; exact hij.symm)
      have hb : (eqMask n c)[e.val] = true := by simp [eqMask, getElem_mkMask, h0]
      rw [hz] at hb; simp at hb
  · intro hinj
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [eqMask, getElem_mkMask]
    have hz0 : (0 : BitVec 28)[i] = false := by simp
    rw [hz0, decide_eq_false_iff_not]
    intro h0
    have heq := (dot5_pairVec_iff hc ⟨i, hi⟩).mp h0
    have hne : ∀ e : Fin 28, (pairEndpoints e).1 ≠ (pairEndpoints e).2 := by decide
    exact hne ⟨i, hi⟩ (hinj heq)

-- Pure Int Gaussian elimination (no Rat, no gcd, fast kernel decide)
def firstNZ (r : Vec5) : Option (Fin 5) :=
  if r.1 ≠ 0 then some 0
  else if r.2.1 ≠ 0 then some 1
  else if r.2.2.1 ≠ 0 then some 2
  else if r.2.2.2.1 ≠ 0 then some 3
  else if r.2.2.2.2 ≠ 0 then some 4
  else none

def get5 (r : Vec5) (p : Fin 5) : ℤ :=
  match p.val with | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2.1 | _ => r.2.2.2.2

lemma get5_firstNZ_ne_zero {r : Vec5} {p : Fin 5} (h : firstNZ r = some p) : get5 r p ≠ 0 := by
  unfold firstNZ at h
  split_ifs at h <;> cases h <;> simp_all [get5]

def elimOne (r v : Vec5) : Vec5 :=
  match firstNZ r with
  | none => v
  | some p =>
    let d := get5 r p
    let c := get5 v p
    if c = 0 then v
    else (d * v.1 - c * r.1, d * v.2.1 - c * r.2.1, d * v.2.2.1 - c * r.2.2.1,
          d * v.2.2.2.1 - c * r.2.2.2.1, d * v.2.2.2.2 - c * r.2.2.2.2)

lemma dot5_elimOne_eq_zero {r v x : Vec5} (hr : dot5 r x = 0) (hv : dot5 v x = 0) :
    dot5 (elimOne r v) x = 0 := by
  unfold elimOne
  cases h : firstNZ r with
  | none => exact hv
  | some p =>
    dsimp only
    split_ifs
    · exact hv
    · have : dot5 (get5 r p * v.1 - get5 v p * r.1, get5 r p * v.2.1 - get5 v p * r.2.1,
          get5 r p * v.2.2.1 - get5 v p * r.2.2.1, get5 r p * v.2.2.2.1 - get5 v p * r.2.2.2.1,
          get5 r p * v.2.2.2.2 - get5 v p * r.2.2.2.2) x = get5 r p * dot5 v x - get5 v p * dot5 r x := by
        unfold dot5; ring
      rw [this, hr, hv]; ring

lemma dot5_of_elimOne_eq_zero {r v x : Vec5} (hr : dot5 r x = 0) (he : dot5 (elimOne r v) x = 0) :
    dot5 v x = 0 := by
  unfold elimOne at he
  cases h : firstNZ r with
  | none => rw [h] at he; exact he
  | some p =>
    rw [h] at he; dsimp only at he
    split_ifs at he
    · exact he
    · have hd : get5 r p ≠ 0 := get5_firstNZ_ne_zero h
      have hlin : dot5 (get5 r p * v.1 - get5 v p * r.1, get5 r p * v.2.1 - get5 v p * r.2.1,
          get5 r p * v.2.2.1 - get5 v p * r.2.2.1, get5 r p * v.2.2.2.1 - get5 v p * r.2.2.2.1,
          get5 r p * v.2.2.2.2 - get5 v p * r.2.2.2.2) x = get5 r p * dot5 v x - get5 v p * dot5 r x := by
        unfold dot5; ring
      rw [hlin, hr] at he
      have hm : get5 r p * dot5 v x = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left hd

def elimTri (tri : List Vec5) (v : Vec5) : Vec5 :=
  tri.foldl (fun acc r => elimOne r acc) v

lemma dot5_elimTri_eq_zero (tri : List Vec5) (v x : Vec5)
    (ht : ∀ r ∈ tri, dot5 r x = 0) (hv : dot5 v x = 0) : dot5 (elimTri tri v) x = 0 := by
  induction tri generalizing v with
  | nil => exact hv
  | cons r rs ih =>
    simp only [elimTri, List.foldl_cons]
    exact ih (elimOne r v) (fun u hu => ht u (List.mem_cons_of_mem r hu))
      (dot5_elimOne_eq_zero (ht r List.mem_cons_self) hv)

lemma dot5_of_elimTri_eq_zero (tri : List Vec5) (v x : Vec5)
    (ht : ∀ r ∈ tri, dot5 r x = 0) (he : elimTri tri v = (0, 0, 0, 0, 0)) : dot5 v x = 0 := by
  induction tri generalizing v with
  | nil =>
    simp only [elimTri, List.foldl_nil] at he; rw [he]; simp [dot5]
  | cons r rs ih =>
    simp only [elimTri, List.foldl_cons] at he
    have h1 := ih (elimOne r v) (fun u hu => ht u (List.mem_cons_of_mem r hu)) he
    exact dot5_of_elimOne_eq_zero (ht r List.mem_cons_self) h1

def buildTri (rows : List Vec5) : List Vec5 :=
  rows.foldl (fun tri r => let w := elimTri tri r; if w == (0, 0, 0, 0, 0) then tri else tri ++ [w]) []

lemma dot5_buildTri_aux (rows tri : List Vec5) (x : Vec5)
    (ht : ∀ r ∈ tri, dot5 r x = 0) (hr : ∀ r ∈ rows, dot5 r x = 0) :
    ∀ u ∈ rows.foldl (fun t r => let w := elimTri t r; if w == (0, 0, 0, 0, 0) then t else t ++ [w]) tri,
      dot5 u x = 0 := by
  induction rows generalizing tri with
  | nil => simpa using ht
  | cons r rs ih =>
    simp only [List.foldl_cons]
    apply ih
    · intro u hu
      split_ifs at hu
      · exact ht u hu
      · simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact ht u hu
        · exact dot5_elimTri_eq_zero tri r x ht (hr r List.mem_cons_self)
    · exact fun u hu => hr u (List.mem_cons_of_mem r hu)

lemma dot5_buildTri (rows : List Vec5) (x : Vec5) (hr : ∀ r ∈ rows, dot5 r x = 0) :
    ∀ u ∈ buildTri rows, dot5 u x = 0 :=
  dot5_buildTri_aux rows [] x (by simp) hr

-- 42 D_4 orbit tables
def orbRows (r : Fin 42) : List Vec5 :=
  match r.val with
  | 0 => []
  | 1 => [(1, -1, 0, 0, 0)]
  | 2 => [(1, 0, -1, 0, 0)]
  | 3 => [(2, 1, 0, 0, -1)]
  | 4 => [(1, 1, 1, 0, -1)]
  | 5 => [(1, 1, -1, -1, 0)]
  | 6 => [(1, -1, 0, 0, 0), (0, 0, 1, -1, 0)]
  | 7 => [(1, 0, -1, 0, 0), (0, 1, 0, -1, 0)]
  | 8 => [(1, 0, 0, -1, 0), (0, 1, 1, -2, 0)]
  | 9 => [(3, 0, -1, 1, -1), (0, 3, 2, -2, -1)]
  | 10 => [(2, 0, 0, 1, -1), (0, 2, 2, -1, -1)]
  | 11 => [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1)]
  | 12 => [(1, 0, 0, 2, -1), (0, 0, 1, 2, -1)]
  | 13 => [(3, 0, 0, 0, -1), (0, 0, 0, 3, -1)]
  | 14 => [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1)]
  | 15 => [(1, 0, 0, 2, -1), (0, 1, 1, -2, 0)]
  | 16 => [(1, 0, 0, 2, -1), (0, 0, 1, -1, 0)]
  | 17 => [(1, 0, 0, 2, -1), (0, 1, -1, 0, 0)]
  | 18 => [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0)]
  | 19 => [(1, 0, 0, 2, -1), (0, 2, 1, 0, -1)]
  | 20 => [(1, 0, 0, 2, -1), (0, 1, 2, 0, -1)]
  | 21 => [(1, 0, 0, -1, 0), (0, 0, 1, -1, 0)]
  | 22 => [(1, 1, 0, 1, -1), (0, 0, 1, -1, 0)]
  | 23 => [(1, 0, -1, 0, 0), (0, 1, 1, 1, -1)]
  | 24 => [(1, -1, 0, 0, 0), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)]
  | 25 => [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, 2, -1)]
  | 26 => [(1, 0, 0, -1, 0), (0, 1, 0, -4, 1), (0, 0, 1, 2, -1)]
  | 27 => [(3, 0, 0, 3, -2), (0, 3, 0, -6, 1), (0, 0, 1, 2, -1)]
  | 28 => [(2, 0, 0, 1, -1), (0, 2, 0, -5, 1), (0, 0, 1, 2, -1)]
  | 29 => [(1, 0, 0, 5, -2), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)]
  | 30 => [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -1, 0)]
  | 31 => [(3, 0, 0, 0, -1), (0, 3, 3, 0, -2), (0, 0, 0, 3, -1)]
  | 32 => [(1, 0, 0, -1, 0), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)]
  | 33 => [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 2, 1, -1)]
  | 34 => [(3, 0, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)]
  | 35 => [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1), (0, 0, 2, 1, -1)]
  | 36 => [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 2, 1, -1)]
  | 37 => [(3, 0, 0, 0, -1), (0, 1, 2, 0, -1), (0, 0, 0, 3, -1)]
  | 38 => [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -4, 1)]
  | 39 => [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)]
  | 40 => [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)]
  | _ => [(3, 0, 0, 0, -1), (0, 3, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)]

def orbMask (r : Fin 42) : BitVec 28 :=
  match r.val with
  | 0 => BitVec.ofNat 28 0
  | 1 => BitVec.ofNat 28 1
  | 2 => BitVec.ofNat 28 138412034
  | 3 => BitVec.ofNat 28 8
  | 4 => BitVec.ofNat 28 16400
  | 5 => BitVec.ofNat 28 8388608
  | 6 => BitVec.ofNat 28 67117057
  | 7 => BitVec.ofNat 28 264241410
  | 8 => BitVec.ofNat 28 67108868
  | 9 => BitVec.ofNat 28 67108872
  | 10 => BitVec.ofNat 28 67125328
  | 11 => BitVec.ofNat 28 2097153
  | 12 => BitVec.ofNat 28 141557762
  | 13 => BitVec.ofNat 28 2097220
  | 14 => BitVec.ofNat 28 2097160
  | 15 => BitVec.ofNat 28 2113552
  | 16 => BitVec.ofNat 28 2236448
  | 17 => BitVec.ofNat 28 2097280
  | 18 => BitVec.ofNat 28 52695808
  | 19 => BitVec.ofNat 28 2098176
  | 20 => BitVec.ofNat 28 2129920
  | 21 => BitVec.ofNat 28 138420230
  | 22 => BitVec.ofNat 28 290832
  | 23 => BitVec.ofNat 28 139204610
  | 24 => BitVec.ofNat 28 68231169
  | 25 => BitVec.ofNat 28 268181250
  | 26 => BitVec.ofNat 28 68321316
  | 27 => BitVec.ofNat 28 68157448
  | 28 => BitVec.ofNat 28 68173904
  | 29 => BitVec.ofNat 28 68157568
  | 30 => BitVec.ofNat 28 69904417
  | 31 => BitVec.ofNat 28 69748820
  | 32 => BitVec.ofNat 28 264249735
  | 33 => BitVec.ofNat 28 2162689
  | 34 => BitVec.ofNat 28 141762662
  | 35 => BitVec.ofNat 28 2162696
  | 36 => BitVec.ofNat 28 52794112
  | 37 => BitVec.ofNat 28 2129988
  | 38 => BitVec.ofNat 28 2114577
  | 39 => BitVec.ofNat 28 52851632
  | 40 => BitVec.ofNat 28 141557891
  | _ => BitVec.ofNat 28 268435455

def orbRep (r : Fin 42) : Fin 206 :=
  match r.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨10, by decide⟩
  | 2 => ⟨11, by decide⟩
  | 3 => ⟨16, by decide⟩
  | 4 => ⟨19, by decide⟩
  | 5 => ⟨17, by decide⟩
  | 6 => ⟨32, by decide⟩
  | 7 => ⟨44, by decide⟩
  | 8 => ⟨62, by decide⟩
  | 9 => ⟨52, by decide⟩
  | 10 => ⟨76, by decide⟩
  | 11 => ⟨86, by decide⟩
  | 12 => ⟨81, by decide⟩
  | 13 => ⟨65, by decide⟩
  | 14 => ⟨84, by decide⟩
  | 15 => ⟨88, by decide⟩
  | 16 => ⟨79, by decide⟩
  | 17 => ⟨83, by decide⟩
  | 18 => ⟨85, by decide⟩
  | 19 => ⟨87, by decide⟩
  | 20 => ⟨90, by decide⟩
  | 21 => ⟨54, by decide⟩
  | 22 => ⟨108, by decide⟩
  | 23 => ⟨46, by decide⟩
  | 24 => ⟨115, by decide⟩
  | 25 => ⟨189, by decide⟩
  | 26 => ⟨120, by decide⟩
  | 27 => ⟨175, by decide⟩
  | 28 => ⟨156, by decide⟩
  | 29 => ⟨200, by decide⟩
  | 30 => ⟨195, by decide⟩
  | 31 => ⟨149, by decide⟩
  | 32 => ⟨122, by decide⟩
  | 33 => ⟨196, by decide⟩
  | 34 => ⟨140, by decide⟩
  | 35 => ⟨181, by decide⟩
  | 36 => ⟨188, by decide⟩
  | 37 => ⟨150, by decide⟩
  | 38 => ⟨194, by decide⟩
  | 39 => ⟨187, by decide⟩
  | 40 => ⟨197, by decide⟩
  | _ => ⟨205, by decide⟩

def orbWeight (r : Fin 42) : ℤ :=
  match r.val with
  | 0 => 1
  | 1 => -4
  | 2 => -2
  | 3 => -8
  | 4 => -4
  | 5 => -2
  | 6 => 4
  | 7 => 3
  | 8 => 4
  | 9 => 8
  | 10 => 16
  | 11 => 8
  | 12 => 8
  | 13 => 8
  | 14 => 8
  | 15 => 8
  | 16 => 16
  | 17 => 8
  | 18 => 12
  | 19 => 4
  | 20 => 4
  | 21 => 8
  | 22 => 8
  | 23 => 4
  | 24 => -16
  | 25 => -40
  | 26 => -32
  | 27 => -4
  | 28 => -16
  | 29 => -8
  | 30 => -36
  | 31 => -24
  | 32 => -12
  | 33 => -8
  | 34 => -48
  | 35 => -8
  | 36 => -24
  | 37 => -16
  | 38 => -16
  | 39 => -48
  | 40 => -16
  | _ => 252

def orbBasis (r : Fin 42) : List (Fin 28) :=
  match r.val with
  | 0 => []
  | 1 => [⟨0, by decide⟩]
  | 2 => [⟨1, by decide⟩]
  | 3 => [⟨3, by decide⟩]
  | 4 => [⟨4, by decide⟩]
  | 5 => [⟨23, by decide⟩]
  | 6 => [⟨0, by decide⟩, ⟨13, by decide⟩]
  | 7 => [⟨1, by decide⟩, ⟨8, by decide⟩]
  | 8 => [⟨2, by decide⟩, ⟨26, by decide⟩]
  | 9 => [⟨3, by decide⟩, ⟨26, by decide⟩]
  | 10 => [⟨4, by decide⟩, ⟨6, by decide⟩]
  | 11 => [⟨0, by decide⟩, ⟨21, by decide⟩]
  | 12 => [⟨1, by decide⟩, ⟨20, by decide⟩]
  | 13 => [⟨2, by decide⟩, ⟨6, by decide⟩]
  | 14 => [⟨3, by decide⟩, ⟨21, by decide⟩]
  | 15 => [⟨4, by decide⟩, ⟨21, by decide⟩]
  | 16 => [⟨5, by decide⟩, ⟨13, by decide⟩]
  | 17 => [⟨7, by decide⟩, ⟨21, by decide⟩]
  | 18 => [⟨8, by decide⟩, ⟨9, by decide⟩]
  | 19 => [⟨10, by decide⟩, ⟨21, by decide⟩]
  | 20 => [⟨15, by decide⟩, ⟨21, by decide⟩]
  | 21 => [⟨1, by decide⟩, ⟨2, by decide⟩]
  | 22 => [⟨4, by decide⟩, ⟨12, by decide⟩]
  | 23 => [⟨1, by decide⟩, ⟨11, by decide⟩]
  | 24 => [⟨0, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩]
  | 25 => [⟨1, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]
  | 26 => [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨15, by decide⟩]
  | 27 => [⟨3, by decide⟩, ⟨20, by decide⟩, ⟨26, by decide⟩]
  | 28 => [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨20, by decide⟩]
  | 29 => [⟨7, by decide⟩, ⟨20, by decide⟩, ⟨26, by decide⟩]
  | 30 => [⟨0, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩]
  | 31 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]
  | 32 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  | 33 => [⟨0, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩]
  | 34 => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩]
  | 35 => [⟨3, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩]
  | 36 => [⟨8, by decide⟩, ⟨9, by decide⟩, ⟨15, by decide⟩]
  | 37 => [⟨2, by decide⟩, ⟨6, by decide⟩, ⟨15, by decide⟩]
  | 38 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨21, by decide⟩]
  | 39 => [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩]
  | 40 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨20, by decide⟩]
  | _ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

-- 206 flat tables (packed tuple for O(1) match lookup)
def flatInfo (k : Fin 206) : BitVec 28 × ℤ × Fin 42 × Fin 8 :=
  match k.val with
  | 0 => (BitVec.ofNat 28 0, 1, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1 => (BitVec.ofNat 28 8192, -1, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 2 => (BitVec.ofNat 28 65536, -1, ⟨3, by decide⟩, ⟨2, by decide⟩)
  | 3 => (BitVec.ofNat 28 1048576, -1, ⟨3, by decide⟩, ⟨5, by decide⟩)
  | 4 => (BitVec.ofNat 28 128, -1, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 5 => (BitVec.ofNat 28 50331904, -1, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | 6 => (BitVec.ofNat 28 1024, -1, ⟨3, by decide⟩, ⟨1, by decide⟩)
  | 7 => (BitVec.ofNat 28 526336, -1, ⟨4, by decide⟩, ⟨1, by decide⟩)
  | 8 => (BitVec.ofNat 28 32768, -1, ⟨3, by decide⟩, ⟨6, by decide⟩)
  | 9 => (BitVec.ofNat 28 67108864, -1, ⟨5, by decide⟩, ⟨1, by decide⟩)
  | 10 => (BitVec.ofNat 28 1, -1, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 11 => (BitVec.ofNat 28 138412034, -1, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 12 => (BitVec.ofNat 28 4, -1, ⟨1, by decide⟩, ⟨3, by decide⟩)
  | 13 => (BitVec.ofNat 28 64, -1, ⟨3, by decide⟩, ⟨4, by decide⟩)
  | 14 => (BitVec.ofNat 28 2097152, -1, ⟨3, by decide⟩, ⟨3, by decide⟩)
  | 15 => (BitVec.ofNat 28 131104, -1, ⟨4, by decide⟩, ⟨2, by decide⟩)
  | 16 => (BitVec.ofNat 28 8, -1, ⟨3, by decide⟩, ⟨0, by decide⟩)
  | 17 => (BitVec.ofNat 28 8388608, -1, ⟨5, by decide⟩, ⟨0, by decide⟩)
  | 18 => (BitVec.ofNat 28 266240, -1, ⟨4, by decide⟩, ⟨3, by decide⟩)
  | 19 => (BitVec.ofNat 28 16400, -1, ⟨4, by decide⟩, ⟨0, by decide⟩)
  | 20 => (BitVec.ofNat 28 512, -1, ⟨3, by decide⟩, ⟨7, by decide⟩)
  | 21 => (BitVec.ofNat 28 1122304, 2, ⟨13, by decide⟩, ⟨3, by decide⟩)
  | 22 => (BitVec.ofNat 28 1081344, 1, ⟨14, by decide⟩, ⟨6, by decide⟩)
  | 23 => (BitVec.ofNat 28 50340224, 2, ⟨21, by decide⟩, ⟨3, by decide⟩)
  | 24 => (BitVec.ofNat 28 50430208, 2, ⟨12, by decide⟩, ⟨3, by decide⟩)
  | 25 => (BitVec.ofNat 28 51907840, 3, ⟨18, by decide⟩, ⟨2, by decide⟩)
  | 26 => (BitVec.ofNat 28 66560, 1, ⟨14, by decide⟩, ⟨2, by decide⟩)
  | 27 => (BitVec.ofNat 28 33920, 2, ⟨13, by decide⟩, ⟨2, by decide⟩)
  | 28 => (BitVec.ofNat 28 9216, 1, ⟨11, by decide⟩, ⟨2, by decide⟩)
  | 29 => (BitVec.ofNat 28 592000, 2, ⟨16, by decide⟩, ⟨3, by decide⟩)
  | 30 => (BitVec.ofNat 28 567296, 2, ⟨16, by decide⟩, ⟨7, by decide⟩)
  | 31 => (BitVec.ofNat 28 1048704, 1, ⟨11, by decide⟩, ⟨6, by decide⟩)
  | 32 => (BitVec.ofNat 28 67117057, 2, ⟨6, by decide⟩, ⟨0, by decide⟩)
  | 33 => (BitVec.ofNat 28 65537, 1, ⟨17, by decide⟩, ⟨3, by decide⟩)
  | 34 => (BitVec.ofNat 28 1048577, 1, ⟨17, by decide⟩, ⟨6, by decide⟩)
  | 35 => (BitVec.ofNat 28 67174400, 1, ⟨9, by decide⟩, ⟨2, by decide⟩)
  | 36 => (BitVec.ofNat 28 68157440, 1, ⟨9, by decide⟩, ⟨5, by decide⟩)
  | 37 => (BitVec.ofNat 28 33280, 1, ⟨14, by decide⟩, ⟨7, by decide⟩)
  | 38 => (BitVec.ofNat 28 8421376, 1, ⟨9, by decide⟩, ⟨6, by decide⟩)
  | 39 => (BitVec.ofNat 28 8915456, 2, ⟨10, by decide⟩, ⟨1, by decide⟩)
  | 40 => (BitVec.ofNat 28 67108992, 1, ⟨8, by decide⟩, ⟨2, by decide⟩)
  | 41 => (BitVec.ofNat 28 299008, 1, ⟨15, by decide⟩, ⟨7, by decide⟩)
  | 42 => (BitVec.ofNat 28 8389632, 1, ⟨9, by decide⟩, ⟨1, by decide⟩)
  | 43 => (BitVec.ofNat 28 138412163, 2, ⟨21, by decide⟩, ⟨2, by decide⟩)
  | 44 => (BitVec.ofNat 28 264241410, 3, ⟨7, by decide⟩, ⟨0, by decide⟩)
  | 45 => (BitVec.ofNat 28 138413570, 2, ⟨12, by decide⟩, ⟨2, by decide⟩)
  | 46 => (BitVec.ofNat 28 139204610, 2, ⟨23, by decide⟩, ⟨0, by decide⟩)
  | 47 => (BitVec.ofNat 28 138461210, 3, ⟨18, by decide⟩, ⟨1, by decide⟩)
  | 48 => (BitVec.ofNat 28 67109376, 1, ⟨9, by decide⟩, ⟨7, by decide⟩)
  | 49 => (BitVec.ofNat 28 8388609, 1, ⟨8, by decide⟩, ⟨1, by decide⟩)
  | 50 => (BitVec.ofNat 28 526344, 1, ⟨15, by decide⟩, ⟨1, by decide⟩)
  | 51 => (BitVec.ofNat 28 67376128, 2, ⟨10, by decide⟩, ⟨7, by decide⟩)
  | 52 => (BitVec.ofNat 28 67108872, 1, ⟨9, by decide⟩, ⟨0, by decide⟩)
  | 53 => (BitVec.ofNat 28 1032, 1, ⟨14, by decide⟩, ⟨1, by decide⟩)
  | 54 => (BitVec.ofNat 28 138420230, 2, ⟨21, by decide⟩, ⟨0, by decide⟩)
  | 55 => (BitVec.ofNat 28 65540, 1, ⟨11, by decide⟩, ⟨3, by decide⟩)
  | 56 => (BitVec.ofNat 28 1179684, 2, ⟨16, by decide⟩, ⟨6, by decide⟩)
  | 57 => (BitVec.ofNat 28 8388740, 2, ⟨6, by decide⟩, ⟨1, by decide⟩)
  | 58 => (BitVec.ofNat 28 50331909, 2, ⟨21, by decide⟩, ⟨1, by decide⟩)
  | 59 => (BitVec.ofNat 28 516, 1, ⟨11, by decide⟩, ⟨4, by decide⟩)
  | 60 => (BitVec.ofNat 28 266252, 2, ⟨16, by decide⟩, ⟨1, by decide⟩)
  | 61 => (BitVec.ofNat 28 1028, 1, ⟨17, by decide⟩, ⟨2, by decide⟩)
  | 62 => (BitVec.ofNat 28 67108868, 1, ⟨8, by decide⟩, ⟨0, by decide⟩)
  | 63 => (BitVec.ofNat 28 542740, 2, ⟨22, by decide⟩, ⟨1, by decide⟩)
  | 64 => (BitVec.ofNat 28 32772, 1, ⟨17, by decide⟩, ⟨7, by decide⟩)
  | 65 => (BitVec.ofNat 28 2097220, 2, ⟨13, by decide⟩, ⟨0, by decide⟩)
  | 66 => (BitVec.ofNat 28 521, 2, ⟨13, by decide⟩, ⟨1, by decide⟩)
  | 67 => (BitVec.ofNat 28 8256, 1, ⟨11, by decide⟩, ⟨5, by decide⟩)
  | 68 => (BitVec.ofNat 28 138608738, 3, ⟨18, by decide⟩, ⟨3, by decide⟩)
  | 69 => (BitVec.ofNat 28 1048640, 1, ⟨14, by decide⟩, ⟨5, by decide⟩)
  | 70 => (BitVec.ofNat 28 8388672, 1, ⟨9, by decide⟩, ⟨4, by decide⟩)
  | 71 => (BitVec.ofNat 28 192, 1, ⟨17, by decide⟩, ⟨5, by decide⟩)
  | 72 => (BitVec.ofNat 28 50331976, 2, ⟨12, by decide⟩, ⟨1, by decide⟩)
  | 73 => (BitVec.ofNat 28 576, 1, ⟨14, by decide⟩, ⟨4, by decide⟩)
  | 74 => (BitVec.ofNat 28 266305, 2, ⟨16, by decide⟩, ⟨5, by decide⟩)
  | 75 => (BitVec.ofNat 28 1088, 1, ⟨20, by decide⟩, ⟨2, by decide⟩)
  | 76 => (BitVec.ofNat 28 67125328, 2, ⟨10, by decide⟩, ⟨0, by decide⟩)
  | 77 => (BitVec.ofNat 28 526400, 1, ⟨15, by decide⟩, ⟨5, by decide⟩)
  | 78 => (BitVec.ofNat 28 32832, 1, ⟨19, by decide⟩, ⟨5, by decide⟩)
  | 79 => (BitVec.ofNat 28 2236448, 2, ⟨16, by decide⟩, ⟨0, by decide⟩)
  | 80 => (BitVec.ofNat 28 2162688, 1, ⟨14, by decide⟩, ⟨3, by decide⟩)
  | 81 => (BitVec.ofNat 28 141557762, 2, ⟨12, by decide⟩, ⟨0, by decide⟩)
  | 82 => (BitVec.ofNat 28 10485760, 1, ⟨9, by decide⟩, ⟨3, by decide⟩)
  | 83 => (BitVec.ofNat 28 2097280, 1, ⟨17, by decide⟩, ⟨0, by decide⟩)
  | 84 => (BitVec.ofNat 28 2097160, 1, ⟨14, by decide⟩, ⟨0, by decide⟩)
  | 85 => (BitVec.ofNat 28 52695808, 3, ⟨18, by decide⟩, ⟨0, by decide⟩)
  | 86 => (BitVec.ofNat 28 2097153, 1, ⟨11, by decide⟩, ⟨0, by decide⟩)
  | 87 => (BitVec.ofNat 28 2098176, 1, ⟨19, by decide⟩, ⟨0, by decide⟩)
  | 88 => (BitVec.ofNat 28 2113552, 1, ⟨15, by decide⟩, ⟨0, by decide⟩)
  | 89 => (BitVec.ofNat 28 69732352, 2, ⟨10, by decide⟩, ⟨5, by decide⟩)
  | 90 => (BitVec.ofNat 28 2129920, 1, ⟨20, by decide⟩, ⟨0, by decide⟩)
  | 91 => (BitVec.ofNat 28 136, 1, ⟨11, by decide⟩, ⟨1, by decide⟩)
  | 92 => (BitVec.ofNat 28 17425, 2, ⟨16, by decide⟩, ⟨2, by decide⟩)
  | 93 => (BitVec.ofNat 28 8519720, 2, ⟨10, by decide⟩, ⟨4, by decide⟩)
  | 94 => (BitVec.ofNat 28 397472, 2, ⟨22, by decide⟩, ⟨3, by decide⟩)
  | 95 => (BitVec.ofNat 28 131616, 1, ⟨15, by decide⟩, ⟨4, by decide⟩)
  | 96 => (BitVec.ofNat 28 50479408, 2, ⟨23, by decide⟩, ⟨1, by decide⟩)
  | 97 => (BitVec.ofNat 28 132128, 1, ⟨15, by decide⟩, ⟨2, by decide⟩)
  | 98 => (BitVec.ofNat 28 657441, 2, ⟨22, by decide⟩, ⟨2, by decide⟩)
  | 99 => (BitVec.ofNat 28 67272736, 2, ⟨10, by decide⟩, ⟨2, by decide⟩)
  | 100 => (BitVec.ofNat 28 17040, 2, ⟨16, by decide⟩, ⟨4, by decide⟩)
  | 101 => (BitVec.ofNat 28 32769, 1, ⟨11, by decide⟩, ⟨7, by decide⟩)
  | 102 => (BitVec.ofNat 28 8200, 1, ⟨17, by decide⟩, ⟨1, by decide⟩)
  | 103 => (BitVec.ofNat 28 65544, 1, ⟨19, by decide⟩, ⟨1, by decide⟩)
  | 104 => (BitVec.ofNat 28 1048584, 1, ⟨20, by decide⟩, ⟨1, by decide⟩)
  | 105 => (BitVec.ofNat 28 8396800, 1, ⟨8, by decide⟩, ⟨3, by decide⟩)
  | 106 => (BitVec.ofNat 28 1064976, 1, ⟨15, by decide⟩, ⟨6, by decide⟩)
  | 107 => (BitVec.ofNat 28 8470544, 2, ⟨10, by decide⟩, ⟨6, by decide⟩)
  | 108 => (BitVec.ofNat 28 290832, 2, ⟨22, by decide⟩, ⟨0, by decide⟩)
  | 109 => (BitVec.ofNat 28 331776, 1, ⟨15, by decide⟩, ⟨3, by decide⟩)
  | 110 => (BitVec.ofNat 28 9703424, 2, ⟨10, by decide⟩, ⟨3, by decide⟩)
  | 111 => (BitVec.ofNat 28 8704, 1, ⟨17, by decide⟩, ⟨4, by decide⟩)
  | 112 => (BitVec.ofNat 28 66048, 1, ⟨20, by decide⟩, ⟨3, by decide⟩)
  | 113 => (BitVec.ofNat 28 1049088, 1, ⟨19, by decide⟩, ⟨4, by decide⟩)
  | 114 => (BitVec.ofNat 28 52014464, -12, ⟨34, by decide⟩, ⟨3, by decide⟩)
  | 115 => (BitVec.ofNat 28 68231169, -4, ⟨24, by decide⟩, ⟨0, by decide⟩)
  | 116 => (BitVec.ofNat 28 1081345, -1, ⟨33, by decide⟩, ⟨7, by decide⟩)
  | 117 => (BitVec.ofNat 28 8956416, -4, ⟨26, by decide⟩, ⟨3, by decide⟩)
  | 118 => (BitVec.ofNat 28 1065616, -2, ⟨38, by decide⟩, ⟨6, by decide⟩)
  | 119 => (BitVec.ofNat 28 8397824, -1, ⟨29, by decide⟩, ⟨4, by decide⟩)
  | 120 => (BitVec.ofNat 28 68321316, -4, ⟨26, by decide⟩, ⟨0, by decide⟩)
  | 121 => (BitVec.ofNat 28 67174404, -1, ⟨29, by decide⟩, ⟨7, by decide⟩)
  | 122 => (BitVec.ofNat 28 264249735, -12, ⟨32, by decide⟩, ⟨0, by decide⟩)
  | 123 => (BitVec.ofNat 28 50430213, -4, ⟨40, by decide⟩, ⟨3, by decide⟩)
  | 124 => (BitVec.ofNat 28 52055349, -12, ⟨39, by decide⟩, ⟨2, by decide⟩)
  | 125 => (BitVec.ofNat 28 66564, -1, ⟨33, by decide⟩, ⟨3, by decide⟩)
  | 126 => (BitVec.ofNat 28 8422532, -4, ⟨24, by decide⟩, ⟨3, by decide⟩)
  | 127 => (BitVec.ofNat 28 67109380, -1, ⟨29, by decide⟩, ⟨2, by decide⟩)
  | 128 => (BitVec.ofNat 28 138421766, -4, ⟨40, by decide⟩, ⟨2, by decide⟩)
  | 129 => (BitVec.ofNat 28 33284, -1, ⟨33, by decide⟩, ⟨4, by decide⟩)
  | 130 => (BitVec.ofNat 28 8997524, -9, ⟨30, by decide⟩, ⟨3, by decide⟩)
  | 131 => (BitVec.ofNat 28 1180196, -2, ⟨38, by decide⟩, ⟨4, by decide⟩)
  | 132 => (BitVec.ofNat 28 67376140, -4, ⟨26, by decide⟩, ⟨5, by decide⟩)
  | 133 => (BitVec.ofNat 28 139261982, -12, ⟨39, by decide⟩, ⟨1, by decide⟩)
  | 134 => (BitVec.ofNat 28 331788, -2, ⟨38, by decide⟩, ⟨3, by decide⟩)
  | 135 => (BitVec.ofNat 28 9834668, -9, ⟨30, by decide⟩, ⟨1, by decide⟩)
  | 136 => (BitVec.ofNat 28 8421377, -1, ⟨29, by decide⟩, ⟨3, by decide⟩)
  | 137 => (BitVec.ofNat 28 8471569, -4, ⟨26, by decide⟩, ⟨4, by decide⟩)
  | 138 => (BitVec.ofNat 28 9224, -1, ⟨33, by decide⟩, ⟨2, by decide⟩)
  | 139 => (BitVec.ofNat 28 592008, -2, ⟨38, by decide⟩, ⟨1, by decide⟩)
  | 140 => (BitVec.ofNat 28 141762662, -12, ⟨34, by decide⟩, ⟨0, by decide⟩)
  | 141 => (BitVec.ofNat 28 10485956, -4, ⟨24, by decide⟩, ⟨1, by decide⟩)
  | 142 => (BitVec.ofNat 28 52695885, -12, ⟨34, by decide⟩, ⟨1, by decide⟩)
  | 143 => (BitVec.ofNat 28 67117577, -4, ⟨24, by decide⟩, ⟨2, by decide⟩)
  | 144 => (BitVec.ofNat 28 138462875, -12, ⟨34, by decide⟩, ⟨2, by decide⟩)
  | 145 => (BitVec.ofNat 28 66057, -2, ⟨37, by decide⟩, ⟨4, by decide⟩)
  | 146 => (BitVec.ofNat 28 9046569, -6, ⟨31, by decide⟩, ⟨1, by decide⟩)
  | 147 => (BitVec.ofNat 28 1049097, -2, ⟨37, by decide⟩, ⟨1, by decide⟩)
  | 148 => (BitVec.ofNat 28 2098244, -2, ⟨37, by decide⟩, ⟨5, by decide⟩)
  | 149 => (BitVec.ofNat 28 69748820, -6, ⟨31, by decide⟩, ⟨0, by decide⟩)
  | 150 => (BitVec.ofNat 28 2129988, -2, ⟨37, by decide⟩, ⟨0, by decide⟩)
  | 151 => (BitVec.ofNat 28 66568, -1, ⟨35, by decide⟩, ⟨2, by decide⟩)
  | 152 => (BitVec.ofNat 28 67109000, -1, ⟨29, by decide⟩, ⟨5, by decide⟩)
  | 153 => (BitVec.ofNat 28 8520744, -2, ⟨28, by decide⟩, ⟨4, by decide⟩)
  | 154 => (BitVec.ofNat 28 1081408, -1, ⟨35, by decide⟩, ⟨6, by decide⟩)
  | 155 => (BitVec.ofNat 28 8396864, -1, ⟨29, by decide⟩, ⟨1, by decide⟩)
  | 156 => (BitVec.ofNat 28 68173904, -2, ⟨28, by decide⟩, ⟨0, by decide⟩)
  | 157 => (BitVec.ofNat 28 50340296, -4, ⟨40, by decide⟩, ⟨1, by decide⟩)
  | 158 => (BitVec.ofNat 28 264487290, -20, ⟨25, by decide⟩, ⟨1, by decide⟩)
  | 159 => (BitVec.ofNat 28 51907912, -6, ⟨36, by decide⟩, ⟨2, by decide⟩)
  | 160 => (BitVec.ofNat 28 8389696, -1, ⟨27, by decide⟩, ⟨1, by decide⟩)
  | 161 => (BitVec.ofNat 28 8768, -1, ⟨33, by decide⟩, ⟨5, by decide⟩)
  | 162 => (BitVec.ofNat 28 67125968, -4, ⟨26, by decide⟩, ⟨2, by decide⟩)
  | 163 => (BitVec.ofNat 28 33344, -1, ⟨35, by decide⟩, ⟨4, by decide⟩)
  | 164 => (BitVec.ofNat 28 138610274, -6, ⟨36, by decide⟩, ⟨3, by decide⟩)
  | 165 => (BitVec.ofNat 28 8915520, -2, ⟨28, by decide⟩, ⟨1, by decide⟩)
  | 166 => (BitVec.ofNat 28 1049152, -1, ⟨35, by decide⟩, ⟨5, by decide⟩)
  | 167 => (BitVec.ofNat 28 33984, -2, ⟨37, by decide⟩, ⟨2, by decide⟩)
  | 168 => (BitVec.ofNat 28 67400785, -9, ⟨30, by decide⟩, ⟨2, by decide⟩)
  | 169 => (BitVec.ofNat 28 299073, -2, ⟨38, by decide⟩, ⟨7, by decide⟩)
  | 170 => (BitVec.ofNat 28 139401443, -12, ⟨39, by decide⟩, ⟨3, by decide⟩)
  | 171 => (BitVec.ofNat 28 9703489, -4, ⟨26, by decide⟩, ⟨1, by decide⟩)
  | 172 => (BitVec.ofNat 28 567360, -2, ⟨38, by decide⟩, ⟨5, by decide⟩)
  | 173 => (BitVec.ofNat 28 1048768, -1, ⟨33, by decide⟩, ⟨6, by decide⟩)
  | 174 => (BitVec.ofNat 28 67273248, -2, ⟨28, by decide⟩, ⟨2, by decide⟩)
  | 175 => (BitVec.ofNat 28 68157448, -1, ⟨27, by decide⟩, ⟨0, by decide⟩)
  | 176 => (BitVec.ofNat 28 67174912, -1, ⟨27, by decide⟩, ⟨2, by decide⟩)
  | 177 => (BitVec.ofNat 28 67540128, -6, ⟨31, by decide⟩, ⟨2, by decide⟩)
  | 178 => (BitVec.ofNat 28 67441664, -2, ⟨28, by decide⟩, ⟨7, by decide⟩)
  | 179 => (BitVec.ofNat 28 2097288, -1, ⟨33, by decide⟩, ⟨1, by decide⟩)
  | 180 => (BitVec.ofNat 28 10625064, -4, ⟨26, by decide⟩, ⟨6, by decide⟩)
  | 181 => (BitVec.ofNat 28 2162696, -1, ⟨35, by decide⟩, ⟨0, by decide⟩)
  | 182 => (BitVec.ofNat 28 141606938, -6, ⟨36, by decide⟩, ⟨1, by decide⟩)
  | 183 => (BitVec.ofNat 28 69732360, -2, ⟨28, by decide⟩, ⟨5, by decide⟩)
  | 184 => (BitVec.ofNat 28 2098184, -1, ⟨35, by decide⟩, ⟨1, by decide⟩)
  | 185 => (BitVec.ofNat 28 10567696, -2, ⟨28, by decide⟩, ⟨6, by decide⟩)
  | 186 => (BitVec.ofNat 28 10518528, -1, ⟨27, by decide⟩, ⟨3, by decide⟩)
  | 187 => (BitVec.ofNat 28 52851632, -12, ⟨39, by decide⟩, ⟨0, by decide⟩)
  | 188 => (BitVec.ofNat 28 52794112, -6, ⟨36, by decide⟩, ⟨0, by decide⟩)
  | 189 => (BitVec.ofNat 28 268181250, -20, ⟨25, by decide⟩, ⟨0, by decide⟩)
  | 190 => (BitVec.ofNat 28 2163712, -1, ⟨35, by decide⟩, ⟨3, by decide⟩)
  | 191 => (BitVec.ofNat 28 2131072, -2, ⟨37, by decide⟩, ⟨7, by decide⟩)
  | 192 => (BitVec.ofNat 28 2237472, -2, ⟨38, by decide⟩, ⟨2, by decide⟩)
  | 193 => (BitVec.ofNat 28 69798016, -4, ⟨26, by decide⟩, ⟨7, by decide⟩)
  | 194 => (BitVec.ofNat 28 2114577, -2, ⟨38, by decide⟩, ⟨0, by decide⟩)
  | 195 => (BitVec.ofNat 28 69904417, -9, ⟨30, by decide⟩, ⟨0, by decide⟩)
  | 196 => (BitVec.ofNat 28 2162689, -1, ⟨33, by decide⟩, ⟨0, by decide⟩)
  | 197 => (BitVec.ofNat 28 141557891, -4, ⟨40, by decide⟩, ⟨0, by decide⟩)
  | 198 => (BitVec.ofNat 28 10485761, -1, ⟨29, by decide⟩, ⟨6, by decide⟩)
  | 199 => (BitVec.ofNat 28 9736192, -2, ⟨28, by decide⟩, ⟨3, by decide⟩)
  | 200 => (BitVec.ofNat 28 68157568, -1, ⟨29, by decide⟩, ⟨0, by decide⟩)
  | 201 => (BitVec.ofNat 28 1081856, -1, ⟨35, by decide⟩, ⟨7, by decide⟩)
  | 202 => (BitVec.ofNat 28 1122312, -2, ⟨37, by decide⟩, ⟨6, by decide⟩)
  | 203 => (BitVec.ofNat 28 9793552, -6, ⟨31, by decide⟩, ⟨3, by decide⟩)
  | 204 => (BitVec.ofNat 28 1122816, -2, ⟨37, by decide⟩, ⟨3, by decide⟩)
  | _ => (BitVec.ofNat 28 268435455, 252, ⟨41, by decide⟩, ⟨0, by decide⟩)

def flatMask (k : Fin 206) : BitVec 28 := (flatInfo k).1
def flatMu (k : Fin 206) : ℤ := (flatInfo k).2.1
def flatOrb (k : Fin 206) : Fin 42 := (flatInfo k).2.2.1
def flatSym (k : Fin 206) : Fin 8 := (flatInfo k).2.2.2

-- Direct list of all 206 (mask, mu) pairs for fast zero-indexing Mobius check
def flatMaskMuList : List (BitVec 28 × ℤ) := (List.finRange 206).map (fun k => (flatMask k, flatMu k))

-- Next-flat table indexed by r : Fin 42 then 28-element List (shallow depth <= 28!)
def nextFlatRow (r : Fin 42) : List (Option (Fin 206)) :=
  match r.val with
  | 0 => [some ⟨10, by decide⟩, some ⟨11, by decide⟩, some ⟨12, by decide⟩, some ⟨16, by decide⟩, some ⟨19, by decide⟩, some ⟨15, by decide⟩, some ⟨13, by decide⟩, some ⟨4, by decide⟩, some ⟨5, by decide⟩, some ⟨20, by decide⟩, some ⟨6, by decide⟩, some ⟨7, by decide⟩, some ⟨18, by decide⟩, some ⟨1, by decide⟩, some ⟨19, by decide⟩, some ⟨8, by decide⟩, some ⟨2, by decide⟩, some ⟨15, by decide⟩, some ⟨18, by decide⟩, some ⟨7, by decide⟩, some ⟨3, by decide⟩, some ⟨14, by decide⟩, some ⟨11, by decide⟩, some ⟨17, by decide⟩, some ⟨5, by decide⟩, some ⟨5, by decide⟩, some ⟨9, by decide⟩, some ⟨11, by decide⟩]
  | 1 => [none, some ⟨43, by decide⟩, some ⟨58, by decide⟩, some ⟨66, by decide⟩, some ⟨92, by decide⟩, some ⟨98, by decide⟩, some ⟨74, by decide⟩, some ⟨43, by decide⟩, some ⟨58, by decide⟩, some ⟨66, by decide⟩, some ⟨92, by decide⟩, some ⟨98, by decide⟩, some ⟨74, by decide⟩, some ⟨32, by decide⟩, some ⟨92, by decide⟩, some ⟨101, by decide⟩, some ⟨33, by decide⟩, some ⟨98, by decide⟩, some ⟨74, by decide⟩, some ⟨98, by decide⟩, some ⟨34, by decide⟩, some ⟨86, by decide⟩, some ⟨43, by decide⟩, some ⟨49, by decide⟩, some ⟨58, by decide⟩, some ⟨58, by decide⟩, some ⟨32, by decide⟩, some ⟨43, by decide⟩]
  | 2 => [some ⟨43, by decide⟩, none, some ⟨54, by decide⟩, some ⟨47, by decide⟩, some ⟨47, by decide⟩, some ⟨68, by decide⟩, some ⟨68, by decide⟩, some ⟨43, by decide⟩, some ⟨44, by decide⟩, some ⟨45, by decide⟩, some ⟨45, by decide⟩, some ⟨46, by decide⟩, some ⟨46, by decide⟩, some ⟨54, by decide⟩, some ⟨47, by decide⟩, some ⟨47, by decide⟩, some ⟨68, by decide⟩, some ⟨68, by decide⟩, some ⟨46, by decide⟩, some ⟨46, by decide⟩, some ⟨81, by decide⟩, some ⟨81, by decide⟩, none, some ⟨44, by decide⟩, some ⟨44, by decide⟩, some ⟨44, by decide⟩, some ⟨44, by decide⟩, none]
  | 3 => [some ⟨66, by decide⟩, some ⟨47, by decide⟩, some ⟨60, by decide⟩, none, some ⟨47, by decide⟩, some ⟨93, by decide⟩, some ⟨72, by decide⟩, some ⟨91, by decide⟩, some ⟨72, by decide⟩, some ⟨66, by decide⟩, some ⟨53, by decide⟩, some ⟨50, by decide⟩, some ⟨60, by decide⟩, some ⟨102, by decide⟩, some ⟨47, by decide⟩, some ⟨47, by decide⟩, some ⟨103, by decide⟩, some ⟨93, by decide⟩, some ⟨60, by decide⟩, some ⟨50, by decide⟩, some ⟨104, by decide⟩, some ⟨84, by decide⟩, some ⟨47, by decide⟩, some ⟨93, by decide⟩, some ⟨72, by decide⟩, some ⟨72, by decide⟩, some ⟨52, by decide⟩, some ⟨47, by decide⟩]
  | 4 => [some ⟨92, by decide⟩, some ⟨47, by decide⟩, some ⟨63, by decide⟩, some ⟨47, by decide⟩, none, some ⟨96, by decide⟩, some ⟨76, by decide⟩, some ⟨100, by decide⟩, some ⟨96, by decide⟩, some ⟨100, by decide⟩, some ⟨92, by decide⟩, some ⟨63, by decide⟩, some ⟨108, by decide⟩, some ⟨108, by decide⟩, none, some ⟨47, by decide⟩, some ⟨107, by decide⟩, some ⟨96, by decide⟩, some ⟨108, by decide⟩, some ⟨63, by decide⟩, some ⟨106, by decide⟩, some ⟨88, by decide⟩, some ⟨47, by decide⟩, some ⟨107, by decide⟩, some ⟨96, by decide⟩, some ⟨96, by decide⟩, some ⟨76, by decide⟩, some ⟨47, by decide⟩]
  | 5 => [some ⟨49, by decide⟩, some ⟨44, by decide⟩, some ⟨57, by decide⟩, some ⟨93, by decide⟩, some ⟨107, by decide⟩, some ⟨93, by decide⟩, some ⟨70, by decide⟩, some ⟨57, by decide⟩, some ⟨44, by decide⟩, some ⟨39, by decide⟩, some ⟨42, by decide⟩, some ⟨39, by decide⟩, some ⟨110, by decide⟩, some ⟨105, by decide⟩, some ⟨107, by decide⟩, some ⟨38, by decide⟩, some ⟨107, by decide⟩, some ⟨93, by decide⟩, some ⟨110, by decide⟩, some ⟨39, by decide⟩, some ⟨110, by decide⟩, some ⟨82, by decide⟩, some ⟨44, by decide⟩, none, some ⟨44, by decide⟩, some ⟨44, by decide⟩, some ⟨44, by decide⟩, some ⟨44, by decide⟩]
  | 6 => [none, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨143, by decide⟩, some ⟨168, by decide⟩, some ⟨195, by decide⟩, some ⟨168, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨143, by decide⟩, some ⟨168, by decide⟩, some ⟨195, by decide⟩, some ⟨168, by decide⟩, none, some ⟨168, by decide⟩, some ⟨195, by decide⟩, some ⟨115, by decide⟩, some ⟨195, by decide⟩, some ⟨168, by decide⟩, some ⟨195, by decide⟩, some ⟨115, by decide⟩, some ⟨195, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, none, some ⟨122, by decide⟩]
  | 7 => [some ⟨122, by decide⟩, none, some ⟨122, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨122, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨122, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, none, none, none, none, none]
  | 8 => [some ⟨122, by decide⟩, some ⟨122, by decide⟩, none, some ⟨132, by decide⟩, some ⟨149, by decide⟩, some ⟨120, by decide⟩, some ⟨149, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨127, by decide⟩, some ⟨132, by decide⟩, some ⟨149, by decide⟩, some ⟨132, by decide⟩, some ⟨122, by decide⟩, some ⟨149, by decide⟩, some ⟨120, by decide⟩, some ⟨121, by decide⟩, some ⟨120, by decide⟩, some ⟨132, by decide⟩, some ⟨149, by decide⟩, some ⟨120, by decide⟩, some ⟨149, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, none, some ⟨122, by decide⟩]
  | 9 => [some ⟨143, by decide⟩, some ⟨158, by decide⟩, some ⟨132, by decide⟩, none, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨152, by decide⟩, some ⟨158, by decide⟩, some ⟨143, by decide⟩, some ⟨132, by decide⟩, some ⟨183, by decide⟩, some ⟨132, by decide⟩, some ⟨143, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨132, by decide⟩, some ⟨183, by decide⟩, some ⟨175, by decide⟩, some ⟨183, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, none, some ⟨158, by decide⟩]
  | 10 => [some ⟨168, by decide⟩, some ⟨158, by decide⟩, some ⟨149, by decide⟩, some ⟨158, by decide⟩, none, some ⟨158, by decide⟩, none, some ⟨162, by decide⟩, some ⟨158, by decide⟩, some ⟨162, by decide⟩, some ⟨168, by decide⟩, some ⟨149, by decide⟩, some ⟨168, by decide⟩, some ⟨168, by decide⟩, none, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨168, by decide⟩, some ⟨149, by decide⟩, some ⟨156, by decide⟩, some ⟨149, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, some ⟨158, by decide⟩, none, some ⟨158, by decide⟩]
  | 11 => [none, some ⟨197, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨194, by decide⟩, some ⟨195, by decide⟩, some ⟨142, by decide⟩, some ⟨197, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨194, by decide⟩, some ⟨195, by decide⟩, some ⟨142, by decide⟩, some ⟨195, by decide⟩, some ⟨194, by decide⟩, some ⟨195, by decide⟩, some ⟨196, by decide⟩, some ⟨195, by decide⟩, some ⟨142, by decide⟩, some ⟨195, by decide⟩, some ⟨197, by decide⟩, none, some ⟨197, by decide⟩, some ⟨198, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨195, by decide⟩, some ⟨197, by decide⟩]
  | 12 => [some ⟨197, by decide⟩, none, some ⟨140, by decide⟩, some ⟨182, by decide⟩, some ⟨182, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨197, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨140, by decide⟩, some ⟨182, by decide⟩, some ⟨182, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, none, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none]
  | 13 => [some ⟨142, by decide⟩, some ⟨140, by decide⟩, none, some ⟨142, by decide⟩, some ⟨149, by decide⟩, some ⟨140, by decide⟩, none, some ⟨141, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨148, by decide⟩, some ⟨149, by decide⟩, some ⟨142, by decide⟩, some ⟨140, by decide⟩, some ⟨149, by decide⟩, some ⟨150, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨142, by decide⟩, some ⟨149, by decide⟩, some ⟨140, by decide⟩, none, some ⟨140, by decide⟩, some ⟨141, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨149, by decide⟩, some ⟨140, by decide⟩]
  | 14 => [some ⟨142, by decide⟩, some ⟨182, by decide⟩, some ⟨142, by decide⟩, none, some ⟨182, by decide⟩, some ⟨180, by decide⟩, some ⟨142, by decide⟩, some ⟨179, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨184, by decide⟩, some ⟨183, by decide⟩, some ⟨142, by decide⟩, some ⟨180, by decide⟩, some ⟨182, by decide⟩, some ⟨182, by decide⟩, some ⟨181, by decide⟩, some ⟨180, by decide⟩, some ⟨142, by decide⟩, some ⟨183, by decide⟩, some ⟨182, by decide⟩, none, some ⟨182, by decide⟩, some ⟨180, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨183, by decide⟩, some ⟨182, by decide⟩]
  | 15 => [some ⟨194, by decide⟩, some ⟨182, by decide⟩, some ⟨149, by decide⟩, some ⟨182, by decide⟩, none, some ⟨187, by decide⟩, some ⟨149, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨194, by decide⟩, some ⟨149, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, none, some ⟨182, by decide⟩, some ⟨185, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨149, by decide⟩, some ⟨182, by decide⟩, none, some ⟨182, by decide⟩, some ⟨185, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨149, by decide⟩, some ⟨182, by decide⟩]
  | 16 => [some ⟨195, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨180, by decide⟩, some ⟨187, by decide⟩, none, some ⟨140, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨192, by decide⟩, some ⟨195, by decide⟩, some ⟨187, by decide⟩, none, some ⟨187, by decide⟩, some ⟨195, by decide⟩, some ⟨140, by decide⟩, none, some ⟨187, by decide⟩, some ⟨195, by decide⟩, some ⟨140, by decide⟩, none, some ⟨140, by decide⟩, some ⟨180, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨195, by decide⟩, some ⟨140, by decide⟩]
  | 17 => [some ⟨197, by decide⟩, some ⟨197, by decide⟩, some ⟨141, by decide⟩, some ⟨179, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨141, by decide⟩, none, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨191, by decide⟩, some ⟨193, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨191, by decide⟩, some ⟨193, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨193, by decide⟩, some ⟨197, by decide⟩, none, some ⟨197, by decide⟩, some ⟨141, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨193, by decide⟩, some ⟨197, by decide⟩]
  | 18 => [some ⟨142, by decide⟩, some ⟨189, by decide⟩, some ⟨142, by decide⟩, some ⟨142, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨142, by decide⟩, some ⟨187, by decide⟩, none, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨188, by decide⟩, some ⟨188, by decide⟩, some ⟨187, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩]
  | 19 => [some ⟨194, by decide⟩, some ⟨189, by decide⟩, some ⟨148, by decide⟩, some ⟨184, by decide⟩, some ⟨194, by decide⟩, some ⟨192, by decide⟩, some ⟨148, by decide⟩, some ⟨191, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨192, by decide⟩, some ⟨194, by decide⟩, some ⟨191, by decide⟩, some ⟨190, by decide⟩, some ⟨192, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩]
  | 20 => [some ⟨195, by decide⟩, some ⟨182, by decide⟩, some ⟨150, by decide⟩, some ⟨182, by decide⟩, some ⟨182, by decide⟩, some ⟨195, by decide⟩, some ⟨150, by decide⟩, some ⟨191, by decide⟩, some ⟨188, by decide⟩, some ⟨188, by decide⟩, some ⟨191, by decide⟩, some ⟨195, by decide⟩, some ⟨188, by decide⟩, some ⟨195, by decide⟩, some ⟨182, by decide⟩, none, some ⟨188, by decide⟩, some ⟨195, by decide⟩, some ⟨188, by decide⟩, some ⟨195, by decide⟩, some ⟨182, by decide⟩, none, some ⟨182, by decide⟩, some ⟨186, by decide⟩, some ⟨188, by decide⟩, some ⟨188, by decide⟩, some ⟨195, by decide⟩, some ⟨182, by decide⟩]
  | 21 => [some ⟨122, by decide⟩, none, none, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨128, by decide⟩, some ⟨128, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, none, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨140, by decide⟩, some ⟨140, by decide⟩, none, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, some ⟨122, by decide⟩, none]
  | 22 => [some ⟨168, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, none, some ⟨187, by decide⟩, some ⟨168, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨168, by decide⟩, some ⟨133, by decide⟩, none, none, none, some ⟨133, by decide⟩, some ⟨203, by decide⟩, some ⟨187, by decide⟩, none, some ⟨133, by decide⟩, some ⟨203, by decide⟩, some ⟨187, by decide⟩, some ⟨133, by decide⟩, some ⟨203, by decide⟩, some ⟨187, by decide⟩, some ⟨187, by decide⟩, some ⟨168, by decide⟩, some ⟨133, by decide⟩]
  | 23 => [some ⟨170, by decide⟩, none, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨170, by decide⟩, some ⟨170, by decide⟩, some ⟨170, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, none, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨133, by decide⟩, some ⟨170, by decide⟩, some ⟨170, by decide⟩, none, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, some ⟨189, by decide⟩, none]
  | 24 => [none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 25 => [some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, none, none, none, none, none, none, none]
  | 26 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 27 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 28 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 29 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 30 => [none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 31 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩]
  | 32 => [none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, none, none, none]
  | 33 => [none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 34 => [some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none]
  | 35 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 36 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 37 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 38 => [none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 39 => [some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩]
  | 40 => [none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none, none, none, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, some ⟨205, by decide⟩, none]
  | _ => [none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]

def nextFlat (r : Fin 42) (e : Fin 28) : Option (Fin 206) := (nextFlatRow r).getD e.val none

-- Orbit action lookup: orbActFlat g r = k such that actMask g (orbMask r) = flatMask k
def orbActFlatRow (g : Fin 8) : List (Fin 206) :=
  match g.val with
  | 0 => [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨16, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨32, by decide⟩, ⟨44, by decide⟩, ⟨62, by decide⟩, ⟨52, by decide⟩, ⟨76, by decide⟩, ⟨86, by decide⟩, ⟨81, by decide⟩, ⟨65, by decide⟩, ⟨84, by decide⟩, ⟨88, by decide⟩, ⟨79, by decide⟩, ⟨83, by decide⟩, ⟨85, by decide⟩, ⟨87, by decide⟩, ⟨90, by decide⟩, ⟨54, by decide⟩, ⟨108, by decide⟩, ⟨46, by decide⟩, ⟨115, by decide⟩, ⟨189, by decide⟩, ⟨120, by decide⟩, ⟨175, by decide⟩, ⟨156, by decide⟩, ⟨200, by decide⟩, ⟨195, by decide⟩, ⟨149, by decide⟩, ⟨122, by decide⟩, ⟨196, by decide⟩, ⟨140, by decide⟩, ⟨181, by decide⟩, ⟨188, by decide⟩, ⟨150, by decide⟩, ⟨194, by decide⟩, ⟨187, by decide⟩, ⟨197, by decide⟩, ⟨205, by decide⟩]
  | 1 => [⟨0, by decide⟩, ⟨12, by decide⟩, ⟨5, by decide⟩, ⟨14, by decide⟩, ⟨18, by decide⟩, ⟨9, by decide⟩, ⟨57, by decide⟩, ⟨44, by decide⟩, ⟨105, by decide⟩, ⟨82, by decide⟩, ⟨110, by decide⟩, ⟨55, by decide⟩, ⟨24, by decide⟩, ⟨21, by decide⟩, ⟨80, by decide⟩, ⟨109, by decide⟩, ⟨29, by decide⟩, ⟨33, by decide⟩, ⟨68, by decide⟩, ⟨103, by decide⟩, ⟨112, by decide⟩, ⟨23, by decide⟩, ⟨94, by decide⟩, ⟨96, by decide⟩, ⟨126, by decide⟩, ⟨158, by decide⟩, ⟨117, by decide⟩, ⟨186, by decide⟩, ⟨199, by decide⟩, ⟨136, by decide⟩, ⟨130, by decide⟩, ⟨203, by decide⟩, ⟨122, by decide⟩, ⟨125, by decide⟩, ⟨114, by decide⟩, ⟨190, by decide⟩, ⟨164, by decide⟩, ⟨204, by decide⟩, ⟨134, by decide⟩, ⟨170, by decide⟩, ⟨123, by decide⟩, ⟨205, by decide⟩]
  | 2 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨2, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨32, by decide⟩, ⟨44, by decide⟩, ⟨40, by decide⟩, ⟨35, by decide⟩, ⟨99, by decide⟩, ⟨28, by decide⟩, ⟨45, by decide⟩, ⟨27, by decide⟩, ⟨26, by decide⟩, ⟨97, by decide⟩, ⟨92, by decide⟩, ⟨61, by decide⟩, ⟨25, by decide⟩, ⟨87, by decide⟩, ⟨75, by decide⟩, ⟨43, by decide⟩, ⟨98, by decide⟩, ⟨46, by decide⟩, ⟨143, by decide⟩, ⟨189, by decide⟩, ⟨162, by decide⟩, ⟨176, by decide⟩, ⟨174, by decide⟩, ⟨127, by decide⟩, ⟨168, by decide⟩, ⟨177, by decide⟩, ⟨122, by decide⟩, ⟨138, by decide⟩, ⟨144, by decide⟩, ⟨151, by decide⟩, ⟨159, by decide⟩, ⟨167, by decide⟩, ⟨192, by decide⟩, ⟨124, by decide⟩, ⟨128, by decide⟩, ⟨205, by decide⟩]
  | 3 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨57, by decide⟩, ⟨44, by decide⟩, ⟨49, by decide⟩, ⟨42, by decide⟩, ⟨39, by decide⟩, ⟨91, by decide⟩, ⟨72, by decide⟩, ⟨66, by decide⟩, ⟨53, by decide⟩, ⟨50, by decide⟩, ⟨60, by decide⟩, ⟨102, by decide⟩, ⟨47, by decide⟩, ⟨103, by decide⟩, ⟨104, by decide⟩, ⟨58, by decide⟩, ⟨63, by decide⟩, ⟨96, by decide⟩, ⟨141, by decide⟩, ⟨158, by decide⟩, ⟨171, by decide⟩, ⟨160, by decide⟩, ⟨165, by decide⟩, ⟨155, by decide⟩, ⟨135, by decide⟩, ⟨146, by decide⟩, ⟨122, by decide⟩, ⟨179, by decide⟩, ⟨142, by decide⟩, ⟨184, by decide⟩, ⟨182, by decide⟩, ⟨147, by decide⟩, ⟨139, by decide⟩, ⟨133, by decide⟩, ⟨157, by decide⟩, ⟨205, by decide⟩]
  | 4 => [⟨0, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨9, by decide⟩, ⟨57, by decide⟩, ⟨44, by decide⟩, ⟨49, by decide⟩, ⟨70, by decide⟩, ⟨93, by decide⟩, ⟨59, by decide⟩, ⟨45, by decide⟩, ⟨66, by decide⟩, ⟨73, by decide⟩, ⟨95, by decide⟩, ⟨100, by decide⟩, ⟨111, by decide⟩, ⟨85, by decide⟩, ⟨113, by decide⟩, ⟨112, by decide⟩, ⟨43, by decide⟩, ⟨94, by decide⟩, ⟨46, by decide⟩, ⟨126, by decide⟩, ⟨189, by decide⟩, ⟨137, by decide⟩, ⟨160, by decide⟩, ⟨153, by decide⟩, ⟨119, by decide⟩, ⟨130, by decide⟩, ⟨146, by decide⟩, ⟨122, by decide⟩, ⟨129, by decide⟩, ⟨144, by decide⟩, ⟨163, by decide⟩, ⟨188, by decide⟩, ⟨145, by decide⟩, ⟨131, by decide⟩, ⟨187, by decide⟩, ⟨128, by decide⟩, ⟨205, by decide⟩]
  | 5 => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨32, by decide⟩, ⟨44, by decide⟩, ⟨62, by decide⟩, ⟨36, by decide⟩, ⟨89, by decide⟩, ⟨67, by decide⟩, ⟨72, by decide⟩, ⟨65, by decide⟩, ⟨69, by decide⟩, ⟨77, by decide⟩, ⟨74, by decide⟩, ⟨71, by decide⟩, ⟨68, by decide⟩, ⟨78, by decide⟩, ⟨75, by decide⟩, ⟨58, by decide⟩, ⟨98, by decide⟩, ⟨96, by decide⟩, ⟨143, by decide⟩, ⟨158, by decide⟩, ⟨132, by decide⟩, ⟨175, by decide⟩, ⟨183, by decide⟩, ⟨152, by decide⟩, ⟨168, by decide⟩, ⟨149, by decide⟩, ⟨122, by decide⟩, ⟨161, by decide⟩, ⟨142, by decide⟩, ⟨166, by decide⟩, ⟨164, by decide⟩, ⟨148, by decide⟩, ⟨172, by decide⟩, ⟨170, by decide⟩, ⟨157, by decide⟩, ⟨205, by decide⟩]
  | 6 => [⟨0, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨8, by decide⟩, ⟨19, by decide⟩, ⟨9, by decide⟩, ⟨57, by decide⟩, ⟨44, by decide⟩, ⟨105, by decide⟩, ⟨38, by decide⟩, ⟨107, by decide⟩, ⟨31, by decide⟩, ⟨81, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨106, by decide⟩, ⟨56, by decide⟩, ⟨34, by decide⟩, ⟨25, by decide⟩, ⟨113, by decide⟩, ⟨104, by decide⟩, ⟨54, by decide⟩, ⟨63, by decide⟩, ⟨46, by decide⟩, ⟨141, by decide⟩, ⟨189, by decide⟩, ⟨180, by decide⟩, ⟨186, by decide⟩, ⟨185, by decide⟩, ⟨198, by decide⟩, ⟨135, by decide⟩, ⟨203, by decide⟩, ⟨122, by decide⟩, ⟨173, by decide⟩, ⟨140, by decide⟩, ⟨154, by decide⟩, ⟨159, by decide⟩, ⟨202, by decide⟩, ⟨118, by decide⟩, ⟨124, by decide⟩, ⟨197, by decide⟩, ⟨205, by decide⟩]
  | _ => [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨5, by decide⟩, ⟨20, by decide⟩, ⟨18, by decide⟩, ⟨17, by decide⟩, ⟨32, by decide⟩, ⟨44, by decide⟩, ⟨40, by decide⟩, ⟨48, by decide⟩, ⟨51, by decide⟩, ⟨101, by decide⟩, ⟨24, by decide⟩, ⟨27, by decide⟩, ⟨37, by decide⟩, ⟨41, by decide⟩, ⟨30, by decide⟩, ⟨64, by decide⟩, ⟨47, by decide⟩, ⟨78, by decide⟩, ⟨90, by decide⟩, ⟨23, by decide⟩, ⟨108, by decide⟩, ⟨96, by decide⟩, ⟨115, by decide⟩, ⟨158, by decide⟩, ⟨193, by decide⟩, ⟨176, by decide⟩, ⟨178, by decide⟩, ⟨121, by decide⟩, ⟨195, by decide⟩, ⟨177, by decide⟩, ⟨122, by decide⟩, ⟨116, by decide⟩, ⟨114, by decide⟩, ⟨201, by decide⟩, ⟨182, by decide⟩, ⟨191, by decide⟩, ⟨169, by decide⟩, ⟨133, by decide⟩, ⟨123, by decide⟩, ⟨205, by decide⟩]

def orbActFlat (g : Fin 8) (r : Fin 42) : Fin 206 := (orbActFlatRow g).getD r.val ⟨0, by decide⟩

-- Finite verification lemmas (checked by kernel decide)
def checkMobiusOrb : Bool :=
  let pairs := flatMaskMuList
  (List.finRange 42).all fun r =>
    let a := orbMask r
    let s : ℤ := pairs.foldl (fun acc km => if (km.1 &&& a) == km.1 then acc + km.2 else acc) 0
    s == (if a == 0 then 1 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma checkMobiusOrb_true : checkMobiusOrb = true := by decide

def checkOrbMaskSound : Bool :=
  (List.finRange 42).all fun r =>
    (List.finRange 28).all fun e =>
      !(orbMask r)[e] || (elimTri (orbRows r) (pairVec e) == (0, 0, 0, 0, 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkOrbMaskSound_true : checkOrbMaskSound = true := by decide

def checkOrbBasisSound : Bool :=
  (List.finRange 42).all fun r =>
    let bs := orbBasis r
    bs.all (fun e => (orbMask r)[e]) &&
    let tri := buildTri (bs.map pairVec)
    (orbRows r).all (fun row => elimTri tri row == (0, 0, 0, 0, 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkOrbBasisSound_true : checkOrbBasisSound = true := by decide

def checkNextFlat : Bool :=
  (List.finRange 42).all fun r =>
    (List.finRange 28).all fun e =>
      (orbMask r)[e] ||
      let w := elimTri (orbRows r) (pairVec e)
      match nextFlat r e with
      | none => w.1 == 0 && w.2.1 == 0 && w.2.2.1 == 0 && w.2.2.2.1 == 0 && w.2.2.2.2 != 0
      | some m =>
        let tri2 := orbRows r ++ [w]
        ((orbRows (flatOrb m)).length == (orbRows r).length + 1) &&
        (orbRows (flatOrb m)).all (fun mr => elimTri tri2 (d4Row (flatSym m) mr) == (0, 0, 0, 0, 0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma checkNextFlat_true : checkNextFlat = true := by decide

def checkFlatSym : Bool :=
  (List.finRange 206).all (fun k => actMask (flatSym k) (flatMask k) == orbMask (flatOrb k)) &&
  (List.finRange 42).all (fun r => flatMask (orbRep r) == orbMask r && (orbRows r).length ≤ 4) &&
  (orbRows ⟨0, by decide⟩).isEmpty &&
  (List.finRange 42).all (fun r =>
    let s : ℤ := (List.finRange 206).foldl (fun acc k => if flatOrb k == r then acc + flatMu k else acc) 0
    s == orbWeight r) &&
  (List.finRange 8).all (fun g => (List.finRange 42).all (fun r =>
    actMask g (orbMask r) == flatMask (orbActFlat g r))) &&
  (List.finRange 206).all (fun k => flatMu k == flatMu (orbRep (flatOrb k)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma checkFlatSym_true : checkFlatSym = true := by decide

lemma foldl_add_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (l : List α) (f : α → ℤ) (init : ℤ)
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l) :
    l.foldl (fun acc x => acc + f x) init = init + ∑ x : α, f x := by
  have hfold : ∀ (xs : List α) (z : ℤ), xs.foldl (fun acc x => acc + f x) z = z + (xs.map f).sum := by
    intro xs; induction xs with
    | nil => intro z; simp
    | cons a as ih => intro z; simp [List.foldl_cons, ih, add_assoc]
  rw [hfold]
  congr 1
  have htoFinset : l.toFinset = Finset.univ := by ext x; simp [hmem x]
  rw [← htoFinset, List.sum_toFinset _ hnd]

lemma actMask_flatSym (k : Fin 206) : actMask (flatSym k) (flatMask k) = orbMask (flatOrb k) := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  simpa using List.all_eq_true.mp h.1.1.1.1.1 k (List.mem_finRange k)

lemma flatMask_orbRep (r : Fin 42) : flatMask (orbRep r) = orbMask r := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  have hr := List.all_eq_true.mp h.1.1.1.1.2 r (List.mem_finRange r)
  simp only [Bool.and_eq_true, beq_iff_eq] at hr; exact hr.1

lemma orbRows_len_le (r : Fin 42) : (orbRows r).length ≤ 4 := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  have hr := List.all_eq_true.mp h.1.1.1.1.2 r (List.mem_finRange r)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; exact hr.2

lemma orbWeight_eq_sum_mu (r : Fin 42) :
    (∑ k : Fin 206, if flatOrb k = r then flatMu k else 0) = orbWeight r := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  have hr := List.all_eq_true.mp h.1.1.2 r (List.mem_finRange r)
  simp only [beq_iff_eq] at hr
  have h1 := foldl_add_eq_sum (List.finRange 206)
    (fun k => if flatOrb k = r then flatMu k else 0) 0
    (List.nodup_finRange 206) (fun x => List.mem_finRange x)
  have heq : (List.finRange 206).foldl (fun acc k => if flatOrb k = r then acc + flatMu k else acc) 0 =
      (List.finRange 206).foldl (fun acc k => acc + (if flatOrb k = r then flatMu k else 0)) 0 := by
    refine congrArg (fun fn => List.foldl fn 0 (List.finRange 206)) (funext fun acc => funext fun k => ?_)
    by_cases hc : flatOrb k = r <;> simp [hc]
  rw [heq, h1, zero_add] at hr; exact hr

lemma actMask_orb_eq (g : Fin 8) (r : Fin 42) : actMask g (orbMask r) = flatMask (orbActFlat g r) := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  have hg := List.all_eq_true.mp h.1.2 g (List.mem_finRange g)
  simpa using List.all_eq_true.mp hg r (List.mem_finRange r)

lemma actMask_flat_closed (g : Fin 8) (a : Fin 206) : ∃ b : Fin 206, actMask g (flatMask a) = flatMask b := by
  have h1 : flatMask a = actMask (d4Inv (flatSym a)) (orbMask (flatOrb a)) := by
    rw [← actMask_flatSym a, actMask_inv]
  rw [h1, actMask_mul, actMask_orb_eq]
  exact ⟨orbActFlat (d4Mul g (d4Inv (flatSym a))) (flatOrb a), rfl⟩

def flatMaskOrder (i : Fin 206) : Fin 206 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨10, by decide⟩
  | 2 => ⟨12, by decide⟩
  | 3 => ⟨16, by decide⟩
  | 4 => ⟨13, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨91, by decide⟩
  | 7 => ⟨71, by decide⟩
  | 8 => ⟨20, by decide⟩
  | 9 => ⟨59, by decide⟩
  | 10 => ⟨66, by decide⟩
  | 11 => ⟨73, by decide⟩
  | 12 => ⟨6, by decide⟩
  | 13 => ⟨61, by decide⟩
  | 14 => ⟨53, by decide⟩
  | 15 => ⟨75, by decide⟩
  | 16 => ⟨1, by decide⟩
  | 17 => ⟨102, by decide⟩
  | 18 => ⟨67, by decide⟩
  | 19 => ⟨111, by decide⟩
  | 20 => ⟨161, by decide⟩
  | 21 => ⟨28, by decide⟩
  | 22 => ⟨138, by decide⟩
  | 23 => ⟨19, by decide⟩
  | 24 => ⟨100, by decide⟩
  | 25 => ⟨92, by decide⟩
  | 26 => ⟨8, by decide⟩
  | 27 => ⟨101, by decide⟩
  | 28 => ⟨64, by decide⟩
  | 29 => ⟨78, by decide⟩
  | 30 => ⟨37, by decide⟩
  | 31 => ⟨129, by decide⟩
  | 32 => ⟨163, by decide⟩
  | 33 => ⟨27, by decide⟩
  | 34 => ⟨167, by decide⟩
  | 35 => ⟨2, by decide⟩
  | 36 => ⟨33, by decide⟩
  | 37 => ⟨55, by decide⟩
  | 38 => ⟨103, by decide⟩
  | 39 => ⟨112, by decide⟩
  | 40 => ⟨145, by decide⟩
  | 41 => ⟨26, by decide⟩
  | 42 => ⟨125, by decide⟩
  | 43 => ⟨151, by decide⟩
  | 44 => ⟨15, by decide⟩
  | 45 => ⟨95, by decide⟩
  | 46 => ⟨97, by decide⟩
  | 47 => ⟨18, by decide⟩
  | 48 => ⟨60, by decide⟩
  | 49 => ⟨74, by decide⟩
  | 50 => ⟨108, by decide⟩
  | 51 => ⟨41, by decide⟩
  | 52 => ⟨169, by decide⟩
  | 53 => ⟨109, by decide⟩
  | 54 => ⟨134, by decide⟩
  | 55 => ⟨94, by decide⟩
  | 56 => ⟨7, by decide⟩
  | 57 => ⟨50, by decide⟩
  | 58 => ⟨77, by decide⟩
  | 59 => ⟨63, by decide⟩
  | 60 => ⟨30, by decide⟩
  | 61 => ⟨172, by decide⟩
  | 62 => ⟨29, by decide⟩
  | 63 => ⟨139, by decide⟩
  | 64 => ⟨98, by decide⟩
  | 65 => ⟨3, by decide⟩
  | 66 => ⟨34, by decide⟩
  | 67 => ⟨104, by decide⟩
  | 68 => ⟨69, by decide⟩
  | 69 => ⟨31, by decide⟩
  | 70 => ⟨173, by decide⟩
  | 71 => ⟨113, by decide⟩
  | 72 => ⟨147, by decide⟩
  | 73 => ⟨166, by decide⟩
  | 74 => ⟨106, by decide⟩
  | 75 => ⟨118, by decide⟩
  | 76 => ⟨22, by decide⟩
  | 77 => ⟨116, by decide⟩
  | 78 => ⟨154, by decide⟩
  | 79 => ⟨201, by decide⟩
  | 80 => ⟨21, by decide⟩
  | 81 => ⟨202, by decide⟩
  | 82 => ⟨204, by decide⟩
  | 83 => ⟨56, by decide⟩
  | 84 => ⟨131, by decide⟩
  | 85 => ⟨14, by decide⟩
  | 86 => ⟨86, by decide⟩
  | 87 => ⟨84, by decide⟩
  | 88 => ⟨65, by decide⟩
  | 89 => ⟨83, by decide⟩
  | 90 => ⟨179, by decide⟩
  | 91 => ⟨87, by decide⟩
  | 92 => ⟨184, by decide⟩
  | 93 => ⟨148, by decide⟩
  | 94 => ⟨88, by decide⟩
  | 95 => ⟨194, by decide⟩
  | 96 => ⟨90, by decide⟩
  | 97 => ⟨150, by decide⟩
  | 98 => ⟨191, by decide⟩
  | 99 => ⟨80, by decide⟩
  | 100 => ⟨196, by decide⟩
  | 101 => ⟨181, by decide⟩
  | 102 => ⟨190, by decide⟩
  | 103 => ⟨79, by decide⟩
  | 104 => ⟨192, by decide⟩
  | 105 => ⟨17, by decide⟩
  | 106 => ⟨49, by decide⟩
  | 107 => ⟨70, by decide⟩
  | 108 => ⟨57, by decide⟩
  | 109 => ⟨42, by decide⟩
  | 110 => ⟨160, by decide⟩
  | 111 => ⟨105, by decide⟩
  | 112 => ⟨155, by decide⟩
  | 113 => ⟨119, by decide⟩
  | 114 => ⟨38, by decide⟩
  | 115 => ⟨136, by decide⟩
  | 116 => ⟨126, by decide⟩
  | 117 => ⟨107, by decide⟩
  | 118 => ⟨137, by decide⟩
  | 119 => ⟨93, by decide⟩
  | 120 => ⟨153, by decide⟩
  | 121 => ⟨39, by decide⟩
  | 122 => ⟨165, by decide⟩
  | 123 => ⟨117, by decide⟩
  | 124 => ⟨130, by decide⟩
  | 125 => ⟨146, by decide⟩
  | 126 => ⟨110, by decide⟩
  | 127 => ⟨171, by decide⟩
  | 128 => ⟨199, by decide⟩
  | 129 => ⟨203, by decide⟩
  | 130 => ⟨135, by decide⟩
  | 131 => ⟨82, by decide⟩
  | 132 => ⟨198, by decide⟩
  | 133 => ⟨141, by decide⟩
  | 134 => ⟨186, by decide⟩
  | 135 => ⟨185, by decide⟩
  | 136 => ⟨180, by decide⟩
  | 137 => ⟨5, by decide⟩
  | 138 => ⟨58, by decide⟩
  | 139 => ⟨72, by decide⟩
  | 140 => ⟨23, by decide⟩
  | 141 => ⟨157, by decide⟩
  | 142 => ⟨24, by decide⟩
  | 143 => ⟨123, by decide⟩
  | 144 => ⟨96, by decide⟩
  | 145 => ⟨25, by decide⟩
  | 146 => ⟨159, by decide⟩
  | 147 => ⟨114, by decide⟩
  | 148 => ⟨124, by decide⟩
  | 149 => ⟨85, by decide⟩
  | 150 => ⟨142, by decide⟩
  | 151 => ⟨188, by decide⟩
  | 152 => ⟨187, by decide⟩
  | 153 => ⟨9, by decide⟩
  | 154 => ⟨62, by decide⟩
  | 155 => ⟨52, by decide⟩
  | 156 => ⟨40, by decide⟩
  | 157 => ⟨152, by decide⟩
  | 158 => ⟨48, by decide⟩
  | 159 => ⟨127, by decide⟩
  | 160 => ⟨32, by decide⟩
  | 161 => ⟨143, by decide⟩
  | 162 => ⟨76, by decide⟩
  | 163 => ⟨162, by decide⟩
  | 164 => ⟨35, by decide⟩
  | 165 => ⟨121, by decide⟩
  | 166 => ⟨176, by decide⟩
  | 167 => ⟨99, by decide⟩
  | 168 => ⟨174, by decide⟩
  | 169 => ⟨51, by decide⟩
  | 170 => ⟨132, by decide⟩
  | 171 => ⟨168, by decide⟩
  | 172 => ⟨178, by decide⟩
  | 173 => ⟨177, by decide⟩
  | 174 => ⟨36, by decide⟩
  | 175 => ⟨175, by decide⟩
  | 176 => ⟨200, by decide⟩
  | 177 => ⟨156, by decide⟩
  | 178 => ⟨115, by decide⟩
  | 179 => ⟨120, by decide⟩
  | 180 => ⟨89, by decide⟩
  | 181 => ⟨183, by decide⟩
  | 182 => ⟨149, by decide⟩
  | 183 => ⟨193, by decide⟩
  | 184 => ⟨195, by decide⟩
  | 185 => ⟨11, by decide⟩
  | 186 => ⟨43, by decide⟩
  | 187 => ⟨45, by decide⟩
  | 188 => ⟨54, by decide⟩
  | 189 => ⟨128, by decide⟩
  | 190 => ⟨47, by decide⟩
  | 191 => ⟨144, by decide⟩
  | 192 => ⟨68, by decide⟩
  | 193 => ⟨164, by decide⟩
  | 194 => ⟨46, by decide⟩
  | 195 => ⟨133, by decide⟩
  | 196 => ⟨170, by decide⟩
  | 197 => ⟨81, by decide⟩
  | 198 => ⟨197, by decide⟩
  | 199 => ⟨182, by decide⟩
  | 200 => ⟨140, by decide⟩
  | 201 => ⟨44, by decide⟩
  | 202 => ⟨122, by decide⟩
  | 203 => ⟨158, by decide⟩
  | 204 => ⟨189, by decide⟩
  | _ => ⟨205, by decide⟩

def flatMaskRank (k : Fin 206) : Fin 206 :=
  match k.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨16, by decide⟩
  | 2 => ⟨35, by decide⟩
  | 3 => ⟨65, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨137, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨56, by decide⟩
  | 8 => ⟨26, by decide⟩
  | 9 => ⟨153, by decide⟩
  | 10 => ⟨1, by decide⟩
  | 11 => ⟨185, by decide⟩
  | 12 => ⟨2, by decide⟩
  | 13 => ⟨4, by decide⟩
  | 14 => ⟨85, by decide⟩
  | 15 => ⟨44, by decide⟩
  | 16 => ⟨3, by decide⟩
  | 17 => ⟨105, by decide⟩
  | 18 => ⟨47, by decide⟩
  | 19 => ⟨23, by decide⟩
  | 20 => ⟨8, by decide⟩
  | 21 => ⟨80, by decide⟩
  | 22 => ⟨76, by decide⟩
  | 23 => ⟨140, by decide⟩
  | 24 => ⟨142, by decide⟩
  | 25 => ⟨145, by decide⟩
  | 26 => ⟨41, by decide⟩
  | 27 => ⟨33, by decide⟩
  | 28 => ⟨21, by decide⟩
  | 29 => ⟨62, by decide⟩
  | 30 => ⟨60, by decide⟩
  | 31 => ⟨69, by decide⟩
  | 32 => ⟨160, by decide⟩
  | 33 => ⟨36, by decide⟩
  | 34 => ⟨66, by decide⟩
  | 35 => ⟨164, by decide⟩
  | 36 => ⟨174, by decide⟩
  | 37 => ⟨30, by decide⟩
  | 38 => ⟨114, by decide⟩
  | 39 => ⟨121, by decide⟩
  | 40 => ⟨156, by decide⟩
  | 41 => ⟨51, by decide⟩
  | 42 => ⟨109, by decide⟩
  | 43 => ⟨186, by decide⟩
  | 44 => ⟨201, by decide⟩
  | 45 => ⟨187, by decide⟩
  | 46 => ⟨194, by decide⟩
  | 47 => ⟨190, by decide⟩
  | 48 => ⟨158, by decide⟩
  | 49 => ⟨106, by decide⟩
  | 50 => ⟨57, by decide⟩
  | 51 => ⟨169, by decide⟩
  | 52 => ⟨155, by decide⟩
  | 53 => ⟨14, by decide⟩
  | 54 => ⟨188, by decide⟩
  | 55 => ⟨37, by decide⟩
  | 56 => ⟨83, by decide⟩
  | 57 => ⟨108, by decide⟩
  | 58 => ⟨138, by decide⟩
  | 59 => ⟨9, by decide⟩
  | 60 => ⟨48, by decide⟩
  | 61 => ⟨13, by decide⟩
  | 62 => ⟨154, by decide⟩
  | 63 => ⟨59, by decide⟩
  | 64 => ⟨28, by decide⟩
  | 65 => ⟨88, by decide⟩
  | 66 => ⟨10, by decide⟩
  | 67 => ⟨18, by decide⟩
  | 68 => ⟨192, by decide⟩
  | 69 => ⟨68, by decide⟩
  | 70 => ⟨107, by decide⟩
  | 71 => ⟨7, by decide⟩
  | 72 => ⟨139, by decide⟩
  | 73 => ⟨11, by decide⟩
  | 74 => ⟨49, by decide⟩
  | 75 => ⟨15, by decide⟩
  | 76 => ⟨162, by decide⟩
  | 77 => ⟨58, by decide⟩
  | 78 => ⟨29, by decide⟩
  | 79 => ⟨103, by decide⟩
  | 80 => ⟨99, by decide⟩
  | 81 => ⟨197, by decide⟩
  | 82 => ⟨131, by decide⟩
  | 83 => ⟨89, by decide⟩
  | 84 => ⟨87, by decide⟩
  | 85 => ⟨149, by decide⟩
  | 86 => ⟨86, by decide⟩
  | 87 => ⟨91, by decide⟩
  | 88 => ⟨94, by decide⟩
  | 89 => ⟨180, by decide⟩
  | 90 => ⟨96, by decide⟩
  | 91 => ⟨6, by decide⟩
  | 92 => ⟨25, by decide⟩
  | 93 => ⟨119, by decide⟩
  | 94 => ⟨55, by decide⟩
  | 95 => ⟨45, by decide⟩
  | 96 => ⟨144, by decide⟩
  | 97 => ⟨46, by decide⟩
  | 98 => ⟨64, by decide⟩
  | 99 => ⟨167, by decide⟩
  | 100 => ⟨24, by decide⟩
  | 101 => ⟨27, by decide⟩
  | 102 => ⟨17, by decide⟩
  | 103 => ⟨38, by decide⟩
  | 104 => ⟨67, by decide⟩
  | 105 => ⟨111, by decide⟩
  | 106 => ⟨74, by decide⟩
  | 107 => ⟨117, by decide⟩
  | 108 => ⟨50, by decide⟩
  | 109 => ⟨53, by decide⟩
  | 110 => ⟨126, by decide⟩
  | 111 => ⟨19, by decide⟩
  | 112 => ⟨39, by decide⟩
  | 113 => ⟨71, by decide⟩
  | 114 => ⟨147, by decide⟩
  | 115 => ⟨178, by decide⟩
  | 116 => ⟨77, by decide⟩
  | 117 => ⟨123, by decide⟩
  | 118 => ⟨75, by decide⟩
  | 119 => ⟨113, by decide⟩
  | 120 => ⟨179, by decide⟩
  | 121 => ⟨165, by decide⟩
  | 122 => ⟨202, by decide⟩
  | 123 => ⟨143, by decide⟩
  | 124 => ⟨148, by decide⟩
  | 125 => ⟨42, by decide⟩
  | 126 => ⟨116, by decide⟩
  | 127 => ⟨159, by decide⟩
  | 128 => ⟨189, by decide⟩
  | 129 => ⟨31, by decide⟩
  | 130 => ⟨124, by decide⟩
  | 131 => ⟨84, by decide⟩
  | 132 => ⟨170, by decide⟩
  | 133 => ⟨195, by decide⟩
  | 134 => ⟨54, by decide⟩
  | 135 => ⟨130, by decide⟩
  | 136 => ⟨115, by decide⟩
  | 137 => ⟨118, by decide⟩
  | 138 => ⟨22, by decide⟩
  | 139 => ⟨63, by decide⟩
  | 140 => ⟨200, by decide⟩
  | 141 => ⟨133, by decide⟩
  | 142 => ⟨150, by decide⟩
  | 143 => ⟨161, by decide⟩
  | 144 => ⟨191, by decide⟩
  | 145 => ⟨40, by decide⟩
  | 146 => ⟨125, by decide⟩
  | 147 => ⟨72, by decide⟩
  | 148 => ⟨93, by decide⟩
  | 149 => ⟨182, by decide⟩
  | 150 => ⟨97, by decide⟩
  | 151 => ⟨43, by decide⟩
  | 152 => ⟨157, by decide⟩
  | 153 => ⟨120, by decide⟩
  | 154 => ⟨78, by decide⟩
  | 155 => ⟨112, by decide⟩
  | 156 => ⟨177, by decide⟩
  | 157 => ⟨141, by decide⟩
  | 158 => ⟨203, by decide⟩
  | 159 => ⟨146, by decide⟩
  | 160 => ⟨110, by decide⟩
  | 161 => ⟨20, by decide⟩
  | 162 => ⟨163, by decide⟩
  | 163 => ⟨32, by decide⟩
  | 164 => ⟨193, by decide⟩
  | 165 => ⟨122, by decide⟩
  | 166 => ⟨73, by decide⟩
  | 167 => ⟨34, by decide⟩
  | 168 => ⟨171, by decide⟩
  | 169 => ⟨52, by decide⟩
  | 170 => ⟨196, by decide⟩
  | 171 => ⟨127, by decide⟩
  | 172 => ⟨61, by decide⟩
  | 173 => ⟨70, by decide⟩
  | 174 => ⟨168, by decide⟩
  | 175 => ⟨175, by decide⟩
  | 176 => ⟨166, by decide⟩
  | 177 => ⟨173, by decide⟩
  | 178 => ⟨172, by decide⟩
  | 179 => ⟨90, by decide⟩
  | 180 => ⟨136, by decide⟩
  | 181 => ⟨101, by decide⟩
  | 182 => ⟨199, by decide⟩
  | 183 => ⟨181, by decide⟩
  | 184 => ⟨92, by decide⟩
  | 185 => ⟨135, by decide⟩
  | 186 => ⟨134, by decide⟩
  | 187 => ⟨152, by decide⟩
  | 188 => ⟨151, by decide⟩
  | 189 => ⟨204, by decide⟩
  | 190 => ⟨102, by decide⟩
  | 191 => ⟨98, by decide⟩
  | 192 => ⟨104, by decide⟩
  | 193 => ⟨183, by decide⟩
  | 194 => ⟨95, by decide⟩
  | 195 => ⟨184, by decide⟩
  | 196 => ⟨100, by decide⟩
  | 197 => ⟨198, by decide⟩
  | 198 => ⟨132, by decide⟩
  | 199 => ⟨128, by decide⟩
  | 200 => ⟨176, by decide⟩
  | 201 => ⟨79, by decide⟩
  | 202 => ⟨81, by decide⟩
  | 203 => ⟨129, by decide⟩
  | 204 => ⟨82, by decide⟩
  | _ => ⟨205, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma flatMaskOrder_rank : ∀ k : Fin 206, flatMaskOrder (flatMaskRank k) = k := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma flatMaskOrder_strict : ∀ i : Fin 205, (flatMask (flatMaskOrder ⟨i.val, by omega⟩)).toNat < (flatMask (flatMaskOrder ⟨i.val + 1, by omega⟩)).toNat := by decide

lemma flatMaskOrder_mono {i j : Fin 206} (hij : i < j) :
    (flatMask (flatMaskOrder i)).toNat < (flatMask (flatMaskOrder j)).toNat := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hle : iv + 1 ≤ jv := hij
  induction jv, hle using Nat.le_induction with
  | base => exact flatMaskOrder_strict ⟨iv, by omega⟩
  | succ m hm ih =>
    exact Nat.lt_trans (ih (by omega) hm) (flatMaskOrder_strict ⟨m, by omega⟩)

lemma flatMask_inj : Function.Injective flatMask := by
  intro a b hab
  have hrank : flatMaskRank a = flatMaskRank b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := flatMaskOrder_mono hlt
      rw [flatMaskOrder_rank a, flatMaskOrder_rank b, hab] at h1; exact lt_irrefl _ h1
    · have h1 := flatMaskOrder_mono hgt
      rw [flatMaskOrder_rank a, flatMaskOrder_rank b, hab] at h1; exact lt_irrefl _ h1
  rw [← flatMaskOrder_rank a, ← flatMaskOrder_rank b, hrank]

lemma flatMu_eq_orbRep (k : Fin 206) : flatMu k = flatMu (orbRep (flatOrb k)) := by
  have h := checkFlatSym_true; unfold checkFlatSym at h
  simp only [Bool.and_eq_true] at h
  simpa using List.all_eq_true.mp h.2 k (List.mem_finRange k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma flatOrb_orbActFlat : ∀ (g' : Fin 8) (r : Fin 42), flatOrb (orbActFlat g' r) = r := by decide

lemma flatMu_actMask (g : Fin 8) (k b : Fin 206) (hb : actMask g (flatMask k) = flatMask b) : flatMu b = flatMu k := by
  have horb : flatOrb b = flatOrb k := by
    have h1 : actMask (flatSym k) (flatMask k) = orbMask (flatOrb k) := actMask_flatSym k
    have h3 : flatMask b = actMask (d4Mul g (d4Inv (flatSym k))) (orbMask (flatOrb k)) := by
      rw [← hb, ← h1, ← actMask_mul, actMask_inv]
    have heq : b = orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k) := by
      apply flatMask_inj; rw [h3, actMask_orb_eq]
    rw [heq]; exact flatOrb_orbActFlat _ _
  rw [flatMu_eq_orbRep b, flatMu_eq_orbRep k, horb]

lemma actMask_and (g : Fin 8) (a b : BitVec 28) : actMask g (a &&& b) = actMask g a &&& actMask g b := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp [actMask, getElem_mkMask, BitVec.getElem_and]

lemma actMask_zero (g : Fin 8) : actMask g 0 = 0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp [actMask, getElem_mkMask]

lemma mobius_sum_orb (r : Fin 42) :
    (∑ k : Fin 206, if (flatMask k &&& orbMask r) = flatMask k then flatMu k else 0) =
      if orbMask r = 0 then (1 : ℤ) else 0 := by
  have h := List.all_eq_true.mp checkMobiusOrb_true r (List.mem_finRange r)
  simp only [beq_iff_eq] at h
  have hmap : flatMaskMuList.foldl (fun acc km => if (km.1 &&& orbMask r) = km.1 then acc + km.2 else acc) 0 =
      (List.finRange 206).foldl (fun acc k => acc + (if (flatMask k &&& orbMask r) = flatMask k then flatMu k else 0)) 0 := by
    unfold flatMaskMuList
    rw [List.foldl_map]
    congr 1; funext acc k; by_cases hc : (flatMask k &&& orbMask r) = flatMask k <;> simp [hc]
  rw [hmap, foldl_add_eq_sum (List.finRange 206) _ 0 (List.nodup_finRange 206) (fun x => List.mem_finRange x), zero_add] at h
  simpa using h

lemma mobius_sum_eq (a : Fin 206) :
    (∑ k : Fin 206, if (flatMask k &&& flatMask a) = flatMask k then flatMu k else 0) =
      if flatMask a = 0 then (1 : ℤ) else 0 := by
  set g := flatSym a
  set r := flatOrb a
  have ha : actMask g (flatMask a) = orbMask r := actMask_flatSym a
  have hz : (flatMask a = 0) ↔ (orbMask r = 0) := by
    constructor
    · intro h0; rw [← ha, h0, actMask_zero]
    · intro h0; have := congr_arg (actMask (d4Inv g)) ha; rw [actMask_inv, h0, actMask_zero] at this; exact this
  simp only [hz]
  rw [← mobius_sum_orb r]
  -- Reindex sum via k ↦ b where flatMask b = actMask g (flatMask k)
  have hbij : ∀ k : Fin 206, ∃! b : Fin 206, actMask g (flatMask k) = flatMask b := by
    intro k; rcases actMask_flat_closed g k with ⟨b, hb⟩
    exact ⟨b, hb, fun b' hb' => flatMask_inj (hb'.symm.trans hb)⟩
  refine Finset.sum_nbij (fun k => orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k)) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_univ _
  · intro k1 _ k2 _ heq
    dsimp only at heq
    have hm1 : actMask g (flatMask k1) = flatMask (orbActFlat (d4Mul g (d4Inv (flatSym k1))) (flatOrb k1)) := by
      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k1, actMask_inv]
    have hm2 : actMask g (flatMask k2) = flatMask (orbActFlat (d4Mul g (d4Inv (flatSym k2))) (flatOrb k2)) := by
      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k2, actMask_inv]
    rw [heq] at hm1
    have h12 : actMask g (flatMask k1) = actMask g (flatMask k2) := hm1.trans hm2.symm
    have := congr_arg (actMask (d4Inv g)) h12
    rw [actMask_inv, actMask_inv] at this
    exact flatMask_inj this
  · intro b _
    rcases actMask_flat_closed (d4Inv g) b with ⟨k, hk⟩
    refine ⟨k, Finset.mem_univ _, ?_⟩
    apply flatMask_inj
    rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k, actMask_inv, ← hk, actMask_mul]
    have hid : ∀ m : BitVec 28, actMask ⟨0, by decide⟩ m = m := by
      intro m; apply BitVec.eq_of_getElem_eq; intro i hi
      simp only [actMask, getElem_mkMask]
      exact congr_arg (fun e : Fin 28 => m[e]) (actPair_zero ⟨i, hi⟩)
    rw [d4Mul_inv g, hid]
  · intro k _
    set b := orbActFlat (d4Mul g (d4Inv (flatSym k))) (flatOrb k)
    have hb : actMask g (flatMask k) = flatMask b := by
      rw [← actMask_orb_eq, ← actMask_mul, ← actMask_flatSym k, actMask_inv]
    have hmu : flatMu b = flatMu k := flatMu_actMask g k b hb
    have hiff : ((flatMask k &&& flatMask a) = flatMask k) ↔ ((flatMask b &&& orbMask r) = flatMask b) := by
      rw [← hb, ← ha, ← actMask_and]
      constructor
      · intro h; rw [h]
      · intro h; have := congr_arg (actMask (d4Inv g)) h; simpa [actMask_inv] using this
    by_cases hc : (flatMask k &&& flatMask a) = flatMask k
    · simp [hc, hiff.mp hc, hmu]
    · have hc' : ¬((flatMask b &&& orbMask r) = flatMask b) := fun h => hc (hiff.mpr h)
      simp [hc, hc']

def orbOk (r : Fin 42) (x : Vec5) : Prop := ∀ row ∈ orbRows r, dot5 row x = 0

instance (r : Fin 42) (x : Vec5) : Decidable (orbOk r x) := by unfold orbOk; infer_instance

lemma orbMask_sub_eqMask_iff (r : Fin 42) (n : ℕ) (c : Vec4) :
    ((orbMask r &&& eqMask n c) = orbMask r) ↔ orbOk r (toVec5 n c) := by
  rw [bitvec_sub_iff]
  constructor
  · intro h row hrow
    have hb := List.all_eq_true.mp checkOrbBasisSound_true r (List.mem_finRange r)
    simp only [Bool.and_eq_true] at hb
    have hall_b : ∀ v ∈ (orbBasis r).map pairVec, dot5 v (toVec5 n c) = 0 := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
      have hm : (orbMask r)[e] = true := List.all_eq_true.mp hb.1 e he
      have heq := h e hm
      simp only [eqMask, getElem_fin_mkMask, decide_eq_true_eq] at heq
      exact heq
    have htri := dot5_buildTri ((orbBasis r).map pairVec) (toVec5 n c) hall_b
    have helim : elimTri (buildTri ((orbBasis r).map pairVec)) row = (0, 0, 0, 0, 0) := by
      have := List.all_eq_true.mp hb.2 row hrow
      simpa using this
    exact dot5_of_elimTri_eq_zero _ row _ htri helim
  · intro hok e he
    have hm := List.all_eq_true.mp (List.all_eq_true.mp checkOrbMaskSound_true r (List.mem_finRange r)) e (List.mem_finRange e)
    simp only [he, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
    have h0 := dot5_of_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hm
    simp [eqMask, getElem_mkMask, h0]

lemma exists_flat_of_orb (n : ℕ) (hn : 0 < n) :
    ∀ (d : ℕ) (r : Fin 42) (c : Vec4), 4 - (orbRows r).length = d → orbOk r (toVec5 n c) →
      ∃ a : Fin 206, eqMask n c = flatMask a := by
  intro d
  induction d with
  | zero =>
    intro r c hd hok
    have hsub : (orbMask r &&& eqMask n c) = orbMask r := (orbMask_sub_eqMask_iff r n c).mpr hok
    by_cases heq : eqMask n c = orbMask r
    · exact ⟨orbRep r, by rw [heq, flatMask_orbRep]⟩
    · exfalso
      have hex : ∃ e : Fin 28, (eqMask n c)[e] = true ∧ (orbMask r)[e] = false := by
        by_contra hall; push_neg at hall
        apply heq; apply BitVec.eq_of_getElem_eq; intro i hi
        cases hb : (eqMask n c)[i] with
        | true =>
          have hne := hall ⟨i, hi⟩ hb
          cases ha : (orbMask r)[i] with
          | true => rfl
          | false => exact absurd ha hne
        | false =>
          cases ha : (orbMask r)[i] with
          | false => rfl
          | true =>
            have hmem : (eqMask n c)[i] = true := (bitvec_sub_iff _ _).mp hsub ⟨i, hi⟩ ha
            rw [hb] at hmem; exact absurd hmem (by decide)
      rcases hex with ⟨e, he_eq, he_not⟩
      have hdot_e : dot5 (pairVec e) (toVec5 n c) = 0 := by
        simpa [eqMask, getElem_mkMask] using he_eq
      have hnf := List.all_eq_true.mp (List.all_eq_true.mp checkNextFlat_true r (List.mem_finRange r)) e (List.mem_finRange e)
      simp only [he_not, Bool.false_or] at hnf
      cases hstep : nextFlat r e with
      | none =>
        rw [hstep] at hnf; dsimp only at hnf
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnf
        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e
        unfold dot5 toVec5 at hw
        rw [hnf.1.1.1.1, hnf.1.1.1.2, hnf.1.1.2, hnf.1.2] at hw
        simp only [zero_mul, zero_add] at hw
        have hnz : (n : ℤ) ≠ 0 := by omega
        exact hnf.2 ((mul_eq_zero.mp hw).resolve_right hnz)
      | some m =>
        rw [hstep] at hnf; dsimp only at hnf
        simp only [Bool.and_eq_true, beq_iff_eq] at hnf
        have hle := orbRows_len_le (flatOrb m)
        omega
  | succ d ih =>
    intro r c hd hok
    have hsub : (orbMask r &&& eqMask n c) = orbMask r := (orbMask_sub_eqMask_iff r n c).mpr hok
    by_cases heq : eqMask n c = orbMask r
    · exact ⟨orbRep r, by rw [heq, flatMask_orbRep]⟩
    · have hex : ∃ e : Fin 28, (eqMask n c)[e] = true ∧ (orbMask r)[e] = false := by
        by_contra hall; push_neg at hall
        apply heq; apply BitVec.eq_of_getElem_eq; intro i hi
        cases hb : (eqMask n c)[i] with
        | true =>
          have hne := hall ⟨i, hi⟩ hb
          cases ha : (orbMask r)[i] with
          | true => rfl
          | false => exact absurd ha hne
        | false =>
          cases ha : (orbMask r)[i] with
          | false => rfl
          | true =>
            have hmem : (eqMask n c)[i] = true := (bitvec_sub_iff _ _).mp hsub ⟨i, hi⟩ ha
            rw [hb] at hmem; exact absurd hmem (by decide)
      rcases hex with ⟨e, he_eq, he_not⟩
      have hdot_e : dot5 (pairVec e) (toVec5 n c) = 0 := by
        simpa [eqMask, getElem_mkMask] using he_eq
      have hnf := List.all_eq_true.mp (List.all_eq_true.mp checkNextFlat_true r (List.mem_finRange r)) e (List.mem_finRange e)
      simp only [he_not, Bool.false_or] at hnf
      cases hstep : nextFlat r e with
      | none =>
        rw [hstep] at hnf; dsimp only at hnf
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnf
        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e
        unfold dot5 toVec5 at hw
        rw [hnf.1.1.1.1, hnf.1.1.1.2, hnf.1.1.2, hnf.1.2] at hw
        simp only [zero_mul, zero_add] at hw
        have hnz : (n : ℤ) ≠ 0 := by omega
        exact absurd ((mul_eq_zero.mp hw).resolve_right hnz) hnf.2
      | some m =>
        rw [hstep] at hnf; dsimp only at hnf
        simp only [Bool.and_eq_true, beq_iff_eq] at hnf
        have hw := dot5_elimTri_eq_zero (orbRows r) (pairVec e) (toVec5 n c) hok hdot_e
        have htri2 : ∀ u ∈ orbRows r ++ [elimTri (orbRows r) (pairVec e)], dot5 u (toVec5 n c) = 0 := by
          intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl; exact hok u hu; exact hw
        have hok_m : orbOk (flatOrb m) (toVec5 n (d4Vec (flatSym m) c)) := by
          intro mr hmr
          rw [toVec5_d4Vec, ← dot5_d4Row]
          have hm0 : elimTri (orbRows r ++ [elimTri (orbRows r) (pairVec e)]) (d4Row (flatSym m) mr) = (0, 0, 0, 0, 0) := by
            simpa using List.all_eq_true.mp hnf.2 mr hmr
          exact dot5_of_elimTri_eq_zero _ _ _ htri2 hm0
        have hd' : 4 - (orbRows (flatOrb m)).length = d := by omega
        rcases ih (flatOrb m) (d4Vec (flatSym m) c) hd' hok_m with ⟨a', ha'⟩
        rw [eqMask_d4Vec] at ha'
        have hback : eqMask n c = actMask (d4Inv (flatSym m)) (flatMask a') := by
          rw [← ha', actMask_inv]
        rcases actMask_flat_closed (d4Inv (flatSym m)) a' with ⟨a, ha⟩
        exact ⟨a, hback.trans ha⟩

lemma eqMask_mem_flats {n : ℕ} (hn : 0 < n) (c : Vec4) : ∃ a : Fin 206, eqMask n c = flatMask a := by
  have h0 : orbRows ⟨0, by decide⟩ = [] := by decide
  exact exists_flat_of_orb n hn 4 ⟨0, by decide⟩ c (by rw [h0]; rfl) (by intro r hr; rw [h0] at hr; cases hr)

def orbSet (r : Fin 42) (n : ℕ) : Finset Vec4 :=
  (Box n).filter (fun c => orbOk r (toVec5 n c))

lemma mem_orbSet {r : Fin 42} {n : ℕ} {c : Vec4} : c ∈ orbSet r n ↔ Valid n c ∧ orbOk r (toVec5 n c) := by
  simp only [orbSet, Finset.mem_filter, mem_Box]

lemma flatCount_eq_orbCount (k : Fin 206) (n : ℕ) :
    ((Box n).filter (fun c => (flatMask k &&& eqMask n c) = flatMask k)).card = (orbSet (flatOrb k) n).card := by
  apply Finset.card_bij (fun c _ => d4Vec (flatSym k) c)
  · intro c hc
    simp only [Finset.mem_filter, mem_Box] at hc
    rw [mem_orbSet]
    refine ⟨d4Vec_valid _ hc.1, (orbMask_sub_eqMask_iff (flatOrb k) n (d4Vec (flatSym k) c)).mp ?_⟩
    rw [eqMask_d4Vec, ← actMask_flatSym k, ← actMask_and, hc.2]
  · intro c₁ _ c₂ _ h
    have := congr_arg (d4Vec (d4Inv (flatSym k))) h
    simpa [d4Vec_inv] using this
  · intro c hc
    rw [mem_orbSet] at hc
    refine ⟨d4Vec (d4Inv (flatSym k)) c, ?_, d4Vec_inv' _ c⟩
    simp only [Finset.mem_filter, mem_Box]
    refine ⟨d4Vec_valid _ hc.1, ?_⟩
    have hsub := (orbMask_sub_eqMask_iff (flatOrb k) n c).mpr hc.2
    rw [← actMask_flatSym k] at hsub
    have heq := congr_arg (actMask (d4Inv (flatSym k))) hsub
    rw [actMask_and, actMask_inv, ← eqMask_d4Vec] at heq
    exact heq

lemma eight_mul_a_eq_orbit_sum {n : ℕ} (hn : 0 < n) :
    (8 : ℤ) * OMA.S_oeis_a380962.a n = ∑ r : Fin 42, orbWeight r * ((orbSet r n).card : ℤ) := by
  rw [eight_mul_a]
  have hgood : ((Good n).card : ℤ) = ∑ c ∈ Box n, if eqMask n c = 0 then (1 : ℤ) else 0 := by
    have hfilt : Good n = (Box n).filter (fun c => eqMask n c = 0) := by
      ext c; simp only [Good, Finset.mem_filter, mem_Box]
      exact ⟨fun ⟨hv, hi⟩ => ⟨hv, (eqMask_eq_zero_iff hv).mpr hi⟩,
             fun ⟨hv, hz⟩ => ⟨hv, (eqMask_eq_zero_iff hv).mp hz⟩⟩
    rw [hfilt, Finset.card_filter]; push_cast; rfl
  rw [hgood]
  have hpt : ∀ c ∈ Box n, (if eqMask n c = 0 then (1 : ℤ) else 0) =
      ∑ k : Fin 206, if (flatMask k &&& eqMask n c) = flatMask k then flatMu k else 0 := by
    intro c _
    rcases eqMask_mem_flats hn c with ⟨a, ha⟩
    rw [ha]; exact (mobius_sum_eq a).symm
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  have hinner : ∀ k : Fin 206,
      (∑ c ∈ Box n, if (flatMask k &&& eqMask n c) = flatMask k then flatMu k else 0) =
      flatMu k * ((orbSet (flatOrb k) n).card : ℤ) := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, flatCount_eq_orbCount]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := flatOrb) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [← orbWeight_eq_sum_mu r, Finset.sum_mul]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rw [hk]

-- ============================================================================
-- Part 3: Order-34 Recurrence Operator L and Exact Factorizations
-- ============================================================================

def L (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f n + 2 * f (n - 1) + 3 * f (n - 2) + 2 * f (n - 3) - 3 * f (n - 5) - 6 * f (n - 6) - 8 * f (n - 7) - 9 * f (n - 8) - 7 * f (n - 9) - 3 * f (n - 10) + 4 * f (n - 11) + 10 * f (n - 12) + 15 * f (n - 13) + 16 * f (n - 14) + 14 * f (n - 15) + 8 * f (n - 16) - 8 * f (n - 18) - 14 * f (n - 19) - 16 * f (n - 20) - 15 * f (n - 21) - 10 * f (n - 22) - 4 * f (n - 23) + 3 * f (n - 24) + 7 * f (n - 25) + 9 * f (n - 26) + 8 * f (n - 27) + 6 * f (n - 28) + 3 * f (n - 29) - 2 * f (n - 31) - 3 * f (n - 32) - 2 * f (n - 33) - f (n - 34)

lemma L_add (f g : ℕ → ℤ) (n : ℕ) : L (fun m => f m + g m) n = L f n + L g n := by
  unfold L; ring

lemma L_sub (f g : ℕ → ℤ) (n : ℕ) : L (fun m => f m - g m) n = L f n - L g n := by
  unfold L; ring

lemma L_smul (c : ℤ) (f : ℕ → ℤ) (n : ℕ) : L (fun m => c * f m) n = c * L f n := by
  unfold L; ring

lemma L_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℤ) (n : ℕ) :
    L (fun m => ∑ i ∈ s, f i m) n = ∑ i ∈ s, L (f i) n := by
  induction s using Finset.cons_induction with
  | empty => simp [L]
  | cons a s ha ih =>
    have : (fun m => ∑ i ∈ Finset.cons a s ha, f i m) = (fun m => f a m + ∑ i ∈ s, f i m) := by
      funext m; exact Finset.sum_cons ha
    rw [this, L_add, ih, Finset.sum_cons]

lemma L_congr {f g : ℕ → ℤ} {n : ℕ} (hn : 46 ≤ n) (h : ∀ m, 12 ≤ m → f m = g m) : L f n = L g n := by
  unfold L
  repeat rw [h (n - _) (by omega)]
  rw [h n (by omega)]

lemma L_eq_zero_of_mul {c : ℤ} (hc : c ≠ 0) {f : ℕ → ℤ} {n : ℕ}
    (h : L (fun m => c * f m) n = 0) : L f n = 0 := by
  rw [L_smul] at h; exact (mul_eq_zero.mp h).resolve_left hc

def op_D1_5 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - 5 * f (m - 1) + 10 * f (m - 2) - 10 * f (m - 3) + 5 * f (m - 4) - f (m - 5)
lemma L_of_D1_5 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 17 ≤ m → op_D1_5 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_5 f n + 7 * op_D1_5 f (n - 1) + 28 * op_D1_5 f (n - 2) + 82 * op_D1_5 f (n - 3) + 195 * op_D1_5 f (n - 4) + 398 * op_D1_5 f (n - 5) + 721 * op_D1_5 f (n - 6) + 1185 * op_D1_5 f (n - 7) + 1793 * op_D1_5 f (n - 8) + 2523 * op_D1_5 f (n - 9) + 3325 * op_D1_5 f (n - 10) + 4125 * op_D1_5 f (n - 11) + 4835 * op_D1_5 f (n - 12) + 5368 * op_D1_5 f (n - 13) + 5654 * op_D1_5 f (n - 14) + 5654 * op_D1_5 f (n - 15) + 5368 * op_D1_5 f (n - 16) + 4835 * op_D1_5 f (n - 17) + 4125 * op_D1_5 f (n - 18) + 3325 * op_D1_5 f (n - 19) + 2523 * op_D1_5 f (n - 20) + 1793 * op_D1_5 f (n - 21) + 1185 * op_D1_5 f (n - 22) + 721 * op_D1_5 f (n - 23) + 398 * op_D1_5 f (n - 24) + 195 * op_D1_5 f (n - 25) + 82 * op_D1_5 f (n - 26) + 28 * op_D1_5 f (n - 27) + 7 * op_D1_5 f (n - 28) + op_D1_5 f (n - 29) := by
    unfold L op_D1_5
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  rw [h (n - 26) (by omega)]
  rw [h (n - 27) (by omega)]
  rw [h (n - 28) (by omega)]
  rw [h (n - 29) (by omega)]
  ring

def op_D1_D2_3 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 1) - 3 * f (m - 2) + 3 * f (m - 3) + 3 * f (m - 4) - 3 * f (m - 5) - f (m - 6) + f (m - 7)
lemma L_of_D1_D2_3 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 19 ≤ m → op_D1_D2_3 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_D2_3 f n + 3 * op_D1_D2_3 f (n - 1) + 9 * op_D1_D2_3 f (n - 2) + 17 * op_D1_D2_3 f (n - 3) + 32 * op_D1_D2_3 f (n - 4) + 47 * op_D1_D2_3 f (n - 5) + 69 * op_D1_D2_3 f (n - 6) + 84 * op_D1_D2_3 f (n - 7) + 102 * op_D1_D2_3 f (n - 8) + 103 * op_D1_D2_3 f (n - 9) + 103 * op_D1_D2_3 f (n - 10) + 80 * op_D1_D2_3 f (n - 11) + 58 * op_D1_D2_3 f (n - 12) + 16 * op_D1_D2_3 f (n - 13) - 16 * op_D1_D2_3 f (n - 14) - 58 * op_D1_D2_3 f (n - 15) - 80 * op_D1_D2_3 f (n - 16) - 103 * op_D1_D2_3 f (n - 17) - 103 * op_D1_D2_3 f (n - 18) - 102 * op_D1_D2_3 f (n - 19) - 84 * op_D1_D2_3 f (n - 20) - 69 * op_D1_D2_3 f (n - 21) - 47 * op_D1_D2_3 f (n - 22) - 32 * op_D1_D2_3 f (n - 23) - 17 * op_D1_D2_3 f (n - 24) - 9 * op_D1_D2_3 f (n - 25) - 3 * op_D1_D2_3 f (n - 26) - op_D1_D2_3 f (n - 27) := by
    unfold L op_D1_D2_3
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  rw [h (n - 26) (by omega)]
  rw [h (n - 27) (by omega)]
  ring

def op_D1_D4_2 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 1) - 2 * f (m - 4) + 2 * f (m - 5) + f (m - 8) - f (m - 9)
lemma L_of_D1_D4_2 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 21 ≤ m → op_D1_D4_2 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_D4_2 f n + 3 * op_D1_D4_2 f (n - 1) + 6 * op_D1_D4_2 f (n - 2) + 8 * op_D1_D4_2 f (n - 3) + 10 * op_D1_D4_2 f (n - 4) + 11 * op_D1_D4_2 f (n - 5) + 11 * op_D1_D4_2 f (n - 6) + 7 * op_D1_D4_2 f (n - 7) + op_D1_D4_2 f (n - 8) - 6 * op_D1_D4_2 f (n - 9) - 12 * op_D1_D4_2 f (n - 10) - 18 * op_D1_D4_2 f (n - 11) - 22 * op_D1_D4_2 f (n - 12) - 22 * op_D1_D4_2 f (n - 13) - 18 * op_D1_D4_2 f (n - 14) - 12 * op_D1_D4_2 f (n - 15) - 6 * op_D1_D4_2 f (n - 16) + op_D1_D4_2 f (n - 17) + 7 * op_D1_D4_2 f (n - 18) + 11 * op_D1_D4_2 f (n - 19) + 11 * op_D1_D4_2 f (n - 20) + 10 * op_D1_D4_2 f (n - 21) + 8 * op_D1_D4_2 f (n - 22) + 6 * op_D1_D4_2 f (n - 23) + 3 * op_D1_D4_2 f (n - 24) + op_D1_D4_2 f (n - 25) := by
    unfold L op_D1_D4_2
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  ring

def op_D3_3 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - 3 * f (m - 3) + 3 * f (m - 6) - f (m - 9)
lemma L_of_D3_3 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 21 ≤ m → op_D3_3 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D3_3 f n + 2 * op_D3_3 f (n - 1) + 3 * op_D3_3 f (n - 2) + 5 * op_D3_3 f (n - 3) + 6 * op_D3_3 f (n - 4) + 6 * op_D3_3 f (n - 5) + 6 * op_D3_3 f (n - 6) + 4 * op_D3_3 f (n - 7) - 3 * op_D3_3 f (n - 9) - 7 * op_D3_3 f (n - 10) - 11 * op_D3_3 f (n - 11) - 12 * op_D3_3 f (n - 12) - 12 * op_D3_3 f (n - 13) - 11 * op_D3_3 f (n - 14) - 7 * op_D3_3 f (n - 15) - 3 * op_D3_3 f (n - 16) + 4 * op_D3_3 f (n - 18) + 6 * op_D3_3 f (n - 19) + 6 * op_D3_3 f (n - 20) + 6 * op_D3_3 f (n - 21) + 5 * op_D3_3 f (n - 22) + 3 * op_D3_3 f (n - 23) + 2 * op_D3_3 f (n - 24) + op_D3_3 f (n - 25) := by
    unfold L op_D3_3
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  ring

def op_D3_D6 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 3) - f (m - 6) + f (m - 9)
lemma L_of_D3_D6 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 21 ≤ m → op_D3_D6 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D3_D6 f n + 2 * op_D3_D6 f (n - 1) + 3 * op_D3_D6 f (n - 2) + 3 * op_D3_D6 f (n - 3) + 2 * op_D3_D6 f (n - 4) - 2 * op_D3_D6 f (n - 6) - 4 * op_D3_D6 f (n - 7) - 6 * op_D3_D6 f (n - 8) - 7 * op_D3_D6 f (n - 9) - 7 * op_D3_D6 f (n - 10) - 5 * op_D3_D6 f (n - 11) - 2 * op_D3_D6 f (n - 12) + 2 * op_D3_D6 f (n - 13) + 5 * op_D3_D6 f (n - 14) + 7 * op_D3_D6 f (n - 15) + 7 * op_D3_D6 f (n - 16) + 6 * op_D3_D6 f (n - 17) + 4 * op_D3_D6 f (n - 18) + 2 * op_D3_D6 f (n - 19) - 2 * op_D3_D6 f (n - 21) - 3 * op_D3_D6 f (n - 22) - 3 * op_D3_D6 f (n - 23) - 2 * op_D3_D6 f (n - 24) - op_D3_D6 f (n - 25) := by
    unfold L op_D3_D6
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  ring

def op_D1_D5 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 1) - f (m - 5) + f (m - 6)
lemma L_of_D1_D5 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 18 ≤ m → op_D1_D5 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_D5 f n + 3 * op_D1_D5 f (n - 1) + 6 * op_D1_D5 f (n - 2) + 8 * op_D1_D5 f (n - 3) + 8 * op_D1_D5 f (n - 4) + 6 * op_D1_D5 f (n - 5) + 2 * op_D1_D5 f (n - 6) - 3 * op_D1_D5 f (n - 7) - 10 * op_D1_D5 f (n - 8) - 17 * op_D1_D5 f (n - 9) - 22 * op_D1_D5 f (n - 10) - 22 * op_D1_D5 f (n - 11) - 17 * op_D1_D5 f (n - 12) - 9 * op_D1_D5 f (n - 13) + 9 * op_D1_D5 f (n - 15) + 17 * op_D1_D5 f (n - 16) + 22 * op_D1_D5 f (n - 17) + 22 * op_D1_D5 f (n - 18) + 17 * op_D1_D5 f (n - 19) + 10 * op_D1_D5 f (n - 20) + 3 * op_D1_D5 f (n - 21) - 2 * op_D1_D5 f (n - 22) - 6 * op_D1_D5 f (n - 23) - 8 * op_D1_D5 f (n - 24) - 8 * op_D1_D5 f (n - 25) - 6 * op_D1_D5 f (n - 26) - 3 * op_D1_D5 f (n - 27) - op_D1_D5 f (n - 28) := by
    unfold L op_D1_D5
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  rw [h (n - 26) (by omega)]
  rw [h (n - 27) (by omega)]
  rw [h (n - 28) (by omega)]
  ring

def op_D1_D7 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 1) - f (m - 7) + f (m - 8)
lemma L_of_D1_D7 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 20 ≤ m → op_D1_D7 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_D7 f n + 3 * op_D1_D7 f (n - 1) + 6 * op_D1_D7 f (n - 2) + 8 * op_D1_D7 f (n - 3) + 8 * op_D1_D7 f (n - 4) + 5 * op_D1_D7 f (n - 5) - op_D1_D7 f (n - 6) - 8 * op_D1_D7 f (n - 7) - 15 * op_D1_D7 f (n - 8) - 19 * op_D1_D7 f (n - 9) - 20 * op_D1_D7 f (n - 10) - 16 * op_D1_D7 f (n - 11) - 9 * op_D1_D7 f (n - 12) + 9 * op_D1_D7 f (n - 14) + 16 * op_D1_D7 f (n - 15) + 20 * op_D1_D7 f (n - 16) + 19 * op_D1_D7 f (n - 17) + 15 * op_D1_D7 f (n - 18) + 8 * op_D1_D7 f (n - 19) + op_D1_D7 f (n - 20) - 5 * op_D1_D7 f (n - 21) - 8 * op_D1_D7 f (n - 22) - 8 * op_D1_D7 f (n - 23) - 6 * op_D1_D7 f (n - 24) - 3 * op_D1_D7 f (n - 25) - op_D1_D7 f (n - 26) := by
    unfold L op_D1_D7
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  rw [h (n - 26) (by omega)]
  ring

def op_D1_D8 (f : ℕ → ℤ) (m : ℕ) : ℤ := f m - f (m - 1) - f (m - 8) + f (m - 9)
lemma L_of_D1_D8 (f : ℕ → ℤ) (n : ℕ) (hn : 46 ≤ n)
    (h : ∀ m, 21 ≤ m → op_D1_D8 f m = 0) : L f n = 0 := by
  have hfac : L f n = op_D1_D8 f n + 3 * op_D1_D8 f (n - 1) + 6 * op_D1_D8 f (n - 2) + 8 * op_D1_D8 f (n - 3) + 8 * op_D1_D8 f (n - 4) + 5 * op_D1_D8 f (n - 5) - op_D1_D8 f (n - 6) - 9 * op_D1_D8 f (n - 7) - 17 * op_D1_D8 f (n - 8) - 22 * op_D1_D8 f (n - 9) - 22 * op_D1_D8 f (n - 10) - 16 * op_D1_D8 f (n - 11) - 6 * op_D1_D8 f (n - 12) + 6 * op_D1_D8 f (n - 13) + 16 * op_D1_D8 f (n - 14) + 22 * op_D1_D8 f (n - 15) + 22 * op_D1_D8 f (n - 16) + 17 * op_D1_D8 f (n - 17) + 9 * op_D1_D8 f (n - 18) + op_D1_D8 f (n - 19) - 5 * op_D1_D8 f (n - 20) - 8 * op_D1_D8 f (n - 21) - 8 * op_D1_D8 f (n - 22) - 6 * op_D1_D8 f (n - 23) - 3 * op_D1_D8 f (n - 24) - op_D1_D8 f (n - 25) := by
    unfold L op_D1_D8
    simp only [Nat.sub_sub]
    ring
  rw [hfac]
  rw [h n (by omega)]
  rw [h (n - 1) (by omega)]
  rw [h (n - 2) (by omega)]
  rw [h (n - 3) (by omega)]
  rw [h (n - 4) (by omega)]
  rw [h (n - 5) (by omega)]
  rw [h (n - 6) (by omega)]
  rw [h (n - 7) (by omega)]
  rw [h (n - 8) (by omega)]
  rw [h (n - 9) (by omega)]
  rw [h (n - 10) (by omega)]
  rw [h (n - 11) (by omega)]
  rw [h (n - 12) (by omega)]
  rw [h (n - 13) (by omega)]
  rw [h (n - 14) (by omega)]
  rw [h (n - 15) (by omega)]
  rw [h (n - 16) (by omega)]
  rw [h (n - 17) (by omega)]
  rw [h (n - 18) (by omega)]
  rw [h (n - 19) (by omega)]
  rw [h (n - 20) (by omega)]
  rw [h (n - 21) (by omega)]
  rw [h (n - 22) (by omega)]
  rw [h (n - 23) (by omega)]
  rw [h (n - 24) (by omega)]
  rw [h (n - 25) (by omega)]
  ring

-- Universal annihilator helpers
lemma L_poly4 (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => c0 + c1*(m:ℤ) + c2*(m:ℤ)^2 + c3*(m:ℤ)^3 + c4*(m:ℤ)^4) n = 0 := by
  apply L_of_D1_5 _ n hn; intro m hm; unfold op_D1_5; dsimp only
  have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have h2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  have h3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
  have h4 : ((m - 4 : ℕ) : ℤ) = (m : ℤ) - 4 := by omega
  have h5 : ((m - 5 : ℕ) : ℤ) = (m : ℤ) - 5 := by omega
  rw [h1, h2, h3, h4, h5]; ring

lemma L_of_shift_const {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)
    (f : ℕ → ℤ) (c : ℤ) (hf : ∀ m, 12 + d ≤ m → f m - f (m - d) = c) (n : ℕ) (hn : 46 ≤ n) :
    L f n = 0 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply L_of_D1_5 _ n hn; intro m hm; unfold op_D1_5
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega); have a2 := hf (m - 2) (by omega)
    have a3 := hf (m - 3) (by omega); have a4 := hf (m - 4) (by omega)
    simp only [Nat.sub_sub] at a0 a1 a2 a3 a4; linarith
  · apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega); have a2 := hf (m - 2) (by omega)
    have a3 := hf (m - 3) (by omega); have a4 := hf (m - 4) (by omega); have a5 := hf (m - 5) (by omega)
    have a6 := hf (m - 6) (by omega); have a7 := hf (m - 7) (by omega)
    simp only [Nat.sub_sub] at a0 a1 a2 a3 a4 a5 a6 a7; linarith
  · apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3
    have a0 := hf m (by omega); have a3 := hf (m - 3) (by omega); have a6 := hf (m - 6) (by omega)
    simp only [Nat.sub_sub] at a0 a3 a6; linarith
  · apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)
    have a4 := hf (m - 4) (by omega); have a5 := hf (m - 5) (by omega)
    simp only [Nat.sub_sub] at a0 a1 a4 a5; linarith
  · apply L_of_D1_D5 _ n hn; intro m hm; unfold op_D1_D5
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)
    simp only [Nat.sub_sub] at a0 a1; linarith
  · apply L_of_D1_D7 _ n hn; intro m hm; unfold op_D1_D7
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)
    simp only [Nat.sub_sub] at a0 a1; linarith
  · apply L_of_D1_D8 _ n hn; intro m hm; unfold op_D1_D8
    have a0 := hf m (by omega); have a1 := hf (m - 1) (by omega)
    simp only [Nat.sub_sub] at a0 a1; linarith

lemma L_floor_nat (a b : ℕ) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)
    (n : ℕ) (hn : 46 ≤ n) : L (fun m => (((a * m + b) / d : ℕ) : ℤ)) n = 0 := by
  apply L_of_shift_const hd _ (a : ℤ) _ n hn
  intro m hm
  have hd0 : 0 < d := by omega
  have hstep : (a * m + b) / d = (a * (m - d) + b) / d + a := by
    have h1 : a * m + b = (a * (m - d) + b) + a * d := by
      have : m = (m - d) + d := by omega
      calc a * m + b = a * ((m - d) + d) + b := by rw [← this]
        _ = (a * (m - d) + b) + a * d := by ring
    rw [h1, Nat.add_mul_div_right _ _ hd0]
  rw [hstep]; push_cast; ring

lemma L_floor_nat_sub (a b : ℕ) (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = 8)
    (hb : b ≤ a * 12) (n : ℕ) (hn : 46 ≤ n) : L (fun m => (((a * m - b) / d : ℕ) : ℤ)) n = 0 := by
  apply L_of_shift_const hd _ (a : ℤ) _ n hn
  intro m hm
  have hd0 : 0 < d := by omega
  have hge : b ≤ a * (m - d) := le_trans hb (Nat.mul_le_mul_left a (by omega))
  have hstep : (a * m - b) / d = (a * (m - d) - b) / d + a := by
    have h1 : a * m - b = (a * (m - d) - b) + a * d := by
      have : m = (m - d) + d := by omega
      have hmul : a * m = a * (m - d) + a * d := by
        calc a * m = a * ((m - d) + d) := by rw [← this]
          _ = a * (m - d) + a * d := by ring
      omega
    rw [h1, Nat.add_mul_div_right _ _ hd0]
  rw [hstep]; push_cast; ring

lemma L_div3_quad (c0 c1 c2 : ℤ) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => if m % 3 = 0 then c0 + c1 * ((m / 3 : ℕ) : ℤ) + c2 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0) n = 0 := by
  apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3
  by_cases h3 : m % 3 = 0
  · have h3a : (m - 3) % 3 = 0 := by omega
    have h3b : (m - 6) % 3 = 0 := by omega
    have h3c : (m - 9) % 3 = 0 := by omega
    simp only [h3, h3a, h3b, h3c, ite_true]
    have e1 : (((m - 3) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega
    have e2 : (((m - 6) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 2 := by omega
    have e3 : (((m - 9) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 3 := by omega
    rw [e1, e2, e3]; ring
  · have h3a : (m - 3) % 3 ≠ 0 := by omega
    have h3b : (m - 6) % 3 ≠ 0 := by omega
    have h3c : (m - 9) % 3 ≠ 0 := by omega
    simp [h3, h3a, h3b, h3c]

lemma L_div3_div2 (a b : ℕ) (hb : b ≤ a * 4) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => if m % 3 = 0 then (((a * (m / 3) - b) / 2 : ℕ) : ℤ) else 0) n = 0 := by
  apply L_of_D3_D6 _ n hn; intro m hm; unfold op_D3_D6
  by_cases h3 : m % 3 = 0
  · have h3a : (m - 3) % 3 = 0 := by omega
    have h3b : (m - 6) % 3 = 0 := by omega
    have h3c : (m - 9) % 3 = 0 := by omega
    simp only [h3, h3a, h3b, h3c, ite_true]
    have hstep1 : (((a * (m / 3) - b) / 2 : ℕ) : ℤ) - (((a * ((m - 6) / 3) - b) / 2 : ℕ) : ℤ) = (a : ℤ) := by
      have hk : m / 3 = (m - 6) / 3 + 2 := by omega
      have hge : b ≤ a * ((m - 6) / 3) := le_trans hb (Nat.mul_le_mul_left a (by omega))
      have hmul : a * (m / 3) = a * ((m - 6) / 3) + a * 2 := by rw [hk]; ring
      have h1 : a * (m / 3) - b = (a * ((m - 6) / 3) - b) + a * 2 := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]; push_cast; ring
    have hstep2 : (((a * ((m - 3) / 3) - b) / 2 : ℕ) : ℤ) - (((a * ((m - 9) / 3) - b) / 2 : ℕ) : ℤ) = (a : ℤ) := by
      have hk : (m - 3) / 3 = (m - 9) / 3 + 2 := by omega
      have hge : b ≤ a * ((m - 9) / 3) := le_trans hb (Nat.mul_le_mul_left a (by omega))
      have hmul : a * ((m - 3) / 3) = a * ((m - 9) / 3) + a * 2 := by rw [hk]; ring
      have h1 : a * ((m - 3) / 3) - b = (a * ((m - 9) / 3) - b) + a * 2 := by omega
      rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]; push_cast; ring
    linarith
  · have h3a : (m - 3) % 3 ≠ 0 := by omega
    have h3b : (m - 6) % 3 ≠ 0 := by omega
    have h3c : (m - 9) % 3 ≠ 0 := by omega
    simp [h3, h3a, h3b, h3c]

lemma L_mul_p4 (f g : ℕ → ℤ) (cf cg : ℤ)
    (hf : ∀ m, 16 ≤ m → f m = f (m - 4) + cf)
    (hg : ∀ m, 16 ≤ m → g m = g (m - 4) + cg) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => f m * g m) n = 0 := by
  apply L_of_D1_D4_2 _ n hn; intro m hm; unfold op_D1_D4_2; dsimp only
  have f0 := hf m (by omega); have f1 := hf (m - 1) (by omega)
  have f4 := hf (m - 4) (by omega); have f5 := hf (m - 5) (by omega)
  have g0 := hg m (by omega); have g1 := hg (m - 1) (by omega)
  have g4 := hg (m - 4) (by omega); have g5 := hg (m - 5) (by omega)
  simp only [Nat.sub_sub] at f0 f1 f4 f5 g0 g1 g4 g5
  rw [f0, f1, f4, f5, g0, g1, g4, g5]; ring

lemma L_mul_p3 (f g : ℕ → ℤ) (cf cg : ℤ)
    (hf : ∀ m, 15 ≤ m → f m = f (m - 3) + cf)
    (hg : ∀ m, 15 ≤ m → g m = g (m - 3) + cg) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => f m * g m) n = 0 := by
  apply L_of_D3_3 _ n hn; intro m hm; unfold op_D3_3; dsimp only
  have f0 := hf m (by omega); have f3 := hf (m - 3) (by omega); have f6 := hf (m - 6) (by omega)
  have g0 := hg m (by omega); have g3 := hg (m - 3) (by omega); have g6 := hg (m - 6) (by omega)
  simp only [Nat.sub_sub] at f0 f3 f6 g0 g3 g6
  rw [f0, f3, f6, g0, g3, g6]; ring

lemma L_mul3_p2 (f g h : ℕ → ℤ) (cf cg ch : ℤ)
    (hf : ∀ m, 14 ≤ m → f m = f (m - 2) + cf)
    (hg : ∀ m, 14 ≤ m → g m = g (m - 2) + cg)
    (hh : ∀ m, 14 ≤ m → h m = h (m - 2) + ch) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => f m * g m * h m) n = 0 := by
  apply L_of_D1_D2_3 _ n hn; intro m hm; unfold op_D1_D2_3; dsimp only
  have f0 := hf m (by omega); have f1 := hf (m-1) (by omega); have f2 := hf (m-2) (by omega)
  have f3 := hf (m-3) (by omega); have f4 := hf (m-4) (by omega); have f5 := hf (m-5) (by omega)
  have g0 := hg m (by omega); have g1 := hg (m-1) (by omega); have g2 := hg (m-2) (by omega)
  have g3 := hg (m-3) (by omega); have g4 := hg (m-4) (by omega); have g5 := hg (m-5) (by omega)
  have h0 := hh m (by omega); have h1 := hh (m-1) (by omega); have h2 := hh (m-2) (by omega)
  have h3 := hh (m-3) (by omega); have h4 := hh (m-4) (by omega); have h5 := hh (m-5) (by omega)
  simp only [Nat.sub_sub] at f0 f1 f2 f3 f4 f5 g0 g1 g2 g3 g4 g5 h0 h1 h2 h3 h4 h5
  rw [f0, f1, f2, f3, f4, f5, g0, g1, g2, g3, g4, g5, h0, h1, h2, h3, h4, h5]; ring

lemma shift_id_step (d : ℕ) : ∀ m, 12 + d ≤ m → (m : ℤ) = ((m - d : ℕ) : ℤ) + (d : ℤ) := fun m hm => by omega
lemma shift_m_step2 : ∀ m, 14 ≤ m → (((m - 1) / 2 : ℕ) : ℤ) = ((((m - 2) - 1) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega
lemma shift_h_step2 : ∀ m, 14 ≤ m → ((m / 2 : ℕ) : ℤ) = (((m - 2) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega
lemma shift_m_step4 : ∀ m, 16 ≤ m → (((m - 1) / 2 : ℕ) : ℤ) = ((((m - 4) - 1) / 2 : ℕ) : ℤ) + 2 := fun m hm => by omega
lemma shift_h_step4 : ∀ m, 16 ≤ m → ((m / 2 : ℕ) : ℤ) = (((m - 4) / 2 : ℕ) : ℤ) + 2 := fun m hm => by omega
lemma shift_k3_step3 : ∀ m, 15 ≤ m → ((m / 3 : ℕ) : ℤ) = (((m - 3) / 3 : ℕ) : ℤ) + 1 := fun m hm => by omega
lemma shift_a4_step4 : ∀ m, 16 ≤ m → ((m / 4 : ℕ) : ℤ) = (((m - 4) / 4 : ℕ) : ℤ) + 1 := fun m hm => by omega
lemma shift_m2_step4 : ∀ m, 16 ≤ m → ((((m - 1) / 2) / 2 : ℕ) : ℤ) = (((((m - 4) - 1) / 2) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega
lemma shift_m2p_step4 : ∀ m, 16 ≤ m → (((((m - 1) / 2) + 1) / 2 : ℕ) : ℤ) = ((((((m - 4) - 1) / 2) + 1) / 2 : ℕ) : ℤ) + 1 := fun m hm => by omega

lemma L_const (c : ℤ) (n : ℕ) (hn : 46 ≤ n) : L (fun _ => c) n = 0 := by
  have h := L_poly4 c 0 0 0 0 n hn; simpa using h

lemma L_deg2_p4 (u v : ℕ → ℤ) (cu cv : ℤ)
    (hu : ∀ m, 16 ≤ m → u m = u (m - 4) + cu)
    (hv : ∀ m, 16 ≤ m → v m = v (m - 4) + cv)
    (c0 c1 c2 c3 c4 c5 : ℤ) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m)) n = 0 := by
  repeat rw [L_add]
  repeat rw [L_smul]
  have hc0 := L_const c0 n hn
  have h1 : L u n = 0 := L_of_shift_const (d := 4) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn
  have h2 : L v n = 0 := L_of_shift_const (d := 4) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn
  have h3 := L_mul_p4 u u cu cu hu hu n hn
  have h4 := L_mul_p4 u v cu cv hu hv n hn
  have h5 := L_mul_p4 v v cv cv hv hv n hn
  rw [hc0, h1, h2, h3, h4, h5]; ring

lemma L_deg2_p3 (u v : ℕ → ℤ) (cu cv : ℤ)
    (hu : ∀ m, 15 ≤ m → u m = u (m - 3) + cu)
    (hv : ∀ m, 15 ≤ m → v m = v (m - 3) + cv)
    (c0 c1 c2 c3 c4 c5 : ℤ) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m)) n = 0 := by
  repeat rw [L_add]
  repeat rw [L_smul]
  have hc0 := L_const c0 n hn
  have h1 : L u n = 0 := L_of_shift_const (d := 3) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn
  have h2 : L v n = 0 := L_of_shift_const (d := 3) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn
  have h3 := L_mul_p3 u u cu cu hu hu n hn
  have h4 := L_mul_p3 u v cu cv hu hv n hn
  have h5 := L_mul_p3 v v cv cv hv hv n hn
  rw [hc0, h1, h2, h3, h4, h5]; ring

lemma L_deg3_p2 (u v : ℕ → ℤ) (cu cv : ℤ)
    (hu : ∀ m, 14 ≤ m → u m = u (m - 2) + cu)
    (hv : ∀ m, 14 ≤ m → v m = v (m - 2) + cv)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ) (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => c0 + c1 * u m + c2 * v m + c3 * (u m * u m) + c4 * (u m * v m) + c5 * (v m * v m) +
        c6 * (u m * u m * u m) + c7 * (u m * u m * v m) + c8 * (u m * v m * v m) + c9 * (v m * v m * v m)) n = 0 := by
  repeat rw [L_add]
  repeat rw [L_smul]
  have h1c : ∀ m, 14 ≤ m → (1 : ℤ) = (1 : ℤ) + 0 := fun _ _ => by ring
  have hc0 := L_const c0 n hn
  have h1 : L u n = 0 := L_of_shift_const (d := 2) (by omega) u cu (fun m hm => by linarith [hu m hm]) n hn
  have h2 : L v n = 0 := L_of_shift_const (d := 2) (by omega) v cv (fun m hm => by linarith [hv m hm]) n hn
  have h3 : L (fun m => u m * u m) n = 0 := by simpa using L_mul3_p2 u u (fun _ => 1) cu cu 0 hu hu h1c n hn
  have h4 : L (fun m => u m * v m) n = 0 := by simpa using L_mul3_p2 u v (fun _ => 1) cu cv 0 hu hv h1c n hn
  have h5 : L (fun m => v m * v m) n = 0 := by simpa using L_mul3_p2 v v (fun _ => 1) cv cv 0 hv hv h1c n hn
  have h6 := L_mul3_p2 u u u cu cu cu hu hu hu n hn
  have h7 := L_mul3_p2 u u v cu cu cv hu hu hv n hn
  have h8 := L_mul3_p2 u v v cu cv cv hu hv hv n hn
  have h9 := L_mul3_p2 v v v cv cv cv hv hv hv n hn
  rw [hc0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring

-- ============================================================================
-- Part 4: Reusable Summation Helpers and All 42 Orbit Proofs
-- ============================================================================

lemma sum_Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Ioc a c, f x = ∑ x ∈ Finset.Ioc a b, f x + ∑ x ∈ Finset.Ioc b c, f x := by
  rw [← Finset.sum_union]
  · congr 1; ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega

lemma two_mul_sum_Ioc_id (a b : ℕ) (h : a ≤ b) :
    2 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) = (b : ℤ) * (b + 1) - (a : ℤ) * (a + 1) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]
    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp
    rw [h1, Finset.sum_singleton]; push_cast; ring

lemma six_mul_sum_Ioc_sq (a b : ℕ) (h : a ≤ b) :
    6 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) ^ 2 =
      (b : ℤ) * (b + 1) * (2 * b + 1) - (a : ℤ) * (a + 1) * (2 * a + 1) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]
    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp
    rw [h1, Finset.sum_singleton]; push_cast; ring

lemma four_mul_sum_Ioc_cube (a b : ℕ) (h : a ≤ b) :
    4 * ∑ x ∈ Finset.Ioc a b, (x : ℤ) ^ 3 =
      ((b : ℤ) * (b + 1)) ^ 2 - ((a : ℤ) * (a + 1)) ^ 2 := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ioc_split hk (Nat.le_succ k), mul_add, ih]
    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp
    rw [h1, Finset.sum_singleton]; push_cast; ring

lemma sum_Ioc_div2 (m : ℕ) :
    ∑ x ∈ Finset.Ioc 0 m, ((x / 2 : ℕ) : ℤ) = ((m / 2 : ℕ) : ℤ) * (((m + 1) / 2 : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_Ioc_split (Nat.zero_le k) (Nat.le_succ k), ih]
    have h1 : Finset.Ioc k (k + 1) = {k + 1} := by simp
    rw [h1, Finset.sum_singleton]
    by_cases hp : k % 2 = 0
    · have a1 : ((k + 1) / 2 : ℕ) = k / 2 := by omega
      have a2 : ((k + 1 + 1) / 2 : ℕ) = k / 2 + 1 := by omega
      rw [a1, a2]; push_cast; ring
    · have a1 : ((k + 1) / 2 : ℕ) = k / 2 + 1 := by omega
      have a2 : ((k + 1 + 1) / 2 : ℕ) = k / 2 + 1 := by omega
      rw [a1, a2]; push_cast; ring

lemma orbCount_eq_card {r : Fin 42} {n : ℕ} {α : Type*} [DecidableEq α] (S : Finset α)
    (toV : α → Vec4) (fromV : Vec4 → α)
    (h_mem : ∀ a ∈ S, toV a ∈ orbSet r n)
    (h_from : ∀ c ∈ orbSet r n, fromV c ∈ S)
    (h_left : ∀ a ∈ S, fromV (toV a) = a)
    (h_right : ∀ c ∈ orbSet r n, toV (fromV c) = c) :
    (orbSet r n).card = S.card := by
  symm
  exact Finset.card_bij (fun a _ => toV a) h_mem
    (fun a₁ ha₁ a₂ ha₂ h => by rw [← h_left a₁ ha₁, ← h_left a₂ ha₂, h])
    (fun c hc => ⟨fromV c, h_from c hc, h_right c hc⟩)

lemma orbRows_0 : orbRows ⟨0, by decide⟩ = [] := rfl
lemma orbRows_1 : orbRows ⟨1, by decide⟩ = [(1, -1, 0, 0, 0)] := rfl
lemma orbRows_2 : orbRows ⟨2, by decide⟩ = [(1, 0, -1, 0, 0)] := rfl
lemma orbRows_3 : orbRows ⟨3, by decide⟩ = [(2, 1, 0, 0, -1)] := rfl
lemma orbRows_4 : orbRows ⟨4, by decide⟩ = [(1, 1, 1, 0, -1)] := rfl
lemma orbRows_5 : orbRows ⟨5, by decide⟩ = [(1, 1, -1, -1, 0)] := rfl
lemma orbRows_6 : orbRows ⟨6, by decide⟩ = [(1, -1, 0, 0, 0), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_7 : orbRows ⟨7, by decide⟩ = [(1, 0, -1, 0, 0), (0, 1, 0, -1, 0)] := rfl
lemma orbRows_8 : orbRows ⟨8, by decide⟩ = [(1, 0, 0, -1, 0), (0, 1, 1, -2, 0)] := rfl
lemma orbRows_9 : orbRows ⟨9, by decide⟩ = [(3, 0, -1, 1, -1), (0, 3, 2, -2, -1)] := rfl
lemma orbRows_10 : orbRows ⟨10, by decide⟩ = [(2, 0, 0, 1, -1), (0, 2, 2, -1, -1)] := rfl
lemma orbRows_11 : orbRows ⟨11, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1)] := rfl
lemma orbRows_12 : orbRows ⟨12, by decide⟩ = [(1, 0, 0, 2, -1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_13 : orbRows ⟨13, by decide⟩ = [(3, 0, 0, 0, -1), (0, 0, 0, 3, -1)] := rfl
lemma orbRows_14 : orbRows ⟨14, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1)] := rfl
lemma orbRows_15 : orbRows ⟨15, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 1, -2, 0)] := rfl
lemma orbRows_16 : orbRows ⟨16, by decide⟩ = [(1, 0, 0, 2, -1), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_17 : orbRows ⟨17, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, -1, 0, 0)] := rfl
lemma orbRows_18 : orbRows ⟨18, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0)] := rfl
lemma orbRows_19 : orbRows ⟨19, by decide⟩ = [(1, 0, 0, 2, -1), (0, 2, 1, 0, -1)] := rfl
lemma orbRows_20 : orbRows ⟨20, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 2, 0, -1)] := rfl
lemma orbRows_21 : orbRows ⟨21, by decide⟩ = [(1, 0, 0, -1, 0), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_22 : orbRows ⟨22, by decide⟩ = [(1, 1, 0, 1, -1), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_23 : orbRows ⟨23, by decide⟩ = [(1, 0, -1, 0, 0), (0, 1, 1, 1, -1)] := rfl
lemma orbRows_24 : orbRows ⟨24, by decide⟩ = [(1, -1, 0, 0, 0), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)] := rfl
lemma orbRows_25 : orbRows ⟨25, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_26 : orbRows ⟨26, by decide⟩ = [(1, 0, 0, -1, 0), (0, 1, 0, -4, 1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_27 : orbRows ⟨27, by decide⟩ = [(3, 0, 0, 3, -2), (0, 3, 0, -6, 1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_28 : orbRows ⟨28, by decide⟩ = [(2, 0, 0, 1, -1), (0, 2, 0, -5, 1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_29 : orbRows ⟨29, by decide⟩ = [(1, 0, 0, 5, -2), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_30 : orbRows ⟨30, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_31 : orbRows ⟨31, by decide⟩ = [(3, 0, 0, 0, -1), (0, 3, 3, 0, -2), (0, 0, 0, 3, -1)] := rfl
lemma orbRows_32 : orbRows ⟨32, by decide⟩ = [(1, 0, 0, -1, 0), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_33 : orbRows ⟨33, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 2, 1, -1)] := rfl
lemma orbRows_34 : orbRows ⟨34, by decide⟩ = [(3, 0, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)] := rfl
lemma orbRows_35 : orbRows ⟨35, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -4, 1), (0, 0, 2, 1, -1)] := rfl
lemma orbRows_36 : orbRows ⟨36, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 2, 1, -1)] := rfl
lemma orbRows_37 : orbRows ⟨37, by decide⟩ = [(3, 0, 0, 0, -1), (0, 1, 2, 0, -1), (0, 0, 0, 3, -1)] := rfl
lemma orbRows_38 : orbRows ⟨38, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, -4, 1)] := rfl
lemma orbRows_39 : orbRows ⟨39, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, -1, 0), (0, 0, 1, -1, 0)] := rfl
lemma orbRows_40 : orbRows ⟨40, by decide⟩ = [(1, 0, 0, 2, -1), (0, 1, 0, 2, -1), (0, 0, 1, 2, -1)] := rfl
lemma orbRows_41 : orbRows ⟨41, by decide⟩ = [(3, 0, 0, 0, -1), (0, 3, 0, 0, -1), (0, 0, 3, 0, -1), (0, 0, 0, 3, -1)] := rfl

-- Dim 0: Orbit 41
lemma L_orb_41 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨41, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => if m % 3 = 0 then (1 : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]
  · exact L_div3_quad 1 0 0 n hn
  · intro m hm
    by_cases h3 : m % 3 = 0
    · simp only [h3, ite_true, zero_mul, add_zero]
      have hc : (orbSet ⟨41, by decide⟩ m).card = ({()} : Finset Unit).card := by
        apply orbCount_eq_card {()} (fun _ => (m/3, m/3, m/3, m/3)) (fun _ => ())
        · intro _ _; simp only [mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c _; simp
        · intro a _; rfl
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc]; simp
    · simp only [h3, ite_false]
      have hempty : orbSet ⟨41, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_41, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp

-- Dim 1: Orbs 24..40
lemma L_orb_24 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨24, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => if m % 3 = 0 then (((3 * (m / 3) - 1) / 2 : ℕ) : ℤ) else 0)]
  · exact L_div3_div2 3 1 (by omega) n hn
  · intro m hm
    by_cases h3 : m % 3 = 0
    · have hc : (orbSet ⟨24, by decide⟩ m).card = (Finset.Ioc (0) ((3 * (m / 3) - 1) / 2)).card := by
        apply orbCount_eq_card (Finset.Ioc (0) ((3 * (m / 3) - 1) / 2)) (fun t => (t, t, (m) / 3, (m) / 3)) (fun c => c.2.1)
        · intro t ht; simp only [Finset.mem_Ioc] at ht
          simp only [mem_orbSet, Valid, orbOk, orbRows_24, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_24, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_24, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega
    · have hempty : orbSet ⟨24, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_24, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp [h3]

lemma L_orb_25 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨25, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((0 * m + 0) / 1 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 0 0 1 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨25, by decide⟩ m).card = (Finset.Ioc (0) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc (0) ((1 * m - 1) / 2)) (fun t => ((m - 2 * t), t, (m - 2 * t), t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_25, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_25, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_25, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_26 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨26, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((2 * m - 1) / 5 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 2 1 5 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨26, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)) (fun t => (t, (4 * t - m), (m - 2 * t), t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_26, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_27 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨27, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (if m % 3 = 0 then (((3 * (m / 3) - 1) / 2 : ℕ) : ℤ) else 0) -
      (if m % 3 = 0 then (((1 * (m / 3) - 0) / 2 : ℕ) : ℤ) else 0))]
  · rw [L_sub, L_div3_div2 3 1 (by omega) n hn, L_div3_div2 1 0 (by omega) n hn]; ring
  · intro m hm
    by_cases h3 : m % 3 = 0
    · have hc : (orbSet ⟨27, by decide⟩ m).card = (Finset.Ioc ((1 * (m / 3)) / 2) ((3 * (m / 3) - 1) / 2)).card := by
        apply orbCount_eq_card (Finset.Ioc ((1 * (m / 3)) / 2) ((3 * (m / 3) - 1) / 2)) (fun t => (((2 * m - 3 * t)) / 3, ((6 * t - m)) / 3, (m - 2 * t), t)) (fun c => c.2.2.2)
        · intro t ht; simp only [Finset.mem_Ioc] at ht
          simp only [mem_orbSet, Valid, orbOk, orbRows_27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega
    · have hempty : orbSet ⟨27, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_27, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp [h3]

lemma L_orb_28 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨28, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((2 * m - 1) / 5 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 2 1 5 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨28, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)) (fun k => (k, (2 * m - 5 * k), (4 * k - m), (m - 2 * k))) (fun c => (m - c.2.2.2) / 2)
      · intro k hk; simp only [Finset.mem_Ioc] at hk
        simp only [mem_orbSet, Valid, orbOk, orbRows_28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro k hk; simp only [Finset.mem_Ioc] at hk; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_28, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_29 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨29, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((2 * m - 1) / 5 : ℕ) : ℤ) - (((2 * m + 0) / 7 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 2 1 5 (by omega) (by omega) n hn, L_floor_nat 2 0 7 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨29, by decide⟩ m).card = (Finset.Ioc ((2 * m) / 7) ((2 * m - 1) / 5)).card := by
      apply orbCount_eq_card (Finset.Ioc ((2 * m) / 7) ((2 * m - 1) / 5)) (fun t => ((2 * m - 5 * t), (m - 2 * t), (m - 2 * t), t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_30 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨30, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨30, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)) (fun t => ((m - 2 * t), (m - 2 * t), t, t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_30, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_31 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨31, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => if m % 3 = 0 then (-1 : ℤ) + 2 * ((m / 3 : ℕ) : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]
  · exact L_div3_quad (-1) 2 0 n hn
  · intro m hm
    by_cases h3 : m % 3 = 0
    · have hc : (orbSet ⟨31, by decide⟩ m).card = (Finset.Ioc (0) ((2 * (m / 3) - 1) / 1)).card := by
        apply orbCount_eq_card (Finset.Ioc (0) ((2 * (m / 3) - 1) / 1)) (fun t => ((m) / 3, ((2 * m - 3 * t)) / 3, t, (m) / 3)) (fun c => c.2.2.1)
        · intro t ht; simp only [Finset.mem_Ioc] at ht
          simp only [mem_orbSet, Valid, orbOk, orbRows_31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega
    · have hempty : orbSet ⟨31, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_31, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp [h3]

lemma L_orb_32 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨32, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((0 * m + 0) / 1 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 0 0 1 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨32, by decide⟩ m).card = (Finset.Ioc (0) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc (0) ((1 * m - 1) / 2)) (fun t => (t, t, t, t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_32, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_33 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨33, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((3 * m - 1) / 8 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 3 1 8 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨33, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((3 * m - 1) / 8)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((3 * m - 1) / 8)) (fun k => ((4 * k - m), (4 * k - m), k, (m - 2 * k))) (fun c => (m - c.2.2.2) / 2)
      · intro k hk; simp only [Finset.mem_Ioc] at hk
        simp only [mem_orbSet, Valid, orbOk, orbRows_33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro k hk; simp only [Finset.mem_Ioc] at hk; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_33, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_34 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨34, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => if m % 3 = 0 then (-1 : ℤ) + 2 * ((m / 3 : ℕ) : ℤ) + 0 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]
  · exact L_div3_quad (-1) 2 0 n hn
  · intro m hm
    by_cases h3 : m % 3 = 0
    · have hc : (orbSet ⟨34, by decide⟩ m).card = (Finset.Ioc (0) ((2 * (m / 3) - 1) / 1)).card := by
        apply orbCount_eq_card (Finset.Ioc (0) ((2 * (m / 3) - 1) / 1)) (fun t => ((m) / 3, t, (m) / 3, (m) / 3)) (fun c => c.2.1)
        · intro t ht; simp only [Finset.mem_Ioc] at ht
          simp only [mem_orbSet, Valid, orbOk, orbRows_34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega
    · have hempty : orbSet ⟨34, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_34, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp [h3]

lemma L_orb_35 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨35, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((3 * m - 1) / 8 : ℕ) : ℤ) - (((2 * m + 0) / 7 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 3 1 8 (by omega) (by omega) n hn, L_floor_nat 2 0 7 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨35, by decide⟩ m).card = (Finset.Ioc ((2 * m) / 7) ((3 * m - 1) / 8)).card := by
      apply orbCount_eq_card (Finset.Ioc ((2 * m) / 7) ((3 * m - 1) / 8)) (fun k => ((4 * k - m), (3 * m - 8 * k), k, (m - 2 * k))) (fun c => (m - c.2.2.2) / 2)
      · intro k hk; simp only [Finset.mem_Ioc] at hk
        simp only [mem_orbSet, Valid, orbOk, orbRows_35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro k hk; simp only [Finset.mem_Ioc] at hk; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_35, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_36 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨36, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨36, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)) (fun k => ((4 * k - m), (m - 2 * k), k, (m - 2 * k))) (fun c => (m - c.2.2.2) / 2)
      · intro k hk; simp only [Finset.mem_Ioc] at hk
        simp only [mem_orbSet, Valid, orbOk, orbRows_36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro k hk; simp only [Finset.mem_Ioc] at hk; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_37 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨37, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (if m % 3 = 0 then (((3 * (m / 3) - 1) / 2 : ℕ) : ℤ) else 0) -
      (if m % 3 = 0 then (((1 * (m / 3) - 0) / 2 : ℕ) : ℤ) else 0))]
  · rw [L_sub, L_div3_div2 3 1 (by omega) n hn, L_div3_div2 1 0 (by omega) n hn]; ring
  · intro m hm
    by_cases h3 : m % 3 = 0
    · have hc : (orbSet ⟨37, by decide⟩ m).card = (Finset.Ioc ((1 * (m / 3)) / 2) ((3 * (m / 3) - 1) / 2)).card := by
        apply orbCount_eq_card (Finset.Ioc ((1 * (m / 3)) / 2) ((3 * (m / 3) - 1) / 2)) (fun t => ((m) / 3, (m - 2 * t), t, (m) / 3)) (fun c => c.2.2.1)
        · intro t ht; simp only [Finset.mem_Ioc] at ht
          simp only [mem_orbSet, Valid, orbOk, orbRows_37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Nat.card_Ioc]; simp only [h3, ite_true]; omega
    · have hempty : orbSet ⟨37, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp [h3]

lemma L_orb_38 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨38, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((2 * m - 1) / 5 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 2 1 5 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨38, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((2 * m - 1) / 5)) (fun t => ((m - 2 * t), (m - 2 * t), (4 * t - m), t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_38, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_39 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨39, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((0 * m + 0) / 1 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 0 0 1 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨39, by decide⟩ m).card = (Finset.Ioc (0) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc (0) ((1 * m - 1) / 2)) (fun t => ((m - 2 * t), t, t, t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_39, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

lemma L_orb_40 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨40, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (((1 * m - 1) / 2 : ℕ) : ℤ) - (((1 * m + 0) / 4 : ℕ) : ℤ))]
  · rw [L_sub, L_floor_nat_sub 1 1 2 (by omega) (by omega) n hn, L_floor_nat 1 0 4 (by omega) n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨40, by decide⟩ m).card = (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)).card := by
      apply orbCount_eq_card (Finset.Ioc ((1 * m) / 4) ((1 * m - 1) / 2)) (fun t => ((m - 2 * t), (m - 2 * t), (m - 2 * t), t)) (fun c => c.2.2.2)
      · intro t ht; simp only [Finset.mem_Ioc] at ht
        simp only [mem_orbSet, Valid, orbOk, orbRows_40, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_40, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro t ht; simp only [Finset.mem_Ioc] at ht; dsimp only; try omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_40, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Nat.card_Ioc]; omega

-- Dim 2: Orbs 6..23
lemma orb_6_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨6, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), (((m - 1) / 2) - (0)) := by
  have hc : (orbSet ⟨6, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) ((m - 1) / 2))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, x, y, y)) (fun c => ⟨c.2.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_6 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨6, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]
  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 0 0 0 1 n hn
  · intro m hm; rw [orb_6_card m hm]; simp [Nat.card_Ioc]; try ring

lemma orb_7_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨7, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) (m - 2), ((m - 1 - x) - (0)) := by
  have hc : (orbSet ⟨7, by decide⟩ m).card =
      ((Finset.Ioc (0) (m - 2)).sigma (fun x => Finset.Ioc (0) (m - 1 - x))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, y, x, y)) (fun c => ⟨c.2.2.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_7, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_7 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨7, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 + (-3)*(m:ℤ) + 1*(m:ℤ)^2 + 0*(m:ℤ)^3 + 0*(m:ℤ)^4)]
  · exact L_poly4 2 (-3) 1 0 0 n hn
  · intro m hm; rw [orb_7_card m hm]; push_cast
    have hsub : ∑ x ∈ Finset.Ioc 0 (m - 2), (((m - 1 - x : ℕ) : ℤ)) = ∑ x ∈ Finset.Ioc 0 (m - 2), (((m : ℤ) - 1) - (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    simp only [Nat.sub_zero, hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_sub]
    have hs := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm2] at hs ⊢; ring_nf at hs ⊢; linarith

lemma orb_8_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨8, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x) (m - x) - 1) - (3 * x - m)) := by
  have hc : (orbSet ⟨8, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (3 * x - m) (min (2 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, 2 * x - y, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_8 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨8, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m =>
      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-2)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +
      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]
  · rw [L_add]
    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-2) n hn]
    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring
  · intro m hm; rw [orb_8_card m hm]; simp only [Nat.cast_sum]
    rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]
    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * x) (m - x) - 1 - (3 * x - m) : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc 0 (m / 3), (2 * (x : ℤ) - 1) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * x) (m - x) - 1 - (3 * x - m) : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((2 * (m : ℤ) - 1) - 4 * (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)
    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)
    have hsub : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega
    rw [hsub]; ring_nf at s1 s2 ⊢; linarith

lemma orb_9_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨9, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), (((2 * m - 3 * x - 1) / 2) - (m - 3 * x)) := by
  have hc : (orbSet ⟨9, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (m - 3 * x) ((2 * m - 3 * x - 1) / 2))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, m - 2 * x, 3 * x + y - m, y)) (fun c => ⟨c.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_9, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_9 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨9, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m =>
      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +
      ((-2) * ((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ)) +
      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]
  · rw [L_add, L_add]
    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn]
    have hm2 : L (fun m => (-2 : ℤ) * (((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ))) n = 0 := by
      rw [L_smul, L_mul_p4 _ _ 1 1 shift_m2_step4 shift_m2p_step4 n hn]; ring
    have hm2' : L (fun m => (-2 : ℤ) * ((((m-1)/2)/2:ℕ):ℤ) * (((((m-1)/2)+1)/2:ℕ):ℤ)) n = 0 := by
      simpa [mul_assoc] using hm2
    rw [hm2', L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring
  · intro m hm; rw [orb_9_card m hm]; simp only [Nat.cast_sum]
    have hsplit : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ)) -
        ∑ x ∈ Finset.Ioc 0 (m / 3), ((m : ℤ) - 3 * (x : ℤ)) := by
      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]
      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2) (f := fun x => ((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ))]
      have ha : ∑ x ∈ Finset.Ioc 0 (m / 3), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =
          ∑ x ∈ Finset.Ioc 0 (m / 3), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ) - ((m : ℤ) - 3 * (x : ℤ))) := by
        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
      have hb : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((2 * m - 3 * x - 1) / 2 - (m - 3 * x) : ℕ) : ℤ) =
          ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ) - ((x / 2 : ℕ) : ℤ)) := by
        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
      rw [ha, hb, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, sum_Ioc_div2]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    have s2 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)
    ring_nf at s1 s2 ⊢; linarith

lemma L_common_10 (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => 2 * (∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))) n = 0 := by
  rw [L_congr hn (g := fun m =>
      ((0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +
      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))))]
  · rw [L_add]
    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn]
    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]; ring
  · intro m hm
    rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ (m - 1) / 2)]
    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 (m / 3), (2 * (x : ℤ) - 1) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 (m / 3) (Nat.zero_le _)
    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)
    have hsub : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega
    rw [hsub]; ring_nf at s1 s2 ⊢; linarith

lemma orb_10_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨10, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x) (m - x) - 1) - (0)) := by
  have hc : (orbSet ⟨10, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, m - x - y, y, m - 2 * x)) (fun c => ⟨c.1, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_10 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨10, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]
  · exact L_common_10 n hn
  · intro m hm; rw [orb_10_card m hm]; simp

lemma orb_11_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨11, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (m / 4) ((m - 1) / 2), ((min (2 * x) (m - x) - 1) - (0)) := by
  have hc : (orbSet ⟨11, by decide⟩ m).card =
      ((Finset.Ioc (m / 4) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, m - 2 * x, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_11, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_11 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨11, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m =>
      (2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ)) -
      ((0:ℤ) + 0*(m:ℤ) + 0*((m/4:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*((m/4:ℕ):ℤ)) + 2*(((m/4:ℕ):ℤ)*((m/4:ℕ):ℤ))))]
  · rw [L_sub, L_common_10 n hn, L_deg2_p4 (fun m => (m:ℤ)) (fun m => ((m/4:ℕ):ℤ)) 4 1 (shift_id_step 4) shift_a4_step4 0 0 0 0 0 2 n hn]; ring
  · intro m hm; rw [orb_11_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]
    rw [sum_Ioc_split (Nat.zero_le (m / 4)) (by omega : m / 4 ≤ (m - 1) / 2) (f := fun x => ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]
    have h1 : ∑ x ∈ Finset.Ioc 0 (m / 4), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 (m / 4), (2 * (x : ℤ) - 1) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 (m / 4) (Nat.zero_le _)
    ring_nf at s1 ⊢; linarith

lemma orb_12_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨12, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((2 * x - 1) - (0)) := by
  have hc : (orbSet ⟨12, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (2 * x - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, y, m - 2 * x, x)) (fun c => ⟨c.2.2.2, c.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_12, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_12 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨12, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]
  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 0 0 0 1 n hn
  · intro m hm; rw [orb_12_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]
    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((2 * x - 1 : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (2 * (x : ℤ) - 1) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    ring_nf at s1 ⊢; linarith

lemma L_orb_13 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨13, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => if m % 3 = 0 then (2 : ℤ) + (-7) * ((m / 3 : ℕ) : ℤ) + 7 * ((m / 3 : ℕ) : ℤ) ^ 2 else 0)]
  · exact L_div3_quad 2 (-7) 7 n hn
  · intro m hm
    by_cases h3 : m % 3 = 0
    · simp only [h3, ite_true]
      have hc : (orbSet ⟨13, by decide⟩ m).card = ((Finset.Ioc 0 (2 * (m / 3) - 1)).sigma (fun x => Finset.Ioc 0 (min (2 * (m / 3)) (3 * (m / 3) - x) - 1))).card := by
        apply orbCount_eq_card _ (fun p => (m / 3, p.1, p.2, m / 3)) (fun c => ⟨c.2.1, c.2.2.1⟩)
        · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
        · intro p _; rcases p with ⟨x, y⟩; rfl
        · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
          simp only [mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
          refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
      rw [hc, Finset.card_sigma]; simp only [Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]
      rw [sum_Ioc_split (Nat.zero_le (m / 3)) (by omega : m / 3 ≤ 2 * (m / 3) - 1)]
      have h1 : ∑ x ∈ Finset.Ioc 0 (m / 3), ((min (2 * (m / 3)) (3 * (m / 3) - x) - 1 : ℕ) : ℤ) =
          ∑ _ ∈ Finset.Ioc 0 (m / 3), (2 * ((m / 3 : ℕ) : ℤ) - 1) := by
        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
      have h2 : ∑ x ∈ Finset.Ioc (m / 3) (2 * (m / 3) - 1), ((min (2 * (m / 3)) (3 * (m / 3) - x) - 1 : ℕ) : ℤ) =
          ∑ x ∈ Finset.Ioc (m / 3) (2 * (m / 3) - 1), ((3 * ((m / 3 : ℕ) : ℤ) - 1) - (x : ℤ)) := by
        apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
      rw [h1, h2]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have s2 := two_mul_sum_Ioc_id (m / 3) (2 * (m / 3) - 1) (by omega)
      have hb1 : ((2 * (m / 3) - 1 : ℕ) : ℤ) = 2 * ((m / 3 : ℕ) : ℤ) - 1 := by omega
      have hb2 : ((2 * (m / 3) - 1 - m / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - 1 := by omega
      rw [hb1] at s2; rw [hb2]; ring_nf at s2 ⊢; linarith
    · simp only [h3, ite_false]
      have hempty : orbSet ⟨13, by decide⟩ m = ∅ := by
        ext c; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [Finset.notMem_empty, iff_false, mem_orbSet, Valid, orbOk, orbRows_13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      rw [hempty]; simp

lemma orb_14_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨14, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (m / 4) ((m - 1) / 2), ((min (2 * m - 4 * x) (m - x) - 1) - (0)) := by
  have hc : (orbSet ⟨14, by decide⟩ m).card =
      ((Finset.Ioc (m / 4) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * m - 4 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, 4 * x - m, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_14 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨14, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m =>
      ((0:ℤ) + 0*(m:ℤ) + (-6)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 4*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +
      ((0:ℤ) + 0*(m:ℤ) + 3*((m/3:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/3:ℕ):ℤ)) + 3*(((m/3:ℕ):ℤ)*((m/3:ℕ):ℤ))) +
      ((0:ℤ) + 0*(m:ℤ) + 3*((m/4:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-2)*((m:ℤ)*((m/4:ℕ):ℤ)) + 1*(((m/4:ℕ):ℤ)*((m/4:ℕ):ℤ))))]
  · rw [L_add, L_add]
    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-6) 0 4 (-4) n hn]
    rw [L_deg2_p3 (fun m => (m:ℤ)) (fun m => ((m/3:ℕ):ℤ)) 3 1 (shift_id_step 3) shift_k3_step3 0 0 3 0 (-2) 3 n hn]
    rw [L_deg2_p4 (fun m => (m:ℤ)) (fun m => ((m/4:ℕ):ℤ)) 4 1 (shift_id_step 4) shift_a4_step4 0 0 3 0 (-2) 1 n hn]; ring
  · intro m hm; rw [orb_14_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]
    rw [sum_Ioc_split (by omega : m / 4 ≤ m / 3) (by omega : m / 3 ≤ (m - 1) / 2)]
    have h1 : ∑ x ∈ Finset.Ioc (m / 4) (m / 3), ((min (2 * m - 4 * x) (m - x) - 1 : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc (m / 4) (m / 3), (((m : ℤ) - 1) - (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    have h2 : ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((min (2 * m - 4 * x) (m - x) - 1 : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc (m / 3) ((m - 1) / 2), ((2 * (m : ℤ) - 1) - 4 * (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, h2]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have s1 := two_mul_sum_Ioc_id (m / 4) (m / 3) (by omega)
    have s2 := two_mul_sum_Ioc_id (m / 3) ((m - 1) / 2) (by omega)
    have hb1 : ((m / 3 - m / 4 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) - ((m / 4 : ℕ) : ℤ) := by omega
    have hb2 : (((m - 1) / 2 - m / 3 : ℕ) : ℤ) = (((m - 1) / 2 : ℕ) : ℤ) - ((m / 3 : ℕ) : ℤ) := by omega
    rw [hb1, hb2]; ring_nf at s1 s2 ⊢; linarith

lemma orb_15_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨15, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x) (m - x) - 1) - (0)) := by
  have hc : (orbSet ⟨15, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, 2 * x - y, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_15, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_15 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨15, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]
  · exact L_common_10 n hn
  · intro m hm; rw [orb_15_card m hm]; simp

lemma orb_16_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨16, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x) (m - x) - 1) - (0)) := by
  have hc : (orbSet ⟨16, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * x) (m - x) - 1))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, y, x, x)) (fun c => ⟨c.2.2.2, c.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_16, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_16 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨16, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x) (m - x) - 1 : ℕ) : ℤ))]
  · exact L_common_10 n hn
  · intro m hm; rw [orb_16_card m hm]; simp

lemma orb_17_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨17, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x - 1) ((m - 1) / 2)) - (0)) := by
  have hc : (orbSet ⟨17, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (min (2 * x - 1) ((m - 1) / 2)))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, y, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_17, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_17, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_17, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma orb_17_closed (m : ℕ) (hm : 12 ≤ m) :
    ((orbSet ⟨17, by decide⟩ m).card : ℤ) =
      (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ) * (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ))) +
      ((((m - 1) / 2 : ℕ) : ℤ) - (((((m - 1) / 2 + 1) / 2 : ℕ) : ℤ))) * (((m - 1) / 2 : ℕ) : ℤ) := by
  rw [orb_17_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]
  set M := (m - 1) / 2; set K := (M + 1) / 2
  rw [sum_Ioc_split (Nat.zero_le K) (by omega : K ≤ M)]
  have h1 : ∑ x ∈ Finset.Ioc 0 K, ((min (2 * x - 1) M : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 K, (2 * (x : ℤ) - 1) := by
    apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
  have h2 : ∑ x ∈ Finset.Ioc K M, ((min (2 * x - 1) M : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc K M, (M : ℤ) := by
    apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
  rw [h1, h2, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have s1 := two_mul_sum_Ioc_id 0 K (Nat.zero_le _)
  have hsub : ((M - K : ℕ) : ℤ) = (M : ℤ) - (K : ℤ) := by omega
  rw [hsub]; ring_nf at s1 ⊢; linarith

lemma L_orb_17 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨17, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(((m-1)/2:ℕ):ℤ) + 0*(((((m-1)/2+1)/2:ℕ):ℤ)) + 1*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((((m-1)/2+1)/2:ℕ):ℤ))) + 1*((((((m-1)/2+1)/2:ℕ):ℤ))*(((((m-1)/2+1)/2:ℕ):ℤ))))]
  · exact L_deg2_p4 (fun m => (((m-1)/2:ℕ):ℤ)) (fun m => (((((m-1)/2)+1)/2:ℕ):ℤ)) 2 1 shift_m_step4 shift_m2p_step4 0 0 0 1 (-1) 1 n hn
  · intro m hm; rw [orb_17_closed m hm]; ring

lemma L_common_18 (n : ℕ) (hn : 46 ≤ n) :
    L (fun m => 2 * (∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))) n = 0 := by
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + (-3)*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 2*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-1)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]
  · exact L_deg2_p4 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 4 2 (shift_id_step 4) shift_m_step4 0 0 (-3) 0 2 (-1) n hn
  · intro m hm
    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ) = ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m : ℤ) - 1) - (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, Finset.sum_sub_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    ring_nf at s1 ⊢; linarith

lemma orb_18_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨18, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((m - 1 - x) - (0)) := by
  have hc : (orbSet ⟨18, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (m - 1 - x))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * x, x, y, x)) (fun c => ⟨c.2.2.2, c.2.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_18, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_18 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨18, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]
  · exact L_common_18 n hn
  · intro m hm; rw [orb_18_card m hm]; simp

lemma orb_19_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨19, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((min (2 * x - 1) ((m - 1) / 2)) - (x / 2)) := by
  have hc : (orbSet ⟨19, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (x / 2) (min (2 * x - 1) ((m - 1) / 2)))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * y, x, m - 2 * x, y)) (fun c => ⟨c.2.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_19 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨19, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => ((orbSet ⟨17, by decide⟩ m).card : ℤ) - ((((m-1)/2)/2 : ℕ) : ℤ) * (((((m-1)/2)+1)/2 : ℕ) : ℤ))]
  · rw [L_sub, L_orb_17 n hn, L_mul_p4 _ _ 1 1 shift_m2_step4 shift_m2p_step4 n hn]; ring
  · intro m hm; rw [orb_19_card m hm, orb_17_card m hm]; simp only [Nat.sub_zero, Nat.cast_sum]
    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((min (2 * x - 1) ((m - 1) / 2) - x / 2 : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((min (2 * x - 1) ((m - 1) / 2) : ℕ) : ℤ) - ((x / 2 : ℕ) : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, Finset.sum_sub_distrib, sum_Ioc_div2]

lemma orb_20_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨20, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), (((m - 1) / 2) - (m / 2 - x)) := by
  have hc : (orbSet ⟨20, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (m / 2 - x) ((m - 1) / 2))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - 2 * y, m - 2 * x, x, y)) (fun c => ⟨c.2.2.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_20, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_20, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_20, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_20 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨20, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => (0:ℤ) + 1*(((m-1)/2:ℕ):ℤ) + 0*((m/2:ℕ):ℤ) + 3*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-2)*((((m-1)/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 0*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)))]
  · exact L_deg2_p4 (fun m => (((m-1)/2:ℕ):ℤ)) (fun m => ((m/2:ℕ):ℤ)) 2 2 shift_m_step4 shift_h_step4 0 1 0 3 (-2) 0 n hn
  · intro m hm; rw [orb_20_card m hm]; simp only [Nat.cast_sum]
    have h1 : ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), (((m - 1) / 2 - (m / 2 - x) : ℕ) : ℤ) =
        ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((((m - 1) / 2 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ) + (x : ℤ)) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx; omega
    rw [h1, Finset.sum_add_distrib]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    ring_nf at s1 ⊢; linarith

lemma orb_21_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨21, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((m - 1 - x) - (0)) := by
  have hc : (orbSet ⟨21, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (m - 1 - x))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, y, x, x)) (fun c => ⟨c.2.2.2, c.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_21, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_21, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_21, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_21 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨21, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]
  · exact L_common_18 n hn
  · intro m hm; rw [orb_21_card m hm]; simp

lemma orb_22_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨22, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) ((m - 1) / 2), ((m - 1 - x) - (0)) := by
  have hc : (orbSet ⟨22, by decide⟩ m).card =
      ((Finset.Ioc (0) ((m - 1) / 2)).sigma (fun x => Finset.Ioc (0) (m - 1 - x))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (m - x - y, y, x, x)) (fun c => ⟨c.2.2.2, c.2.1⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_22 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨22, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 2) (by decide)
  rw [L_congr hn (g := fun m => 2 * ∑ x ∈ Finset.Ioc 0 ((m - 1) / 2), ((m - 1 - x : ℕ) : ℤ))]
  · exact L_common_18 n hn
  · intro m hm; rw [orb_22_card m hm]; simp

lemma orb_23_card (m : ℕ) (hm : 12 ≤ m) :
    (orbSet ⟨23, by decide⟩ m).card = ∑ x ∈ Finset.Ioc (0) (m - 2), ((m - 1 - x) - (0)) := by
  have hc : (orbSet ⟨23, by decide⟩ m).card =
      ((Finset.Ioc (0) (m - 2)).sigma (fun x => Finset.Ioc (0) (m - 1 - x))).card := by
    apply orbCount_eq_card _ (fun p => let x := p.1; let y := p.2; (x, m - x - y, x, y)) (fun c => ⟨c.2.2.1, c.2.2.2⟩)
    · intro p hp; rcases p with ⟨x, y⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
      simp only [mem_orbSet, Valid, orbOk, orbRows_23, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
      simp only [mem_orbSet, Valid, orbOk, orbRows_23, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
    · intro p _; rcases p with ⟨x, y⟩; rfl
    · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
      simp only [mem_orbSet, Valid, orbOk, orbRows_23, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
      refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
  rw [hc, Finset.card_sigma]
  apply Finset.sum_congr rfl; intro x _; exact Nat.card_Ioc _ _

lemma L_orb_23 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨23, by decide⟩ m).card : ℤ)) n = 0 := by
  rw [L_congr hn (g := fun m => ((orbSet ⟨7, by decide⟩ m).card : ℤ))]
  · exact L_orb_7 n hn
  · intro m hm; rw [orb_23_card m hm, orb_7_card m hm]

-- Dim 3: Orbs 1..5
lemma L_orb_1 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨1, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 12) (by decide)
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 16*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-18)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]
  · exact L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 16 0 (-18) 0 0 6 0 (-4) n hn
  · intro m hm
    have hc : (orbSet ⟨1, by decide⟩ m).card =
        ((Finset.Ioc 0 ((m - 1) / 2)).sigma (fun x => (Finset.Ioc 0 (m - 1 - x)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by
      apply orbCount_eq_card _ (fun p => (p.1, p.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)
      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]
    rw [Finset.mul_sum]
    have hinner : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),
        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
        6 * ((m : ℤ) - 1) * ((m : ℤ) - 2) + 12 * (x : ℤ) - 12 * (x : ℤ) ^ 2 := by
      intro x hx; simp only [Finset.mem_Ioc] at hx
      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 1 - x)]
      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      have hb : ∑ y ∈ Finset.Ioc x (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (m - 1 - x), (((m : ℤ) - 1) - (y : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have s1 := two_mul_sum_Ioc_id x (m - 1 - x) (by omega)
      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega
      have hb2 : ((m - 1 - x - x : ℕ) : ℤ) = (m : ℤ) - 1 - 2 * (x : ℤ) := by omega
      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    have s2 := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)
    ring_nf at s1 s2 ⊢; linarith

lemma L_orb_2 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨2, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 6) (by decide)
  rw [L_congr hn (g := fun m => (-6 : ℤ) + 13*(m:ℤ) + (-9)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4)]
  · exact L_poly4 (-6) 13 (-9) 2 0 n hn
  · intro m hm
    have hc : (orbSet ⟨2, by decide⟩ m).card =
        ((Finset.Ioc 0 (m - 2)).sigma (fun x => Finset.Ioc 0 (m - 1 - x) ×ˢ Finset.Ioc 0 (m - 1 - x))).card := by
      apply orbCount_eq_card _ (fun p => (p.1, p.2.1, p.1, p.2.2)) (fun c => ⟨c.1, (c.2.1, c.2.2.2)⟩)
      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc] at hp
        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Finset.card_sigma]; simp only [Finset.card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum, Nat.cast_mul]
    have h1 : ∑ x ∈ Finset.Ioc 0 (m - 2), (((m - 1 - x : ℕ) : ℤ) * ((m - 1 - x : ℕ) : ℤ)) =
        ∑ x ∈ Finset.Ioc 0 (m - 2), (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (x : ℤ) + (x : ℤ) ^ 2) := by
      apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_Ioc] at hx
      have : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega
      rw [this]; ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)
    have s2 := six_mul_sum_Ioc_sq 0 (m - 2) (Nat.zero_le _)
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm2] at s1 s2 ⊢; have s1m := congr_arg ((m : ℤ) * ·) s1; ring_nf at s1 s2 s1m ⊢; linarith

lemma L_orb_3 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨3, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 12) (by decide)
  rw [L_congr hn (g := fun m => (0:ℤ) + 0*(m:ℤ) + 4*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-18)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 0*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 12*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-10)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)))]
  · exact L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 4 0 0 (-18) 0 0 12 (-10) n hn
  · intro m hm
    have hc : (orbSet ⟨3, by decide⟩ m).card =
        ((Finset.Ioc 0 ((m - 1) / 2)).sigma (fun x => (Finset.Ioc 0 (2 * x - 1)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by
      apply orbCount_eq_card _ (fun p => (p.1, m - 2 * p.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)
      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]
    rw [Finset.mul_sum]
    have hinner : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),
        12 * (∑ y ∈ Finset.Ioc 0 (2 * x - 1), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
        (-12) * ((m : ℤ) - 1) + (24 * (m : ℤ) - 6) * (x : ℤ) - 30 * (x : ℤ) ^ 2 := by
      intro x hx; simp only [Finset.mem_Ioc] at hx
      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ 2 * x - 1)]
      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      have hb : ∑ y ∈ Finset.Ioc x (2 * x - 1), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (2 * x - 1), (((m : ℤ) - 1) - (y : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have s1 := two_mul_sum_Ioc_id x (2 * x - 1) (by omega)
      have hb1 : ((2 * x - 1 : ℕ) : ℤ) = 2 * (x : ℤ) - 1 := by omega
      have hb2 : ((2 * x - 1 - x : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    have s2 := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)
    have s1m := congr_arg ((m : ℤ) * ·) s1; ring_nf at s1 s2 s1m ⊢; linarith

lemma L_orb_4 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨4, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 12) (by decide)
  rw [L_congr hn (g := fun m =>
      ((0:ℤ) + 0*(m:ℤ) + 16*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-18)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + (-4)*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))) +
      ((-12:ℤ) + 26*(m:ℤ) + (-18)*(m:ℤ)^2 + 4*(m:ℤ)^3 + 0*(m:ℤ)^4) -
      ((0:ℤ) + 0*(m:ℤ) + 26*(((m-1)/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-36)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)) + 18*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 12*((m:ℤ)*(m:ℤ)*(((m-1)/2:ℕ):ℤ)) + (-12)*((m:ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)) + 4*((((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ)*(((m-1)/2:ℕ):ℤ))))]
  · rw [L_sub, L_add]
    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 16 0 (-18) 0 0 6 0 (-4) n hn]
    rw [L_poly4 (-12) 26 (-18) 4 0 n hn]
    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => (((m-1)/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_m_step2 0 0 26 0 (-36) 18 0 12 (-12) 4 n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨4, by decide⟩ m).card =
        ((Finset.Ioc 0 (m - 2)).sigma (fun x => (Finset.Ioc 0 (m - 1 - x)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by
      apply orbCount_eq_card _ (fun p => (p.1, m - p.1 - p.2.1, p.2.1, p.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, c.2.2.2⟩⟩)
      · intro p hp; rcases p with ⟨x, ⟨y, z⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro p _; rcases p with ⟨x, ⟨y, z⟩⟩; rfl
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum]
    rw [sum_Ioc_split (Nat.zero_le ((m - 1) / 2)) (by omega : (m - 1) / 2 ≤ m - 2), mul_add, Finset.mul_sum, Finset.mul_sum]
    have hpart1 : ∀ x ∈ Finset.Ioc 0 ((m - 1) / 2),
        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
        6 * ((m : ℤ) - 1) * ((m : ℤ) - 2) + 12 * (x : ℤ) - 12 * (x : ℤ) ^ 2 := by
      intro x hx; simp only [Finset.mem_Ioc] at hx
      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 1 - x)]
      have ha : ∑ y ∈ Finset.Ioc 0 x, ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1) - (x : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      have hb : ∑ y ∈ Finset.Ioc x (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ y ∈ Finset.Ioc x (m - 1 - x), (((m : ℤ) - 1) - (y : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      rw [ha, hb]; simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have s1 := two_mul_sum_Ioc_id x (m - 1 - x) (by omega)
      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega
      have hb2 : ((m - 1 - x - x : ℕ) : ℤ) = (m : ℤ) - 1 - 2 * (x : ℤ) := by omega
      rw [hb1] at s1; rw [hb2]; ring_nf at s1 ⊢; linarith
    have hpart2 : ∀ x ∈ Finset.Ioc ((m - 1) / 2) (m - 2),
        12 * (∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
        12 * (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (x : ℤ) + (x : ℤ) ^ 2) := by
      intro x hx; simp only [Finset.mem_Ioc] at hx
      have ha : ∑ y ∈ Finset.Ioc 0 (m - 1 - x), ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (m - 1 - x), (((m : ℤ) - 1) - (x : ℤ)) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy; omega
      rw [ha]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have hb1 : ((m - 1 - x : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega
      rw [hb1]; ring
    rw [Finset.sum_congr rfl hpart1, Finset.sum_congr rfl hpart2]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1a := two_mul_sum_Ioc_id 0 ((m - 1) / 2) (Nat.zero_le _)
    have s2a := six_mul_sum_Ioc_sq 0 ((m - 1) / 2) (Nat.zero_le _)
    have s1b := two_mul_sum_Ioc_id ((m - 1) / 2) (m - 2) (by omega)
    have s2b := six_mul_sum_Ioc_sq ((m - 1) / 2) (m - 2) (by omega)
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hsub : ((m - 2 - (m - 1) / 2 : ℕ) : ℤ) = (m : ℤ) - 2 - (((m - 1) / 2 : ℕ) : ℤ) := by omega
    rw [hm2] at s1b s2b; have s1bm := congr_arg ((m : ℤ) * ·) s1b; rw [hsub]; ring_nf at s1a s2a s1b s2b s1bm ⊢; linarith

lemma L_orb_5 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨5, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 6) (by decide)
  rw [L_congr hn (g := fun m =>
      ((-6:ℤ) + 13*(m:ℤ) + (-9)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4) -
      ((0:ℤ) + 4*(m:ℤ) + (-6)*(m:ℤ)^2 + 2*(m:ℤ)^3 + 0*(m:ℤ)^4) +
      ((0:ℤ) + 0*(m:ℤ) + (-2)*((m/2:ℕ):ℤ) + 0*((m:ℤ)*(m:ℤ)) + (-6)*((m:ℤ)*((m/2:ℕ):ℤ)) + 6*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 0*((m:ℤ)*(m:ℤ)*(m:ℤ)) + 6*((m:ℤ)*(m:ℤ)*((m/2:ℕ):ℤ)) + (-12)*((m:ℤ)*((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)) + 8*(((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ)*((m/2:ℕ):ℤ))))]
  · rw [L_add, L_sub]
    rw [L_poly4 (-6) 13 (-9) 2 0 n hn, L_poly4 0 4 (-6) 2 0 n hn]
    rw [L_deg3_p2 (fun m => (m:ℤ)) (fun m => ((m/2:ℕ):ℤ)) 2 1 (shift_id_step 2) shift_h_step2 0 0 (-2) 0 (-6) 6 0 6 (-12) 8 n hn]; ring
  · intro m hm
    have hc : (orbSet ⟨5, by decide⟩ m).card =
        ((Finset.Ioc 1 (m - 1)).sigma (fun s => (Finset.Ioc 0 (s - 1)).sigma (fun a => Finset.Ioc (s + a - m) (min (s - 1) (a + m - s - 1))))).card := by
      apply orbCount_eq_card _ (fun p => (p.2.1, p.1 - p.2.1, p.2.2, p.1 - p.2.2)) (fun c => ⟨c.1 + c.2.1, ⟨c.1, c.2.2.1⟩⟩)
      · intro p hp; rcases p with ⟨s, ⟨a, b⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5]; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc; omega
      · intro p hp; rcases p with ⟨s, ⟨a, b⟩⟩; simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
        dsimp only; have hs : a + (s - a) = s := by omega
        simp [hs]
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩
        simp only [mem_orbSet, Valid, orbOk, orbRows_5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, dot5, toVec5] at hc
        refine Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (Prod.ext (by first | rfl | (dsimp only; omega)) (by first | rfl | (dsimp only; omega))))
    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Nat.card_Ioc, Nat.cast_sum]
    rw [sum_Ioc_split (by omega : 1 ≤ m / 2) (by omega : m / 2 ≤ m - 1)]
    have hp1 : ∀ s ∈ Finset.Ioc 1 (m / 2),
        (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ)) = ((s : ℤ) - 1) ^ 2 := by
      intro s hs; simp only [Finset.mem_Ioc] at hs
      have ha : ∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (s - 1), ((s : ℤ) - 1) := by
        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      rw [ha]; simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      rw [this]; ring
    have hp2 : ∀ s ∈ Finset.Ioc (m / 2) (m - 1),
        (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ)) =
        ((s : ℤ) - 1) ^ 2 - (2 * (s : ℤ) - (m : ℤ) - 1) * (2 * (s : ℤ) - (m : ℤ)) := by
      intro s hs; simp only [Finset.mem_Ioc] at hs
      have hsep : ∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) - (s + a - m) : ℕ) : ℤ) =
          (∑ a ∈ Finset.Ioc 0 (s - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ)) -
          (∑ a ∈ Finset.Ioc 0 (s - 1), ((s + a - m : ℕ) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      rw [hsep]
      rw [sum_Ioc_split (Nat.zero_le (2 * s - m - 1)) (by omega : 2 * s - m - 1 ≤ s - 1) (f := fun a => ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ))]
      rw [sum_Ioc_split (Nat.zero_le (m - s)) (by omega : m - s ≤ s - 1) (f := fun a => ((s + a - m : ℕ) : ℤ))]
      have h1 : ∑ a ∈ Finset.Ioc 0 (2 * s - m - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ) =
          ∑ a ∈ Finset.Ioc 0 (2 * s - m - 1), ((a : ℤ) + ((m : ℤ) - (s : ℤ) - 1)) := by
        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      have h2 : ∑ a ∈ Finset.Ioc (2 * s - m - 1) (s - 1), ((min (s - 1) (a + m - s - 1) : ℕ) : ℤ) =
          ∑ _ ∈ Finset.Ioc (2 * s - m - 1) (s - 1), ((s : ℤ) - 1) := by
        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      have h3 : ∑ a ∈ Finset.Ioc 0 (m - s), ((s + a - m : ℕ) : ℤ) = ∑ _ ∈ Finset.Ioc 0 (m - s), (0 : ℤ) := by
        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      have h4 : ∑ a ∈ Finset.Ioc (m - s) (s - 1), ((s + a - m : ℕ) : ℤ) =
          ∑ a ∈ Finset.Ioc (m - s) (s - 1), ((a : ℤ) + ((s : ℤ) - (m : ℤ))) := by
        apply Finset.sum_congr rfl; intro a ha; simp only [Finset.mem_Ioc] at ha; omega
      rw [h1, h2, h3, h4]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_zero]
      have s1 := two_mul_sum_Ioc_id 0 (2 * s - m - 1) (Nat.zero_le _)
      have s4 := two_mul_sum_Ioc_id (m - s) (s - 1) (by omega)
      have c1 : ((2 * s - m - 1 : ℕ) : ℤ) = 2 * (s : ℤ) - (m : ℤ) - 1 := by omega
      have c2 : ((m - s : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by omega
      have c3 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      have c4 : ((s - 1 - (2 * s - m - 1) : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by omega
      have c5 : ((s - 1 - (m - s) : ℕ) : ℤ) = 2 * (s : ℤ) - (m : ℤ) - 1 := by omega
      rw [c1] at s1; rw [c2, c3] at s4; rw [c1, c4, c5]; ring_nf at s1 s4 ⊢; linarith
    rw [Finset.sum_congr rfl hp1, Finset.sum_congr rfl hp2, Finset.sum_sub_distrib]
    rw [← add_sub_assoc, ← sum_Ioc_split (by omega : 1 ≤ m / 2) (by omega : m / 2 ≤ m - 1) (f := fun s => ((s : ℤ) - 1) ^ 2)]
    have htot1 : ∑ s ∈ Finset.Ioc 1 (m - 1), ((s : ℤ) - 1) ^ 2 = ∑ s ∈ Finset.Ioc 1 (m - 1), ((s : ℤ) ^ 2 - 2 * (s : ℤ) + 1) := by
      apply Finset.sum_congr rfl; intro s _; ring
    have htot2 : ∑ s ∈ Finset.Ioc (m / 2) (m - 1), (2 * (s : ℤ) - (m : ℤ) - 1) * (2 * (s : ℤ) - (m : ℤ)) =
        ∑ s ∈ Finset.Ioc (m / 2) (m - 1), (4 * (s : ℤ) ^ 2 - (4 * (m : ℤ) + 2) * (s : ℤ) + (m : ℤ) * ((m : ℤ) + 1)) := by
      apply Finset.sum_congr rfl; intro s _; ring
    rw [htot1, htot2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    have a1 := two_mul_sum_Ioc_id 1 (m - 1) (by omega)
    have a2 := six_mul_sum_Ioc_sq 1 (m - 1) (by omega)
    have b1 := two_mul_sum_Ioc_id (m / 2) (m - 1) (by omega)
    have b2 := six_mul_sum_Ioc_sq (m / 2) (m - 1) (by omega)
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have hm2 : ((m - 1 - 1 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have hmh : ((m - 1 - m / 2 : ℕ) : ℤ) = (m : ℤ) - 1 - ((m / 2 : ℕ) : ℤ) := by omega
    rw [hm1] at a1 a2 b1 b2; have b1m := congr_arg ((m : ℤ) * ·) b1; rw [hm2, hmh]; ring_nf at a1 a2 b1 b2 b1m ⊢; linarith

-- Dim 4: Orbit 0 (Full Box)
lemma L_orb_0 (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet ⟨0, by decide⟩ m).card : ℤ)) n = 0 := by
  apply L_eq_zero_of_mul (c := 12) (by decide)
  rw [L_congr hn (g := fun m => (12 : ℤ) + (-30)*(m:ℤ) + 28*(m:ℤ)^2 + (-12)*(m:ℤ)^3 + 2*(m:ℤ)^4)]
  · exact L_poly4 12 (-30) 28 (-12) 2 n hn
  · intro m hm
    have hc : (orbSet ⟨0, by decide⟩ m).card =
        ((Finset.Ioc 0 (m - 2)).sigma (fun x => (Finset.Ioc 0 (m - 2)).sigma (fun y => Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y)) ×ˢ Finset.Ioc 0 (min (m - 1 - x) (m - 1 - y))))).card := by
      apply orbCount_eq_card _ (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) (fun c => ⟨c.1, ⟨c.2.2.1, (c.2.1, c.2.2.2)⟩⟩)
      · intro p hp; rcases p with ⟨x, ⟨y, ⟨z1, z2⟩⟩⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc, le_min_iff] at hp
        rw [mem_orbSet]; refine ⟨?_, fun r hr => by cases hr⟩; unfold Valid; dsimp only; omega
      · intro c hc; rcases c with ⟨c0, c1, c2, c3⟩; simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioc]
        simp only [mem_orbSet, Valid, orbOk, orbRows_0] at hc; omega
      · intro p _; rcases p with ⟨x, ⟨y, ⟨z1, z2⟩⟩⟩; rfl
      · intro c _; rcases c with ⟨c0, c1, c2, c3⟩; rfl
    rw [hc, Finset.card_sigma]; simp only [Finset.card_sigma, Finset.card_product, Nat.card_Ioc, Nat.sub_zero, Nat.cast_sum, Nat.cast_mul]
    rw [Finset.mul_sum]
    have hinner : ∀ x ∈ Finset.Ioc 0 (m - 2),
        12 * (∑ y ∈ Finset.Ioc 0 (m - 2), (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ))) =
        (4 * (m : ℤ) ^ 3 - 18 * (m : ℤ) ^ 2 + 26 * (m : ℤ) - 12) +
        (12 * (m : ℤ) - 14) * (x : ℤ) +
        (-12 * (m : ℤ) + 6) * (x : ℤ) ^ 2 + 8 * (x : ℤ) ^ 3 := by
      intro x hx; simp only [Finset.mem_Ioc] at hx
      rw [sum_Ioc_split (Nat.zero_le x) (by omega : x ≤ m - 2)]
      have ha : ∑ y ∈ Finset.Ioc 0 x, (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
          ∑ _ ∈ Finset.Ioc 0 x, (((m : ℤ) - 1 - (x : ℤ)) ^ 2) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy
        have : ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = (m : ℤ) - 1 - (x : ℤ) := by omega
        rw [this]; ring
      have hb : ∑ y ∈ Finset.Ioc x (m - 2), (((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) * ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ)) =
          ∑ y ∈ Finset.Ioc x (m - 2), (((m : ℤ) - 1) ^ 2 - 2 * ((m : ℤ) - 1) * (y : ℤ) + (y : ℤ) ^ 2) := by
        apply Finset.sum_congr rfl; intro y hy; simp only [Finset.mem_Ioc] at hy
        have : ((min (m - 1 - x) (m - 1 - y) : ℕ) : ℤ) = (m : ℤ) - 1 - (y : ℤ) := by omega
        rw [this]; ring
      rw [ha, hb, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      have s1 := two_mul_sum_Ioc_id x (m - 2) (by omega)
      have s2 := six_mul_sum_Ioc_sq x (m - 2) (by omega)
      have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
      have hsub : ((m - 2 - x : ℕ) : ℤ) = (m : ℤ) - 2 - (x : ℤ) := by omega
      rw [hm2] at s1 s2; have s1m := congr_arg ((m : ℤ) * ·) s1; rw [hsub]; ring_nf at s1 s2 s1m ⊢; linarith
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
    have s1 := two_mul_sum_Ioc_id 0 (m - 2) (Nat.zero_le _)
    have s2 := six_mul_sum_Ioc_sq 0 (m - 2) (Nat.zero_le _)
    have s3 := four_mul_sum_Ioc_cube 0 (m - 2) (Nat.zero_le _)
    have hm2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    rw [hm2] at s1 s2 s3 ⊢; have s1m := congr_arg ((m : ℤ) * ·) s1; have s2m := congr_arg ((m : ℤ) * ·) s2; ring_nf at s1 s2 s3 s1m s2m ⊢; linarith

-- Combine all 42 orbits
lemma L_orb_all (r : Fin 42) (n : ℕ) (hn : 46 ≤ n) : L (fun m => ((orbSet r m).card : ℤ)) n = 0 := by
  fin_cases r
  · exact L_orb_0 n hn
  · exact L_orb_1 n hn
  · exact L_orb_2 n hn
  · exact L_orb_3 n hn
  · exact L_orb_4 n hn
  · exact L_orb_5 n hn
  · exact L_orb_6 n hn
  · exact L_orb_7 n hn
  · exact L_orb_8 n hn
  · exact L_orb_9 n hn
  · exact L_orb_10 n hn
  · exact L_orb_11 n hn
  · exact L_orb_12 n hn
  · exact L_orb_13 n hn
  · exact L_orb_14 n hn
  · exact L_orb_15 n hn
  · exact L_orb_16 n hn
  · exact L_orb_17 n hn
  · exact L_orb_18 n hn
  · exact L_orb_19 n hn
  · exact L_orb_20 n hn
  · exact L_orb_21 n hn
  · exact L_orb_22 n hn
  · exact L_orb_23 n hn
  · exact L_orb_24 n hn
  · exact L_orb_25 n hn
  · exact L_orb_26 n hn
  · exact L_orb_27 n hn
  · exact L_orb_28 n hn
  · exact L_orb_29 n hn
  · exact L_orb_30 n hn
  · exact L_orb_31 n hn
  · exact L_orb_32 n hn
  · exact L_orb_33 n hn
  · exact L_orb_34 n hn
  · exact L_orb_35 n hn
  · exact L_orb_36 n hn
  · exact L_orb_37 n hn
  · exact L_orb_38 n hn
  · exact L_orb_39 n hn
  · exact L_orb_40 n hn
  · exact L_orb_41 n hn

lemma L_a_eq_zero (n : ℕ) (hn : 46 ≤ n) : L OMA.S_oeis_a380962.a n = 0 := by
  apply L_eq_zero_of_mul (c := 8) (by decide)
  rw [L_congr hn (g := fun m => ∑ r : Fin 42, orbWeight r * ((orbSet r m).card : ℤ))]
  · rw [L_sum]
    apply Finset.sum_eq_zero; intro r _
    rw [L_smul, L_orb_all r n hn, mul_zero]
  · intro m hm; exact eight_mul_a_eq_orbit_sum (by omega)

end A380962Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a380962.main := by
  intro n hn
  have h := A380962Proof.L_a_eq_zero n hn
  unfold A380962Proof.L at h
  linarith
