import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R2
import Mathlib

namespace OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1

open SimpleGraph Finset

lemma exists_pairing_inj {α : Type*} [DecidableEq α] (mate : α → α)
    (hmate_ne : ∀ x, mate x ≠ x) (hmate_idem : ∀ x, mate (mate x) = x) :
    ∀ (m : ℕ) (F : Finset α) (hF : ∀ x ∈ F, mate x ∈ F), F.card = 2 * m →
      ∃ f : F → Fin m × Bool, Function.Injective f ∧
        ∀ x : F, f ⟨mate x.1, hF x.1 x.2⟩ = ((f x).1, !(f x).2) := by
  intro m
  induction m with
  | zero =>
    intro F hF hcard
    have hempty : F = ∅ := Finset.card_eq_zero.mp (by omega)
    have hbot : ∀ x : F, False := fun x => notMem_empty x.1 (hempty ▸ x.2)
    exact ⟨fun x => False.elim (hbot x), fun x => False.elim (hbot x),
      fun x => False.elim (hbot x)⟩
  | succ m ih =>
    intro F hF hcard
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hne
    let y₀ := mate x₀
    have hy₀ : y₀ ∈ F := hF x₀ hx₀
    have hxy : y₀ ≠ x₀ := hmate_ne x₀
    let F' := (F.erase x₀).erase y₀
    have hy₀' : y₀ ∈ F.erase x₀ := Finset.mem_erase.mpr ⟨hxy, hy₀⟩
    have hcard' : F'.card = 2 * m := by
      rw [Finset.card_erase_of_mem hy₀', Finset.card_erase_of_mem hx₀]
      omega
    have hF' : ∀ z ∈ F', mate z ∈ F' := by
      intro z hz
      rw [Finset.mem_erase, Finset.mem_erase] at hz ⊢
      refine ⟨?_, ?_, hF z hz.2.2⟩
      · intro h
        apply hz.2.1
        calc z = mate (mate z) := (hmate_idem z).symm
          _ = mate y₀ := by rw [h]
          _ = x₀ := hmate_idem x₀
      · intro h
        apply hz.1
        calc z = mate (mate z) := (hmate_idem z).symm
          _ = mate x₀ := by rw [h]
    obtain ⟨f', hf'_inj, hf'_mate⟩ := ih F' hF' hcard'
    have hmemF' : ∀ z : α, z ∈ F → z ≠ x₀ → z ≠ y₀ → z ∈ F' := fun z hz h1 h2 =>
      Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hz⟩⟩
    let f : F → Fin (m + 1) × Bool := fun z =>
      if h1 : z.1 = x₀ then (Fin.last m, false)
      else if h2 : z.1 = y₀ then (Fin.last m, true)
      else
        let p := f' ⟨z.1, hmemF' z.1 z.2 h1 h2⟩
        (p.1.castSucc, p.2)
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      dsimp only [f] at hab
      by_cases ha1 : a.1 = x₀
      · rw [dif_pos ha1] at hab
        by_cases hb1 : b.1 = x₀
        · exact Subtype.ext (ha1.trans hb1.symm)
        · rw [dif_neg hb1] at hab
          by_cases hb2 : b.1 = y₀
          · rw [dif_pos hb2] at hab; exact absurd (congrArg Prod.snd hab) Bool.false_ne_true
          · rw [dif_neg hb2] at hab
            exact absurd (congrArg Prod.fst hab).symm (Fin.castSucc_lt_last _).ne
      · rw [dif_neg ha1] at hab
        by_cases ha2 : a.1 = y₀
        · rw [dif_pos ha2] at hab
          by_cases hb1 : b.1 = x₀
          · rw [dif_pos hb1] at hab; exact absurd (congrArg Prod.snd hab) Bool.false_ne_true.symm
          · rw [dif_neg hb1] at hab
            by_cases hb2 : b.1 = y₀
            · exact Subtype.ext (ha2.trans hb2.symm)
            · rw [dif_neg hb2] at hab
              exact absurd (congrArg Prod.fst hab).symm (Fin.castSucc_lt_last _).ne
        · rw [dif_neg ha2] at hab
          by_cases hb1 : b.1 = x₀
          · rw [dif_pos hb1] at hab
            exact absurd (congrArg Prod.fst hab) (Fin.castSucc_lt_last _).ne
          · rw [dif_neg hb1] at hab
            by_cases hb2 : b.1 = y₀
            · rw [dif_pos hb2] at hab
              exact absurd (congrArg Prod.fst hab) (Fin.castSucc_lt_last _).ne
            · rw [dif_neg hb2] at hab
              have hfst := Fin.castSucc_injective _ (congrArg Prod.fst hab)
              have hsnd := congrArg Prod.snd hab
              exact Subtype.ext (congrArg (Subtype.val : F' → α) (hf'_inj (Prod.ext hfst hsnd)))
    · intro z
      by_cases hz1 : z.1 = x₀
      · have hm1 : mate z.1 ≠ x₀ := by rw [hz1]; exact hmate_ne x₀
        have hm2 : mate z.1 = y₀ := by rw [hz1]
        dsimp only [f]
        rw [dif_neg hm1, dif_pos hm2, dif_pos hz1]
        rfl
      · by_cases hz2 : z.1 = y₀
        · have hm1 : mate z.1 = x₀ := by rw [hz2]; exact hmate_idem x₀
          dsimp only [f]
          rw [dif_pos hm1, dif_neg hz1, dif_pos hz2]
          rfl
        · have hm1 : mate z.1 ≠ x₀ := fun h => hz2 (by rw [← hmate_idem z.1, h])
          have hm2 : mate z.1 ≠ y₀ := fun h => hz1 (by rw [← hmate_idem z.1, h]; exact hmate_idem x₀)
          dsimp only [f]
          rw [dif_neg hm1, dif_neg hm2, dif_neg hz1, dif_neg hz2]
          have hm := hf'_mate ⟨z.1, hmemF' z.1 z.2 hz1 hz2⟩
          have hmem_eq : (⟨mate z.1, hmemF' (mate z.1) (hF z.1 z.2) hm1 hm2⟩ : F') =
              ⟨mate z.1, hF' z.1 (hmemF' z.1 z.2 hz1 hz2)⟩ := rfl
          rw [hmem_eq, hm]

noncomputable def exists_pairing_equiv_aux {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (mate : α → α) (hmate_ne : ∀ x, mate x ≠ x) (hmate_idem : ∀ x, mate (mate x) = x)
    (hcard : Fintype.card α = 2 * m) :
    {e : α ≃ Fin m × Bool // ∀ x, e (mate x) = ((e x).1, !(e x).2)} := by
  classical
  have hex :=
    exists_pairing_inj mate hmate_ne hmate_idem m Finset.univ (fun _ _ => Finset.mem_univ _)
      (by simpa using hcard)
  let f := Classical.choose hex
  have hf_spec := Classical.choose_spec hex
  let g : α → Fin m × Bool := fun x => f ⟨x, Finset.mem_univ x⟩
  have hginj : Function.Injective g := fun a b hab =>
    congrArg Subtype.val (hf_spec.1 hab)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega⟩
  exact ⟨Equiv.ofBijective g hbij, fun x => hf_spec.2 ⟨x, Finset.mem_univ x⟩⟩

def pairToOption (t : ℕ) : Fin (t + 1) × Bool → Option (ZMod (2 * t + 1))
  | (⟨0, _⟩, false) => none
  | (⟨0, _⟩, true) => some 0
  | (⟨j + 1, _⟩, false) => some ((j + 1 : ℕ) : ZMod (2 * t + 1))
  | (⟨j + 1, _⟩, true) => some (-((j + 1 : ℕ) : ZMod (2 * t + 1)))

lemma zmod_val_nat_add_one {t j : ℕ} (hj : j + 1 ≤ t) :
    ((j + 1 : ℕ) : ZMod (2 * t + 1)).val = j + 1 := by
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

lemma zmod_nat_add_one_ne_zero {t j : ℕ} (hj : j + 1 ≤ t) :
    ((j + 1 : ℕ) : ZMod (2 * t + 1)) ≠ 0 := by
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  intro h
  have := congrArg ZMod.val h
  rw [zmod_val_nat_add_one hj, ZMod.val_zero] at this
  omega

lemma zmod_val_neg_nat_add_one {t j : ℕ} (hj : j + 1 ≤ t) :
    (-((j + 1 : ℕ) : ZMod (2 * t + 1))).val = 2 * t + 1 - (j + 1) := by
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  rw [ZMod.neg_val, if_neg (zmod_nat_add_one_ne_zero hj), zmod_val_nat_add_one hj]

lemma pairToOption_injective (t : ℕ) : Function.Injective (pairToOption t) := by
  intro ⟨⟨i, hi⟩, bi⟩ ⟨⟨j, hj⟩, bj⟩ heq
  rcases i with _ | i <;> rcases j with _ | j <;> cases bi <;> cases bj <;>
    dsimp only [pairToOption] at heq
  all_goals try rfl
  all_goals try exact absurd heq (fun h => by cases h)
  all_goals
    injection heq with heq
    have hv := congrArg ZMod.val heq
    repeat
      first
      | rw [ZMod.val_zero] at hv
      | rw [zmod_val_nat_add_one (by omega)] at hv
      | rw [zmod_val_neg_nat_add_one (by omega)] at hv
    first
    | omega
    | { have : i = j := by omega
        subst this
        rfl }

noncomputable def pairToOptionEquiv (t : ℕ) : Fin (t + 1) × Bool ≃ Option (ZMod (2 * t + 1)) :=
  Equiv.ofBijective (pairToOption t)
    ((Fintype.bijective_iff_injective_and_card (pairToOption t)).mpr
      ⟨pairToOption_injective t, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_option, ZMod.card]
        omega⟩)

lemma pairToOption_mate_none {t : ℕ} (p : Fin (t + 1) × Bool) :
    pairToOption t p = some 0 → pairToOption t (p.1, !p.2) = none := by
  rcases p with ⟨⟨i, hi⟩, b⟩
  rcases i with _ | i <;> cases b <;> dsimp only [pairToOption] <;> intro h
  · cases h
  · rfl
  · injection h with h
    exact absurd h (zmod_nat_add_one_ne_zero (by omega))
  · injection h with h
    exact absurd (neg_eq_zero.mp h) (zmod_nat_add_one_ne_zero (by omega))

lemma pairToOption_mate_some {t : ℕ} (p : Fin (t + 1) × Bool) (x : ZMod (2 * t + 1)) :
    pairToOption t p = some x →
    (x = 0 ∧ pairToOption t (p.1, !p.2) = none) ∨
    (x ≠ 0 ∧ pairToOption t (p.1, !p.2) = some (-x)) := by
  rcases p with ⟨⟨i, hi⟩, b⟩
  rcases i with _ | i <;> cases b <;> dsimp only [pairToOption] <;> intro h
  · cases h
  · injection h with h
    exact Or.inl ⟨h.symm, rfl⟩
  · injection h with h
    subst x
    exact Or.inr ⟨zmod_nat_add_one_ne_zero (by omega), rfl⟩
  · injection h with h
    subst x
    refine Or.inr ⟨neg_ne_zero.mpr (zmod_nat_add_one_ne_zero (by omega)), ?_⟩
    simp only [Bool.not_true, neg_neg]

end OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1 := by
  intro k hk0 hkeven G inst hreg
  classical
  obtain ⟨t, rfl⟩ := hkeven
  have htpos : 0 < t := by omega
  let : NeZero (2 * t + 1) := ⟨by omega⟩
  have hnon_card : ∀ u : Fin (t + t + 2),
      ((Finset.univ.erase u).filter (fun w => ¬ G.Adj u w)).card = 1 := by
    intro u
    let S := Finset.univ.erase u
    have hS : S.card = t + t + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
      omega
    have hpart : (S.filter (fun w => G.Adj u w)).card +
        (S.filter (fun w => ¬ G.Adj u w)).card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun w => G.Adj u w)
    have hdeg : (S.filter (fun w => G.Adj u w)).card = t + t := by
      have heq : S.filter (fun w => G.Adj u w) = G.neighborFinset u := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg u
    rw [hdeg, hS] at hpart
    have h1 : (S.filter (fun w => ¬ G.Adj u w)).card = 1 := by omega
    convert h1 using 2
  have hmate_ex : ∀ u : Fin (t + t + 2), ∃! w, w ≠ u ∧ ¬ G.Adj u w := by
    intro u
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hnon_card u)
    refine ⟨w, ?_, ?_⟩
    · have hmem : w ∈ (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w) := by
        rw [hw]; exact Finset.mem_singleton_self w
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      exact hmem
    · intro z ⟨hne, hnadj⟩
      have hmem : z ∈ (Finset.univ.erase u).filter (fun w => ¬ G.Adj u w) := by
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨hne, hnadj⟩
      rw [hw, Finset.mem_singleton] at hmem
      exact hmem
  let mate : Fin (t + t + 2) → Fin (t + t + 2) := fun u => Classical.choose (hmate_ex u)
  have hmate_spec : ∀ u, (mate u ≠ u ∧ ¬ G.Adj u (mate u)) ∧
      ∀ z, z ≠ u → ¬ G.Adj u z → z = mate u := fun u =>
    ⟨(Classical.choose_spec (hmate_ex u)).1, fun z hz1 hz2 =>
      (Classical.choose_spec (hmate_ex u)).2 z ⟨hz1, hz2⟩⟩
  have hmate_ne : ∀ u, mate u ≠ u := fun u => (hmate_spec u).1.1
  have hmate_nadj : ∀ u, ¬ G.Adj u (mate u) := fun u => (hmate_spec u).1.2
  have hmate_idem : ∀ u, mate (mate u) = u := fun u =>
    ((hmate_spec (mate u)).2 u (hmate_ne u).symm
      (fun h => hmate_nadj u h.symm)).symm
  let e1_sub :=
    OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.exists_pairing_equiv_aux (t + 1) mate hmate_ne
      hmate_idem (by rw [Fintype.card_fin]; omega)
  let e1 := e1_sub.1
  have he1 : ∀ x, e1 (mate x) = ((e1 x).1, !(e1 x).2) := e1_sub.2
  let φ := e1.trans (OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOptionEquiv t)
  let paint : Option (ZMod (2 * t + 1)) → Option (ZMod (2 * t + 1)) → ZMod (2 * t + 1)
    | none, none => 0
    | none, some x => x + x
    | some x, none => x + x
    | some x, some y => x + y
  have hcop : Nat.Coprime 2 (2 * t + 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hunit : IsUnit (2 : ZMod (2 * t + 1)) := (ZMod.isUnit_iff_coprime 2 (2 * t + 1)).mpr hcop
  have hpaint_zero : ∀ u v : Fin (t + t + 2), paint (φ u) (φ v) = 0 → u = v ∨ u = mate v := by
    intro u v hp
    have hφ_eq : ∀ z, φ z = OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOption t (e1 z) :=
      fun _ => rfl
    cases hu : φ u with
    | none =>
      cases hv : φ v with
      | none => exact Or.inl (φ.injective (hu.trans hv.symm))
      | some y =>
        rw [hu, hv] at hp
        have hy0 : y = 0 := by simpa [paint, two_mul] using hp
        subst hy0
        right
        apply φ.injective
        rw [hu, hφ_eq (mate v), he1 v]
        exact (OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOption_mate_none (e1 v)
          (by simpa [hφ_eq v] using hv)).symm
    | some x =>
      cases hv : φ v with
      | none =>
        rw [hu, hv] at hp
        have hx0 : x = 0 := by simpa [paint, two_mul] using hp
        subst hx0
        right
        apply φ.injective
        have hmate_v : φ (mate v) = some 0 := by
          have hv' : OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOption t (e1 v) = none := hv
          rcases hv_e : e1 v with ⟨⟨j, hj⟩, bj⟩
          rw [hv_e] at hv'
          rcases j with _ | j <;> cases bj <;>
            simp only [OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOption] at hv'
          · rw [hφ_eq (mate v), he1 v, hv_e]; rfl
          · cases hv'
          · cases hv'
          · cases hv'
        exact hu.trans hmate_v.symm
      | some y =>
        rw [hu, hv] at hp
        have hyx : y = -x := eq_neg_of_add_eq_zero_right (by simpa [paint] using hp)
        subst hyx
        rcases OMA.P_arxiv_1810_06660_R2_H1_R1_H2_R2_H1.pairToOption_mate_some (e1 u) x
            (by simpa [hφ_eq u] using hu) with ⟨rfl, _⟩ | ⟨_, hm⟩
        · left
          exact φ.injective (hu.trans (by simpa [neg_zero] using hv.symm))
        · right
          have hmv : φ (mate u) = φ v := by
            rw [hφ_eq (mate u), he1 u, hm, hv]
          have hmu_v : mate u = v := φ.injective hmv
          calc u = mate (mate u) := (hmate_idem u).symm
            _ = mate v := by rw [hmu_v]
  have hcard_nz : Fintype.card {c : ZMod (2 * t + 1) // c ≠ 0} = t + t := by
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
    omega
  let out : {c : ZMod (2 * t + 1) // c ≠ 0} ≃ Fin (t + t) :=
    Fintype.equivFinOfCardEq hcard_nz
  let color : Fin (t + t + 2) → Fin (t + t + 2) → Fin (t + t) := fun u v =>
    if h : paint (φ u) (φ v) = 0 then ⟨0, by omega⟩
    else out ⟨paint (φ u) (φ v), h⟩
  refine OMA.R_arxiv_1810_06660_R2.lineGraph_colorable_of_symm_fn G (t + t) color ?_ ?_
  · intro x y
    have hps : paint (φ x) (φ y) = paint (φ y) (φ x) := by
      cases φ x <;> cases φ y <;> simp [paint, add_comm]
    dsimp [color]
    simp only [hps]
  · intro u v w huv huw hne heq
    have huv_nz : paint (φ u) (φ v) ≠ 0 := by
      intro hz
      rcases hpaint_zero u v hz with rfl | rfl
      · exact huv.ne rfl
      · exact hmate_nadj v huv.symm
    have huw_nz : paint (φ u) (φ w) ≠ 0 := by
      intro hz
      rcases hpaint_zero u w hz with rfl | rfl
      · exact huw.ne rfl
      · exact hmate_nadj w huw.symm
    dsimp [color] at heq
    rw [dif_neg huv_nz, dif_neg huw_nz] at heq
    have he : paint (φ u) (φ v) = paint (φ u) (φ w) :=
      congrArg Subtype.val (out.injective heq)
    apply hne
    apply φ.injective
    cases hu : φ u with
    | none =>
      cases hv : φ v with
      | none => exact absurd (by simp [hu, hv, paint]) huv_nz
      | some xv =>
        cases hw : φ w with
        | none => exact absurd (by simp [hu, hw, paint]) huw_nz
        | some xw =>
          rw [hu, hv, hw] at he
          dsimp only [paint] at he
          congr 1
          exact hunit.mul_left_cancel (by simpa only [two_mul] using he)
    | some xu =>
      cases hv : φ v with
      | none =>
        cases hw : φ w with
        | none => rfl
        | some xw =>
          rw [hu, hv, hw] at he
          dsimp only [paint] at he
          exact absurd (φ.injective (hu.trans (by
            rw [hw]
            congr 1
            exact add_left_cancel he))) (G.ne_of_adj huw)
      | some xv =>
        cases hw : φ w with
        | none =>
          rw [hu, hv, hw] at he
          dsimp only [paint] at he
          exact absurd (φ.injective (hu.trans (by
            rw [hv]
            congr 1
            exact (add_left_cancel he).symm))) (G.ne_of_adj huv)
        | some xw =>
          rw [hu, hv, hw] at he
          dsimp only [paint] at he
          congr 1
          exact add_left_cancel he
