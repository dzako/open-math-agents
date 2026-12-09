/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by @flash631, statement commit 4a7bbb793d1277a6715e92fa96b9826b64e39b20, based on the MathOverflow question by Anton Petrunin (https://mathoverflow.net/questions/332061/finding-a-plane-numerically).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182636.
Source: https://github.com/xor2k/open-math-agents/blob/ff9daa29dacc3a56fd6a80b1298827d63b57fe9c/proofs/mo-332061.lean
Source commit: ff9daa29dacc3a56fd6a80b1298827d63b57fe9c
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_332061
import Mathlib

/-!
The recovery program compares squared residuals from the first four `x` readings
and one further row whose index ranges over the sample. Its candidates use
injective four-entry selections from the `y` and `z` lists. A product of
nonzero polynomials excludes false coplanar selections and false row matches.
Strict score inequalities persist under small perturbations, and the plane
coefficients depend continuously on the selected readings.
-/

namespace OMA.Mo332061

open OMA.S_mo_332061
open MvPolynomial
open scoped BigOperators

noncomputable section

private abbrev Quad (n : ℕ) := Fin 4 ↪ Fin n

private def delta {R : Type*} [Ring R] (x y : Fin 4 → R) : R :=
  (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)

private def vol {R : Type*} [CommRing R] (x y z : Fin 4 → R) : R :=
  (z 3 - z 0) * delta x y - (x 3 - x 0) * delta z y - (y 3 - y 0) * delta x z

private def spike {ι : Type*} [DecidableEq ι] (i : ι) (j : ι) : ℝ :=
  if j = i then 1 else 0

private lemma spike_comp {n : ℕ} (e : Quad n) (i : Fin 4) :
    spike (e i) ∘ e = spike i := by
  funext k
  simp [spike, e.injective.eq_iff]

private lemma vol_spike (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    vol (spike i) (spike j) (spike k) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [vol, delta, spike, Fin.ext_iff] at *

private lemma vol_add_self (x y z : Fin 4 → ℝ) :
    vol x y (z + x) = vol x y z := by
  simp only [vol, delta, Pi.add_apply]
  ring

private lemma vol_swap (x y z : Fin 4 → ℝ) : vol x y z = -vol y x z := by
  unfold vol delta
  ring

private lemma separating {n : ℕ} (e f g : Quad n) (h : e ≠ f) :
    ∃ x y : Fin n → ℝ, vol (x ∘ e) (y ∘ g) (x ∘ f) ≠ 0 := by
  classical
  by_cases hm : ∃ i j : Fin 4, i ≠ j ∧ f i = e j
  · obtain ⟨i, j, hij, heq⟩ := hm
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      clear heq hij
      revert i j
      decide
    refine ⟨spike (e j), spike (g k), ?_⟩
    rw [spike_comp, spike_comp, ← heq, spike_comp]
    exact vol_spike _ _ _ (Ne.symm hkj) (Ne.symm hij) hki
  · push Not at hm
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ e i := by
      by_contra! hh
      exact h (Function.Embedding.ext fun i => (hh i).symm)
    have hne (j : Fin 4) : f i ≠ e j := fun hj => hi ((not_ne_iff.mp (fun h => hm i j h hj)) ▸ hj)
    obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
      clear hi hne
      revert i
      decide
    let x := spike (e j) + spike (f i)
    have hx : x ∘ e = spike j := by
      funext l
      simp [x, spike, e.injective.eq_iff, Ne.symm (hne l)]
    have hxe : spike (e j) ∘ f = if f j = e j then spike j else 0 := by
      split_ifs with hj
      · rw [← hj, spike_comp]
      · funext l
        have hl : f l ≠ e j := by
          intro heq
          exact hj ((not_ne_iff.mp (fun hh => hm l j hh heq)) ▸ heq)
        simp [spike, hl]
    have hxf : x ∘ f = spike i + if f j = e j then spike j else 0 := by
      change (spike (e j) ∘ f) + (spike (f i) ∘ f) = _
      rw [hxe, spike_comp, add_comm]
    refine ⟨x, spike (g k), ?_⟩
    rw [hx, hxf, spike_comp]
    split_ifs <;> simp only [add_zero, vol_add_self] <;> exact vol_spike _ _ _ hjk hji hki

private def px {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ := X (.inr (.inl i))
private def py {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ := X (.inr (.inr i))
private def pz {n : ℕ} (i : Fin n) : MvPolynomial (Parameter n) ℝ :=
  X (.inl 0) * px i + X (.inl 1) * py i + X (.inl 2)

private def params {n : ℕ} (a b : ℝ) (x y : Fin n → ℝ) : Parameter n → ℝ :=
  Sum.elim ![a, b, 0] (Sum.elim x y)

private lemma pvol_ne {n : ℕ} (e f g : Quad n) (h : e ≠ g ∨ f ≠ g) :
    vol (px ∘ e) (py ∘ f) (pz ∘ g) ≠ 0 := by
  rintro hzero
  rcases h with h | h
  · obtain ⟨x, y, hxy⟩ := separating e g f h
    apply hxy
    simpa [vol, delta, pz, px, py, params, Function.comp_def] using
      congrArg (eval (params 1 0 x y)) hzero
  · obtain ⟨y, x, hxy⟩ := separating f g e h
    have he := congrArg (eval (params 0 1 x y)) hzero
    have hz : vol (x ∘ e) (y ∘ f) (y ∘ g) = 0 := by
      simpa [vol, delta, pz, px, py, params, Function.comp_def] using he
    rw [vol_swap, neg_eq_zero] at hz
    exact hxy hz

private lemma pdelta_ne {n : ℕ} (e f : Quad n) : delta (px ∘ e) (py ∘ f) ≠ 0 := by
  intro h
  have he := congrArg (eval (params 0 0 (spike (e 1)) (spike (f 2)))) h
  norm_num [delta, px, py, params, Function.comp_def, spike, e.injective.eq_iff,
    f.injective.eq_iff, Fin.ext_iff] at he

private def pres {n : ℕ} (i j k : Fin n) : MvPolynomial (Parameter n) ℝ :=
  X (.inl 0) * px i + X (.inl 1) * py j + X (.inl 2) - pz k

private lemma pres_ne {n : ℕ} (i j k : Fin n) (h : i ≠ k ∨ j ≠ k) : pres i j k ≠ 0 := by
  intro hz
  rcases h with h | h
  · have he := congrArg (eval (params 1 0 (spike i) 0)) hz
    norm_num [pres, pz, px, py, params, spike, Ne.symm h] at he
  · have he := congrArg (eval (params 0 1 0 (spike j))) hz
    norm_num [pres, pz, px, py, params, spike, Ne.symm h] at he


private def xval {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ := p (.inr (.inl i))
private def yval {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ := p (.inr (.inr i))
private def zval {n : ℕ} (p : Parameter n → ℝ) (i : Fin n) : ℝ :=
  (generatingPlane p).height (xval p i) (yval p i)

private def Good {n : ℕ} (p : Parameter n → ℝ) : Prop :=
  (∀ e f : Quad n, delta (xval p ∘ e) (yval p ∘ f) ≠ 0) ∧
  (∀ e f g : Quad n, e ≠ g ∨ f ≠ g → vol (xval p ∘ e) (yval p ∘ f) (zval p ∘ g) ≠ 0) ∧
  (∀ i j k, i ≠ k ∨ j ≠ k → (generatingPlane p).height (xval p i) (yval p j) ≠ zval p k)

private theorem exists_good (n : ℕ) :
    ∃ E : MvPolynomial (Parameter n) ℝ, E ≠ 0 ∧ ∀ p, eval p E ≠ 0 → Good p := by
  classical
  let D := fun ef : Quad n × Quad n => delta (px ∘ ef.1) (py ∘ ef.2)
  let V := fun efg : Quad n × Quad n × Quad n =>
    if efg.1 ≠ efg.2.2 ∨ efg.2.1 ≠ efg.2.2 then
      vol (px ∘ efg.1) (py ∘ efg.2.1) (pz ∘ efg.2.2) else 1
  let R := fun ijk : Fin n × Fin n × Fin n =>
    if ijk.1 ≠ ijk.2.2 ∨ ijk.2.1 ≠ ijk.2.2 then pres ijk.1 ijk.2.1 ijk.2.2 else 1
  refine ⟨(∏ u, D u) * (∏ u, V u) * (∏ u, R u), ?_, ?_⟩
  · apply mul_ne_zero (mul_ne_zero ?_ ?_) <;> apply Finset.prod_ne_zero_iff.mpr
    · intro u _
      unfold R
      split_ifs with h
      · exact pres_ne _ _ _ h
      · exact one_ne_zero
    · intro u _
      exact pdelta_ne _ _
    · intro u _
      unfold V
      split_ifs with h
      · exact pvol_ne _ _ _ h
      · exact one_ne_zero
  · intro p hp
    simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_univ, true_implies] at hp
    refine ⟨?_, ?_, ?_⟩
    · intro e f
      simpa [D, delta, xval, yval, px, py, Function.comp_def] using hp.1.1 (e, f)
    · intro e f g h
      simpa [V, h, vol, delta, px, py, pz, xval, yval, zval,
        generatingPlane, Plane.height, Function.comp_def] using hp.1.2 (e, f, g)
    · intro i j k h
      simpa [R, h, pres, pz, px, py, xval, yval, zval, generatingPlane, Plane.height,
        sub_ne_zero] using hp.2 (i, j, k)

private def fit (x y z : Fin 4 → ℝ) : Plane ℝ :=
  let a := delta z y / delta x y
  let b := delta x z / delta x y
  ⟨a, b, z 0 - a * x 0 - b * y 0⟩

private lemma fit_eq (x y z : Fin 4 → ℝ) (p : Plane ℝ) (hd : delta x y ≠ 0)
    (hz : ∀ i, z i = p.height (x i) (y i)) : fit x y z = p := by
  have ha : delta z y / delta x y = p.a := by
    apply (div_eq_iff hd).2
    simp only [delta, hz, Plane.height]
    ring
  have hb : delta x z / delta x y = p.b := by
    apply (div_eq_iff hd).2
    simp only [delta, hz, Plane.height]
    ring
  cases p with
  | mk a b c =>
    unfold fit
    dsimp at ha hb ⊢
    rw [ha, hb, hz 0]
    congr 1
    unfold Plane.height
    ring

private lemma vol_eq_zero (x y z : Fin 4 → ℝ) (p : Plane ℝ)
    (hz : ∀ i, z i = p.height (x i) (y i)) : vol x y z = 0 := by
  simp only [vol, delta, hz, Plane.height]
  ring

private lemma normal_z_ne (x y z : Fin 4 → ℝ) {u v w d : ℝ} (hd : delta x y ≠ 0)
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) (he : ∀ i, u * x i + v * y i + w * z i = d) :
    w ≠ 0 := by
  intro hw
  have hu : u * delta x y = 0 := by
    unfold delta
    linear_combination (y 2 - y 0) * (he 1 - he 0) - (y 1 - y 0) * (he 2 - he 0) +
      ((y 1 - y 0) * (z 2 - z 0) - (y 2 - y 0) * (z 1 - z 0)) * hw
  have hv : v * delta x y = 0 := by
    unfold delta
    linear_combination (x 1 - x 0) * (he 2 - he 0) - (x 2 - x 0) * (he 1 - he 0) +
      ((x 2 - x 0) * (z 1 - z 0) - (x 1 - x 0) * (z 2 - z 0)) * hw
  simp [hw, (mul_eq_zero.mp hu).resolve_right hd, (mul_eq_zero.mp hv).resolve_right hd] at hn

private lemma height_of_normal {u v w d x y z : ℝ} (hw : w ≠ 0)
    (he : u * x + v * y + w * z = d) :
    z = (⟨-u / w, -v / w, d / w⟩ : Plane ℝ).height x y := by
  unfold Plane.height
  dsimp
  field_simp [hw]
  linarith

private def first {n : ℕ} (hn : 4 ≤ n) : Quad n := Fin.castLEEmb hn

private lemma uniqueness {n : ℕ} (hn : 4 ≤ n) {p : Parameter n → ℝ} (hp : Good p)
    (ox oy oz qy qz : Equiv.Perm (Fin n)) (u v w d : ℝ)
    (hnorm : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (he : ∀ i, u * (cleanData p ox oy oz).x i + v * (cleanData p ox oy oz).y (qy i) +
      w * (cleanData p ox oy oz).z (qz i) = d) :
    qy = ox.symm.trans oy ∧ qz = ox.symm.trans oz ∧ w ≠ 0 ∧
      (⟨-u / w, -v / w, d / w⟩ : Plane ℝ) = generatingPlane p := by
  let e := (first hn).trans ox.symm.toEmbedding
  let f := (first hn).trans (qy.trans oy.symm).toEmbedding
  let g := (first hn).trans (qz.trans oz.symm).toEmbedding
  have hall (i : Fin n) : u * xval p (ox.symm i) + v * yval p (oy.symm (qy i)) +
      w * zval p (oz.symm (qz i)) = d := he i
  have h4 : ∀ i : Fin 4,
      u * (xval p ∘ e) i + v * (yval p ∘ f) i + w * (zval p ∘ g) i = d :=
    fun i => hall (first hn i)
  have hw := normal_z_ne _ _ _ (hp.1 e f) hnorm h4
  let other : Plane ℝ := ⟨-u / w, -v / w, d / w⟩
  have hh (i : Fin n) : zval p (oz.symm (qz i)) =
      other.height (xval p (ox.symm i)) (yval p (oy.symm (qy i))) :=
    height_of_normal hw (hall i)
  have hh4 : ∀ i, (zval p ∘ g) i = other.height ((xval p ∘ e) i) ((yval p ∘ f) i) :=
    fun i => hh (first hn i)
  have heg : e = g ∧ f = g := by
    by_contra! h
    exact hp.2.1 e f g (or_iff_not_imp_left.mpr (fun hn => h (not_ne_iff.mp hn))) (vol_eq_zero _ _ _ _ hh4)
  have hplane : other = generatingPlane p := by
    have ho := fit_eq _ _ _ other (hp.1 e f) hh4
    rw [heg.1, heg.2] at ho
    exact ho.symm.trans (fit_eq _ _ _ (generatingPlane p) (hp.1 g g) (fun _ => rfl))
  have hmatch (i : Fin n) : ox.symm i = oz.symm (qz i) ∧ oy.symm (qy i) = oz.symm (qz i) := by
    by_contra! h
    exact hp.2.2 _ _ _ (or_iff_not_imp_left.mpr (fun hn => h (not_ne_iff.mp hn))) (hplane ▸ (hh i).symm)
  refine ⟨?_, ?_, hw, hplane⟩
  · apply Equiv.ext
    intro i
    apply oy.symm.injective
    exact ((hmatch i).2.trans (hmatch i).1.symm).trans (oy.symm_apply_apply _).symm
  · apply Equiv.ext
    intro i
    apply oz.symm.injective
    exact ((hmatch i).1.symm).trans (oz.symm_apply_apply _).symm


private def planeFrom {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (e f : Quad n) : Plane ℝ :=
  fit (d.x ∘ first hn) (d.y ∘ e) (d.z ∘ f)

private def rowNumerator (x y z : Fin 4 → ℝ) (u v w : ℝ) : ℝ :=
  (w - z 0) * delta x y - (u - x 0) * delta z y - (v - y 0) * delta x z

private def score {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (e f : Quad n) (i j k : Fin n) : ℝ :=
  let x := d.x ∘ first hn
  let y := d.y ∘ e
  let z := d.z ∘ f
  vol x y z ^ 2 + rowNumerator x y z (d.x i) (d.y j) (d.z k) ^ 2

private def chosen {n : ℕ} (hn : 4 ≤ n) (p : Equiv.Perm (Fin n)) : Quad n :=
  (first hn).trans p.toEmbedding

private def Wins {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (e f : Quad n) (j k : Fin n),
    (e, f, j, k) ≠ (chosen hn q, chosen hn r, q i, r i) →
    score d hn (chosen hn q) (chosen hn r) i (q i) (r i) < score d hn e f i j k

private lemma rowNumerator_eq (x y z : Fin 4 → ℝ) (u v w : ℝ) (hd : delta x y ≠ 0) :
    rowNumerator x y z u v w = (w - (fit x y z).height u v) * delta x y := by
  unfold rowNumerator fit Plane.height
  dsimp
  field_simp
  ring

private lemma clean_wins {n : ℕ} (hn : 4 ≤ n) {p : Parameter n → ℝ} (hp : Good p)
    (ox oy oz : Equiv.Perm (Fin n)) :
    let d := cleanData p ox oy oz
    let q := ox.symm.trans oy
    let r := ox.symm.trans oz
    delta (d.x ∘ first hn) (d.y ∘ chosen hn q) ≠ 0 ∧
    planeFrom d hn (chosen hn q) (chosen hn r) = generatingPlane p ∧ Wins d hn q r := by
  dsimp only
  let d := cleanData p ox oy oz
  let q := ox.symm.trans oy
  let r := ox.symm.trans oz
  let e₀ := chosen hn q
  let f₀ := chosen hn r
  let x := d.x ∘ first hn
  let y := d.y ∘ e₀
  let z := d.z ∘ f₀
  have hy (i : Fin n) : d.y (q i) = yval p (ox.symm i) := by
    change yval p (oy.symm (oy (ox.symm i))) = _
    rw [oy.symm_apply_apply]
  have hz (i : Fin n) : d.z (r i) = zval p (ox.symm i) := by
    change zval p (oz.symm (oz (ox.symm i))) = _
    rw [oz.symm_apply_apply]
  have hrow (i : Fin n) : d.z (r i) = (generatingPlane p).height (d.x i) (d.y (q i)) := by
    rw [hy, hz]
    rfl
  have hd : delta x y ≠ 0 := by
    let e := (first hn).trans ox.symm.toEmbedding
    have hxy : y = yval p ∘ e := funext fun i => hy (first hn i)
    rw [hxy]
    exact hp.1 e e
  have hz4 (i : Fin 4) : z i = (generatingPlane p).height (x i) (y i) := hrow (first hn i)
  have hfit : fit x y z = generatingPlane p := fit_eq _ _ _ _ hd hz4
  have hv := vol_eq_zero _ _ _ _ hz4
  refine ⟨hd, hfit, ?_⟩
  intro i e f j k hne
  have hzero : score d hn e₀ f₀ i (q i) (r i) = 0 := by
    change vol x y z ^ 2 + rowNumerator x y z (d.x i) (d.y (q i)) (d.z (r i)) ^ 2 = 0
    rw [rowNumerator_eq _ _ _ _ _ _ hd, hv, hfit, ← hrow i]
    simp
  rw [hzero]
  by_cases h : e = e₀ ∧ f = f₀
  · obtain ⟨rfl, rfl⟩ := h
    have hh : ox.symm i ≠ oz.symm k ∨ oy.symm j ≠ oz.symm k := by
      by_contra! h
      obtain ⟨h₁, h₂⟩ := h
      apply hne
      have hj : j = q i := by
        apply oy.symm.injective
        simpa [q] using h₂.trans h₁.symm
      have hk : k = r i := by
        apply oz.symm.injective
        simpa [r] using h₁.symm
      simp [hj, hk, e₀, f₀, q, r]
    have hr : d.z k ≠ (generatingPlane p).height (d.x i) (d.y j) := (hp.2.2 _ _ _ hh).symm
    change 0 < vol x y z ^ 2 + rowNumerator x y z (d.x i) (d.y j) (d.z k) ^ 2
    rw [rowNumerator_eq _ _ _ _ _ _ hd, hfit, hv]
    simpa using sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr) hd)
  · let e' := (first hn).trans ox.symm.toEmbedding
    let f' := e.trans oy.symm.toEmbedding
    let g' := f.trans oz.symm.toEmbedding
    have h' : e' ≠ g' ∨ f' ≠ g' := by
      by_contra! h'
      obtain ⟨h₁, h₂⟩ := h'
      apply h
      constructor <;> apply Function.Embedding.ext <;> intro l
      · apply oy.symm.injective
        simpa [e', f', e₀, chosen, q] using DFunLike.congr_fun (h₂.trans h₁.symm) l
      · apply oz.symm.injective
        simpa [e', g', f₀, chosen, r] using DFunLike.congr_fun h₁.symm l
    have hvol : vol x (d.y ∘ e) (d.z ∘ f) ≠ 0 := hp.2.1 e' f' g' h'
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvol) (sq_nonneg _)

private abbrev Sample (n : ℕ) := Fin n → ℝ × (ℝ × ℝ)

private def pack {n : ℕ} (d : Coordinates ℝ n) : Sample n := fun i => ⟨d.x i, d.y i, d.z i⟩
private def unpack {n : ℕ} (d : Sample n) : Coordinates ℝ n :=
  ⟨fun i => (d i).1, fun i => (d i).2.1, fun i => (d i).2.2⟩

private lemma score_continuous {n : ℕ} (hn : 4 ≤ n) (e f : Quad n) (i j k : Fin n) :
    Continuous (fun d : Sample n => score (unpack d) hn e f i j k) := by
  simp only [score, vol, rowNumerator, delta, unpack, Function.comp_apply]
  fun_prop

private lemma nearby_wins {n : ℕ} (hn : 4 ≤ n) (d : Coordinates ℝ n) (q r : Equiv.Perm (Fin n))
    (hd : delta (d.x ∘ first hn) (d.y ∘ chosen hn q) ≠ 0) (hw : Wins d hn q r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d', readingsWithin d' d η → Wins d' hn q r ∧
      coefficientsWithin (planeFrom d' hn (chosen hn q) (chosen hn r))
        (planeFrom d hn (chosen hn q) (chosen hn r)) ε := by
  classical
  let e := chosen hn q
  let f := chosen hn r
  let fit' := fun d' : Sample n => planeFrom (unpack d') hn e f
  let den := fun d' : Sample n => delta ((unpack d').x ∘ first hn) ((unpack d').y ∘ e)
  let numa := fun d' : Sample n => delta ((unpack d').z ∘ f) ((unpack d').y ∘ e)
  let numb := fun d' : Sample n => delta ((unpack d').x ∘ first hn) ((unpack d').z ∘ f)
  have hden : ContinuousAt den (pack d) := by
    simp only [den, delta, unpack, Function.comp_apply]
    fun_prop
  have hna : ContinuousAt numa (pack d) := by
    simp only [numa, delta, unpack, Function.comp_apply]
    fun_prop
  have hnb : ContinuousAt numb (pack d) := by
    simp only [numb, delta, unpack, Function.comp_apply]
    fun_prop
  have ha : ContinuousAt (fun d' => (fit' d').a) (pack d) := hna.div hden hd
  have hb : ContinuousAt (fun d' => (fit' d').b) (pack d) := hnb.div hden hd
  have hx : ContinuousAt (fun d' : Sample n => (d' (first hn 0)).1) (pack d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hy : ContinuousAt (fun d' : Sample n => (d' (e 0)).2.1) (pack d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hz : ContinuousAt (fun d' : Sample n => (d' (f 0)).2.2) (pack d) :=
    (show Continuous _ by fun_prop).continuousAt
  have hc : ContinuousAt (fun d' => (fit' d').c) (pack d) :=
    (hz.sub (ha.mul hx)).sub (hb.mul hy)
  have hnear (g : Sample n → ℝ) (hg : ContinuousAt g (pack d)) :
      ∀ᶠ d' in nhds (pack d), |g d' - g (pack d)| < ε := by
    exact (hg.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa using hε)
  have hwin : ∀ᶠ d' in nhds (pack d), Wins (unpack d') hn q r := by
    unfold Wins
    simp only [Filter.eventually_all]
    intro i e' f' j k h
    exact (score_continuous hn e f i (q i) (r i)).continuousAt.eventually_lt
      (score_continuous hn e' f' i j k).continuousAt (hw i e' f' j k h)
  have hev := hwin.and ((hnear _ ha).and ((hnear _ hb).and (hnear _ hc)))
  obtain ⟨η, hη, hup⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨η, hη, ?_⟩
  intro d' herr
  apply hup (pack d')
  rw [Metric.mem_ball, dist_pi_lt_iff hη]
  intro i
  simpa [pack, Prod.dist_eq, Real.dist_eq, max_lt_iff] using herr i

end
end OMA.Mo332061

namespace OMA.Mo332061

open OMA.S_mo_332061

noncomputable section


private structure Work where
  h : ℤ
  a : ℝ
  t : ℤ → ℝ

private def Work.atPC (s : Work) (pc : ℕ) : State ℝ := ⟨pc, s.h, s.a, s.t⟩

private inductive Atom where
  | left | right | load | store | zero | one | add | sub | mul | div

private def Atom.instr : Atom → Instruction
  | .left => .left | .right => .right | .load => .load | .store => .store
  | .zero => .zero | .one => .one | .add => .add | .sub => .sub | .mul => .mul | .div => .div

private def Atom.do (a : Atom) (s : Work) : Work :=
  match a with
  | .left => {s with h := s.h - 1}
  | .right => {s with h := s.h + 1}
  | .load => {s with a := s.t s.h}
  | .store => {s with t := Function.update s.t s.h s.a}
  | .zero => {s with a := 0}
  | .one => {s with a := 1}
  | .add => {s with a := s.a + s.t s.h}
  | .sub => {s with a := s.a - s.t s.h}
  | .mul => {s with a := s.a * s.t s.h}
  | .div => {s with a := s.a / s.t s.h}

private inductive Test where
  | zero | lt

private def Test.holds (t : Test) (s : Work) : Prop :=
  match t with | .zero => s.t s.h = 0 | .lt => s.a < s.t s.h

private instance (q : Test) (s : Work) : Decidable (q.holds s) := by
  cases q <;> unfold Test.holds <;> infer_instance

private def Test.instr (t : Test) (k : ℕ) : Instruction :=
  match t with | .zero => .branchZero k | .lt => .branchLt k

private inductive Code where
  | straight (a : List Atom)
  | seq (a b : Code)
  | choose (t : Test) (yes no : Code)
  | loop (t : Test) (body : Code)

private def Code.size : Code → ℕ
  | .straight a => a.length
  | .seq a b => a.size + b.size
  | .choose _ y n => 1 + n.size + 1 + y.size
  | .loop _ b => 2 + b.size + 1

private def Code.emit : Code → ℕ → List Instruction
  | .straight a, _ => a.map Atom.instr
  | .seq a b, k => a.emit k ++ b.emit (k + a.size)
  | .choose t y n, k =>
    [t.instr (k + 1 + n.size + 1)] ++ n.emit (k + 1) ++
      [.jump (k + (1 + n.size + 1 + y.size))] ++ y.emit (k + 1 + n.size + 1)
  | .loop t b, k => [t.instr (k + 2), .jump (k + (2 + b.size + 1))] ++ b.emit (k + 2) ++ [.jump k]

@[simp] private theorem Code.emit_length (c : Code) (k : ℕ) : (c.emit k).length = c.size := by
  induction c generalizing k with
  | straight => simp [emit, size]
  | seq a b ha hb => simp [emit, size, ha, hb]
  | choose t y n hy hn =>
    simp [emit, size, hy, hn]
    omega
  | loop t b hb =>
    simp [emit, size, hb]
    omega

private def walk (a : List Atom) (s : Work) : Work :=
  Classical.choose (show ∃ r : Work, r = a.foldl (fun t i => i.do t) s from ⟨_, rfl⟩)

private lemma walk_eq (a : List Atom) (s : Work) : walk a s = a.foldl (fun t i => i.do t) s :=
  Classical.choose_spec (show ∃ r : Work, r = a.foldl (fun t i => i.do t) s from ⟨_, rfl⟩)

private inductive Exec : Code → Work → Work → ℕ → Prop where
  | straight (a : List Atom) (s : Work) : Exec (.straight a) s (walk a s) a.length
  | seq {a b s m t k l} : Exec a s m k → Exec b m t l → Exec (.seq a b) s t (k + l)
  | yes {q y n s t k} : q.holds s → Exec y s t k → Exec (.choose q y n) s t (1 + k)
  | no {q y n s t k} : ¬q.holds s → Exec n s t k → Exec (.choose q y n) s t (1 + k + 1)
  | done {q b s} : ¬q.holds s → Exec (.loop q b) s s 2
  | more {q b s m t k l} : q.holds s → Exec b s m k → Exec (.loop q b) m t l →
      Exec (.loop q b) s t (1 + k + 1 + l)

private def Placed (p : Program) (k : ℕ) (l : List Instruction) : Prop :=
  ∀ i a, l[i]? = some a → p[k + i]? = some a

private lemma Placed.left {p : Program} {k : ℕ} {a b : List Instruction}
    (h : Placed p k (a ++ b)) : Placed p k a := by
  intro i x hx
  apply h i x
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose]

private lemma Placed.right {p : Program} {k : ℕ} {a b : List Instruction}
    (h : Placed p k (a ++ b)) : Placed p (k + a.length) b := by
  intro i x hx
  have h' := h (a.length + i) x
  rw [List.getElem?_append_right (by omega : a.length ≤ a.length + i)] at h'
  simpa [Nat.add_assoc] using h' (by simpa using hx)

private lemma Placed.first {p : Program} {k : ℕ} {a : Instruction} {l : List Instruction}
    (h : Placed p k (a :: l)) : p[k]? = some a := by
  simpa using h 0 a rfl

private lemma Placed.tail {p : Program} {k : ℕ} {a : Instruction} {l : List Instruction}
    (h : Placed p k (a :: l)) : Placed p (k + 1) l := by
  simpa using h.right (a := [a])

private lemma atom_run (a : Atom) (s : Work) (p : Program) (pc f : ℕ)
    (h : p[pc]? = some a.instr) :
    run p (f + 1) (s.atPC pc) = run p f ((a.do s).atPC (pc + 1)) := by
  rw [run.eq_2]
  erw [h]
  cases a <;> try rfl
  change run p f ⟨pc + 1, s.h, s.a, fun i => if i = s.h then s.a else s.t i⟩ = _
  simp only [Atom.do, Work.atPC]
  congr 1
  congr 1
  funext i
  rw [Function.update_apply]

private lemma jump_run (s : Work) (p : Program) (pc dest f : ℕ)
    (h : p[pc]? = some (.jump dest)) :
    run p (f + 1) (s.atPC pc) = run p f (s.atPC dest) := by
  rw [run.eq_2]
  erw [h]
  rfl

private lemma test_run (q : Test) (s : Work) (p : Program) (pc dest f : ℕ)
    (h : p[pc]? = some (q.instr dest)) :
    run p (f + 1) (s.atPC pc) = run p f (s.atPC (if q.holds s then dest else pc + 1)) := by
  classical
  rw [run.eq_2]
  erw [h]
  cases q <;> change run p f (if _ then _ else _) = _ <;>
    dsimp only [Work.atPC, Test.holds] <;> split_ifs <;> simp_all [not_lt.mpr]

private lemma straight_run (a : List Atom) (s : Work) (p : Program) (pc f : ℕ)
    (h : Placed p pc (a.map Atom.instr)) :
    run p (a.length + f) (s.atPC pc) = run p f ((walk a s).atPC (pc + a.length)) := by
  induction a generalizing s pc with
  | nil => simp [walk_eq]
  | cons a l ih =>
    have hp : Placed p pc (a.instr :: l.map Atom.instr) := h
    have hl := ih (a.do s) (pc + 1) hp.tail
    have hf := atom_run a s p pc (l.length + f) hp.first
    simpa [walk_eq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hf.trans hl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Exec.sound {c : Code} {s t : Work} {k : ℕ} (e : Exec c s t k)
    (p : Program) (pc f : ℕ) (h : Placed p pc (c.emit pc)) :
    run p (k + f) (s.atPC pc) = run p f (t.atPC (pc + c.size)) := by
  induction e generalizing pc f with
  | straight a s => exact straight_run a s p pc f h
  | @seq a b s m t k l ea eb ia ib =>
    have hp : Placed p pc (a.emit pc ++ b.emit (pc + a.size)) := h
    have hq : Placed p (pc + a.size) (b.emit (pc + a.size)) := by simpa using hp.right
    rw [Nat.add_assoc, ia pc (l + f) hp.left, ib (pc + a.size) f hq]
    simp [Code.size, Nat.add_assoc]
  | @yes q y n s t k hq ey iy =>
    have hp : Placed p pc ([q.instr (pc + 1 + n.size + 1)] ++ n.emit (pc + 1) ++
        [.jump (pc + (1 + n.size + 1 + y.size))] ++ y.emit (pc + 1 + n.size + 1)) := h
    have hy : Placed p (pc + 1 + n.size + 1) (y.emit (pc + 1 + n.size + 1)) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp.right
    have hi := test_run q s p pc (pc + 1 + n.size + 1) (k + f) (by exact hp 0 _ rfl)
    rw [if_pos hq] at hi
    rw [show 1 + k + f = k + f + 1 by omega, hi, iy _ _ hy]
    rw [show pc + 1 + n.size + 1 + y.size = pc + (Code.choose q y n).size by simp [Code.size]; omega]
  | @no q y n s t k hq en inn =>
    have hp : Placed p pc ([q.instr (pc + 1 + n.size + 1)] ++ n.emit (pc + 1) ++
        [.jump (pc + (1 + n.size + 1 + y.size))] ++ y.emit (pc + 1 + n.size + 1)) := h
    have hn' := hp.left.left
    have hn : Placed p (pc + 1) (n.emit (pc + 1)) := by simpa using hn'.right
    have hj : p[pc + 1 + n.size]? = some (.jump (pc + (1 + n.size + 1 + y.size))) := by
      have hh := hp.left.right.first
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
    have hi := test_run q s p pc (pc + 1 + n.size + 1) (k + (f + 1)) (by exact hp 0 _ rfl)
    rw [if_neg hq] at hi
    rw [show 1 + k + 1 + f = k + (f + 1) + 1 by omega, hi, inn _ _ hn, jump_run t p _ _ f hj]
    rfl
  | @done q b s hq =>
    have hj : p[pc + 1]? = some (.jump (pc + (2 + b.size + 1))) := h 1 _ rfl
    have hi := test_run q s p pc (pc + 2) (f + 1) (by exact h 0 _ rfl)
    rw [if_neg hq] at hi
    rw [show 2 + f = f + 1 + 1 by omega, hi, jump_run s p _ _ f hj]
    rfl
  | @more q b s m t k l hq eb el ib il =>
    have hp : Placed p pc ([q.instr (pc + 2), .jump (pc + (2 + b.size + 1))] ++
        b.emit (pc + 2) ++ [.jump pc]) := h
    have hb : Placed p (pc + 2) (b.emit (pc + 2)) := by simpa using hp.left.right
    have hj : p[pc + 2 + b.size]? = some (.jump pc) := by
      have hh := hp.right.first
      rw [show pc + 2 + b.size = pc + (([q.instr (pc + 2), .jump (pc + (2 + b.size + 1))] ++
        b.emit (pc + 2)).length) by simp; omega]
      exact hh
    have hi := test_run q s p pc (pc + 2) (k + ((l + f) + 1)) (by exact h 0 _ rfl)
    rw [if_pos hq] at hi
    rw [show 1 + k + 1 + l + f = k + ((l + f) + 1) + 1 by omega, hi, ib _ _ hb,
      jump_run m p _ _ _ hj, il pc f h]

private def Code.program (c : Code) : Program := (c.emit 0 ++ [Instruction.halt]).toArray

private lemma Exec.program {c : Code} {s t : Work} {k : ℕ} (e : Exec c s t k) {budget : ℕ}
    (hk : k < budget) : run c.program budget (s.atPC 0) = some t.t := by
  have hp : Placed c.program 0 (c.emit 0 ++ [.halt]) := by
    intro i a ha
    simpa [Code.program] using ha
  have hhalt : c.program[c.size]? = some .halt := by simpa using hp.right.first
  obtain ⟨f, hf⟩ : ∃ f, budget = k + (f + 1) := ⟨budget - k - 1, by omega⟩
  rw [hf, e.sound _ _ _ hp.left, run.eq_2]
  simp [Work.atPC, hhalt]


private lemma walk_append (a b : List Atom) (s : Work) :
    walk (a ++ b) s = walk b (walk a s) := by simp [walk_eq, List.foldl_append]

@[simp] private lemma walk_single (a : Atom) (s : Work) : walk [a] s = a.do s := by simp [walk_eq]

private lemma walk_cons (a : Atom) (l : List Atom) (s : Work) :
    walk (a :: l) s = walk l (a.do s) := by simp [walk_eq]

@[simp] private lemma walk_nil (s : Work) : walk [] s = s := by simp [walk_eq]

private def mv (i : ℤ) : List Atom :=
  if 0 ≤ i then List.replicate i.toNat .right else List.replicate (-i).toNat .left

private lemma walk_right (n : ℕ) (s : Work) :
    walk (List.replicate n .right) s = {s with h := s.h + (n : ℤ)} := by
  induction n generalizing s with
  | zero => simp [walk_eq]
  | succ n ih =>
    simp only [List.replicate_succ, walk_cons, ih, Atom.do, Int.natCast_succ]
    congr 1
    omega

private lemma walk_left (n : ℕ) (s : Work) :
    walk (List.replicate n .left) s = {s with h := s.h - (n : ℤ)} := by
  induction n generalizing s with
  | zero => simp [walk_eq]
  | succ n ih =>
    simp only [List.replicate_succ, walk_cons, ih, Atom.do, Int.natCast_succ]
    congr 1
    omega

@[simp] private lemma walk_mv (i : ℤ) (s : Work) :
    walk (mv i) s = {s with h := s.h + i} := by
  unfold mv
  split_ifs with hi
  · simp [walk_right, Int.toNat_of_nonneg hi]
  · simp [walk_left, Int.toNat_of_nonneg (by omega : 0 ≤ -i), sub_eq_add_neg]

private def atOffset (i : ℤ) (a : Atom) : List Atom := mv i ++ [a] ++ mv (-i)

private def rd (i : ℤ) := atOffset i Atom.load
private def wr (i : ℤ) := atOffset i Atom.store

@[simp] private lemma walk_rd (i : ℤ) (s : Work) :
    walk (rd i) s = {s with a := s.t (s.h + i)} := by
  simp [rd, atOffset, walk_append, walk_cons, Atom.do]

@[simp] private lemma walk_wr (i : ℤ) (s : Work) :
    walk (wr i) s = {s with t := Function.update s.t (s.h + i) s.a} := by
  simp [wr, atOffset, walk_append, walk_cons, Atom.do]

private def Op (a : Atom) (v w : ℝ) : ℝ :=
  match a with | .add => v + w | .sub => v - w | .mul => v * w | .div => v / w | _ => v

private def atArith (i : ℤ) (a : Atom) : List Atom := atOffset i a

private lemma walk_atArith (i : ℤ) (s : Work) (a : Atom)
    (ha : a = .add ∨ a = .sub ∨ a = .mul ∨ a = .div) :
    walk (atArith i a) s = {s with a := Op a s.a (s.t (s.h + i))} := by
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [atArith, atOffset, walk_append, walk_cons, Atom.do, Op]

@[simp] private lemma walk_add (i : ℤ) (s : Work) :
    walk (atArith i .add) s = {s with a := s.a + s.t (s.h + i)} :=
  walk_atArith _ _ _ (by simp)

@[simp] private lemma walk_sub (i : ℤ) (s : Work) :
    walk (atArith i .sub) s = {s with a := s.a - s.t (s.h + i)} :=
  walk_atArith _ _ _ (by simp)

@[simp] private lemma walk_zero (s : Work) : walk [.zero] s = {s with a := 0} := by rw [walk_single]; rfl
@[simp] private lemma walk_one (s : Work) : walk [.one] s = {s with a := 1} := by rw [walk_single]; rfl

private def adjSwap (i : ℤ) : List Atom :=
  let j := i + 1
  rd i ++ atArith j .add ++ wr j ++ atArith i .sub ++ wr i ++
    rd j ++ atArith i .sub ++ wr j

private lemma walk_adjSwap (i : ℤ) (s : Work) :
    walk (adjSwap i) s = { s with
      a := s.t (s.h + i)
      t := Function.update (Function.update s.t (s.h + i) (s.t (s.h + (i + 1))))
        (s.h + (i + 1)) (s.t (s.h + i))} := by
  have h : s.h + i ≠ s.h + (i + 1) := by omega
  simp [adjSwap, walk_append, Function.update_of_ne, h, Function.update_comm h.symm,
    Function.update_idem, add_sub_cancel_left, add_sub_cancel_right]

private def rotR : List Atom := adjSwap 0 ++ adjSwap (-1) ++ adjSwap (-2) ++ adjSwap (-3) ++ mv 1
private def rotL : List Atom := adjSwap (-4) ++ adjSwap (-3) ++ adjSwap (-2) ++ adjSwap (-1) ++ mv (-1)

@[simp] private lemma walk_rotR_h (s : Work) : (walk rotR s).h = s.h + 1 := by
  simp [rotR, walk_append, walk_adjSwap]

@[simp] private lemma walk_rotL_h (s : Work) : (walk rotL s).h = s.h - 1 := by
  simp [rotL, walk_append, walk_adjSwap, sub_eq_add_neg]

private lemma walk_rotR_t (s : Work) (i : ℤ) : (walk rotR s).t i =
    if i = s.h - 3 then s.t (s.h + 1)
    else if s.h - 3 < i ∧ i ≤ s.h + 1 then s.t (i - 1)
    else s.t i := by
  have hh : i = s.h - 3 ∨ i = s.h - 2 ∨ i = s.h - 1 ∨ i = s.h ∨ i = s.h + 1 ∨
      i < s.h - 3 ∨ s.h + 1 < i := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | hh | hh <;>
    simp (disch := omega) [rotR, walk_append, walk_adjSwap,
      sub_eq_add_neg, Int.add_assoc] <;> split_ifs <;> first | rfl | omega

private lemma walk_rotL_t (s : Work) (i : ℤ) : (walk rotL s).t i =
    if i = s.h then s.t (s.h - 4)
    else if s.h - 4 ≤ i ∧ i < s.h then s.t (i + 1)
    else s.t i := by
  have hh : i = s.h - 4 ∨ i = s.h - 3 ∨ i = s.h - 2 ∨ i = s.h - 1 ∨ i = s.h ∨
      i < s.h - 4 ∨ s.h < i := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | hh | hh <;>
    simp (disch := omega) [rotL, walk_append, walk_adjSwap,
      sub_eq_add_neg, Int.add_assoc] <;> split_ifs <;> first | rfl | omega


private def pos (H : ℤ) (i : ℕ) : ℤ := H + 1 + (i : ℤ)
private def moved (H : ℤ) (d i : ℕ) : ℤ := pos H i - (if i < d then 4 else 0)

/-- The four scratch cells move together, preserving the order of the cells they pass. -/
private structure Layout (H : ℤ) (d : ℕ) (s : Work) (t : ℤ → ℝ) : Prop where
  head : s.h = H + (d : ℤ)
  lhs : ∀ i < H - 3, s.t i = t i
  rhs : ∀ i : ℕ, s.t (moved H d i) = t (pos H i)

private lemma Layout.zero (s : Work) : Layout s.h 0 s s.t := by
  constructor <;> simp [moved]

private lemma Layout.setAcc {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (a : ℝ) : Layout H d {s with a := a} t := ⟨h.head, h.lhs, h.rhs⟩

private lemma Layout.get {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t) :
    s.t (s.h + 1) = t (pos H d) := by
  simpa [moved, pos, h.head, Int.add_right_comm] using h.rhs d

private lemma Layout.scratch {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (o : ℤ) (ho₁ : -3 ≤ o) (ho₂ : o ≤ 0) (v a : ℝ) :
    Layout H d {s with t := Function.update s.t (s.h + o) v, a := a} t := by
  refine ⟨h.head, ?_, ?_⟩
  · intro j hj
    have he : j ≠ s.h + o := by rw [h.head]; omega
    change Function.update s.t (s.h + o) v j = t j
    rw [Function.update_of_ne he, h.lhs j hj]
  · intro j
    have hj : moved H d j ≠ s.h + o := by
      unfold moved pos
      rw [h.head]
      split_ifs <;> omega
    change Function.update s.t (s.h + o) v (moved H d j) = t (pos H j)
    rw [Function.update_of_ne hj, h.rhs]

private lemma Layout.write {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t)
    (v : ℝ) : Layout H d {s with t := Function.update s.t (s.h + 1) v}
      (Function.update t (pos H d) v) := by
  refine ⟨h.head, ?_, ?_⟩
  · intro j hj
    have h₁ : j ≠ s.h + 1 := by rw [h.head]; omega
    have h₂ : j ≠ pos H d := by unfold pos; omega
    change Function.update s.t (s.h + 1) v j = Function.update t (pos H d) v j
    rw [Function.update_of_ne h₁, Function.update_of_ne h₂, h.lhs j hj]
  · intro j
    change Function.update s.t (s.h + 1) v (moved H d j) = Function.update t (pos H d) v (pos H j)
    by_cases hj : j = d
    · subst j
      have he : moved H d d = s.h + 1 := by simp [moved, pos, h.head, Int.add_right_comm]
      rw [he, Function.update_self, Function.update_self]
    · have h₁ : moved H d j ≠ s.h + 1 := by
        unfold moved pos
        rw [h.head]
        split_ifs <;> omega
      have h₂ : pos H j ≠ pos H d := by unfold pos; omega
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂, h.rhs]

private lemma Layout.rotR {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ} (h : Layout H d s t) :
    Layout H (d + 1) (walk rotR s) t := by
  constructor
  · simp [h.head, Int.add_assoc]
  · intro j hj
    rw [walk_rotR_t]
    split_ifs <;> first | exact h.lhs j hj | (exfalso; rw [h.head] at *; omega)
  · intro j
    rw [walk_rotR_t]
    rcases lt_trichotomy j d with hj | rfl | hj
    · have he : moved H (d + 1) j = moved H d j := by simp [moved, hj, show j < d + 1 by omega]
      rw [he]
      have hb : moved H d j < s.h - 3 := by simp [moved, pos, hj, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]
    · have he : moved H (j + 1) j = s.h - 3 := by simp [moved, pos, h.head]; omega
      rw [he, if_pos rfl, h.get]
    · have he : moved H (d + 1) j = moved H d j := by
        simp [moved, show ¬j < d + 1 by omega, show ¬j < d by omega]
      rw [he]
      have hb : s.h + 1 < moved H d j := by simp [moved, pos, show ¬j < d by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]

private lemma Layout.rotL {H : ℤ} {d : ℕ} {s : Work} {t : ℤ → ℝ}
    (h : Layout H (d + 1) s t) : Layout H d (walk rotL s) t := by
  constructor
  · simp [h.head]
    omega
  · intro j hj
    rw [walk_rotL_t]
    split_ifs <;> first | exact h.lhs j hj | (exfalso; rw [h.head] at *; omega)
  · intro j
    rw [walk_rotL_t]
    rcases lt_trichotomy j d with hj | rfl | hj
    · have he : moved H d j = moved H (d + 1) j := by simp [moved, hj, show j < d + 1 by omega]
      rw [he]
      have hb : moved H (d + 1) j < s.h - 4 := by
        simp [moved, pos, show j < d + 1 by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]
    · have he : moved H j j = s.h := by simp [moved, pos, h.head]; omega
      have he' : moved H (j + 1) j = s.h - 4 := by simp [moved, pos, h.head]; omega
      rw [he, if_pos rfl, ← he', h.rhs]
    · have he : moved H d j = moved H (d + 1) j := by
        simp [moved, show ¬j < d + 1 by omega, show ¬j < d by omega]
      rw [he]
      have hb : s.h < moved H (d + 1) j := by
        simp [moved, pos, show ¬j < d + 1 by omega, h.head]; omega
      rw [if_neg (by omega), if_neg (by omega), h.rhs]

private lemma rotR_slot (s : Work) (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) :
    (walk rotR s).t ((walk rotR s).h + o) = s.t (s.h + o) := by
  rw [walk_rotR_h, walk_rotR_t, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

private lemma rotL_slot (s : Work) (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) :
    (walk rotL s).t ((walk rotL s).h + o) = s.t (s.h + o) := by
  rw [walk_rotL_h, walk_rotL_t, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  congr 1
  omega

private def leftUpdate : List Atom := rd 0 ++ atArith (-2) .sub ++ wr 0
private def rightUpdate : List Atom := leftUpdate ++ rd (-1) ++ atArith (-2) .add ++ wr (-1)
private def leftStep : List Atom := leftUpdate ++ rotL ++ [.zero]
private def rightStep : List Atom := rightUpdate ++ rotR ++ [.zero]

private lemma leftUpdate_eq (s : Work) : walk leftUpdate s =
    ⟨s.h, s.t s.h - s.t (s.h - 2), Function.update s.t s.h (s.t s.h - s.t (s.h - 2))⟩ := by
  simp [leftUpdate, walk_append, sub_eq_add_neg]

private lemma rightUpdate_eq (s : Work) : walk rightUpdate s =
    ⟨s.h, s.t (s.h - 1) + s.t (s.h - 2),
      Function.update (Function.update s.t s.h (s.t s.h - s.t (s.h - 2)))
        (s.h - 1) (s.t (s.h - 1) + s.t (s.h - 2))⟩ := by
  simp (disch := omega) [rightUpdate, leftUpdate_eq, walk_append, sub_eq_add_neg]

private lemma loopCount {q : Test} {a : List Atom} (I : ℕ → Work → Prop)
    (hnext : ∀ l s, I (l + 1) s → q.holds s ∧ I l (walk a s))
    (hstop : ∀ s, I 0 s → ¬ q.holds s) (l : ℕ) (s : Work) (hs : I l s) :
    ∃ t, I 0 t ∧ Exec (.loop q (.straight a)) s t (2 + l * (a.length + 2)) := by
  induction l generalizing s with
  | zero => exact ⟨s, hs, by simpa using Exec.done (b := .straight a) (hstop s hs)⟩
  | succ l ih =>
    obtain ⟨hq, hs'⟩ := hnext l s hs
    obtain ⟨t, ht, he⟩ := ih _ hs'
    refine ⟨t, ht, ?_⟩
    convert Exec.more hq (Exec.straight a s) he using 1
    rw [Nat.add_mul]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma leftRun (H : ℤ) (d : ℕ) (s : Work) (t : ℤ → ℝ) (v : ℝ)
    (ht : Layout H d s t) (hcount : s.t s.h = (d : ℝ)) (hone : s.t (s.h - 2) = 1)
    (hp : s.t (s.h - 3) = v) (hz : s.a = 0) :
    ∃ s', Layout H 0 s' t ∧ s'.t (s'.h - 3) = v ∧
      Exec (.loop .lt (.straight leftStep)) s s' (2 + d * (leftStep.length + 2)) := by
  let I := fun d (s : Work) => Layout H d s t ∧ s.t s.h = (d : ℝ) ∧
    s.t (s.h - 2) = 1 ∧ s.t (s.h - 3) = v ∧ s.a = 0
  have hstep (l : ℕ) (s : Work) (hs : I (l + 1) s) : Test.lt.holds s ∧ I l (walk leftStep s) := by
    obtain ⟨hl, hr, h1, hv, ha⟩ := hs
    refine ⟨?_, ?_⟩
    · change s.a < s.t s.h
      rw [hr, ha]
      exact_mod_cast Nat.succ_pos l
    let x := walk leftUpdate s
    have hx : Layout H (l + 1) x t := by
      simpa [x, leftUpdate_eq] using hl.scratch 0 (by decide) (by decide) _ _
    have hp : x.t x.h = (l : ℝ) := by simp [x, leftUpdate_eq, hr, h1]
    have hxp : x.t (x.h - 3) = v := by simp (disch := omega) [x, leftUpdate_eq, hv]
    have hx1 : x.t (x.h - 2) = 1 := by simp (disch := omega) [x, leftUpdate_eq, h1]
    have hy : walk leftStep s = {walk rotL x with a := 0} := by
      rw [leftStep, walk_append, walk_append, walk_zero]
    rw [hy]
    refine ⟨hx.rotL.setAcc 0, ?_, ?_, ?_, rfl⟩
    · exact (by simpa using rotL_slot x 0 (by decide) (by decide) :
          (walk rotL x).t (walk rotL x).h = x.t x.h).trans hp
    · have hh := rotL_slot x (-2) (by decide) (by decide)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
      exact hh.trans hx1
    · have hh := rotL_slot x (-3) (by decide) (by decide)
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
      exact hh.trans hxp
  obtain ⟨s', h', he⟩ := loopCount I hstep (by rintro s ⟨_, h, _, _, h'⟩; simp [Test.holds, h, h'])
    d s ⟨ht, hcount, hone, hp, hz⟩
  exact ⟨s', h'.1, h'.2.2.2.1, he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma rightRun (H : ℤ) (d r : ℕ) (s : Work) (t : ℤ → ℝ) (v : ℝ)
    (ht : Layout H d s t) (hr : s.t s.h = (r : ℝ)) (hd : s.t (s.h - 1) = (d : ℝ))
    (hone : s.t (s.h - 2) = 1) (hp : s.t (s.h - 3) = v) (hz : s.a = 0) :
    ∃ s', Layout H (d + r) s' t ∧ s'.t (s'.h - 1) = ((d + r : ℕ) : ℝ) ∧
      s'.t (s'.h - 2) = 1 ∧ s'.t (s'.h - 3) = v ∧
      Exec (.loop .lt (.straight rightStep)) s s' (2 + r * (rightStep.length + 2)) := by
  induction r generalizing d s with
  | zero => exact ⟨s, by simpa using ht, by simpa using hd, hone, hp,
      by simpa using Exec.done (b := .straight rightStep) (show ¬Test.lt.holds s by simp [Test.holds, hr, hz])⟩
  | succ r ih =>
    let x := walk rightUpdate s
    have hx : Layout H d x t := by
      change Layout H d (walk rightUpdate s) t
      rw [rightUpdate_eq]
      let z : Work := {s with t := Function.update s.t s.h (s.t s.h - s.t (s.h - 2))}
      have hz : Layout H d z t := by
        simpa [z] using ht.scratch 0 (by decide) (by decide) _ s.a
      simpa [z, sub_eq_add_neg] using hz.scratch (-1) (by decide) (by decide)
        (s.t (s.h - 1) + s.t (s.h - 2)) (s.t (s.h - 1) + s.t (s.h - 2))
    have hx0 : x.t x.h = (r : ℝ) := by
      simp (disch := omega) [x, rightUpdate_eq, hr, hone]
    have hx1 : x.t (x.h - 1) = ((d + 1 : ℕ) : ℝ) := by simp [x, rightUpdate_eq, hd, hone]
    have hx2 : x.t (x.h - 2) = 1 := by
      simp (disch := omega) [x, rightUpdate_eq, hone]
    have hx3 : x.t (x.h - 3) = v := by
      simp (disch := omega) [x, rightUpdate_eq, hp]
    let y := walk rightStep s
    have hy : y = {walk rotR x with a := 0} := by
      change walk rightStep s = _
      rw [rightStep, walk_append, walk_append, walk_zero]
    obtain ⟨s', hl, h1, h2, h3, he⟩ := ih (d + 1) y (by rw [hy]; exact hx.rotR.setAcc 0)
      (by rw [hy]; exact (by simpa using rotR_slot x 0 (by decide) (by decide) :
        (walk rotR x).t (walk rotR x).h = x.t x.h).trans hx0)
      (by
        rw [hy]
        have hh := rotR_slot x (-1) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx1)
      (by
        rw [hy]
        have hh := rotR_slot x (-2) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx2)
      (by
        rw [hy]
        have hh := rotR_slot x (-3) (by decide) (by decide)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg] at hh
        exact hh.trans hx3)
      (by rw [hy])
    have hq : Test.lt.holds s := by
      change s.a < s.t s.h
      rw [hr, hz]
      exact_mod_cast Nat.succ_pos r
    rw [show d + (r + 1) = d + 1 + r by omega]
    refine ⟨s', hl, h1, h2, h3, ?_⟩
    convert Exec.more hq (Exec.straight rightStep s) he using 1
    rw [Nat.add_mul]
    omega


private def accessInit : List Atom := wr 0 ++ [.zero] ++ wr (-1) ++ [.one] ++ wr (-2) ++ [.zero]
private def accessData (write : Bool) : List Atom :=
  if write then rd (-3) ++ wr 1 else rd 1 ++ wr (-3)
private def accessBack : List Atom := rd (-1) ++ wr 0 ++ [.zero]
private def access (write : Bool) : Code := .seq (.straight accessInit)
  (.seq (.loop .lt (.straight rightStep))
    (.seq (.straight (accessData write ++ accessBack))
      (.seq (.loop .lt (.straight leftStep)) (.straight (rd (-3))))))

private def accessCost (write : Bool) (i : ℕ) : ℕ :=
  accessInit.length + (2 + i * (rightStep.length + 2)) + (accessData write ++ accessBack).length +
    (2 + i * (leftStep.length + 2)) + (rd (-3)).length

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma access_sound (write : Bool) (s : Work) (i : ℕ) (ha : s.a = (i : ℝ)) :
    let v := s.t (s.h - 3)
    let t := if write then Function.update s.t (pos s.h i) v else s.t
    ∃ u, Layout s.h 0 u t ∧ u.a = (if write then v else s.t (pos s.h i)) ∧
      Exec (access write) s u (accessCost write i) := by
  let v := s.t (s.h - 3)
  let s₀ := walk accessInit s
  have hs₀ : s₀ = ⟨s.h, 0, Function.update (Function.update (Function.update s.t s.h s.a)
      (s.h - 1) 0) (s.h - 2) 1⟩ := by
    simp [s₀, accessInit, walk_append, walk_cons, Atom.do, sub_eq_add_neg]
  have hinit : Layout s.h 0 s₀ s.t := by
    have h₀ := (Layout.zero s).scratch 0 (by decide) (by decide) s.a 0
    have h₁ := h₀.scratch (-1) (by decide) (by decide) 0 1
    have h₂ := h₁.scratch (-2) (by decide) (by decide) 1 0
    simpa [hs₀, sub_eq_add_neg] using h₂
  obtain ⟨s₁, hl, hdist, hone, hv, he⟩ := rightRun s.h 0 i s₀ s.t v hinit
    (by simp (disch := omega) [hs₀, ha])
    (by simp (disch := omega) [hs₀])
    (by simp [hs₀])
    (by simp (disch := omega) [hs₀, v])
    (by simp [hs₀])
  simp only [zero_add] at hl hdist
  let s₂ := walk (accessData write) s₁
  let t := if write then Function.update s.t (pos s.h i) v else s.t
  let payload := if write then v else s.t (pos s.h i)
  have hdata : Layout s.h i s₂ t ∧ s₂.t (s₂.h - 1) = (i : ℝ) ∧
      s₂.t (s₂.h - 2) = 1 ∧ s₂.t (s₂.h - 3) = payload := by
    cases write
    · have hget := hl.get
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [s₂, accessData, t, walk_append] using hl.scratch (-3) (by decide) (by decide)
          (s₁.t (s₁.h + 1)) (s₁.t (s₁.h + 1))
      all_goals simp (disch := omega) [s₂, accessData, walk_append,
        hdist, hone, hget, payload, ← sub_eq_add_neg]
    · have hs : s₂ = { s₁ with
          a := v
          t := Function.update s₁.t (s₁.h + 1) v } := by
        simp [s₂, accessData, walk_append, ← sub_eq_add_neg, hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs]
        exact (hl.write v).setAcc v
      all_goals simp (disch := omega) [hs, hdist, hone, hv, payload]
  obtain ⟨h₂, hdist', hone', hp⟩ := hdata
  let s₃ := walk accessBack s₂
  have hback : s₃ = { s₂ with
      a := 0
      t := Function.update s₂.t s₂.h (i : ℝ) } := by
    simp [s₃, accessBack, walk_append, walk_cons, Atom.do, ← sub_eq_add_neg, hdist']
  obtain ⟨s₄, h₄, hp₄, hb⟩ := leftRun s.h i s₃ t payload
    (by simpa [hback] using h₂.scratch 0 (by decide) (by decide) (i : ℝ) 0)
    (by simp [hback]) (by simp (disch := omega) [hback, hone'])
    (by simp (disch := omega) [hback, hp]) (by simp [hback])
  refine ⟨walk (rd (-3)) s₄, ?_, ?_, ?_⟩
  · rw [walk_rd]
    exact h₄.setAcc _
  · simpa [← sub_eq_add_neg] using hp₄
  · have hs₃ : s₃ = walk (accessData write ++ accessBack) s₁ := by simp [s₃, s₂, walk_append]
    rw [hs₃] at hb
    have hh := Exec.seq (Exec.straight accessInit s)
      (Exec.seq he (Exec.seq (Exec.straight (accessData write ++ accessBack) s₁)
        (Exec.seq hb (Exec.straight (rd (-3)) s₄))))
    simpa only [access, accessCost, Nat.add_assoc] using hh


private abbrev Register := Fin 64
private def regOff (r : Register) : ℤ := -5 - (r.val : ℤ)
private def tmpOff (d : ℕ) : ℤ := -69 - (d : ℤ)

private inductive Formula where
  | zero | one | size | reg (r : Register)
  | bin (a : Atom) (ok : a = .add ∨ a = .sub ∨ a = .mul ∨ a = .div) (x y : Formula)

private instance : Zero Formula := ⟨.zero⟩
private instance : One Formula := ⟨.one⟩
private instance : Add Formula := ⟨.bin .add (Or.inl rfl)⟩
private instance : Sub Formula := ⟨.bin .sub (Or.inr (Or.inl rfl))⟩
private instance : Mul Formula := ⟨.bin .mul (Or.inr (Or.inr (Or.inl rfl)))⟩
private instance : Div Formula := ⟨.bin .div (Or.inr (Or.inr (Or.inr rfl)))⟩

private def Formula.val (n : ℝ) (r : Register → ℝ) : Formula → ℝ
  | .zero => 0 | .one => 1 | .size => n | .reg k => r k
  | .bin a _ x y => Op a (x.val n r) (y.val n r)

private def Formula.asm : Formula → ℕ → List Atom
  | .zero, _ => [.zero] | .one, _ => [.one] | .size, _ => rd (-4) | .reg k, _ => rd (regOff k)
  | .bin a _ x y, d => y.asm d ++ wr (tmpOff d) ++ x.asm (d + 1) ++ atArith (tmpOff d) a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Formula.asm_correct (f : Formula) (d : ℕ) (s : Work) :
    let t := walk (f.asm d) s
    t.h = s.h ∧ t.a = f.val (s.t (s.h + -4)) (fun k => s.t (s.h + regOff k)) ∧
      ∀ i > s.h + tmpOff d, t.t i = s.t i := by
  induction f generalizing d s with
  | zero => simp [Formula.asm, Formula.val, Atom.do]
  | one => simp [Formula.asm, Formula.val, Atom.do]
  | size => simp [Formula.asm, Formula.val]
  | reg k => simp [Formula.asm, Formula.val]
  | bin a ok x y ix iy =>
    let t := walk (y.asm d) s
    let u := walk (wr (tmpOff d)) t
    let v := walk (x.asm (d + 1)) u
    obtain ⟨ht, htA, htT⟩ := iy d s
    change t.h = s.h at ht
    have hu : u.h = s.h := by simp [u, ht]
    have hU (i : ℤ) (hi : i > s.h + tmpOff d) : u.t i = s.t i := by
      have he : i ≠ t.h + tmpOff d := by omega
      rw [show u.t i = Function.update t.t (t.h + tmpOff d) t.a i by simp [u]]
      rw [Function.update_of_ne he]
      exact htT i hi
    obtain ⟨hv, hvA, hvT⟩ := ix (d + 1) u
    change v.h = u.h at hv
    change v.a = _ at hvA
    have hvEq (i : ℤ) (hi : i > s.h + tmpOff (d + 1)) : v.t i = u.t i :=
      hvT i (by rwa [hu])
    have htmp : v.t (v.h + tmpOff d) = t.a := by
      rw [hv, hu, hvEq]
      · rw [show s.h + tmpOff d = t.h + tmpOff d by rw [ht]]
        simp [u]
      · unfold tmpOff
        omega
    have hVal : v.a = x.val (s.t (s.h + -4)) (fun k => s.t (s.h + regOff k)) := by
      rw [hvA, hu, hU]
      · congr 1
        funext k
        apply hU
        have hk := k.isLt
        unfold regOff tmpOff
        omega
      · unfold tmpOff
        omega
    dsimp only
    have he : walk ((Formula.bin a ok x y).asm d) s = walk (atArith (tmpOff d) a) v := by
      rw [Formula.asm, walk_append, walk_append, walk_append]
    rw [he, walk_atArith _ _ _ ok]
    refine ⟨hv.trans hu, ?_, ?_⟩
    · change Op a v.a (v.t (v.h + tmpOff d)) = _
      rw [htmp, hVal, show t.a = _ from htA]
      rfl
    · intro i hi
      change v.t i = s.t i
      rw [hvEq, hU i hi]
      unfold tmpOff at *
      omega

private structure Bank where
  r : Register → ℝ
  m : ℕ → ℝ

private def Bank.set (s : Bank) (r : Register) (v : ℝ) : Bank := {s with r := Function.update s.r r v}
private def Bank.put (s : Bank) (i : ℕ) (v : ℝ) : Bank := {s with m := Function.update s.m i v}

@[simp] private lemma Bank.set_m (s : Bank) (r : Register) (v : ℝ) : (s.set r v).m = s.m := rfl
@[simp] private lemma Bank.set_r (s : Bank) (r : Register) (v : ℝ) :
    (s.set r v).r = Function.update s.r r v := rfl
@[simp] private lemma Bank.put_r (s : Bank) (i : ℕ) (v : ℝ) : (s.put i v).r = s.r := rfl
@[simp] private lemma Bank.put_m (s : Bank) (i : ℕ) (v : ℝ) :
    (s.put i v).m = Function.update s.m i v := rfl

private structure Rep (n : ℕ) (H : ℤ) (s : Work) (b : Bank) : Prop where
  head : s.h = H
  size : s.t (H + -4) = (n : ℝ)
  reg : ∀ r : Register, s.t (H + regOff r) = b.r r
  mem : ∀ i, s.t (pos H i) = b.m i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma Rep.formula {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) (f : Formula) :
    Rep n H (walk (f.asm 0) s) b ∧ (walk (f.asm 0) s).a = f.val (n : ℝ) b.r ∧
      (walk (f.asm 0) s).t H = s.t H ∧ (walk (f.asm 0) s).t (H - 3) = s.t (H - 3) := by
  obtain ⟨hh, ha, ht⟩ := f.asm_correct 0 s
  rw [hs.head] at hh ha ht
  rw [hs.size, show (fun k => s.t (H + regOff k)) = b.r from funext hs.reg] at ha
  refine ⟨⟨hh, ?_, ?_, ?_⟩, ha, ?_, ?_⟩
  · rw [ht, hs.size]; unfold tmpOff; omega
  · intro r
    rw [ht, hs.reg]
    have hr := r.isLt
    unfold regOff tmpOff
    omega
  · intro i
    rw [ht, hs.mem]; unfold pos tmpOff; omega
  · apply ht; unfold tmpOff; omega
  · apply ht; unfold tmpOff; omega

private lemma Rep.writeReg {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) (r : Register) :
    Rep n H (walk (wr (regOff r)) s) (b.set r s.a) := by
  rw [walk_wr, hs.head]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Function.update s.t (H + regOff r) s.a (H + -4) = _
    rw [Function.update_of_ne (by unfold regOff; omega), hs.size]
  · intro k
    change Function.update s.t (H + regOff r) s.a (H + regOff k) = (b.set r s.a).r k
    by_cases h : k = r
    · subst k
      simp
    · have h' : H + regOff k ≠ H + regOff r := by
        intro he
        apply h
        apply Fin.ext
        unfold regOff at he
        omega
      rw [Bank.set_r, Function.update_of_ne h', Function.update_of_ne h, hs.reg]
  · intro i
    change Function.update s.t (H + regOff r) s.a (pos H i) = _
    rw [Function.update_of_ne (by unfold pos regOff; omega)]
    exact hs.mem i

private lemma Rep.scratchWrite {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b)
    (o : ℤ) (h₁ : -3 ≤ o) (h₂ : o ≤ 0) : Rep n H (walk (wr o) s) b := by
  rw [walk_wr, hs.head]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change Function.update s.t (H + o) s.a (H + -4) = _
    rw [Function.update_of_ne (by omega), hs.size]
  · intro r
    change Function.update s.t (H + o) s.a (H + regOff r) = _
    rw [Function.update_of_ne (by unfold regOff; omega), hs.reg]
  · intro i
    change Function.update s.t (H + o) s.a (pos H i) = _
    rw [Function.update_of_ne (by unfold pos; omega), hs.mem]

private structure Routine where
  code : Code
  gas : ℕ → ℕ
  poly : ∃ c d : ℕ, ∀ n : ℕ, gas n ≤ c * (n + 1) ^ d

private def Routine.Rel (p : Routine) (n : ℕ) (b c : Bank) : Prop :=
  ∀ H s, Rep n H s b → ∃ t k, Rep n H t c ∧ k ≤ p.gas n ∧ Exec p.code s t k

private lemma pow_mono₃ (n a b : ℕ) (h : a ≤ b) : (n + 1)^a ≤ (n + 1)^b :=
  Nat.pow_le_pow_right (by omega) h

private lemma gas_add {f g : ℕ → ℕ} (hf : ∃ a b : ℕ, ∀ n : ℕ, f n ≤ a * (n + 1)^b)
    (hg : ∃ a b : ℕ, ∀ n : ℕ, g n ≤ a * (n + 1)^b) :
    ∃ a b : ℕ, ∀ n : ℕ, f n + g n ≤ a * (n + 1)^b := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a + c, max b d, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((hf n).trans (Nat.mul_le_mul_left _ (pow_mono₃ _ _ _ (le_max_left _ _))))
    ((hg n).trans (Nat.mul_le_mul_left _ (pow_mono₃ _ _ _ (le_max_right _ _))))

private lemma gas_const (k : ℕ) : ∃ a b : ℕ, ∀ n : ℕ, k ≤ a * (n + 1)^b :=
  ⟨k, 0, by simp⟩

private def Routine.seq (p q : Routine) : Routine :=
  ⟨.seq p.code q.code, fun n => p.gas n + q.gas n, gas_add p.poly q.poly⟩

private lemma Routine.Rel.seq {p q : Routine} {n : ℕ} {a b c : Bank}
    (hp : p.Rel n a b) (hq : q.Rel n b c) : (p.seq q).Rel n a c := by
  intro H s hs
  obtain ⟨t, k, ht, hk, ep⟩ := hp H s hs
  obtain ⟨u, l, hu, hl, eq⟩ := hq H t ht
  exact ⟨u, k + l, hu, Nat.add_le_add hk hl, Exec.seq ep eq⟩

private def nop : Routine := ⟨.straight [], fun _ => 0, gas_const 0⟩
private lemma nop_sound (n : ℕ) (b : Bank) : nop.Rel n b b := by
  intro H s hs
  exact ⟨s, 0, hs, le_rfl, by simpa [nop] using Exec.straight [] s⟩

private def assignAsm (r : Register) (e : Formula) := e.asm 0 ++ wr (regOff r)
private def assign (r : Register) (e : Formula) : Routine :=
  ⟨.straight (assignAsm r e), fun _ => (assignAsm r e).length, gas_const _⟩

private lemma assign_sound (n : ℕ) (b : Bank) (r : Register) (e : Formula) :
    (assign r e).Rel n b (b.set r (e.val n b.r)) := by
  intro H s hs
  refine ⟨_, _, ?_, le_rfl, Exec.straight _ s⟩
  have he := hs.formula e
  simpa [assignAsm, walk_append, he.2.1] using he.1.writeReg r

private def limit (n : ℕ) := 5 * n + 5

private lemma access_mono (w : Bool) {i j : ℕ} (h : i ≤ j) : accessCost w i ≤ accessCost w j := by
  unfold accessCost
  have h₁ := Nat.mul_le_mul_right (rightStep.length + 2) h
  have h₂ := Nat.mul_le_mul_right (leftStep.length + 2) h
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma access_poly (w : Bool) : ∃ c d : ℕ, ∀ n : ℕ, accessCost w (limit n) ≤ c * (n + 1)^d := by
  let k := rightStep.length + 2 + (leftStep.length + 2)
  let c := accessCost w 0
  have he (i : ℕ) : accessCost w i = c + i * k := by simp only [accessCost, c, k, Nat.zero_mul, Nat.add_zero, Nat.mul_add]; omega
  refine ⟨c + 5 * k, 1, fun n => ?_⟩
  rw [he, pow_one, Nat.add_mul, show limit n = 5 * (n + 1) by unfold limit; omega]
  rw [show 5 * (n + 1) * k = (5 * k) * (n + 1) by ac_rfl]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) _

private def fetch (r : Register) (e : Formula) : Routine :=
  ⟨.seq (.straight (e.asm 0)) (.seq (access false) (.straight (wr (regOff r)))),
    fun n => (e.asm 0).length + accessCost false (limit n) + (wr (regOff r)).length,
    gas_add (gas_add (gas_const _) (access_poly false)) (gas_const _)⟩

private lemma fetch_sound (n : ℕ) (b : Bank) (r : Register) (e : Formula) (i : ℕ)
    (hi : e.val n b.r = (i : ℝ)) (hbound : i ≤ limit n) :
    (fetch r e).Rel n b (b.set r (b.m i)) := by
  intro H s hs
  let t := walk (e.asm 0) s
  obtain ⟨ht, ha, _, _⟩ := hs.formula e
  change Rep n H t b at ht
  obtain ⟨u, hu, hua, hex⟩ := access_sound false t i (ha.trans hi)
  change Layout t.h 0 u t.t at hu
  have hh : u.h = H := (by simpa using hu.head : u.h = t.h).trans ht.head
  have hr : Rep n H u b := by
    refine ⟨hh, ?_, ?_, ?_⟩
    · rw [← ht.head, hu.lhs _ (by omega), ht.head, ht.size]
    · intro j
      rw [← ht.head, hu.lhs _ (by unfold regOff; omega), ht.head, ht.reg]
    · intro j
      have hh := hu.rhs j
      rw [ht.head] at hh
      simpa [moved, ht.mem] using hh
  have hm : u.a = b.m i := by simpa [ht.head, ht.mem] using hua
  have hExec := Exec.seq (Exec.straight (e.asm 0) s) (Exec.seq hex (Exec.straight (wr (regOff r)) u))
  refine ⟨_, _, ?_, ?_, hExec⟩
  · simpa [hm] using hr.writeReg r
  · dsimp [fetch]
    have hle := access_mono false hbound
    omega

private def emitMem (e v : Formula) : Routine :=
  let init := v.asm 0 ++ wr (-3) ++ e.asm 0
  ⟨.seq (.straight init) (access true), fun n => init.length + accessCost true (limit n),
    gas_add (gas_const _) (access_poly true)⟩

private lemma emitMem_sound (n : ℕ) (b : Bank) (e v : Formula) (i : ℕ)
    (hi : e.val n b.r = (i : ℝ)) (hbound : i ≤ limit n) :
    (emitMem e v).Rel n b (b.put i (v.val n b.r)) := by
  intro H s hs
  let x := walk (v.asm 0) s
  let y := walk (wr (-3)) x
  let z := walk (e.asm 0) y
  obtain ⟨hx, hxa, _, _⟩ := hs.formula v
  change Rep n H x b at hx
  have hy : Rep n H y b := hx.scratchWrite (-3) (by decide) (by decide)
  obtain ⟨hz, hza, _, hzp⟩ := hy.formula e
  change Rep n H z b at hz
  have hp : z.t (z.h - 3) = v.val n b.r := by
    change z.t (H - 3) = y.t (H - 3) at hzp
    rw [hz.head, hzp]
    change (walk (wr (-3)) x).t (H - 3) = _
    rw [walk_wr, ← hx.head, sub_eq_add_neg]
    exact (Function.update_self _ _ _).trans hxa
  obtain ⟨u, hu, _, hex⟩ := access_sound true z i (hza.trans hi)
  change Layout z.h 0 u (Function.update z.t (pos z.h i) (z.t (z.h - 3))) at hu
  have hh : u.h = H := (by simpa using hu.head : u.h = z.h).trans hz.head
  have huLeft (j : ℤ) (hj : j < H - 3) : u.t j = z.t j := by
    have hh := hu.lhs j (by rwa [hz.head])
    rw [Function.update_of_ne (by unfold pos; rw [hz.head]; omega)] at hh
    exact hh
  have huRight (j : ℕ) : u.t (pos H j) = (b.put i (v.val n b.r)).m j := by
    have h := hu.rhs j
    rw [hz.head] at hp
    simp only [hz.head, hp, moved, Nat.not_lt_zero, if_false, sub_zero] at h
    rw [h, Bank.put_m]
    by_cases he : j = i
    · subst j; simp
    · rw [Function.update_of_ne he, Function.update_of_ne (by unfold pos; omega), hz.mem]
  have hExec := Exec.seq (Exec.straight (v.asm 0 ++ wr (-3) ++ e.asm 0) s)
    (show Exec (access true) (walk (v.asm 0 ++ wr (-3) ++ e.asm 0) s) u _ by
      rw [walk_append, walk_append]
      exact hex)
  refine ⟨u, _, ⟨hh, ?_, ?_, huRight⟩, ?_, hExec⟩
  · rw [huLeft _ (by omega), hz.size]
  · intro r
    rw [huLeft _ (by unfold regOff; omega), hz.reg]
    rfl
  · exact Nat.add_le_add_left (access_mono true hbound) _


private inductive Guard where
  | zero (e : Formula) | lt (e f : Formula)

private def Guard.test : Guard → Test
  | .zero _ => .zero | .lt _ _ => .lt

private def Guard.asm : Guard → List Atom
  | .zero e => e.asm 0 ++ wr 0
  | .lt e f => f.asm 0 ++ wr 0 ++ e.asm 0

private def Guard.valid (n : ℕ) (b : Bank) : Guard → Prop
  | .zero e => e.val n b.r = 0
  | .lt e f => e.val n b.r < f.val n b.r

private lemma Guard.correct (g : Guard) {n : ℕ} {H : ℤ} {s : Work} {b : Bank} (hs : Rep n H s b) :
    let t := walk g.asm s
    Rep n H t b ∧ (g.test.holds t ↔ g.valid n b) := by
  cases g with
  | zero e =>
    have he := hs.formula e
    rw [Guard.asm, walk_append]
    refine ⟨he.1.scratchWrite 0 (by decide) (by decide), ?_⟩
    simp [Guard.valid, Guard.test, Test.holds, he.2.1]
  | lt e f =>
    let t := walk (f.asm 0) s
    let u := walk (wr 0) t
    let v := walk (e.asm 0) u
    have hf := hs.formula f
    have hu := hf.1.scratchWrite 0 (by decide) (by decide)
    have he := hu.formula e
    rw [Guard.asm, walk_append, walk_append]
    refine ⟨he.1, ?_⟩
    change v.a < v.t v.h ↔ _
    rw [he.1.head, he.2.1, he.2.2.1]
    have h : u.t H = f.val n b.r := by
      change (walk (wr 0) t).t H = _
      have hh : t.h = H := hf.1.head
      rw [walk_wr, ← hh]
      simpa using hf.2.1
    rw [h]
    rfl

private def select (g : Guard) (p q : Routine) : Routine :=
  ⟨.seq (.straight g.asm) (.choose g.test p.code q.code),
    fun n => g.asm.length + (p.gas n + q.gas n) + 2,
    gas_add (gas_add (gas_const _) (gas_add p.poly q.poly)) (gas_const _)⟩

private lemma select_yes {g : Guard} {p q : Routine} {n : ℕ} {b c : Bank}
    (hg : g.valid n b) (hp : p.Rel n b c) : (select g p q).Rel n b c := by
  intro H s hs
  have h := g.correct hs
  obtain ⟨u, k, hu, hk, hex⟩ := hp H _ h.1
  refine ⟨u, _, hu, ?_, Exec.seq (Exec.straight g.asm s) (Exec.yes (h.2.mpr hg) hex)⟩
  dsimp [select]
  omega

private lemma select_no {g : Guard} {p q : Routine} {n : ℕ} {b c : Bank}
    (hg : ¬g.valid n b) (hq : q.Rel n b c) : (select g p q).Rel n b c := by
  intro H s hs
  have h := g.correct hs
  obtain ⟨u, k, hu, hk, hex⟩ := hq H _ h.1
  refine ⟨u, _, hu, ?_, Exec.seq (Exec.straight g.asm s) (Exec.no (hg ∘ h.2.mp) hex)⟩
  dsimp [select]
  omega

private lemma gas_repeat {f : ℕ → ℕ} (hf : ∃ a b : ℕ, ∀ n : ℕ, f n ≤ a * (n + 1)^b) :
    ∃ a b : ℕ, ∀ n : ℕ, n * f n ≤ a * (n + 1)^b := by
  obtain ⟨a, b, hf⟩ := hf
  refine ⟨a, b + 1, fun n => ?_⟩
  calc
    n * f n ≤ (n + 1) * (a * (n + 1)^b) := Nat.mul_le_mul (by omega) (hf n)
    _ = a * (n + 1)^(b + 1) := by rw [pow_succ]; ac_rfl

private def forGuard (r : Register) := Guard.lt (.reg r) .size
private def forPrefix (r : Register) := assignAsm r .zero ++ (forGuard r).asm
private def forNext (r : Register) := assignAsm r (.reg r + 1) ++ (forGuard r).asm
private def iter (r : Register) (p : Routine) : Routine :=
  ⟨.seq (.straight (forPrefix r)) (.loop .lt (.seq p.code (.straight (forNext r)))),
    fun n => (forPrefix r).length + 2 + n * (p.gas n + ((forNext r).length + 2)),
    gas_add (gas_const _) (gas_repeat (gas_add p.poly (gas_const _)))⟩

private lemma loopBound (q : Test) (body : Code) (B : ℕ) (I : ℕ → Work → Prop)
    (hstep : ∀ l s, I (l + 1) s → q.holds s ∧ ∃ t k, I l t ∧ k ≤ B ∧ Exec body s t k)
    (hdone : ∀ s, I 0 s → ¬q.holds s) (l : ℕ) (s : Work) (hs : I l s) :
    ∃ t k, I 0 t ∧ k ≤ 2 + l * (B + 2) ∧ Exec (.loop q body) s t k := by
  induction l generalizing s with
  | zero => exact ⟨s, 2, hs, by simp, Exec.done (hdone s hs)⟩
  | succ l ih =>
    obtain ⟨hq, t, k, ht, hk, he⟩ := hstep l s hs
    obtain ⟨u, a, hu, ha, he'⟩ := ih t ht
    refine ⟨u, _, hu, ?_, Exec.more hq he he'⟩
    rw [Nat.add_mul]
    omega

private lemma setPrep (n : ℕ) (H : ℤ) (b : Bank) (s : Work) (hs : Rep n H s b)
    (r : Register) (e : Formula) :
    let t := walk (assignAsm r e ++ (forGuard r).asm) s
    let b' := b.set r (e.val n b.r)
    Rep n H t b' ∧ (Test.lt.holds t ↔ e.val n b.r < (n : ℝ)) := by
  have h := hs.formula e
  have h' : Rep n H (walk (assignAsm r e) s) (b.set r (e.val n b.r)) := by
    simpa [assignAsm, walk_append, h.2.1] using h.1.writeReg r
  rw [walk_append]
  simpa [forGuard, Guard.valid, Guard.test, Formula.val] using (forGuard r).correct h'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma iter_sound (n : ℕ) (r : Register) (p : Routine) (b : Bank) (Inv : ℕ → Bank → Prop)
    (hzero : Inv 0 (b.set r 0))
    (hstep : ∀ i < n, ∀ b, Inv i b → b.r r = (i : ℝ) →
      ∃ c, p.Rel n b c ∧ c.r r = (i : ℝ) ∧ Inv (i + 1) (c.set r (i + 1 : ℕ))) :
    ∃ c, Inv n c ∧ (iter r p).Rel n b c := by
  -- A deterministic abstract computation chooses one post-state at each iteration.
  classical
  let P (i : ℕ) (b : Bank) := Inv i b ∧ b.r r = (i : ℝ)
  have next (i : ℕ) (hi : i < n) (b : Bank) (hb : P i b) := hstep i hi b hb.1 hb.2
  let bank : (i : ℕ) → { b : Bank // P i b ∨ n < i } := Nat.rec
    ⟨b.set r 0, Or.inl ⟨hzero, by simp⟩⟩ (fun i b₀ =>
      if hi : i < n then
        let hb₀ : P i b₀.val := b₀.property.resolve_right (by omega)
        let c := Classical.choose (next i hi b₀.val hb₀)
        ⟨c.set r (i + 1 : ℕ), Or.inl ⟨(Classical.choose_spec (next i hi b₀.val hb₀)).2.2, by simp⟩⟩
      else ⟨b, Or.inr (by omega)⟩)
  have bankzero : (bank 0).val = b.set r 0 := rfl
  have hbank (i : ℕ) (hi : i < n) : ∃ c, p.Rel n (bank i).val c ∧ c.r r = (i : ℝ) ∧
      (bank (i + 1)).val = c.set r (i + 1 : ℕ) := by
    have hb := (bank i).property.resolve_right (show ¬n < i by omega)
    have h₁ := Classical.choose_spec (next i hi (bank i).val hb)
    refine ⟨_, h₁.1, h₁.2.1, ?_⟩
    simp [bank, hi]
  refine ⟨(bank n).val, ((bank n).property.resolve_right (lt_irrefl n)).1, ?_⟩
  intro H s hs
  let I := fun l w => Rep n H w (bank (n - l)).val ∧ (Test.lt.holds w ↔ n - l < n)
  have h0 := setPrep n H b s hs r .zero
  have hi : I n (walk (forPrefix r) s) := by
    unfold I
    rw [Nat.sub_self, bankzero]
    simpa [forPrefix, Formula.val] using h0
  have hrun (l : ℕ) (w : Work) (hw : I (l + 1) w) (hl : l + 1 ≤ n) :
      Test.lt.holds w ∧ ∃ t k, I l t ∧ k ≤ p.gas n + (forNext r).length ∧
        Exec (.seq p.code (.straight (forNext r))) w t k := by
    let i := n - (l + 1)
    have hii : i < n := by omega
    obtain ⟨c, hc, hr, hcb⟩ := hbank i hii
    obtain ⟨u, k, hu, hk, hx⟩ := hc H w hw.1
    let t := walk (forNext r) u
    have ht := setPrep n H c u hu r (.reg r + 1)
    have hf : (Formula.reg r + 1 : Formula).val n c.r = ((i + 1 : ℕ) : ℝ) := by
      change c.r r + 1 = _
      simp [hr]
    have hidx : n - l = i + 1 := by omega
    change Rep n H t _ ∧ _ at ht
    rw [hf] at ht
    refine ⟨hw.2.mpr hii, t, _, ?_, Nat.add_le_add_right hk _, Exec.seq hx (Exec.straight (forNext r) u)⟩
    unfold I
    rw [hidx, hcb]
    exact ⟨ht.1, ht.2.trans Nat.cast_lt⟩
  let J := fun l w => I l w ∧ l ≤ n
  obtain ⟨u, k, hu, hk, huExec⟩ := loopBound .lt (.seq p.code (.straight (forNext r)))
    (p.gas n + (forNext r).length) J (by
      intro l w hw
      obtain ⟨h, t, k, ht, hk, he⟩ := hrun l w hw.1 hw.2
      exact ⟨h, t, k, ⟨ht, by omega⟩, hk, he⟩)
    (by intro w hw; simpa [I] using hw.1.2) n (walk (forPrefix r) s) ⟨hi, le_rfl⟩
  refine ⟨u, _, by simpa [I] using hu.1.1, ?_, Exec.seq (Exec.straight (forPrefix r) s) huExec⟩
  have hk' := Nat.add_le_add_left hk (forPrefix r).length
  simpa [iter, Nat.add_assoc] using hk'


private def shiftCount (n : ℕ) := 2 * n + 5
private def anchor (n : ℕ) : ℤ := -(shiftCount n : ℤ)
private def unpackStart (s : State ℝ) : Work := ⟨s.head, s.accumulator, s.tape⟩

private def setupStart : List Atom := rd 0 ++ wr (-3) ++ [.one] ++ wr (-2) ++ rd 0 ++ atArith 0 .add ++
  atArith (-2) .add ++ atArith (-2) .add ++ atArith (-2) .add ++ atArith (-2) .add ++ atArith (-2) .add ++
  wr 0 ++ [.zero]

private def setup : Code := .seq (.straight setupStart)
  (.seq (.loop .lt (.straight leftStep)) (.straight (rd (-3) ++ wr (-4))))

private def setupCost (n : ℕ) : ℕ := setupStart.length + (2 + shiftCount n * (leftStep.length + 2)) +
  (rd (-3) ++ wr (-4)).length

private lemma setupPoly : ∃ c d : ℕ, ∀ n : ℕ, setupCost n ≤ c * (n + 1)^d := by
  let a := setupStart.length + 2 + (rd (-3) ++ wr (-4)).length
  let b := leftStep.length + 2
  refine ⟨a + 5 * b, 1, fun n => ?_⟩
  have he : setupCost n = a + shiftCount n * b := by unfold setupCost a b; omega
  have h₁ : a ≤ a * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h₂ : shiftCount n * b ≤ 5 * (n + 1) * b := Nat.mul_le_mul_right _ (by unfold shiftCount; omega)
  rw [he, pow_one, Nat.add_mul]
  calc
    a + shiftCount n * b ≤ a * (n + 1) + 5 * (n + 1) * b := Nat.add_le_add h₁ h₂
    _ = _ := by ring

private def startMem {n : ℕ} (d : Coordinates ℝ n) (i : ℕ) : ℝ :=
  if 0 < pos (anchor n) i then (initialState d).tape (pos (anchor n) i) else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma setup_sound {n : ℕ} (d : Coordinates ℝ n) :
    ∃ t b, b.m = startMem d ∧ Rep n (anchor n) t b ∧
      Exec setup (unpackStart (initialState d)) t (setupCost n) := by
  let L := shiftCount n
  let H := anchor n
  let t₀ := (initialState d).tape
  let s := unpackStart (initialState d)
  let t : ℤ → ℝ := fun i => if 0 < i then t₀ i else 0
  let x := walk setupStart s
  have hs : s.h = 0 := rfl
  have hn : s.t 0 = (n : ℝ) := by simp [s, unpackStart, initialState]
  have hz (i : ℤ) (hi : i < 0) : s.t i = 0 := by simp [s, unpackStart, initialState, hi]
  have hL : (L : ℝ) = 2 * n + 5 := by simp [L, shiftCount]
  have hx : x = ⟨0, 0, Function.update (Function.update (Function.update s.t (-3) (n : ℝ))
      (-2) 1) 0 (L : ℝ)⟩ := by
    simp (disch := decide) [x, setupStart, walk_append, walk_cons, Atom.do, hs, hn, hL]
    congr 1
    ring
  have hH : H = -(L : ℤ) := rfl
  have hy : Layout H L x t := by
    refine ⟨by simp [hx, hH], ?_, ?_⟩
    · intro i hi
      have hh : i < -3 := by rw [hH] at hi; omega
      simp (disch := omega) [hx, t, hz i (by omega : i < 0), show ¬0 < i by omega]
    · intro i
      by_cases hi : i < L
      · have h₁ : pos H i ≤ 0 := by unfold pos; rw [hH]; omega
        have h₂ : pos H i - 4 < -3 := by omega
        simp (disch := omega) [moved, hi, hx, t, show ¬0 < pos H i by omega, hz (pos H i - 4) (by omega : pos H i - 4 < 0)]
      · have h₁ : 0 < pos H i := by unfold pos; rw [hH]; omega
        simp (disch := omega) [moved, hi, hx, t, h₁, s, unpackStart, t₀]
  obtain ⟨y, hy, hv, he⟩ := leftRun H L x t (n : ℝ) hy (by simp [hx]) (by simp [hx])
    (by simp [hx]) (by simp [hx])
  let tail := rd (-3) ++ wr (-4)
  let u := walk tail y
  have hh : y.h = H := by simpa using hy.head
  have hu : u = { y with
      a := (n : ℝ)
      t := Function.update y.t (H + -4) (n : ℝ) } := by
    have hv' : y.t (H - 3) = (n : ℝ) := hh ▸ hv
    simp [u, tail, walk_append, ← sub_eq_add_neg, hv', hh]
  refine ⟨u, ⟨fun r => u.t (H + regOff r), startMem d⟩, rfl, ⟨?_, ?_, fun _ => rfl, ?_⟩, ?_⟩
  · change u.h = H
    rw [hu]
    exact hh
  · change u.t (H + -4) = (n : ℝ)
    simp [hu]
  · intro j
    have heq : pos H j ≠ H + -4 := by unfold pos; omega
    change u.t (pos H j) = t (pos H j)
    rw [hu]
    change Function.update y.t (H + -4) (n : ℝ) (pos H j) = _
    rw [Function.update_of_ne heq]
    simpa [moved] using hy.rhs j
  · have hf := Exec.seq (Exec.straight setupStart s) (Exec.seq he (Exec.straight tail y))
    simpa only [setup, setupCost, Nat.add_assoc] using hf

end
end OMA.Mo332061

namespace OMA.Mo332061

open OMA.S_mo_332061

noncomputable section


private def nest (p : Routine) (digits : List Register) : Routine := digits.foldr iter p

private def InRange (n : ℕ) (digits : List Register) (b : Bank) : Prop :=
  ∀ r ∈ digits, ∃ i < n, b.r r = (i : ℝ)

private def Agrees (target : Register → ℕ) (digits : List Register) (b : Bank) : Prop :=
  ∀ r ∈ digits, b.r r = (target r : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma nest_sound (n : ℕ) (body : Routine) (P Q : Bank → Prop)
    (target : Register → ℕ) (counters : Register → Prop)
    (hsetP : ∀ b r v, counters r → (P (b.set r v) ↔ P b))
    (hsetQ : ∀ b r v, counters r → (Q (b.set r v) ↔ Q b))
    (digits frozen : List Register) (hnodup : (digits ++ frozen).Nodup)
    (hprotect : ∀ r ∈ digits ++ frozen, counters r)
    (hbound : ∀ r ∈ digits, target r < n)
    (step : ∀ b, P b → InRange n (digits ++ frozen) b →
      ∃ c, body.Rel n b c ∧ P c ∧ (∀ r, counters r → c.r r = b.r r) ∧
        (Q b ∨ Agrees target (digits ++ frozen) b → Q c))
    (b : Bank) (hb : P b) (hfixed : InRange n frozen b) :
    ∃ c, (nest body digits).Rel n b c ∧ P c ∧
      (∀ r, counters r → r ∉ digits → c.r r = b.r r) ∧
      (Q b ∨ Agrees target frozen b → Q c) := by
  induction digits generalizing frozen b with
  | nil => simpa [nest] using step b hb (by simpa using hfixed)
  | cons r rs ih =>
    have hp : counters r := hprotect r (by simp)
    have hrt : target r < n := hbound r (by simp)
    have hrnot : r ∉ rs ++ frozen := (List.nodup_cons.mp hnodup).1
    let Frame := fun c : Bank => ∀ j, counters j → j ∉ r :: rs → c.r j = b.r j
    let Inv := fun i c => P c ∧ Frame c ∧ (Q b ∨ (Agrees target frozen b ∧ target r < i) → Q c)
    have h0 : Inv 0 (b.set r 0) := by
      refine ⟨(hsetP _ _ _ hp).mpr hb, ?_, ?_⟩
      · intro j _ hj
        exact Function.update_of_ne (by simp_all : j ≠ r) _ _
      · intro h
        apply (hsetQ _ _ _ hp).mpr
        exact h.resolve_right (by omega)
    have subNodup : (rs ++ r :: frozen).Nodup := by
      rw [← List.nodup_append_comm, List.cons_append]
      simpa [List.nodup_append_comm, and_comm] using hnodup
    have hmem (j : Register) : j ∈ (rs ++ r :: frozen) ↔ j ∈ (r :: rs) ++ frozen := by
      simp only [List.mem_append, List.mem_cons]
      tauto
    have subStep : ∀ b, P b → InRange n (rs ++ r :: frozen) b →
      ∃ c, body.Rel n b c ∧ P c ∧ (∀ r, counters r → c.r r = b.r r) ∧
        (Q b ∨ Agrees target (rs ++ r :: frozen) b → Q c) := by
      intro b hb h
      obtain ⟨c, hc, hp, hf, hq⟩ := step b hb (fun j hj => h j ((hmem j).mpr hj))
      exact ⟨c, hc, hp, hf, fun h => hq (h.imp_right fun h j hj => h j ((hmem j).mpr hj))⟩
    have hs (i : ℕ) (hi : i < n) (s : Bank) (hs : Inv i s) (hri : s.r r = (i : ℝ)) :
        ∃ t, (nest body rs).Rel n s t ∧ t.r r = (i : ℝ) ∧ Inv (i + 1) (t.set r (i + 1 : ℕ)) := by
      have hw : ∀ j ∈ frozen, s.r j = b.r j := by
        intro j hj
        apply hs.2.1 j (hprotect j (by simp [hj]))
        have hN := List.nodup_append.mp hnodup
        exact fun h => hN.2.2 j h j hj rfl
      have hfr : InRange n (r :: frozen) s := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact ⟨i, hi, hri⟩
        · rw [hw j hj]
          exact hfixed j hj
      obtain ⟨t, ht, htP, htFrame, htQ⟩ := ih (r :: frozen) subNodup
        (fun j hj => hprotect j ((hmem j).mp hj)) (fun j hj => hbound j (by simp [hj])) subStep s hs.1 hfr
      refine ⟨t, ht, (htFrame _ hp (by simp_all)).trans hri,
        (hsetP _ _ _ hp).mpr htP, ?_, ?_⟩
      · intro j hpr hj
        have h' : j ≠ r ∧ j ∉ rs := by simpa only [List.mem_cons, not_or] using hj
        rw [Bank.set_r, Function.update_of_ne h'.1, htFrame j hpr h'.2]
        exact hs.2.1 j hpr hj
      · intro h
        apply (hsetQ _ _ _ hp).mpr
        apply htQ
        rcases h with h | ⟨ha, hi'⟩
        · exact Or.inl (hs.2.2 (Or.inl h))
        · by_cases hi'' : target r < i
          · exact Or.inl (hs.2.2 (Or.inr ⟨ha, hi''⟩))
          · right
            intro j hj
            rcases List.mem_cons.mp hj with he | hj
            · subst j
              rw [hri, show i = target r by omega]
            · exact (hw j hj).trans (ha j hj)
    obtain ⟨c, hc, he⟩ := iter_sound n r (nest body rs) b Inv h0 hs
    exact ⟨c, he, hc.1, hc.2.1, fun h => hc.2.2 (h.imp_right fun h => ⟨h, hrt⟩)⟩

@[simp] private lemma val_zero (n : ℝ) (r : Register → ℝ) : (0 : Formula).val n r = 0 := rfl
@[simp] private lemma val_one (n : ℝ) (r : Register → ℝ) : (1 : Formula).val n r = 1 := rfl
@[simp] private lemma val_size (n : ℝ) (r : Register → ℝ) : Formula.size.val n r = n := rfl
@[simp] private lemma val_reg (n : ℝ) (r : Register → ℝ) (j : Register) :
    (Formula.reg j).val n r = r j := rfl
@[simp] private lemma val_add (n : ℝ) (r : Register → ℝ) (x y : Formula) :
    (x + y).val n r = x.val n r + y.val n r := rfl
@[simp] private lemma val_sub (n : ℝ) (r : Register → ℝ) (x y : Formula) :
    (x - y).val n r = x.val n r - y.val n r := rfl
@[simp] private lemma val_mul (n : ℝ) (r : Register → ℝ) (x y : Formula) :
    (x * y).val n r = x.val n r * y.val n r := rfl
@[simp] private lemma val_div (n : ℝ) (r : Register → ℝ) (x y : Formula) :
    (x / y).val n r = x.val n r / y.val n r := rfl

private def lit : ℕ → Formula
  | 0 => 0 | j + 1 => lit j + 1

@[simp] private lemma val_lit (j : ℕ) (n : ℝ) (r : Register → ℝ) : (lit j).val n r = (j : ℝ) := by
  induction j with
  | zero => simp [lit]
  | succ j ih => simp [lit, ih]

private def fShift : Formula := lit 2 * .size + lit 5
private def address (b : Fin 3) (index : Formula) : Formula := fShift + lit b.val * .size + index
private def inAddr {n : ℕ} (b : Fin 3) (i : Fin n) : ℕ := shiftCount n + b.val * n + i.val
private def reading {n : ℕ} (d : Coordinates ℝ n) (b : Fin 3) (i : Fin n) : ℝ :=
  ![d.x, d.y, d.z] b i
private def Input {n : ℕ} (d : Coordinates ℝ n) (b : Bank) : Prop :=
  ∀ block i, b.m (inAddr block i) = reading d block i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma input_start {n : ℕ} (d : Coordinates ℝ n) (b : Bank) (h : b.m = startMem d) : Input d b := by
  intro block i
  have hp : pos (anchor n) (inAddr block i) = 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) := by
    simp [pos, anchor, inAddr]; ring
  rw [h, startMem, hp, if_pos (by positivity)]
  have he : (1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ)).toNat = block.val * n + i.val + 1 := by
    rw [show 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) = ((block.val * n + i.val + 1 : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have hi := i.isLt
  unfold initialState
  dsimp only
  have hnon : 0 ≤ 1 + (block.val : ℤ) * (n : ℤ) + (i.val : ℤ) := by positivity
  rw [if_neg (not_lt.mpr hnon), he]
  fin_cases block <;> simp [reading]
  all_goals split_ifs <;> first | rfl | omega

private lemma fetch_reading {n : ℕ} (d : Coordinates ℝ n) (b : Bank) (hb : Input d b)
    (slot : Register) (q : Fin 3) (i : Fin n) (f : Formula) (hf : f.val n b.r = (i.val : ℝ)) :
    (fetch slot (address q f)).Rel n b (b.set slot (reading d q i)) := by
  rw [← hb]
  apply fetch_sound _ _ _ _ (inAddr q i)
  · simp [address, fShift, inAddr, shiftCount, hf, Nat.cast_add, Nat.cast_mul]
  · have hi := i.isLt
    fin_cases q <;> simp [inAddr, shiftCount, limit] <;> omega

private def digit (j : Fin 10) : Register := ⟨j.val + 1, by omega⟩
private def slot (j : Fin 15) : Register := ⟨j.val + 20, by omega⟩
private def digits : List Register := (List.finRange 10).map digit
private def rowReg : Register := 0
private def scoreReg : Register := 11
private def aReg : Register := 12
private def bReg : Register := 13
private def cReg : Register := 14
private def yReg : Register := 15
private def zReg : Register := 16

private def route (j : Fin 15) : Fin 3 × (Fin 4 ⊕ Option (Fin 10)) :=
  ![(0, .inl 0), (0, .inl 1), (0, .inl 2), (0, .inl 3),
    (1, .inr (some 0)), (1, .inr (some 1)), (1, .inr (some 2)), (1, .inr (some 3)),
    (2, .inr (some 4)), (2, .inr (some 5)), (2, .inr (some 6)), (2, .inr (some 7)),
    (0, .inr none), (1, .inr (some 8)), (2, .inr (some 9))] j

private def routeIndex : Fin 4 ⊕ Option (Fin 10) → Formula
  | .inl j => lit j.val
  | .inr none => .reg rowReg
  | .inr (some j) => .reg (digit j)

private def routeVal {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n) :
    Fin 4 ⊕ Option (Fin 10) → Fin n
  | .inl j => first hn j
  | .inr none => i
  | .inr (some j) => u j

private def gather (l : List (Fin 15)) : Routine :=
  l.foldr (fun j p => (fetch (slot j) (address (route j).1 (routeIndex (route j).2))).seq p) nop

private lemma gather_sound {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (l : List (Fin 15)) (hl : l.Nodup) (b : Bank) (hb : Input d b)
    (hrow : b.r rowReg = (i.val : ℝ)) (hdigit : ∀ j, b.r (digit j) = ((u j).val : ℝ)) :
    ∃ c, (gather l).Rel n b c ∧ c.m = b.m ∧
      (∀ r, r ∉ l.map slot → c.r r = b.r r) ∧
      (∀ j ∈ l, c.r (slot j) = reading d (route j).1 (routeVal hn i u (route j).2)) := by
  induction l generalizing b with
  | nil => exact ⟨b, nop_sound _ _, rfl, by simp, by simp⟩
  | cons j l ih =>
    let v := reading d (route j).1 (routeVal hn i u (route j).2)
    let b' := b.set (slot j) v
    have he (k : Fin 4 ⊕ Option (Fin 10)) :
        (routeIndex k).val n b.r = ((routeVal hn i u k).val : ℝ) := by
      rcases k with k | (_ | k) <;> simp [routeIndex, routeVal, first, hrow, hdigit]
    have hget : (fetch (slot j) (address (route j).1 (routeIndex (route j).2))).Rel n b b' :=
      fetch_reading d b hb _ _ _ _ (he (route j).2)
    have hsame (r : Register) (h : r.val < 20) : b'.r r = b.r r := by
      rw [Bank.set_r, Function.update_of_ne]
      intro h'
      have hh := congrArg Fin.val h'
      change r.val = j.val + 20 at hh
      omega
    obtain ⟨c, hc, hm, hf, hv⟩ := ih (List.nodup_cons.mp hl).2 b' hb
      ((hsame _ (by decide)).trans hrow) (fun k => (hsame _ (by change k.val + 1 < 20; omega)).trans (hdigit k))
    refine ⟨c, hget.seq hc, hm, ?_, ?_⟩
    · intro r hr
      have h' : r ≠ slot j ∧ r ∉ l.map slot := by simpa only [List.map_cons, List.mem_cons, not_or] using hr
      exact (hf r h'.2).trans (Function.update_of_ne h'.1 _ _)
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [hf (slot k)]
        · simp [b', v]
        · simp only [List.mem_map, not_exists, not_and]
          intro h hmem heq
          have he := congrArg Fin.val heq
          change h.val + 20 = k.val + 20 at he
          have he' : h = k := Fin.ext (by omega)
          exact (List.nodup_cons.mp hl).1 (he' ▸ hmem)
      · exact hv k hk


private def yDigit (i : Fin 4) : Fin 10 := Fin.castLE (by decide : 4 ≤ 10) i
private def zDigit (i : Fin 4) : Fin 10 := ⟨i.val + 4, by omega⟩
private def xSlot (i : Fin 4) : Fin 15 := Fin.castLE (by decide : 4 ≤ 15) i
private def ySlot (i : Fin 4) : Fin 15 := ⟨i.val + 4, by omega⟩
private def zSlot (i : Fin 4) : Fin 15 := ⟨i.val + 8, by omega⟩
private def digitFormula (i : Fin 10) : Formula := .reg (digit i)
private def slotFormula (i : Fin 15) : Formula := .reg (slot i)
private def rawX (i : Fin 4) : Formula := slotFormula (xSlot i)
private def rawY (i : Fin 4) : Formula := slotFormula (ySlot i)
private def rawZ (i : Fin 4) : Formula := slotFormula (zSlot i)

private def discriminant (f : Fin 4 → Formula) : Formula :=
  (f 0 - f 1) * (f 0 - f 2) * (f 0 - f 3) * (f 1 - f 2) * (f 1 - f 3) * (f 2 - f 3)

private def invalid : Guard := .zero (discriminant (digitFormula ∘ yDigit) * discriminant (digitFormula ∘ zDigit))

private lemma discriminant_ne (f : Fin 4 → Formula) (n : ℕ) (b : Bank) :
    (discriminant f).val n b.r ≠ 0 ↔ Function.Injective (fun i => (f i).val n b.r) := by
  simp only [discriminant, val_mul, val_sub, mul_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro h
    repeat' first | constructor | exact h.ne (by decide)

private lemma invalid_iff (n : ℕ) (s : Bank) (u : Fin 10 → Fin n)
    (hu : ∀ i, s.r (digit i) = ((u i).val : ℝ)) :
    ¬ invalid.valid n s ↔ Function.Injective (u ∘ yDigit) ∧ Function.Injective (u ∘ zDigit) := by
  simp only [invalid, Guard.valid, val_mul, mul_ne_zero_iff, discriminant_ne, Function.comp_apply,
    digitFormula, val_reg, hu]
  constructor
  · intro h
    exact ⟨fun _ _ h' => h.1 (congrArg (fun j : Fin n => (j.val : ℝ)) h'),
      fun _ _ h' => h.2 (congrArg (fun j : Fin n => (j.val : ℝ)) h')⟩
  · intro h
    exact ⟨fun _ _ h' => h.1 (Fin.ext (Nat.cast_injective h')),
      fun _ _ h' => h.2 (Fin.ext (Nat.cast_injective h'))⟩

private def deltaF (x y : Fin 4 → Formula) : Formula :=
  (x 1 - x 0) * (y 2 - y 0) - (x 2 - x 0) * (y 1 - y 0)

private def residualF (x y z : Formula) : Formula :=
  (z - rawZ 0) * deltaF rawX rawY - (x - rawX 0) * deltaF rawZ rawY - (y - rawY 0) * deltaF rawX rawZ

private def scoreF : Formula :=
  let a := residualF (rawX 3) (rawY 3) (rawZ 3)
  let b := residualF (slotFormula 12) (slotFormula 13) (slotFormula 14)
  a * a + b * b

private def aF := deltaF rawZ rawY / deltaF rawX rawY
private def bF := deltaF rawX rawZ / deltaF rawX rawY
private def cF := rawZ 0 - aF * rawX 0 - bF * rawY 0

private def recorded : List (Register × Formula) :=
  [(scoreReg, scoreF), (aReg, aF), (bReg, bF), (cReg, cF), (yReg, digitFormula 8), (zReg, digitFormula 9)]

private def setAll (l : List (Register × Formula)) : Routine :=
  l.foldr (fun (r, e) p => (assign r e).seq p) nop

private def Bank.setAll (n : ℕ) (l : List (Register × Formula)) (s : Bank) : Bank :=
  l.foldl (fun s (r, e) => s.set r (e.val n s.r)) s

private lemma setAll_sound (n : ℕ) (l : List (Register × Formula)) (s : Bank) :
    (setAll l).Rel n s (s.setAll n l) := by
  induction l generalizing s with
  | nil => exact nop_sound _ _
  | cons a l ih =>
    rcases a with ⟨r, e⟩
    exact (assign_sound n s r e).seq (ih _)

private def arm : Routine := setAll recorded
private def improve : Routine := select (.lt (.reg scoreReg) 0) arm
  (select (.lt scoreF (.reg scoreReg)) arm nop)
private def takeSample : Routine := gather (List.finRange 15)
private def consider : Routine := select invalid nop (takeSample.seq improve)

private def digTarget {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) : Fin 10 → Fin n :=
  ![q (first hn 0), q (first hn 1), q (first hn 2), q (first hn 3),
    r (first hn 0), r (first hn 1), r (first hn 2), r (first hn 3), q i, r i]

private lemma digTarget_y {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) :
    digTarget hn q r i ∘ yDigit = chosen hn q := by
  funext j
  fin_cases j <;> rfl

private lemma digTarget_z {n : ℕ} (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n)) (i : Fin n) :
    digTarget hn q r i ∘ zDigit = chosen hn r := by
  funext j
  fin_cases j <;> rfl

private lemma digits_mem (j : Fin 10) : digit j ∈ digits := by simp [digits]
private lemma digit_inj : Function.Injective digit := by
  intro j k h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change j.val + 1 = k.val + 1 at h'
  omega

private def targetOn {n : ℕ} (t : Fin 10 → Fin n) (r : Register) : ℕ :=
  if h : ∃ j, digit j = r then (t (Classical.choose h)).val else 0

private lemma targetOn_digit {n : ℕ} (t : Fin 10 → Fin n) (k : Fin 10) : targetOn t (digit k) = (t k).val := by
  unfold targetOn
  rw [dif_pos ⟨k, rfl⟩, digit_inj (Classical.choose_spec (p := fun j => digit j = digit k) (⟨k, rfl⟩ : ∃ j, digit j = digit k))]

private def Low (r : Register) : Prop := 0 < r.val ∧ r.val ≤ 10
private def Kept (r : Register) : Prop := r.val ≤ 16

private lemma gather_kept (s t : Bank) (hf : ∀ r, r ∉ (List.finRange 15).map slot → t.r r = s.r r)
    {r : Register} (hr : Kept r) : t.r r = s.r r := by
  apply hf
  simp only [List.mem_map, not_exists, not_and]
  intro j _ hj
  have he := congrArg Fin.val hj
  change j.val + 20 = r.val at he
  unfold Kept at hr
  omega

private lemma Low_digit (j : Fin 10) : Low (digit j) := by
  unfold Low digit
  dsimp
  omega

private lemma sample_values {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (s : Bank) (hs : ∀ j, s.r (slot j) = reading d (route j).1 (routeVal hn i u (route j).2)) :
    (fun j => (rawX j).val n s.r) = d.x ∘ first hn ∧
    (fun j => (rawY j).val n s.r) = d.y ∘ u ∘ yDigit ∧
    (fun j => (rawZ j).val n s.r) = d.z ∘ u ∘ zDigit ∧
    (slotFormula 12).val n s.r = d.x i ∧ (slotFormula 13).val n s.r = d.y (u 8) ∧
    (slotFormula 14).val n s.r = d.z (u 9) := by
  refine ⟨?_, ?_, ?_, hs 12, hs 13, hs 14⟩ <;> funext j <;> fin_cases j <;>
    first | exact hs _

private lemma score_compute {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (i : Fin n) (u : Fin 10 → Fin n)
    (s : Bank) (hs : ∀ j, s.r (slot j) = reading d (route j).1 (routeVal hn i u (route j).2))
    (e f : Quad n) (he : e.toFun = u ∘ yDigit) (hf : f.toFun = u ∘ zDigit) :
    scoreF.val n s.r = score d hn e f i (u 8) (u 9) ∧
    aF.val n s.r = (planeFrom d hn e f).a ∧ bF.val n s.r = (planeFrom d hn e f).b ∧
    cF.val n s.r = (planeFrom d hn e f).c := by
  obtain ⟨hx, hy, hz, h₁, h₂, h₃⟩ := sample_values d hn i u s hs
  have hx' (j) := congrFun hx j
  have hy' (j) := congrFun hy j
  have hz' (j) := congrFun hz j
  have he' : (⇑e : Fin 4 → Fin n) = u ∘ yDigit := he
  have hf' : (⇑f : Fin 4 → Fin n) = u ∘ zDigit := hf
  simp only [scoreF, aF, bF, cF, residualF, deltaF, val_add, val_sub, val_mul, val_div,
    score, planeFrom, fit, vol, rowNumerator, delta, hx', hy', hz', h₁, h₂, h₃, he', hf', pow_two]
  trivial


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma recorded_values (n : ℕ) (s : Bank) :
    let t := s.setAll n recorded
    t.m = s.m ∧ (∀ r : Register, r.val < 11 → t.r r = s.r r) ∧
    t.r scoreReg = scoreF.val n s.r ∧ t.r aReg = aF.val n s.r ∧ t.r bReg = bF.val n s.r ∧
    t.r cReg = cF.val n s.r ∧ t.r yReg = s.r (digit 8) ∧ t.r zReg = s.r (digit 9) := by
  dsimp only [Bank.setAll, recorded, List.foldl_cons, List.foldl_nil]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hne (r : Register) (hr : 11 ≤ r.val) : j ≠ r := by
      intro h; rw [h] at hj; omega
    simp only [Bank.set_r, Function.update_of_ne (hne scoreReg (by decide)),
      Function.update_of_ne (hne aReg (by decide)),
      Function.update_of_ne (hne bReg (by decide)),
      Function.update_of_ne (hne cReg (by decide)),
      Function.update_of_ne (hne yReg (by decide)),
      Function.update_of_ne (hne zReg (by decide))]
  all_goals
    simp (disch := decide) only [Bank.set_r, Function.update_self, Function.update_of_ne,
      aF, bF, cF, deltaF, val_sub, val_mul, val_div,
      rawX, rawY, rawZ, slotFormula, digitFormula, val_reg]

private def outputs {n : ℕ} (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.r aReg = p.a ∧ b.r bReg = p.b ∧ b.r cReg = p.c ∧
  b.r yReg = (j.val : ℝ) ∧ b.r zReg = (k.val : ℝ)

private def saved {n : ℕ} (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.r scoreReg = S ∧ outputs p j k b

private def searchState {n : ℕ} (d : Coordinates ℝ n) (m : ℕ → ℝ) (i : Fin n)
    (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) : Prop :=
  b.m = m ∧ Input d b ∧ b.r rowReg = (i.val : ℝ) ∧
    (b.r scoreReg < 0 ∨ S < b.r scoreReg ∨ saved S p j k b)

private lemma low_ne (r : Register) (hr : Low r) (s : Register) (hs : s.val = 0 ∨ 11 ≤ s.val) : s ≠ r := by
  intro h
  rw [h] at hs
  unfold Low at hr
  omega

private lemma saved_set {n : ℕ} (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank)
    (r : Register) (v : ℝ) (hr : Low r) : saved S p j k (b.set r v) ↔ saved S p j k b := by
  have hn := low_ne r hr
  simp only [saved, outputs, Bank.set_r, Function.update_of_ne (hn scoreReg (by decide)),
    Function.update_of_ne (hn aReg (by decide)),
    Function.update_of_ne (hn bReg (by decide)),
    Function.update_of_ne (hn cReg (by decide)),
    Function.update_of_ne (hn yReg (by decide)),
    Function.update_of_ne (hn zReg (by decide))]

private lemma searchState_set {n : ℕ} (d : Coordinates ℝ n) (m : ℕ → ℝ) (i : Fin n)
    (S : ℝ) (p : Plane ℝ) (j k : Fin n) (b : Bank) (r : Register) (v : ℝ) (hr : Low r) :
    searchState d m i S p j k (b.set r v) ↔ searchState d m i S p j k b := by
  have hn := low_ne r hr
  simp only [searchState, Input, Bank.set_m, Bank.set_r,
    Function.update_of_ne (hn rowReg (by decide)), Function.update_of_ne (hn scoreReg (by decide)), saved_set _ _ _ _ _ _ _ hr]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem consider_step {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : Wins d hn q r) (m : ℕ → ℝ) (i : Fin n) (b : Bank) :
    let S := score d hn (chosen hn q) (chosen hn r) i (q i) (r i)
    let p := planeFrom d hn (chosen hn q) (chosen hn r)
    let P := searchState d m i S p (q i) (r i)
    let Q := saved S p (q i) (r i)
    let target := targetOn (digTarget hn q r i)
    P b → InRange n digits b →
      ∃ c, consider.Rel n b c ∧ P c ∧ (∀ j, Low j → c.r j = b.r j) ∧
        (Q b ∨ Agrees target digits b → Q c) := by
  classical
  dsimp only
  let E := chosen hn q
  let F := chosen hn r
  let S := score d hn E F i (q i) (r i)
  let p := planeFrom d hn E F
  let P := searchState d m i S p (q i) (r i)
  let Q := saved S p (q i) (r i)
  let goal := digTarget hn q r i
  change P b → InRange n digits b → ∃ c, consider.Rel n b c ∧ P c ∧
    (∀ j, Low j → c.r j = b.r j) ∧ (Q b ∨ Agrees (targetOn goal) digits b → Q c)
  intro hp hrange
  obtain ⟨u, hu⟩ : ∃ u : Fin 10 → Fin n, ∀ j, b.r (digit j) = ((u j).val : ℝ) := by
    have h (j : Fin 10) : ∃ k : Fin n, b.r (digit j) = (k.val : ℝ) := by
      obtain ⟨k, hk, h⟩ := hrange _ (digits_mem j)
      exact ⟨⟨k, hk⟩, h⟩
    exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩
  have matchDigits : Agrees (targetOn goal) digits b → u = goal := by
    intro h
    funext j
    apply Fin.ext
    apply Nat.cast_injective (R := ℝ)
    exact (hu j).symm.trans ((h _ (digits_mem j)).trans (by rw [targetOn_digit]))
  have goalY : goal ∘ yDigit = E := digTarget_y hn q r i
  have goalZ : goal ∘ zDigit = F := digTarget_z hn q r i
  by_cases hv : invalid.valid n b
  · refine ⟨b, select_yes hv (nop_sound _ _), hp, fun _ _ => rfl, ?_⟩
    rintro (h | hm)
    · exact h
    · have hinj : ¬invalid.valid n b := (invalid_iff n b u hu).mpr (by
        rw [matchDigits hm, goalY, goalZ]
        exact ⟨E.injective, F.injective⟩)
      exact (hinj hv).elim
  let e : Quad n := ⟨u ∘ yDigit, ((invalid_iff n b u hu).mp hv).1⟩
  let f : Quad n := ⟨u ∘ zDigit, ((invalid_iff n b u hu).mp hv).2⟩
  obtain ⟨s, hs, hmem, hframe, hvals⟩ := gather_sound d hn i u (List.finRange 15)
    (List.nodup_finRange _) b hp.2.1 hp.2.2.1 hu
  have same (j : Register) (hj : Kept j) : s.r j = b.r j := gather_kept b s hframe hj
  have hold : s.r scoreReg = b.r scoreReg := same _ (by unfold Kept; decide)
  have hq : Q s ↔ Q b := by
    simp only [Q, saved, outputs, hold, same aReg (by unfold Kept; decide),
      same bReg (by unfold Kept; decide),
      same cReg (by unfold Kept; decide),
      same yReg (by unfold Kept; decide),
      same zReg (by unfold Kept; decide)]
  obtain ⟨hsco, ha, hb, hc⟩ := score_compute d hn i u s (fun j => hvals j (by simp)) e f rfl rfl
  let V := score d hn e f i (u 8) (u 9)
  have hle : S ≤ V := by
    by_cases h : (e, f, u 8, u 9) = (E, F, q i, r i)
    · simpa [S, V] using congrArg (fun h : Quad n × Quad n × Fin n × Fin n =>
        score d hn h.1 h.2.1 i h.2.2.1 h.2.2.2) h.symm |>.le
    · exact (hw i e f _ _ h).le
  have heq : V = S → (e, f, u 8, u 9) = (E, F, q i, r i) := by
    intro h
    by_contra hh
    exact (hw i e f _ _ hh).ne h.symm
  have hmatch : Agrees (targetOn goal) digits b → V = S := by
    intro h
    have he : e = E := Function.Embedding.ext fun j => congrFun ((congrArg (· ∘ yDigit) (matchDigits h)).trans goalY) j
    have hf : f = F := Function.Embedding.ext fun j => congrFun ((congrArg (· ∘ zDigit) (matchDigits h)).trans goalZ) j
    rw [show V = score d hn e f i (u 8) (u 9) from rfl, he, hf, matchDigits h]
    rfl
  have hsco' : scoreF.val n s.r = V := hsco
  have hkeep (z : Register) (hz : Low z) : s.r z = b.r z := same _ (by unfold Low Kept at *; omega)
  have hrow : s.r rowReg = (i.val : ℝ) := (same _ (by unfold Kept; decide)).trans hp.2.2.1
  have hS : 0 ≤ S := by unfold S score; positivity
  let t := s.setAll n recorded
  obtain ⟨hmt, hft, htScore, htA, htB, htC, htY, htZ⟩ := recorded_values n s
  have hscore : t.r scoreReg = V := htScore.trans hsco'
  have htr : ∀ j : Register, j.val < 11 → t.r j = s.r j := hft
  have htQ (he : V = S) : Q t := by
    have heq' : e = E ∧ f = F ∧ u 8 = q i ∧ u 9 = r i := by
      simpa only [Prod.mk.injEq] using heq he
    obtain ⟨he₁, he₂, he₃, he₄⟩ := heq'
    refine ⟨hscore.trans he, ?_, ?_, ?_, ?_, ?_⟩
    · exact htA.trans (by simpa only [he₁, he₂] using ha)
    · exact htB.trans (by simpa only [he₁, he₂] using hb)
    · exact htC.trans (by simpa only [he₁, he₂] using hc)
    · exact htY.trans ((hkeep _ (Low_digit _)).trans (by rw [hu, he₃]))
    · exact htZ.trans ((hkeep _ (Low_digit _)).trans (by rw [hu, he₄]))
  have htAll (better : b.r scoreReg < 0 ∨ V < b.r scoreReg) :
      P t ∧ (∀ j, Low j → t.r j = b.r j) ∧ (Q b ∨ Agrees (targetOn goal) digits b → Q t) := by
    refine ⟨⟨hmt.trans (hmem.trans hp.1), ?_, (htr _ (by decide)).trans hrow, ?_⟩, ?_, ?_⟩
    · intro k j
      rw [hmt, hmem]
      exact hp.2.1 k j
    · by_cases he : V = S
      · exact Or.inr (Or.inr (htQ he))
      · exact Or.inr (Or.inl (hscore ▸ lt_of_le_of_ne hle (Ne.symm he)))
    · intro j hj
      exact (htr j (by unfold Low at hj; omega)).trans (hkeep j hj)
    · rintro (h | h)
      · rcases better with h' | h'
        · exact (not_lt_of_ge hS (h.1 ▸ h')).elim
        · exact (not_lt_of_ge hle (h.1 ▸ h')).elim
      · exact htQ (hmatch h)
  have heArm : arm.Rel n s t := setAll_sound n _ s
  by_cases hneg : b.r scoreReg < 0
  · have hi : improve.Rel n s t := select_yes (g := .lt (.reg scoreReg) 0)
        (by simpa [Guard.valid, hold] using hneg) heArm
    exact ⟨t, select_no hv (hs.seq hi), htAll (Or.inl hneg)⟩
  by_cases hlt : V < b.r scoreReg
  · have hi : improve.Rel n s t := select_no (g := .lt (.reg scoreReg) 0)
        (by simpa [Guard.valid, hold] using hneg) (select_yes (g := .lt scoreF (.reg scoreReg))
          (by simpa [Guard.valid, hold, hsco'] using hlt) heArm)
    exact ⟨t, select_no hv (hs.seq hi), htAll (Or.inr hlt)⟩
  have himp : improve.Rel n s s := select_no (g := .lt (.reg scoreReg) 0)
    (by simpa [Guard.valid, hold] using hneg) (select_no (g := .lt scoreF (.reg scoreReg))
      (by simpa [Guard.valid, hold, hsco'] using hlt) (nop_sound _ _))
  refine ⟨s, select_no hv (hs.seq himp), ⟨hmem.trans hp.1, ?_, hrow, ?_⟩, hkeep, ?_⟩
  · intro k j
    rw [hmem]
    exact hp.2.1 k j
  · change s.r scoreReg < 0 ∨ S < s.r scoreReg ∨ Q s
    rw [hold, hq]
    exact hp.2.2.2
  · rw [hq]
    rintro (h | h)
    · exact h
    · rcases hp.2.2.2 with hh | hh | hh
      · exact False.elim (hneg hh)
      · exact False.elim (hlt ((hmatch h).symm ▸ hh))
      · exact hh


private def searchRow : Routine := (assign scoreReg (0 - 1)).seq (nest consider digits)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem searchRow_sound {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : Wins d hn q r) (i : Fin n) (b : Bank)
    (hb : Input d b) (hi : b.r rowReg = (i.val : ℝ)) :
    ∃ c, searchRow.Rel n b c ∧ c.m = b.m ∧ c.r rowReg = (i.val : ℝ) ∧
      outputs (planeFrom d hn (chosen hn q) (chosen hn r)) (q i) (r i) c := by
  let S := score d hn (chosen hn q) (chosen hn r) i (q i) (r i)
  let p := planeFrom d hn (chosen hn q) (chosen hn r)
  let P := searchState d b.m i S p (q i) (r i)
  let Q := saved S p (q i) (r i)
  let u := b.set scoreReg (-1)
  have he : (assign scoreReg (0 - 1)).Rel n b u := by
    simpa [u] using assign_sound n b scoreReg (0 - 1)
  have hu : P u := by
    refine ⟨rfl, hb, ?_, Or.inl ?_⟩
    · simpa [u, Function.update_of_ne (by decide : rowReg ≠ scoreReg)] using hi
    · norm_num [u]
  have hD (j : Register) (hj : j ∈ digits) : ∃ k, digit k = j := by
    simpa [digits] using hj
  obtain ⟨v, hRel, hv, _, hQ⟩ := nest_sound n consider P Q (targetOn (digTarget hn q r i)) Low
    (searchState_set d b.m i S p _ _) (saved_set S p _ _) digits [] (by decide)
    (by intro j hj; obtain ⟨k, rfl⟩ := hD j (by simpa using hj); exact Low_digit k)
    (by intro j hj; obtain ⟨k, rfl⟩ := hD j hj; rw [targetOn_digit]; exact (digTarget hn q r i k).isLt)
    (by simpa using consider_step d hn q r hw b.m i) u hu (by simp [InRange])
  exact ⟨v, he.seq hRel, hv.1, hv.2.2.1, (hQ (Or.inr (by simp [Agrees]))).2⟩

private def outputCircuit (j : Fin 6) : Formula × Formula :=
  ![(fShift - lit 2, 1), (fShift - lit 3, .reg aReg), (fShift - lit 4, .reg bReg),
    (fShift - lit 5, .reg cReg), (fShift - lit 6 - .reg rowReg, .reg yReg),
    (fShift - lit 6 - .size - .reg rowReg, .reg zReg)] j

private def outAddr {n : ℕ} (i : Fin n) (j : Fin 6) : ℕ :=
  ![2 * n + 3, 2 * n + 2, 2 * n + 1, 2 * n, 2 * n - 1 - i.val, n - 1 - i.val] j

private def outVal {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin 6) : ℝ :=
  ![1, p.a, p.b, p.c, ((q i).val : ℝ), ((r i).val : ℝ)] j

private def writeOutput (l : List (Fin 6)) : Routine :=
  l.foldr (fun j c => (emitMem (outputCircuit j).1 (outputCircuit j).2).seq c) nop

private lemma out_bounded {n : ℕ} (i : Fin n) (j : Fin 6) : outAddr i j < shiftCount n := by
  fin_cases j <;> simp [outAddr, shiftCount] <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma out_indexes {n : ℕ} (i i' : Fin n) (j j' : Fin 6)
    (h : outAddr i j = outAddr i' j') : j = j' ∧ (j.val < 4 ∨ i = i') := by
  have hi := i.isLt
  have hi' := i'.isLt
  fin_cases j <;> fin_cases j' <;> simp [outAddr, Fin.ext_iff] at * <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma eval_out {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n) (b : Bank)
    (hi : b.r rowReg = (i.val : ℝ)) (hb : outputs p (q i) (r i) b) (j : Fin 6) :
    (outputCircuit j).1.val n b.r = (outAddr i j : ℝ) ∧ (outputCircuit j).2.val n b.r = outVal p q r i j := by
  obtain ⟨ha, hb, hc, hy, hz⟩ := hb
  have hn := i.isLt
  have hx : 1 + i.val ≤ 2 * n := by omega
  have hy' : i.val ≤ 2 * n - 1 := by omega
  have hz' : i.val ≤ n - 1 := by omega
  have h₁ : 1 ≤ n := by omega
  have h₂ : 1 ≤ 2 * n := by omega
  fin_cases j <;> simp [outputCircuit, fShift, outAddr, outVal, hi, ha, hb, hc, hy, hz,
    Nat.cast_add, Nat.cast_mul, Nat.cast_sub, hy', hz', h₁, h₂] <;> ring

private lemma writeOutput_sound {n : ℕ} (p : Plane ℝ) (q r : Equiv.Perm (Fin n)) (i : Fin n)
    (l : List (Fin 6)) (lN : l.Nodup) (b : Bank)
    (hi : b.r rowReg = (i.val : ℝ)) (hb : outputs p (q i) (r i) b) :
    ∃ c, (writeOutput l).Rel n b c ∧ c.r = b.r ∧
      (∀ a, a ∉ l.map (outAddr i) → c.m a = b.m a) ∧
      (∀ j ∈ l, c.m (outAddr i j) = outVal p q r i j) := by
  induction l generalizing b with
  | nil => exact ⟨b, nop_sound _ _, rfl, by simp, by simp⟩
  | cons j l ih =>
    let x := outAddr i j
    let v := outVal p q r i j
    let s := b.put x v
    obtain ⟨ha, hv⟩ := eval_out p q r i b hi hb j
    have bound : x ≤ limit n := by have hh := out_bounded i j; unfold shiftCount at hh; unfold limit; omega
    have hRel : (emitMem (outputCircuit j).1 (outputCircuit j).2).Rel n b s := by
      simpa only [s, v, hv] using emitMem_sound n b (outputCircuit j).1 (outputCircuit j).2 x ha bound
    obtain ⟨t, hRel', ht, h₁, h₂⟩ := ih (List.nodup_cons.mp lN).2 s hi hb
    refine ⟨t, hRel.seq hRel', ht, ?_, ?_⟩
    · intro a h
      have h' : a ≠ x ∧ a ∉ l.map (outAddr i) := by simpa only [List.map_cons, List.mem_cons, not_or] using h
      exact (h₁ a h'.2).trans (Function.update_of_ne h'.1 _ _)
    · intro k hk
      apply List.mem_cons.mp at hk
      rcases hk with rfl | hk
      · rw [h₁]
        · simp [s, x, v]
        · simp only [List.mem_map, not_exists, not_and]
          intro h hmem heq
          exact (List.nodup_cons.mp lN).1 ((out_indexes i i h k heq).1 ▸ hmem)
      · exact h₂ k hk

private def rows : Routine := iter rowReg (searchRow.seq (writeOutput (List.finRange 6)))

private def RecordedRows {n : ℕ} (d : Coordinates ℝ n) (p : Plane ℝ) (q r : Equiv.Perm (Fin n))
    (k : ℕ) (b : Bank) : Prop :=
  Input d b ∧ ∀ (i : Fin n), i.val < k → ∀ j, b.m (outAddr i j) = outVal p q r i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rows_sound {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n) (q r : Equiv.Perm (Fin n))
    (hw : Wins d hn q r) (b : Bank) (hb : Input d b) :
    ∃ c, rows.Rel n b c ∧
      RecordedRows d (planeFrom d hn (chosen hn q) (chosen hn r)) q r n c := by
  let p := planeFrom d hn (chosen hn q) (chosen hn r)
  suffices ∃ c, RecordedRows d p q r n c ∧ rows.Rel n b c by
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, h, hc⟩
  apply iter_sound (Inv := RecordedRows d p q r)
  · exact ⟨hb, by intro i hi; omega⟩
  intro j hj s hs hr
  let i : Fin n := ⟨j, hj⟩
  obtain ⟨t, ht, hm, hi, ho⟩ := searchRow_sound d hn q r hw i s hs.1 hr
  obtain ⟨u, hRel, hu, hkeep, hOut⟩ := writeOutput_sound p q r i (List.finRange 6)
    (List.nodup_finRange _) t hi ho
  refine ⟨u, ht.seq hRel, by rw [hu]; exact hi, ?_, ?_⟩
  · intro l k
    change u.m (inAddr l k) = reading d l k
    rw [hkeep, hm]
    · exact hs.1 l k
    · simp only [List.mem_map, not_exists, not_and]
      intro a _ h
      have h' := out_bounded i a
      unfold inAddr at h
      omega
  · intro k hk l
    change u.m (outAddr k l) = outVal p q r k l
    by_cases h : outAddr k l ∈ (List.finRange 6).map (outAddr i)
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      rw [← he, hOut _ ha]
      obtain ⟨rfl, hl | hik⟩ := out_indexes i k a l he
      · fin_cases a <;> simp [outVal] at *
      · rw [hik]
    · have hki : k ≠ i := by
        intro h'
        apply h
        rw [h']
        exact List.mem_map.mpr ⟨l, by simp, rfl⟩
      have hk' : k.val < j := by
        have he : k.val ≠ j := fun h => hki (Fin.ext h)
        omega
      rw [hkeep _ h, hm, hs.2 k hk' l]

private def reconstruction : Code := .seq setup rows.code
private def budget (n : ℕ) : ℕ := setupCost n + rows.gas n + 1

private theorem budget_ok : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n ≥ N, k * budget n < n.factorial ^ 2 := by
  intro k _
  obtain ⟨c, d, h⟩ := gas_add (gas_add setupPoly rows.poly) (gas_const 1)
  have hpow (n : ℕ) : n + 1 ≤ 2 ^ n := by
    simpa using Nat.choose_succ_le_two_pow n 1
  have hfac := Nat.eventually_mul_pow_lt_factorial_sub (k * c) (2 ^ d) 0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfac
  refine ⟨N, fun n hn => ?_⟩
  calc
    k * budget n ≤ k * (c * (n + 1)^d) := Nat.mul_le_mul_left _ (h n)
    _ ≤ (k * c) * (2 ^ d)^n := by
      rw [Nat.mul_assoc, ← pow_mul, Nat.mul_comm d n, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hpow n) _))
    _ < n.factorial := by simpa using hN n hn
    _ ≤ n.factorial ^ 2 := Nat.le_self_pow (by decide) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem directly_recovers {n : ℕ} (d : Coordinates ℝ n) (hn : 4 ≤ n)
    (q r : Equiv.Perm (Fin n)) (hw : Wins d hn q r) :
    Recovers reconstruction.program (budget n) d (planeFrom d hn (chosen hn q) (chosen hn r)) q r := by
  obtain ⟨s, b, hm, hs, hex⟩ := setup_sound d
  obtain ⟨c, hRel, hc⟩ := rows_sound d hn q r hw b (input_start d b hm)
  obtain ⟨t, k, ht, hk, hex'⟩ := hRel _ _ hs
  have hrun := (Exec.seq hex hex').program (budget := budget n) (by unfold budget; omega)
  have hread (i : Fin n) (j : Fin 6) : t.t (pos (anchor n) (outAddr i j)) =
      outVal (planeFrom d hn (chosen hn q) (chosen hn r)) q r i j :=
    (ht.mem _).trans (hc.2 i i.isLt j)
  have hpos (i : Fin n) (j : Fin 6) : pos (anchor n) (outAddr i j) =
      ![-1, -2, -3, -4, -5 - (i.val : ℤ), -5 - (n : ℤ) - (i.val : ℤ)] j := by
    have hi := i.isLt
    fin_cases j <;> simp [pos, anchor, shiftCount, outAddr] <;> omega
  have i₀ : Fin n := ⟨0, by omega⟩
  refine ⟨t.t, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hpos, outVal] using hread i₀ 0
  · simpa [hpos, outVal] using hread i₀ 1
  · simpa [hpos, outVal] using hread i₀ 2
  · simpa [hpos, outVal] using hread i₀ 3
  · intro i
    exact ⟨by simpa [hpos, outVal] using hread i 4, by simpa [hpos, outVal] using hread i 5⟩

end
end OMA.Mo332061

open OMA.S_mo_332061 in
open OMA.Mo332061 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332061.main := by
  refine ⟨reconstruction.program, budget, budget_ok, ?_⟩
  intro n hn
  obtain ⟨E, hE, hgood⟩ := exists_good n
  refine ⟨E, hE, ?_⟩
  intro p hp ox oy oz
  have h := hgood p hp
  obtain ⟨hden, hplane, hwin⟩ := clean_wins hn h ox oy oz
  dsimp only
  refine ⟨hplane ▸ directly_recovers _ hn _ _ hwin, ?_, uniqueness hn h ox oy oz⟩
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := nearby_wins hn (cleanData p ox oy oz) (ox.symm.trans oy) (ox.symm.trans oz)
    hden hwin ε hε
  refine ⟨δ, hδ, ?_⟩
  intro observed hobs
  obtain ⟨hw, hclose⟩ := he observed hobs
  exact ⟨_, directly_recovers _ hn _ _ hw, hplane ▸ hclose⟩
