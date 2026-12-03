import OMAReductions.R_wp_big_line_big_clique_conjecture_R1

/-!
# Proof of `wp-big-line-big-clique-conjecture.R1.H1`

We formalize the Empty Pentagon theorem with bounded collinearities of Abel, Ballinger, Bose,
Collette, Dujmović, Hurtado, Kominers, Langerman, Pór, and Wood (*Graphs and Combinatorics* 2011,
`arXiv:0904.0262`), establishing the Big-Line-Big-Clique conjecture for `k ≤ 5` and all `ℓ ≥ 4`.
-/

namespace BigLineBigCliqueH1

open OMA.S_wp_big_line_big_clique_conjecture
open OMA.R_wp_big_line_big_clique_conjecture_R1

abbrev P := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Planar Orientation, Cramer/Plücker Identities, Collinearity & Extreme Points -/

/-- Signed area determinant of `(p, q, r)`. Positive iff `(p, q, r)` is a strict left (CCW) turn. -/
def side (p q r : P) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- No three points of `A` are collinear. -/
def GeneralPosition (A : Finset P) : Prop :=
  ∀ T ⊆ A, T.card = 3 → ¬ Collinear ℝ (T : Set P)

lemma side_self_left (p r : P) : side p p r = 0 := by unfold side; ring
lemma side_self_mid (p q : P) : side p q p = 0 := by unfold side; ring
lemma side_self_right (p q : P) : side p q q = 0 := by unfold side; ring
lemma side_swap12 (a b c : P) : side b a c = -side a b c := by unfold side; ring
lemma side_swap23 (a b c : P) : side a c b = -side a b c := by unfold side; ring
lemma side_swap13 (a b c : P) : side c b a = -side a b c := by unfold side; ring
lemma side_rot (a b c : P) : side b c a = side a b c := by unfold side; ring
lemma side_rot2 (a b c : P) : side c a b = side a b c := by unfold side; ring

lemma side_affine3 {p q x y : P} {a b : ℝ} (hab : a + b = 1) :
    side p q (a • x + b • y) = a * side p q x + b * side p q y := by
  have hb : b = 1 - a := by linarith
  subst hb
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma side_affine2 {p x y r : P} {a b : ℝ} (hab : a + b = 1) :
    side p (a • x + b • y) r = a * side p x r + b * side p y r := by
  rw [side_swap23, side_affine3 hab, side_swap23 p x r, side_swap23 p y r]
  ring

lemma side_affine1 {x y q r : P} {a b : ℝ} (hab : a + b = 1) :
    side (a • x + b • y) q r = a * side x q r + b * side y q r := by
  have hb : b = 1 - a := by linarith
  subst hb
  unfold side
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma sum_smul_apply {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → P) (k : Fin 2) :
    (∑ i ∈ S, w i • f i) k = ∑ i ∈ S, w i * f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

lemma side_sum_smul3 {ι : Type*} {S : Finset ι} {w : ι → ℝ} (hw : ∑ i ∈ S, w i = 1)
    (f : ι → P) (p q : P) :
    side p q (∑ i ∈ S, w i • f i) = ∑ i ∈ S, w i * side p q (f i) := by
  unfold side
  rw [sum_smul_apply, sum_smul_apply]
  have h1 : (∑ i ∈ S, w i * f i 1) - p 1 = ∑ i ∈ S, w i * (f i 1 - p 1) := by
    calc (∑ i ∈ S, w i * f i 1) - p 1
        = (∑ i ∈ S, w i * f i 1) - (∑ i ∈ S, w i) * p 1 := by rw [hw, one_mul]
      _ = (∑ i ∈ S, w i * f i 1) - ∑ i ∈ S, w i * p 1 := by rw [Finset.sum_mul]
      _ = ∑ i ∈ S, w i * (f i 1 - p 1) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have h0 : (∑ i ∈ S, w i * f i 0) - p 0 = ∑ i ∈ S, w i * (f i 0 - p 0) := by
    calc (∑ i ∈ S, w i * f i 0) - p 0
        = (∑ i ∈ S, w i * f i 0) - (∑ i ∈ S, w i) * p 0 := by rw [hw, one_mul]
      _ = (∑ i ∈ S, w i * f i 0) - ∑ i ∈ S, w i * p 0 := by rw [Finset.sum_mul]
      _ = ∑ i ∈ S, w i * (f i 0 - p 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [h1, h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma cramer_sum (q a b c : P) :
    side q b c + side a q c + side a b q = side a b c := by
  unfold side; ring

lemma cramer_coord0 (q a b c : P) :
    side q b c * a 0 + side a q c * b 0 + side a b q * c 0 = side a b c * q 0 := by
  unfold side; ring

lemma cramer_coord1 (q a b c : P) :
    side q b c * a 1 + side a q c * b 1 + side a b q * c 1 = side a b c * q 1 := by
  unfold side; ring

lemma plucker_vertex (o a b c d : P) :
    side o a b * side o c d + side o b c * side o a d + side o c a * side o b d = 0 := by
  unfold side; ring

lemma bary_det_z (x y z p q : P) :
    side x y z * side p q z = side y z p * side z x q - side z x p * side y z q := by
  unfold side; ring

lemma bary_det_x (x y z p q : P) :
    side x y z * side p q x = side z x p * side x y q - side x y p * side z x q := by
  unfold side; ring

lemma bary_det_y (x y z p q : P) :
    side x y z * side p q y = side x y p * side y z q - side y z p * side x y q := by
  unfold side; ring

lemma collinear_setOf_side_eq_zero {a b : P} (hab : a ≠ b) :
    Collinear ℝ {x : P | side a b x = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  change side a b x = 0 at hx
  unfold side at hx
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro h1
      apply hab
      ext i
      fin_cases i <;> simp <;> linarith
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp [vadd_eq_add]; field_simp; linarith
    · simp [vadd_eq_add]; field_simp; ring
  · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp [vadd_eq_add]; field_simp; ring
    · simp [vadd_eq_add]; field_simp; linarith

lemma collinear_of_side_eq_zero {a b c : P} (hab : a ≠ b) (h : side a b c = 0) :
    Collinear ℝ ({a, b, c} : Set P) := by
  refine (collinear_setOf_side_eq_zero hab).subset ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change side a b x = 0
  rcases hx with rfl | rfl | rfl
  · exact side_self_mid x b
  · exact side_self_right a x
  · exact h

lemma side_eq_zero_of_collinear {a b c : P} (h : Collinear ℝ ({a, b, c} : Set P)) :
    side a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v₀, hv⟩ := h
  obtain ⟨ra, hra⟩ := hv a (by simp)
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  unfold side
  simp [hra, hrb, hrc, vadd_eq_add]
  ring

lemma side_ne_zero_of_genPos {A : Finset P} (hA : GeneralPosition A)
    {a b c : P} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : side a b c ≠ 0 := by
  classical
  intro h0
  have hsub : ({a, b, c} : Finset P) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset P).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  exact hA {a, b, c} hsub hcard (by simpa using collinear_of_side_eq_zero hab h0)

lemma genPos_of_forall_side_ne_zero {B : Finset P}
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c → side a b c ≠ 0) :
    GeneralPosition B := by
  classical
  intro T hTB hT3 hcol
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT3
  apply h a (hTB (by simp)) b (hTB (by simp)) c (hTB (by simp)) hab hac hbc
  exact side_eq_zero_of_collinear (by simpa using hcol)

lemma mem_finset_convexHull_iff {S : Finset P} {x : P} :
    x ∈ convexHull ℝ ((S : Finset P) : Set P) ↔
      ∃ w : P → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ ∑ y ∈ S, w y • y = x := by
  rw [Finset.convexHull_eq]
  change (∃ w : P → ℝ, (∀ y ∈ S, 0 ≤ w y) ∧ ∑ y ∈ S, w y = 1 ∧ S.centerMass w id = x) ↔ _
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨w, h1, h2, by simpa [Finset.centerMass, h2] using h3⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨w, h1, h2, by simpa [Finset.centerMass, h2] using h3⟩

lemma mem_convexHull_three_of_bary {q a b c : P}
    (hpos : 0 < side a b c)
    (ha : 0 ≤ side q b c) (hb : 0 ≤ side a q c) (hc : 0 ≤ side a b q) :
    q ∈ convexHull ℝ ({a, b, c} : Set P) := by
  classical
  have hset : ({a, b, c} : Set P) = ↑({a, b, c} : Finset P) := by simp
  have hab : a ≠ b := by rintro rfl; rw [side_self_left] at hpos; linarith
  have hac : a ≠ c := by rintro rfl; rw [side_self_mid] at hpos; linarith
  have hbc : b ≠ c := by rintro rfl; rw [side_self_right] at hpos; linarith
  rw [hset, mem_finset_convexHull_iff]
  let w : P → ℝ := fun y =>
    if y = a then side q b c / side a b c
    else if y = b then side a q c / side a b c
    else side a b q / side a b c
  have hwa : w a = side q b c / side a b c := by simp [w]
  have hwb : w b = side a q c / side a b c := by simp [w, hab.symm]
  have hwc : w c = side a b q / side a b c := by simp [w, hac.symm, hbc.symm]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [hwa]; exact div_nonneg ha hpos.le
    · rw [hwb]; exact div_nonneg hb hpos.le
    · rw [hwc]; exact div_nonneg hc hpos.le
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hwa, hwb, hwc]
    have hcs := cramer_sum q a b c
    field_simp
    linarith
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hwa, hwb, hwc]
    ext i
    fin_cases i
    · simp; have hc0 := cramer_coord0 q a b c; field_simp; linarith
    · simp; have hc1 := cramer_coord1 q a b c; field_simp; linarith

lemma open_triangle_bary {q a b c : P}
    (hpos : 0 < side a b c)
    (ha : 0 < side q b c) (hb : 0 < side a q c) (hc : 0 < side a b q) :
    ∃ wa wb wc : ℝ, 0 < wa ∧ 0 < wb ∧ 0 < wc ∧ wa + wb + wc = 1 ∧
      wa • a + wb • b + wc • c = q ∧
      wa = side q b c / side a b c ∧
      wb = side a q c / side a b c ∧
      wc = side a b q / side a b c := by
  refine ⟨side q b c / side a b c, side a q c / side a b c, side a b q / side a b c,
    div_pos ha hpos, div_pos hb hpos, div_pos hc hpos, ?_, ?_, rfl, rfl, rfl⟩
  · have hcs := cramer_sum q a b c; field_simp; linarith
  · ext i
    fin_cases i
    · simp; have hc0 := cramer_coord0 q a b c; field_simp; linarith
    · simp; have hc1 := cramer_coord1 q a b c; field_simp; linarith

lemma extreme_of_mem_min_hull {A E : Finset P} (hEA : E ⊆ A)
    (hEhull : (A : Set P) ⊆ convexHull ℝ ((E : Finset P) : Set P))
    (hEmin : ∀ E' ⊆ A, (A : Set P) ⊆ convexHull ℝ ((E' : Finset P) : Set P) → E.card ≤ E'.card)
    {v : P} (hv : v ∈ E) :
    v ∉ convexHull ℝ ((A.erase v : Finset P) : Set P) := by
  classical
  intro hv_hull
  rw [mem_finset_convexHull_iff] at hv_hull
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := hv_hull
  have hex : ∀ a ∈ A.erase v, ∃ c : P → ℝ,
      (∀ e ∈ E, 0 ≤ c e) ∧ ∑ e ∈ E, c e = 1 ∧ ∑ e ∈ E, c e • e = a := by
    intro a ha
    have haA : (a : P) ∈ (A : Set P) := Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha)
    exact mem_finset_convexHull_iff.mp (hEhull haA)
  let c : P → P → ℝ := fun a =>
    if ha : a ∈ A.erase v then Classical.choose (hex a ha) else fun _ => 0
  have hc_nonneg : ∀ a ∈ A.erase v, ∀ e ∈ E, 0 ≤ c a e := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).1
  have hc_sum : ∀ a ∈ A.erase v, ∑ e ∈ E, c a e = 1 := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).2.1
  have hc_eq : ∀ a ∈ A.erase v, ∑ e ∈ E, c a e • e = a := by
    intro a ha; simp only [c, dif_pos ha]; exact (Classical.choose_spec (hex a ha)).2.2
  have hc_lt_one : ∀ a ∈ A.erase v, c a v < 1 := by
    intro a ha
    have hne : a ≠ v := Finset.ne_of_mem_erase ha
    by_contra hge
    have hge' : 1 ≤ c a v := le_of_not_gt hge
    have hsplit : c a v + ∑ e ∈ E.erase v, c a e = 1 := by
      rw [Finset.add_sum_erase E (fun e => c a e) hv, hc_sum a ha]
    have hrest_nonneg : 0 ≤ ∑ e ∈ E.erase v, c a e :=
      Finset.sum_nonneg fun e he => hc_nonneg a ha e (Finset.mem_of_mem_erase he)
    have hrest_zero : ∑ e ∈ E.erase v, c a e = 0 := by linarith
    have hc_one : c a v = 1 := by linarith
    have hall_zero : ∀ e ∈ E.erase v, c a e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e he =>
        hc_nonneg a ha e (Finset.mem_of_mem_erase he)).mp hrest_zero
    have ha_eq_v : a = v := by
      rw [← hc_eq a ha, ← Finset.add_sum_erase E (fun e => c a e • e) hv, hc_one, one_smul]
      have h0 : ∑ e ∈ E.erase v, c a e • e = 0 :=
        Finset.sum_eq_zero fun e he => by rw [hall_zero e he, zero_smul]
      rw [h0, add_zero]
    exact hne ha_eq_v
  let W : ℝ := ∑ a ∈ A.erase v, w a * c a v
  have h1W_pos : 0 < 1 - W := by
    have h1W_eq : 1 - W = ∑ a ∈ A.erase v, w a * (1 - c a v) := by
      simp only [W, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
    rw [h1W_eq]
    obtain ⟨a₀, ha₀, hwa₀⟩ : ∃ a₀ ∈ A.erase v, 0 < w a₀ := by
      by_contra hall
      have h0 : ∑ a ∈ A.erase v, w a = 0 :=
        Finset.sum_eq_zero fun a ha =>
          le_antisymm (le_of_not_gt fun hpos => hall ⟨a, ha, hpos⟩) (hw_nonneg a ha)
      linarith
    have hpos₀ : 0 < w a₀ * (1 - c a₀ v) := mul_pos hwa₀ (sub_pos.mpr (hc_lt_one a₀ ha₀))
    have hle₀ : w a₀ * (1 - c a₀ v) ≤ ∑ a ∈ A.erase v, w a * (1 - c a v) :=
      Finset.single_le_sum (f := fun a => w a * (1 - c a v))
        (fun a ha => mul_nonneg (hw_nonneg a ha) (sub_nonneg.mpr (hc_lt_one a ha).le)) ha₀
    exact lt_of_lt_of_le hpos₀ hle₀
  have hv_expand : v = ∑ e ∈ E, (∑ a ∈ A.erase v, w a * c a e) • e := by
    calc v = ∑ a ∈ A.erase v, w a • a := hw_eq.symm
      _ = ∑ a ∈ A.erase v, w a • (∑ e ∈ E, c a e • e) :=
          Finset.sum_congr rfl fun a ha => by rw [hc_eq a ha]
      _ = ∑ a ∈ A.erase v, ∑ e ∈ E, (w a * c a e) • e :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun e _ => (mul_smul _ _ _).symm
      _ = ∑ e ∈ E, ∑ a ∈ A.erase v, (w a * c a e) • e := Finset.sum_comm
      _ = ∑ e ∈ E, (∑ a ∈ A.erase v, w a * c a e) • e :=
          Finset.sum_congr rfl fun e _ => (Finset.sum_smul).symm
  have hv_in_erase : v ∈ convexHull ℝ ((E.erase v : Finset P) : Set P) := by
    rw [mem_finset_convexHull_iff]
    refine ⟨fun e => (∑ a ∈ A.erase v, w a * c a e) / (1 - W), ?_, ?_, ?_⟩
    · intro e he
      exact div_nonneg (Finset.sum_nonneg fun a ha =>
        mul_nonneg (hw_nonneg a ha) (hc_nonneg a ha e (Finset.mem_of_mem_erase he))) h1W_pos.le
    · have htot : ∑ e ∈ E, ∑ a ∈ A.erase v, w a * c a e = 1 := by
        rw [Finset.sum_comm]
        calc ∑ a ∈ A.erase v, ∑ e ∈ E, w a * c a e
            = ∑ a ∈ A.erase v, w a * (∑ e ∈ E, c a e) :=
              Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ a ∈ A.erase v, w a * 1 :=
              Finset.sum_congr rfl fun a ha => by rw [hc_sum a ha]
          _ = 1 := by simp [hw_sum]
      have herase_sum : ∑ e ∈ E.erase v, ∑ a ∈ A.erase v, w a * c a e = 1 - W := by
        have hsp := Finset.add_sum_erase E (fun e => ∑ a ∈ A.erase v, w a * c a e) hv
        linarith
      rw [← Finset.sum_div, herase_sum, div_self (ne_of_gt h1W_pos)]
    · have hsp := Finset.add_sum_erase E (fun e => (∑ a ∈ A.erase v, w a * c a e) • e) hv
      rw [← hv_expand] at hsp
      have hsub_smul : (1 - W) • v = ∑ e ∈ E.erase v, (∑ a ∈ A.erase v, w a * c a e) • e := by
        rw [sub_smul, one_smul]
        exact (eq_sub_of_add_eq' hsp).symm
      calc ∑ e ∈ E.erase v, ((∑ a ∈ A.erase v, w a * c a e) / (1 - W)) • e
          = ∑ e ∈ E.erase v, (1 - W)⁻¹ • ((∑ a ∈ A.erase v, w a * c a e) • e) :=
            Finset.sum_congr rfl fun e _ => by rw [div_eq_inv_mul, mul_smul]
        _ = (1 - W)⁻¹ • ∑ e ∈ E.erase v, (∑ a ∈ A.erase v, w a * c a e) • e :=
            (Finset.smul_sum).symm
        _ = (1 - W)⁻¹ • ((1 - W) • v) := by rw [hsub_smul]
        _ = v := inv_smul_smul₀ (ne_of_gt h1W_pos) v
  have hE_sub : (E : Set P) ⊆ convexHull ℝ ((E.erase v : Finset P) : Set P) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_in_erase
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩))
  have hA_sub : (A : Set P) ⊆ convexHull ℝ ((E.erase v : Finset P) : Set P) :=
    hEhull.trans (convexHull_min hE_sub (convex_convexHull ℝ _))
  have hle := hEmin (E.erase v) ((Finset.erase_subset v E).trans hEA) hA_sub
  have hcard := Finset.card_erase_of_mem hv
  have hpos : 1 ≤ E.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

def linForm (a b : ℝ) (w : P) : ℝ := a * w 0 + b * w 1
def orthForm (a b : ℝ) (w : P) : ℝ := b * w 0 - a * w 1

noncomputable def raySlope (a b : ℝ) (v x : P) : ℝ :=
  orthForm a b (x - v) / (-linForm a b (x - v))

lemma isCompact_finset_convexHull (S : Finset P) :
    IsCompact (convexHull ℝ ((S : Finset P) : Set P)) := by
  let box : Set (S → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  let simpSet : Set (S → ℝ) := {w | (∀ y : S, 0 ≤ w y) ∧ ∑ y : S, w y = 1}
  have hclosed_simp : IsClosed simpSet := by
    have h1 : IsClosed {w : S → ℝ | ∀ y : S, 0 ≤ w y} := by
      have heq : {w : S → ℝ | ∀ y : S, 0 ≤ w y} = ⋂ y : S, {w : S → ℝ | 0 ≤ w y} := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h2 : IsClosed {w : S → ℝ | ∑ y : S, w y = 1} :=
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
    exact h1.inter h2
  have hsub_box : simpSet ⊆ box := by
    intro w hw y _
    refine ⟨hw.1 y, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun z _ => hw.1 z) (Finset.mem_univ y)
  have hcomp_simp : IsCompact simpSet := hbox.of_isClosed_subset hclosed_simp hsub_box
  let g : (S → ℝ) → P := fun w => ∑ y : S, w y • (y : P)
  have hg : Continuous g :=
    continuous_finsetSum _ fun y _ => (continuous_apply y).smul continuous_const
  have himg : g '' simpSet = convexHull ℝ ((S : Finset P) : Set P) := by
    classical
    ext x
    rw [Set.mem_image, mem_finset_convexHull_iff]
    constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      refine ⟨fun z => if hz : z ∈ S then w ⟨z, hz⟩ else 0, ?_, ?_, ?_⟩
      · intro z hz; simp [hz, hw0 ⟨z, hz⟩]
      · rw [← hw1, ← Finset.sum_attach S, Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun y _ => by simp [y.2]
      · simp only [g]
        rw [← Finset.sum_attach S, Finset.attach_eq_univ]
        exact Finset.sum_congr rfl fun y _ => by simp [y.2]
    · rintro ⟨w, hw0, hw1, rfl⟩
      refine ⟨fun y => w y.1, ⟨fun y => hw0 y.1 y.2, ?_⟩, ?_⟩
      · rw [← hw1, ← Finset.sum_attach S, Finset.attach_eq_univ]
      · simp only [g]; rw [← Finset.sum_attach S, Finset.attach_eq_univ]
  rw [← himg]
  exact hcomp_simp.image hg

lemma exists_sep_linForm {S : Finset P} {v : P}
    (hv : v ∉ convexHull ℝ ((S : Finset P) : Set P)) :
    ∃ a b : ℝ, ∀ x ∈ S, linForm a b (x - v) < 0 := by
  have hclosed : IsClosed (convexHull ℝ ((S : Finset P) : Set P)) :=
    (isCompact_finset_convexHull S).isClosed
  have hconv : Convex ℝ (convexHull ℝ ((S : Finset P) : Set P)) := convex_convexHull ℝ _
  obtain ⟨φ, u, hu, hv'⟩ := geometric_hahn_banach_point_closed hconv hclosed hv
  let e0 : P := EuclideanSpace.single 0 1
  let e1 : P := EuclideanSpace.single 1 1
  refine ⟨-φ e0, -φ e1, fun x hx => ?_⟩
  have hx_lt : φ v < φ x := lt_trans hu (hv' x (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)))
  have hdecomp : x - v = (x 0 - v 0) • e0 + (x 1 - v 1) • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hφ : φ (x - v) = (x 0 - v 0) * φ e0 + (x 1 - v 1) * φ e1 := by
    conv_lhs => rw [hdecomp]
    simp [map_add, map_smul, smul_eq_mul]
  have hsub : φ (x - v) = φ x - φ v := map_sub φ x v
  unfold linForm
  simp only [PiLp.sub_apply]
  linarith

lemma sq_add_sq_pos_of_linForm_neg {a b : ℝ} {w : P} (h : linForm a b w < 0) :
    0 < a ^ 2 + b ^ 2 := by
  by_contra hle
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  unfold linForm at h
  simp [ha, hb] at h

lemma side_mul_sq_eq_slope_det (a b : ℝ) (v x y : P) :
    (a ^ 2 + b ^ 2) * side v x y =
      (-linForm a b (x - v)) * orthForm a b (y - v) -
        (-linForm a b (y - v)) * orthForm a b (x - v) := by
  unfold linForm orthForm side
  simp only [PiLp.sub_apply]
  ring

lemma side_pos_iff_raySlope_lt {a b : ℝ} {v x y : P}
    (hx : linForm a b (x - v) < 0) (hy : linForm a b (y - v) < 0) :
    0 < side v x y ↔ raySlope a b v x < raySlope a b v y := by
  have hab : 0 < a ^ 2 + b ^ 2 := sq_add_sq_pos_of_linForm_neg hx
  have hfx : 0 < -linForm a b (x - v) := by linarith
  have hfy : 0 < -linForm a b (y - v) := by linarith
  unfold raySlope
  rw [div_lt_div_iff₀ hfx hfy]
  have hid := side_mul_sq_eq_slope_det a b v x y
  constructor <;> intro h
  · have hpos : 0 < (a ^ 2 + b ^ 2) * side v x y := mul_pos hab h
    linarith
  · nlinarith

lemma raySlope_injOn {S : Finset P} (hS : GeneralPosition S) {v : P} (hv : v ∈ S)
    {a b : ℝ} (hsep : ∀ x ∈ S.erase v, linForm a b (x - v) < 0) :
    ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, raySlope a b v x = raySlope a b v y → x = y := by
  classical
  intro x hx y hy heq
  by_contra hxy
  have hxv : x ≠ v := Finset.ne_of_mem_erase hx
  have hyv : y ≠ v := Finset.ne_of_mem_erase hy
  have hne := side_ne_zero_of_genPos hS hv
    (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxv.symm hyv.symm hxy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < side v y x := by rw [side_swap23]; linarith
    have := (side_pos_iff_raySlope_lt (hsep y hy) (hsep x hx)).mp hpos
    linarith
  · have := (side_pos_iff_raySlope_lt (hsep x hx) (hsep y hy)).mp hgt
    linarith

open Classical in
noncomputable def finsetRank (T : Finset P) (f : P → ℝ) (x : P) : ℕ :=
  (T.filter (fun y => f y < f x)).card

lemma finsetRank_lt_card {T : Finset P} {f : P → ℝ} {x : P} (hx : x ∈ T) :
    finsetRank T f x < T.card := by
  classical
  unfold finsetRank
  have hsub : T.filter (fun y => f y < f x) ⊆ T.erase x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_erase] at hy ⊢
    exact ⟨fun h => by subst h; exact lt_irrefl _ hy.2, hy.1⟩
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  omega

lemma finsetRank_strictMono {T : Finset P} {f : P → ℝ}
    {x y : P} (hx : x ∈ T) (hxy : f x < f y) :
    finsetRank T f x < finsetRank T f y := by
  classical
  unfold finsetRank
  have hx_not : x ∉ T.filter (fun z => f z < f x) := by simp
  have hsub : insert x (T.filter (fun z => f z < f x)) ⊆ T.filter (fun z => f z < f y) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_filter] at hz ⊢
    rcases hz with rfl | ⟨hzT, hzx⟩
    · exact ⟨hx, hxy⟩
    · exact ⟨hzT, lt_trans hzx hxy⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx_not] at hle
  omega

lemma finsetRank_lt_iff {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y)
    {x y : P} (hx : x ∈ T) (hy : y ∈ T) :
    finsetRank T f x < finsetRank T f y ↔ f x < f y := by
  constructor
  · intro hrk
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact hlt
    · rw [hinj x hx y hy heq] at hrk; exact absurd hrk (lt_irrefl _)
    · exact absurd (lt_trans hrk (finsetRank_strictMono hy hgt)) (lt_irrefl _)
  · exact finsetRank_strictMono hx

lemma finsetRank_injOn {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    ∀ x ∈ T, ∀ y ∈ T, finsetRank T f x = finsetRank T f y → x = y := by
  intro x hx y hy heq
  rcases lt_trichotomy (f x) (f y) with hlt | hfeq | hgt
  · have := finsetRank_strictMono hx hlt; omega
  · exact hinj x hx y hy hfeq
  · have := finsetRank_strictMono hy hgt; omega

lemma image_finsetRank_eq_range {T : Finset P} {f : P → ℝ}
    (hinj : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    (by classical exact T.image (finsetRank T f)) = Finset.range T.card := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨x, hx, rfl⟩ := hk
    exact finsetRank_lt_card hx
  · rw [Finset.card_range, Finset.card_image_of_injOn (fun x hx y hy h =>
      finsetRank_injOn hinj x hx y hy h)]

/-! ### Section 2: Cyclic Strictly Convex Polygons & Interior-Empty Pentagon → Visible 5-Clique -/

def cycSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩

def IsStrictConvexPoly (m : ℕ) (v : Fin m → P) : Prop :=
  ∀ i j k : Fin m, i < j → j < k → 0 < side (v i) (v j) (v k)

def InOpenPoly (m : ℕ) (v : Fin m → P) (w : P) : Prop :=
  ∀ i : Fin m, 0 < side (v i) (v (cycSucc i)) w

def InClosedPoly (m : ℕ) (v : Fin m → P) (w : P) : Prop :=
  ∀ i : Fin m, 0 ≤ side (v i) (v (cycSucc i)) w

lemma IsStrictConvexPoly.injective {m : ℕ} {v : Fin m → P}
    (hm : 3 ≤ m) (hv : IsStrictConvexPoly m v) : Function.Injective v := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    by_cases hjb : b.1 + 1 < m
    · have hpos := hv a b ⟨b.1 + 1, hjb⟩ hlt (by rw [Fin.lt_def]; dsimp; omega)
      rw [hab, side_self_left] at hpos; linarith
    · by_cases ha0 : 0 < a.1
      · have hpos := hv ⟨0, by omega⟩ a b (by rw [Fin.lt_def]; exact ha0) hlt
        rw [hab, side_self_right] at hpos; linarith
      · have hpos := hv a ⟨1, by omega⟩ b
          (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega)
        rw [hab, side_self_mid] at hpos; linarith
  · rfl
  · exfalso
    by_cases hja : a.1 + 1 < m
    · have hpos := hv b a ⟨a.1 + 1, hja⟩ hgt (by rw [Fin.lt_def]; dsimp; omega)
      rw [hab, side_self_left] at hpos; linarith
    · by_cases hb0 : 0 < b.1
      · have hpos := hv ⟨0, by omega⟩ b a (by rw [Fin.lt_def]; exact hb0) hgt
        rw [hab, side_self_right] at hpos; linarith
      · have hpos := hv b ⟨1, by omega⟩ a
          (by rw [Fin.lt_def]; dsimp; omega) (by rw [Fin.lt_def]; dsimp; omega)
        rw [hab, side_self_mid] at hpos; linarith

lemma IsStrictConvexPoly.side_cycSucc_pos {m : ℕ} {v : Fin m → P}
    (hv : IsStrictConvexPoly m v) (i r : Fin m) (hri : r ≠ i) (hrs : r ≠ cycSucc i) :
    0 < side (v i) (v (cycSucc i)) (v r) := by
  by_cases hi : i.1 + 1 < m
  · have hcs : (cycSucc i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · rw [side_rot (v r) (v i) (v (cycSucc i))]
      exact hv r i (cycSucc i) hlt (by rw [Fin.lt_def, hcs]; omega)
    · have hgt' : cycSucc i < r := by
        rw [Fin.lt_def, hcs]
        have hne : r.1 ≠ i.1 + 1 := fun h => hrs (Fin.ext (by rw [hcs, h]))
        have : i.1 < r.1 := hgt
        omega
      exact hv i (cycSucc i) r (by rw [Fin.lt_def, hcs]; omega) hgt'
  · have him : i.1 + 1 = m := by omega
    have hcs : (cycSucc i).1 = 0 := by simp [cycSucc, him]
    have hr0 : 0 < r.1 := by
      have hne : r.1 ≠ 0 := fun h => hrs (Fin.ext (by rw [hcs, h]))
      omega
    have hri' : r < i := by
      rw [Fin.lt_def]
      have hne : r.1 ≠ i.1 := fun h => hri (Fin.ext h)
      omega
    rw [side_rot2 (v (cycSucc i)) (v r) (v i)]
    exact hv (cycSucc i) r i (by rw [Fin.lt_def, hcs]; exact hr0) hri'

lemma IsStrictConvexPoly.side_cycSucc_nonneg {m : ℕ} {v : Fin m → P}
    (hv : IsStrictConvexPoly m v) (i r : Fin m) :
    0 ≤ side (v i) (v (cycSucc i)) (v r) := by
  by_cases hri : r = i
  · subst hri; simp [side_self_mid]
  · by_cases hrs : r = cycSucc i
    · subst hrs; simp [side_self_right]
    · exact (hv.side_cycSucc_pos i r hri hrs).le

lemma cycSucc_bijective {m : ℕ} : Function.Bijective (cycSucc (m := m)) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro a b hab
  have heq : (a.1 + 1) % m = (b.1 + 1) % m := congrArg Fin.val hab
  by_cases ha : a.1 + 1 < m <;> by_cases hb : b.1 + 1 < m
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = m by omega, Nat.mod_self] at heq
    omega
  · rw [show a.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at heq
    omega
  · exact Fin.ext (by omega)

lemma IsStrictConvexPoly.rotate {m : ℕ} {v : Fin m → P}
    (hv : IsStrictConvexPoly m v) : IsStrictConvexPoly m (fun t => v (cycSucc t)) := by
  intro a b c hab hbc
  by_cases hc : c.1 + 1 < m
  · have ha : a.1 + 1 < m := by have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; omega
    have hb : b.1 + 1 < m := by have : b.1 < c.1 := hbc; omega
    have hab' : cycSucc a < cycSucc b := by
      rw [Fin.lt_def]; dsimp [cycSucc]
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have : a.1 < b.1 := hab; omega
    have hbc' : cycSucc b < cycSucc c := by
      rw [Fin.lt_def]; dsimp [cycSucc]
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]
      have : b.1 < c.1 := hbc; omega
    exact hv (cycSucc a) (cycSucc b) (cycSucc c) hab' hbc'
  · have hcm : c.1 + 1 = m := by omega
    have ha : a.1 + 1 < m := by have : a.1 < b.1 := hab; have : b.1 < c.1 := hbc; omega
    have hb : b.1 + 1 < m := by have : b.1 < c.1 := hbc; omega
    have hca' : cycSucc c < cycSucc a := by
      rw [Fin.lt_def]; dsimp [cycSucc]
      rw [hcm, Nat.mod_self, Nat.mod_eq_of_lt ha]
      omega
    have hab' : cycSucc a < cycSucc b := by
      rw [Fin.lt_def]; dsimp [cycSucc]
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
      have : a.1 < b.1 := hab; omega
    dsimp only
    rw [side_rot (v (cycSucc c)) (v (cycSucc a)) (v (cycSucc b))]
    exact hv (cycSucc c) (cycSucc a) (cycSucc b) hca' hab'

lemma InOpenPoly_rotate_iff {m : ℕ} (v : Fin m → P) (w : P) :
    InOpenPoly m (fun t => v (cycSucc t)) w ↔ InOpenPoly m v w := by
  unfold InOpenPoly
  exact ⟨fun h i => by
    obtain ⟨j, rfl⟩ := cycSucc_bijective.2 i
    exact h j, fun h j => h (cycSucc j)⟩

lemma InClosedPoly_rotate_iff {m : ℕ} (v : Fin m → P) (w : P) :
    InClosedPoly m (fun t => v (cycSucc t)) w ↔ InClosedPoly m v w := by
  unfold InClosedPoly
  exact ⟨fun h i => by
    obtain ⟨j, rfl⟩ := cycSucc_bijective.2 i
    exact h j, fun h j => h (cycSucc j)⟩

def rotPoly {m : ℕ} (k : ℕ) (v : Fin m → P) : Fin m → P :=
  Nat.iterate (fun f t => f (cycSucc t)) k v

lemma IsStrictConvexPoly.rotPoly {m : ℕ} (k : ℕ) {v : Fin m → P}
    (hv : IsStrictConvexPoly m v) : IsStrictConvexPoly m (BigLineBigCliqueH1.rotPoly k v) := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih => exact ih hv.rotate

lemma InOpenPoly_rotPoly_iff {m : ℕ} (k : ℕ) (v : Fin m → P) (w : P) :
    InOpenPoly m (rotPoly k v) w ↔ InOpenPoly m v w := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact (ih _).trans (InOpenPoly_rotate_iff v w)

lemma InClosedPoly_rotPoly_iff {m : ℕ} (k : ℕ) (v : Fin m → P) (w : P) :
    InClosedPoly m (rotPoly k v) w ↔ InClosedPoly m v w := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => exact (ih _).trans (InClosedPoly_rotate_iff v w)

lemma rotPoly_five_zero (a : Fin 5) (v : Fin 5 → P) :
    rotPoly a.1 v 0 = v a ∧ rotPoly a.1 v 1 = v (cycSucc a) := by
  fin_cases a <;> exact ⟨rfl, rfl⟩

lemma pentagon_edge_shrink {u : Fin 5 → P} (hu : IsStrictConvexPoly 5 u)
    {r : P} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1)
    (hr : α • u 0 + β • u 1 = r) :
    let u' : Fin 5 → P := fun i => if i = 0 then r else u i
    IsStrictConvexPoly 5 u' ∧
      (∀ w : P, InOpenPoly 5 u' w → InOpenPoly 5 u w) ∧
      (∀ w : P, InClosedPoly 5 u' w → InClosedPoly 5 u w) ∧
      InClosedPoly 5 u (u 0) ∧
      ¬ InClosedPoly 5 u' (u 0) := by
  intro u'
  have hu'0 : u' 0 = r := rfl
  have hu'1 : u' 1 = u 1 := rfl
  have hu'2 : u' 2 = u 2 := rfl
  have hu'3 : u' 3 = u 3 := rfl
  have hu'4 : u' 4 = u 4 := rfl
  have hcs0 : cycSucc (0 : Fin 5) = 1 := rfl
  have hcs1 : cycSucc (1 : Fin 5) = 2 := rfl
  have hcs2 : cycSucc (2 : Fin 5) = 3 := rfl
  have hcs3 : cycSucc (3 : Fin 5) = 4 := rfl
  have hcs4 : cycSucc (4 : Fin 5) = 0 := rfl
  have hside_r1 : ∀ w : P, side r (u 1) w = α * side (u 0) (u 1) w := by
    intro w
    rw [← hr, side_affine1 hαβ, side_self_left, mul_zero, add_zero]
  have hpl : ∀ w : P,
      side (u 3) (u 4) r * side (u 4) (u 0) w =
        side (u 3) (u 4) (u 0) * side (u 4) r w + side (u 4) (u 0) r * side (u 3) (u 4) w := by
    intro w
    have hp := plucker_vertex (u 4) (u 3) (u 0) r w
    unfold side at hp ⊢
    linarith
  have hc_340 : 0 < side (u 3) (u 4) (u 0) := by
    rw [side_rot (u 0) (u 3) (u 4)]; exact hu 0 3 4 (by decide) (by decide)
  have hc_40r : 0 < side (u 4) (u 0) r := by
    rw [← hr, side_affine3 hαβ, side_self_right, mul_zero, zero_add]
    have h014 : 0 < side (u 0) (u 1) (u 4) := hu 0 1 4 (by decide) (by decide)
    rw [side_rot2 (u 0) (u 1) (u 4)]
    exact mul_pos hβ h014
  have hc_34r : 0 < side (u 3) (u 4) r := by
    rw [← hr, side_affine3 hαβ]
    have h134 : 0 < side (u 1) (u 3) (u 4) := hu 1 3 4 (by decide) (by decide)
    rw [side_rot (u 1) (u 3) (u 4)]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hij hjk
    by_cases hi0 : i = 0
    · subst hi0
      have hj0 : j ≠ 0 := ne_of_gt hij
      have hk0 : k ≠ 0 := ne_of_gt (lt_trans hij hjk)
      have huj : u' j = u j := if_neg hj0
      have huk : u' k = u k := if_neg hk0
      rw [hu'0, huj, huk, ← hr, side_affine1 hαβ]
      have h0jk : 0 < side (u 0) (u j) (u k) := hu 0 j k hij hjk
      have h1jk : 0 ≤ side (u 1) (u j) (u k) := by
        by_cases hj1 : j = 1
        · subst hj1; simp [side_self_left]
        · have h1j : (1 : Fin 5) < j := by omega
          exact (hu 1 j k h1j hjk).le
      nlinarith
    · have hj0 : j ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      rw [show u' i = u i from if_neg hi0, show u' j = u j from if_neg hj0,
        show u' k = u k from if_neg hk0]
      exact hu i j k hij hjk
  · intro w hw i
    have h0 := hw 0; rw [hcs0, hu'0, hu'1, hside_r1] at h0
    have h1 := hw 1; rw [hcs1, hu'1, hu'2] at h1
    have h2 := hw 2; rw [hcs2, hu'2, hu'3] at h2
    have h3 := hw 3; rw [hcs3, hu'3, hu'4] at h3
    have h4 := hw 4; rw [hcs4, hu'4, hu'0] at h4
    fin_cases i
    · change 0 < side (u 0) (u 1) w; nlinarith
    · exact h1
    · exact h2
    · exact h3
    · change 0 < side (u 4) (u 0) w; have := hpl w; nlinarith
  · intro w hw i
    have h0 := hw 0; rw [hcs0, hu'0, hu'1, hside_r1] at h0
    have h1 := hw 1; rw [hcs1, hu'1, hu'2] at h1
    have h2 := hw 2; rw [hcs2, hu'2, hu'3] at h2
    have h3 := hw 3; rw [hcs3, hu'3, hu'4] at h3
    have h4 := hw 4; rw [hcs4, hu'4, hu'0] at h4
    fin_cases i
    · change 0 ≤ side (u 0) (u 1) w; nlinarith
    · exact h1
    · exact h2
    · exact h3
    · change 0 ≤ side (u 4) (u 0) w; have := hpl w; nlinarith
  · intro i
    exact hu.side_cycSucc_nonneg i 0
  · intro hclosed
    have h4 := hclosed 4
    rw [hcs4, hu'4, hu'0, side_swap23] at h4
    linarith

lemma exists_visible_five_of_empty_open_pent {S : Finset P} {v₀ : Fin 5 → P}
    (hvS : ∀ i, v₀ i ∈ S)
    (hv_conv : IsStrictConvexPoly 5 v₀)
    (hv_empty : ∀ w ∈ S, ¬ InOpenPoly 5 v₀ w) :
    ∃ C ⊆ S, C.card = 5 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q := by
  classical
  suffices hrec : ∀ n : ℕ, ∀ v : Fin 5 → P,
      (S.filter (fun w => InClosedPoly 5 v w)).card = n →
      (∀ i, v i ∈ S) →
      IsStrictConvexPoly 5 v →
      (∀ w ∈ S, ¬ InOpenPoly 5 v w) →
      ∃ C ⊆ S, C.card = 5 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q by
    exact hrec _ v₀ rfl hvS hv_conv hv_empty
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hn hv_mem hv_sc hv_emp
    let C : Finset P := Finset.univ.image v
    have hCS : C ⊆ S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hv_mem i
    have hinj : Function.Injective v := hv_sc.injective (by decide)
    have hC_card : C.card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    by_cases hvis : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q
    · exact ⟨C, hCS, hC_card, hvis⟩
    · unfold Visible at hvis
      push Not at hvis
      obtain ⟨p, hpC, q, hqC, hpq, r, hrS, hr_seg⟩ := hvis
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hpC
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hqC
      have hab : a ≠ b := fun h => hpq (h ▸ rfl)
      obtain ⟨α, β, hα, hβ, hαβ, hr_eq⟩ := hr_seg
      by_cases hedge : b = cycSucc a ∨ a = cycSucc b
      · have hex_adj : ∃ a₀ : Fin 5, ∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧ α₀ + β₀ = 1 ∧
            α₀ • v a₀ + β₀ • v (cycSucc a₀) = r := by
          rcases hedge with rfl | rfl
          · exact ⟨a, α, β, hα, hβ, hαβ, hr_eq⟩
          · exact ⟨b, β, α, hβ, hα, by linarith, by rw [add_comm]; exact hr_eq⟩
        obtain ⟨a₀, α₀, β₀, hα₀, hβ₀, hαβ₀, hr_eq₀⟩ := hex_adj
        let u : Fin 5 → P := rotPoly a₀.1 v
        have hu_mem : ∀ i, u i ∈ S := by
          intro i
          dsimp [u, rotPoly]
          fin_cases a₀ <;> fin_cases i <;> exact hv_mem _
        have hu_sc : IsStrictConvexPoly 5 u := hv_sc.rotPoly a₀.1
        have hu_emp : ∀ w ∈ S, ¬ InOpenPoly 5 u w := fun w hw => by
          rw [InOpenPoly_rotPoly_iff]; exact hv_emp w hw
        have hu_closed_eq : S.filter (fun w => InClosedPoly 5 u w) =
            S.filter (fun w => InClosedPoly 5 v w) := by
          ext w; simp only [Finset.mem_filter, u, InClosedPoly_rotPoly_iff]
        obtain ⟨hu0, hu1⟩ := rotPoly_five_zero a₀ v
        have hr_u : α₀ • u 0 + β₀ • u 1 = r := by dsimp [u]; rw [hu0, hu1, hr_eq₀]
        obtain ⟨hu'_sc, hu'_open, hu'_closed, hu0_in, hu0_not⟩ :=
          pentagon_edge_shrink hu_sc hα₀ hβ₀ hαβ₀ hr_u
        let u' : Fin 5 → P := fun i => if i = 0 then r else u i
        have hu'_mem : ∀ i, u' i ∈ S := by
          intro i
          by_cases hi : i = 0
          · subst hi; exact hrS
          · simp [u', hi, hu_mem i]
        have hu'_emp : ∀ w ∈ S, ¬ InOpenPoly 5 u' w :=
          fun w hw h => hu_emp w hw (hu'_open w h)
        have hssub : S.filter (fun w => InClosedPoly 5 u' w) ⊂
            S.filter (fun w => InClosedPoly 5 u w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hu'_closed w hw.2⟩
          · have hmem : u 0 ∈ S.filter (fun w => InClosedPoly 5 u w) :=
              Finset.mem_filter.mpr ⟨hu_mem 0, hu0_in⟩
            rw [← heq] at hmem
            exact hu0_not (Finset.mem_filter.mp hmem).2
        have hcard_lt : (S.filter (fun w => InClosedPoly 5 u' w)).card < n := by
          rw [← hn, ← hu_closed_eq]
          exact Finset.card_lt_card hssub
        exact ih _ hcard_lt u' rfl hu'_mem hu'_sc hu'_emp
      · exfalso
        push Not at hedge
        apply hv_emp r hrS
        intro i
        rw [← hr_eq, side_affine3 hαβ]
        have ha_nn := hv_sc.side_cycSucc_nonneg i a
        have hb_nn := hv_sc.side_cycSucc_nonneg i b
        by_cases hai : a = i
        · subst hai
          have hpos_b := hv_sc.side_cycSucc_pos a b hab.symm hedge.1
          nlinarith
        · by_cases has : a = cycSucc i
          · subst has
            have hbi : b ≠ i := fun h => hedge.2 (h ▸ rfl)
            have hbs : b ≠ cycSucc i := hab.symm
            have hpos_b := hv_sc.side_cycSucc_pos i b hbi hbs
            nlinarith
          · have hpos_a := hv_sc.side_cycSucc_pos i a hai has
            nlinarith

/-! ### Section 3: Erdős–Szekeres in General Position & Bounded-Collinearity Reduction -/

noncomputable def shear (t : ℝ) (w : P) : P :=
  w + (t * w 1) • EuclideanSpace.single 0 1

lemma shear_apply0 (t : ℝ) (w : P) : shear t w 0 = w 0 + t * w 1 := by
  simp [shear]

lemma shear_apply1 (t : ℝ) (w : P) : shear t w 1 = w 1 := by
  simp [shear]

lemma shear_injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y hxy
  have h0 : x 0 + t * x 1 = y 0 + t * y 1 := by simpa [shear_apply0] using congrArg (· 0) hxy
  have h1 : x 1 = y 1 := by simpa [shear_apply1] using congrArg (· 1) hxy
  ext i
  fin_cases i
  · dsimp; rw [h1] at h0; linarith
  · exact h1

lemma side_shear (t : ℝ) (a b c : P) :
    side (shear t a) (shear t b) (shear t c) = side a b c := by
  unfold side
  simp only [shear_apply0, shear_apply1]
  ring

lemma exists_shear_coord0_injOn (G : Finset P) :
    ∃ t : ℝ, ∀ x ∈ G, ∀ y ∈ G, shear t x 0 = shear t y 0 → x = y := by
  classical
  let bad : Finset ℝ := (G ×ˢ G).image (fun pq =>
    if pq.1 1 = pq.2 1 then 0 else -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let t : ℝ := (∑ b ∈ bad, |b|) + 1
  have ht_not_mem : t ∉ bad := by
    intro hmem
    have hle : |t| ≤ ∑ b ∈ bad, |b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg b) hmem
    have htle : t ≤ |t| := le_abs_self t
    dsimp [t] at hle htle
    linarith
  refine ⟨t, fun x hx y hy heq => ?_⟩
  simp only [shear_apply0] at heq
  by_cases h1 : x 1 = y 1
  · ext i
    fin_cases i
    · dsimp; rw [h1] at heq; linarith
    · exact h1
  · exfalso
    have hsub : x 1 - y 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = -(x 0 - y 0) / (x 1 - y 1) := by
      field_simp
      linarith
    apply ht_not_mem
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, by simp [h1]⟩

noncomputable def slope (x y : P) : ℝ := (y 1 - x 1) / (y 0 - x 0)

lemma side_eq_slope_mid {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    side a b c = (b 0 - a 0) * (c 0 - b 0) * (slope b c - slope a b) := by
  unfold side slope
  have h1 : b 0 - a 0 ≠ 0 := by linarith
  have h2 : c 0 - b 0 ≠ 0 := by linarith
  field_simp
  ring

lemma side_eq_slope_right {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    side a b c = (c 0 - a 0) * (c 0 - b 0) * (slope b c - slope a c) := by
  unfold side slope
  have h1 : c 0 - a 0 ≠ 0 := by linarith
  have h2 : c 0 - b 0 ≠ 0 := by linarith
  field_simp
  ring

lemma side_eq_slope_left {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    side a b c = (b 0 - a 0) * (c 0 - a 0) * (slope a c - slope a b) := by
  unfold side slope
  have h1 : b 0 - a 0 ≠ 0 := by linarith
  have h2 : c 0 - a 0 ≠ 0 := by linarith
  field_simp

lemma slope_lt_mid_of_side_pos {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : 0 < side a b c) : slope a b < slope b c := by
  rw [side_eq_slope_mid hab hbc] at h
  have hp : 0 < (b 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma slope_lt_right_of_side_pos {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : 0 < side a b c) : slope a c < slope b c := by
  rw [side_eq_slope_right hab hbc] at h
  have hp : 0 < (c 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma slope_lt_left_of_side_pos {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : 0 < side a b c) : slope a b < slope a c := by
  rw [side_eq_slope_left hab hbc] at h
  have hp : 0 < (b 0 - a 0) * (c 0 - a 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma side_pos_of_slope_lt_mid {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : slope a b < slope b c) : 0 < side a b c := by
  rw [side_eq_slope_mid hab hbc]
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

lemma slope_gt_mid_of_side_neg {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : side a b c < 0) : slope b c < slope a b := by
  rw [side_eq_slope_mid hab hbc] at h
  have hp : 0 < (b 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma slope_gt_right_of_side_neg {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : side a b c < 0) : slope b c < slope a c := by
  rw [side_eq_slope_right hab hbc] at h
  have hp : 0 < (c 0 - a 0) * (c 0 - b 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma slope_gt_left_of_side_neg {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : side a b c < 0) : slope a c < slope a b := by
  rw [side_eq_slope_left hab hbc] at h
  have hp : 0 < (b 0 - a 0) * (c 0 - a 0) := mul_pos (by linarith) (by linarith)
  nlinarith

lemma side_neg_of_slope_gt_mid {a b c : P} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (h : slope b c < slope a b) : side a b c < 0 := by
  rw [side_eq_slope_mid hab hbc]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)

def IsCup (a : ℕ) (u : Fin a → P) : Prop :=
  (∀ i j : Fin a, i < j → u i 0 < u j 0) ∧
    ∀ i j k : Fin a, i < j → j < k → 0 < side (u i) (u j) (u k)

def IsCap (b : ℕ) (w : Fin b → P) : Prop :=
  (∀ i j : Fin b, i < j → w i 0 < w j 0) ∧
    ∀ i j k : Fin b, i < j → j < k → side (w i) (w j) (w k) < 0

def snocP {n : ℕ} (u : Fin n → P) (y : P) (i : Fin (n + 1)) : P :=
  if h : i.1 < n then u ⟨i.1, h⟩ else y

def consP {n : ℕ} (x : P) (w : Fin n → P) (i : Fin (n + 1)) : P :=
  if h : i.1 = 0 then x else w ⟨i.1 - 1, by omega⟩

lemma isCup_snoc {p : ℕ} {u : Fin (p + 2) → P} {y : P}
    (hu : IsCup (p + 2) u)
    (hy0 : u ⟨p + 1, by omega⟩ 0 < y 0)
    (hys : slope (u ⟨p, by omega⟩) (u ⟨p + 1, by omega⟩) < slope (u ⟨p + 1, by omega⟩) y) :
    IsCup (p + 3) (snocP u y) := by
  let ip : Fin (p + 2) := ⟨p, by omega⟩
  let ip1 : Fin (p + 2) := ⟨p + 1, by omega⟩
  have hx_ord : ∀ i j : Fin (p + 3), i < j → snocP u y i 0 < snocP u y j 0 := by
    intro i j hij
    by_cases hj : j.1 < p + 2
    · have hi : i.1 < p + 2 := lt_trans hij hj
      simpa [snocP, hi, hj] using hu.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by rw [Fin.lt_def]; exact hij)
    · have hi : i.1 < p + 2 := by omega
      simp only [snocP, dif_pos hi, dif_neg hj]
      by_cases hi1 : i.1 = p + 1
      · have heq : (⟨i.1, hi⟩ : Fin (p + 2)) = ip1 := Fin.ext hi1
        rw [heq]; exact hy0
      · exact lt_trans (hu.1 ⟨i.1, hi⟩ ip1 (by rw [Fin.lt_def]; dsimp [ip1]; omega)) hy0
  refine ⟨hx_ord, fun i j k hij hjk => ?_⟩
  by_cases hk : k.1 < p + 2
  · have hj : j.1 < p + 2 := lt_trans hjk hk
    have hi : i.1 < p + 2 := lt_trans hij hj
    simpa [snocP, hi, hj, hk] using
      hu.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨k.1, hk⟩ (by rw [Fin.lt_def]; exact hij) (by rw [Fin.lt_def]; exact hjk)
  · have hj : j.1 < p + 2 := by omega
    have hi : i.1 < p + 2 := lt_trans hij hj
    simp only [snocP, dif_pos hi, dif_pos hj, dif_neg hk]
    let i' : Fin (p + 2) := ⟨i.1, hi⟩
    let j' : Fin (p + 2) := ⟨j.1, hj⟩
    have hij' : i' < j' := by rw [Fin.lt_def]; exact hij
    by_cases hj1 : j.1 = p + 1
    · have hjeq : j' = ip1 := Fin.ext hj1
      change 0 < side (u i') (u j') y
      rw [hjeq]
      by_cases hip : i.1 = p
      · have hieq : i' = ip := Fin.ext hip
        rw [hieq]
        exact side_pos_of_slope_lt_mid (hu.1 ip ip1 (by rw [Fin.lt_def]; dsimp [ip, ip1]; omega)) hy0 hys
      · have hi_lt_p : i' < ip := by rw [Fin.lt_def]; dsimp [i', ip]; omega
        have hsl1 := slope_lt_right_of_side_pos (hu.1 i' ip hi_lt_p)
          (hu.1 ip ip1 (by rw [Fin.lt_def]; dsimp [ip, ip1]; omega))
          (hu.2 i' ip ip1 hi_lt_p (by rw [Fin.lt_def]; dsimp [ip, ip1]; omega))
        exact side_pos_of_slope_lt_mid (hu.1 i' ip1 (by rw [Fin.lt_def]; dsimp [i', ip1]; omega))
          hy0 (lt_trans hsl1 hys)
    · change 0 < side (u i') (u j') y
      have hj_lt_p1 : j' < ip1 := by rw [Fin.lt_def]; dsimp [j', ip1]; omega
      have hsl_jp1 : slope (u j') (u ip1) ≤ slope (u ip) (u ip1) := by
        by_cases hjp : j.1 = p
        · have : j' = ip := Fin.ext hjp; rw [this]
        · have hj_lt_p : j' < ip := by rw [Fin.lt_def]; dsimp [j', ip]; omega
          exact (slope_lt_right_of_side_pos (hu.1 j' ip hj_lt_p)
            (hu.1 ip ip1 (by rw [Fin.lt_def]; dsimp [ip, ip1]; omega))
            (hu.2 j' ip ip1 hj_lt_p (by rw [Fin.lt_def]; dsimp [ip, ip1]; omega))).le
      have hside_jp1_y : 0 < side (u j') (u ip1) y :=
        side_pos_of_slope_lt_mid (hu.1 j' ip1 hj_lt_p1) hy0 (lt_of_le_of_lt hsl_jp1 hys)
      have hsl_jy : slope (u j') (u ip1) < slope (u j') y :=
        slope_lt_left_of_side_pos (hu.1 j' ip1 hj_lt_p1) hy0 hside_jp1_y
      have hsl_ij : slope (u i') (u j') < slope (u j') (u ip1) :=
        slope_lt_mid_of_side_pos (hu.1 i' j' hij') (hu.1 j' ip1 hj_lt_p1)
          (hu.2 i' j' ip1 hij' hj_lt_p1)
      exact side_pos_of_slope_lt_mid (hu.1 i' j' hij')
        (lt_trans (hu.1 j' ip1 hj_lt_p1) hy0) (lt_trans hsl_ij hsl_jy)

lemma isCap_cons {q : ℕ} {w : Fin (q + 2) → P} {x : P}
    (hw : IsCap (q + 2) w)
    (hx0 : x 0 < w ⟨0, by omega⟩ 0)
    (hxs : slope (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) < slope x (w ⟨0, by omega⟩)) :
    IsCap (q + 3) (consP x w) := by
  let i0 : Fin (q + 2) := ⟨0, by omega⟩
  let i1 : Fin (q + 2) := ⟨1, by omega⟩
  have h01 : i0 < i1 := by change (0 : ℕ) < 1; omega
  have hx_ord : ∀ i j : Fin (q + 3), i < j → consP x w i 0 < consP x w j 0 := by
    intro i j hij
    have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
    by_cases hi0 : i.1 = 0
    · simp only [consP, dif_pos hi0, dif_neg hj0]
      let j' : Fin (q + 2) := ⟨j.1 - 1, by omega⟩
      change x 0 < w j' 0
      by_cases hj_zero : j.1 - 1 = 0
      · have heq : j' = i0 := Fin.ext hj_zero
        rw [heq]; exact hx0
      · exact lt_trans hx0 (hw.1 i0 j' (by change 0 < j.1 - 1; omega))
    · simp only [consP, dif_neg hi0, dif_neg hj0]
      exact hw.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (by change i.1 - 1 < j.1 - 1; have : i.1 < j.1 := hij; omega)
  refine ⟨hx_ord, fun i j k hij hjk => ?_⟩
  have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
  have hk0 : k.1 ≠ 0 := by have : j.1 < k.1 := hjk; omega
  let j' : Fin (q + 2) := ⟨j.1 - 1, by omega⟩
  let k' : Fin (q + 2) := ⟨k.1 - 1, by omega⟩
  have hjk_lt : j' < k' := by change j.1 - 1 < k.1 - 1; have : j.1 < k.1 := hjk; omega
  by_cases hi0 : i.1 = 0
  · simp only [consP, dif_pos hi0, dif_neg hj0, dif_neg hk0]
    change side x (w j') (w k') < 0
    by_cases hj_zero : j.1 - 1 = 0
    · have hjeq : j' = i0 := Fin.ext hj_zero
      rw [hjeq]
      by_cases hk1 : k.1 - 1 = 1
      · have hkeq : k' = i1 := Fin.ext hk1
        rw [hkeq]
        exact side_neg_of_slope_gt_mid hx0 (hw.1 i0 i1 h01) hxs
      · have h1k : i1 < k' := by
          change 1 < k.1 - 1
          have : j.1 < k.1 := hjk; omega
        have hsl1 := slope_gt_left_of_side_neg (hw.1 i0 i1 h01) (hw.1 i1 k' h1k)
          (hw.2 i0 i1 k' h01 h1k)
        exact side_neg_of_slope_gt_mid hx0 (hw.1 i0 k' (hjeq ▸ hjk_lt)) (lt_trans hsl1 hxs)
    · have h0j : i0 < j' := by change 0 < j.1 - 1; omega
      have hsl_0j : slope (w i0) (w j') ≤ slope (w i0) (w i1) := by
        by_cases hj1 : j.1 - 1 = 1
        · have hjeq : j' = i1 := Fin.ext hj1
          rw [hjeq]
        · have h1j : i1 < j' := by change 1 < j.1 - 1; omega
          exact (slope_gt_left_of_side_neg (hw.1 i0 i1 h01) (hw.1 i1 j' h1j)
            (hw.2 i0 i1 j' h01 h1j)).le
      have hside_x0j : side x (w i0) (w j') < 0 :=
        side_neg_of_slope_gt_mid hx0 (hw.1 i0 j' h0j) (lt_of_le_of_lt hsl_0j hxs)
      have hsl_xj : slope (w i0) (w j') < slope x (w j') :=
        slope_gt_right_of_side_neg hx0 (hw.1 i0 j' h0j) hside_x0j
      have hsl_jk : slope (w j') (w k') < slope (w i0) (w j') :=
        slope_gt_mid_of_side_neg (hw.1 i0 j' h0j) (hw.1 j' k' hjk_lt)
          (hw.2 i0 j' k' h0j hjk_lt)
      exact side_neg_of_slope_gt_mid (lt_trans hx0 (hw.1 i0 j' h0j))
        (hw.1 j' k' hjk_lt) (lt_trans hsl_jk hsl_xj)
  · simp only [consP, dif_neg hi0, dif_neg hj0, dif_neg hk0]
    let i' : Fin (q + 2) := ⟨i.1 - 1, by omega⟩
    have hij_lt : i' < j' := by rw [Fin.lt_def]; dsimp [i', j']; have : i.1 < j.1 := hij; omega
    exact hw.2 i' j' k' hij_lt hjk_lt

def esNum : ℕ → ℕ → ℕ
  | 0, _ => 2
  | _, 0 => 2
  | p + 1, q + 1 => esNum p (q + 1) + esNum (p + 1) q

lemma exists_pair_coord0_lt {H : Finset P} (hcard : 2 ≤ H.card)
    (hinj : ∀ x ∈ H, ∀ y ∈ H, x 0 = y 0 → x = y) :
    ∃ x ∈ H, ∃ y ∈ H, x 0 < y 0 := by
  obtain ⟨S2, hS2H, hS2_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2_card
  have ha : a ∈ H := hS2H (by simp)
  have hb : b ∈ H := hS2H (by simp)
  have hne0 : a 0 ≠ b 0 := fun h => hab (hinj a ha b hb h)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact ⟨a, ha, b, hb, hlt⟩
  · exact ⟨b, hb, a, ha, hgt⟩

lemma exists_cup_or_cap (p q : ℕ) :
    ∀ H : Finset P, esNum p q ≤ H.card → GeneralPosition H →
      (∀ x ∈ H, ∀ y ∈ H, x 0 = y 0 → x = y) →
      (∃ u : Fin (p + 2) → P, (∀ i, u i ∈ H) ∧ IsCup (p + 2) u) ∨
      (∃ w : Fin (q + 2) → P, (∀ i, w i ∈ H) ∧ IsCap (q + 2) w) := by
  classical
  induction hsum : p + q using Nat.strong_induction_on generalizing p q with
  | h s ih =>
    intro H hcard hgp hinj
    cases p with
    | zero =>
      left
      simp only [esNum] at hcard
      obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_coord0_lt hcard hinj
      refine ⟨![x, y], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> assumption
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hxy
      · intro i j k hij hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> omega
    | succ p' =>
      cases q with
      | zero =>
        right
        simp only [esNum] at hcard
        obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_coord0_lt hcard hinj
        refine ⟨![x, y], ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> assumption
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact hxy
        · intro i j k hij hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> omega
      | succ q' =>
        simp only [esNum] at hcard
        let E : Finset P := H.filter (fun x =>
          ∃ u : Fin (p' + 2) → P, (∀ i, u i ∈ H) ∧ IsCup (p' + 2) u ∧ u ⟨p' + 1, by omega⟩ = x)
        let R : Finset P := H \ E
        have hpart : E.card + R.card = H.card := by
          dsimp [R]
          rw [add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ H)
        by_cases hR : esNum p' (q' + 1) ≤ R.card
        · have hR_sub : R ⊆ H := Finset.sdiff_subset
          have hR_gp : GeneralPosition R := fun T hTR => hgp T (hTR.trans hR_sub)
          have hR_inj : ∀ x ∈ R, ∀ y ∈ R, x 0 = y 0 → x = y :=
            fun x hx y hy => hinj x (hR_sub hx) y (hR_sub hy)
          rcases ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl R hR hR_gp hR_inj with
            ⟨u, huR, hcup⟩ | ⟨w, hwR, hcap⟩
          · exfalso
            let x := u ⟨p' + 1, by omega⟩
            have hxR : x ∈ R := huR ⟨p' + 1, by omega⟩
            have hxE : x ∈ E := Finset.mem_filter.mpr
              ⟨hR_sub hxR, u, fun i => hR_sub (huR i), hcup, rfl⟩
            exact (Finset.mem_sdiff.mp hxR).2 hxE
          · exact Or.inr ⟨w, fun i => hR_sub (hwR i), hcap⟩
        · have hE : esNum (p' + 1) q' ≤ E.card := by omega
          have hE_sub : E ⊆ H := Finset.filter_subset _ H
          have hE_gp : GeneralPosition E := fun T hTE => hgp T (hTE.trans hE_sub)
          have hE_inj : ∀ x ∈ E, ∀ y ∈ E, x 0 = y 0 → x = y :=
            fun x hx y hy => hinj x (hE_sub hx) y (hE_sub hy)
          rcases ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl E hE hE_gp hE_inj with
            ⟨u, huE, hcup⟩ | ⟨w, hwE, hcap⟩
          · exact Or.inl ⟨u, fun i => hE_sub (huE i), hcup⟩
          · let q0 : Fin (q' + 2) := ⟨0, by omega⟩
            let q1 : Fin (q' + 2) := ⟨1, by omega⟩
            have hw0E : w q0 ∈ E := hwE q0
            obtain ⟨_, u, huH, hcup, hu_end⟩ := Finset.mem_filter.mp hw0E
            let ip : Fin (p' + 2) := ⟨p', by omega⟩
            let ip1 : Fin (p' + 2) := ⟨p' + 1, by omega⟩
            have h01 : q0 < q1 := by change (0 : ℕ) < 1; omega
            have hup_w0 : u ip 0 < w q0 0 := by
              rw [← hu_end]
              exact hcup.1 ip ip1 (by change p' < p' + 1; omega)
            have hw0_w1 : w q0 0 < w q1 0 := hcap.1 q0 q1 h01
            have hne_side : side (u ip) (w q0) (w q1) ≠ 0 := by
              apply side_ne_zero_of_genPos hgp (huH ip) (hE_sub (hwE q0)) (hE_sub (hwE q1))
              · intro h; rw [h] at hup_w0; exact lt_irrefl _ hup_w0
              · intro h; have := lt_trans hup_w0 hw0_w1; rw [h] at this; exact lt_irrefl _ this
              · intro h; rw [h] at hw0_w1; exact lt_irrefl _ hw0_w1
            rcases lt_or_gt_of_ne hne_side with hneg | hpos
            · right
              have hsl := slope_gt_mid_of_side_neg hup_w0 hw0_w1 hneg
              refine ⟨consP (u ip) w, ?_, isCap_cons hcap hup_w0 hsl⟩
              intro i
              by_cases hi0 : i.1 = 0
              · simp [consP, hi0, huH ip]
              · simp [consP, hi0, hE_sub (hwE _)]
            · left
              have hsl := slope_lt_mid_of_side_pos hup_w0 hw0_w1 hpos
              have hw1_gt : u ip1 0 < w q1 0 := by rw [hu_end]; exact hw0_w1
              have hsl' : slope (u ip) (u ip1) < slope (u ip1) (w q1) := by rw [hu_end]; exact hsl
              refine ⟨snocP u (w q1), ?_, isCup_snoc hcup hw1_gt hsl'⟩
              intro i
              by_cases hi : i.1 < p' + 2
              · simp [snocP, hi, huH _]
              · simp [snocP, hi, hE_sub (hwE q1)]

lemma isStrictConvexPoly_of_isCap {b : ℕ} {w : Fin b → P} (hw : IsCap b w) :
    IsStrictConvexPoly b (fun t => w ⟨b - 1 - t.1, by omega⟩) := by
  intro i j k hij hjk
  let i' : Fin b := ⟨b - 1 - i.1, by omega⟩
  let j' : Fin b := ⟨b - 1 - j.1, by omega⟩
  let k' : Fin b := ⟨b - 1 - k.1, by omega⟩
  have hkj' : k' < j' := by
    rw [Fin.lt_def]; dsimp [k', j']
    have : j.1 < k.1 := hjk; omega
  have hji' : j' < i' := by
    rw [Fin.lt_def]; dsimp [j', i']
    have : i.1 < j.1 := hij; omega
  change 0 < side (w i') (w j') (w k')
  rw [side_swap13]
  linarith [hw.2 k' j' i' hkj' hji']

lemma erdos_szekeres_genPos (m : ℕ) (hm : 3 ≤ m) :
    ∃ M : ℕ, ∀ G : Finset P, M ≤ G.card → GeneralPosition G →
      ∃ v : Fin m → P, (∀ i, v i ∈ G) ∧ IsStrictConvexPoly m v := by
  classical
  refine ⟨esNum (m - 2) (m - 2), fun G hG hgp => ?_⟩
  obtain ⟨t, htinj⟩ := exists_shear_coord0_injOn G
  let H : Finset P := G.image (shear t)
  have hH_card : H.card = G.card := Finset.card_image_of_injective G (shear_injective t)
  have hH_gp : GeneralPosition H := by
    apply genPos_of_forall_side_ne_zero
    intro a ha b hb c hc hab hac hbc
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rw [side_shear]
    exact side_ne_zero_of_genPos hgp ha₀ hb₀ hc₀
      (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl)) (fun h => hbc (h ▸ rfl))
  have hH_inj0 : ∀ x ∈ H, ∀ y ∈ H, x 0 = y 0 → x = y := by
    intro x hx y hy heq
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    rw [htinj x₀ hx₀ y₀ hy₀ heq]
  have hm2 : m - 2 + 2 = m := by omega
  have hcard' : esNum (m - 2) (m - 2) ≤ H.card := by rw [hH_card]; exact hG
  have pull : ∀ vH : Fin m → P, (∀ i, vH i ∈ H) → IsStrictConvexPoly m vH →
      ∃ v : Fin m → P, (∀ i, v i ∈ G) ∧ IsStrictConvexPoly m v := by
    intro vH hvH hvH_sc
    have hex : ∀ i : Fin m, ∃ g ∈ G, shear t g = vH i := fun i => Finset.mem_image.mp (hvH i)
    let v : Fin m → P := fun i => Classical.choose (hex i)
    have hvG : ∀ i, v i ∈ G := fun i => (Classical.choose_spec (hex i)).1
    have hv_eq : ∀ i, shear t (v i) = vH i := fun i => (Classical.choose_spec (hex i)).2
    refine ⟨v, hvG, fun i j k hij hjk => ?_⟩
    rw [← side_shear t, hv_eq, hv_eq, hv_eq]
    exact hvH_sc i j k hij hjk
  rcases exists_cup_or_cap (m - 2) (m - 2) H hcard' hH_gp hH_inj0 with
    ⟨u, huH, hcup⟩ | ⟨w, hwH, hcap⟩
  · let u' : Fin m → P := fun i => u ⟨i.1, by omega⟩
    refine pull u' (fun i => huH _) (fun i j k hij hjk => ?_)
    exact hcup.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨k.1, by omega⟩
      (by rw [Fin.lt_def]; exact hij) (by rw [Fin.lt_def]; exact hjk)
  · have hsc := isStrictConvexPoly_of_isCap hcap
    let w' : Fin m → P := fun i => w ⟨m - 2 + 2 - 1 - i.1, by omega⟩
    refine pull w' (fun i => hwH _) (fun i j k hij hjk => ?_)
    exact hsc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨k.1, by omega⟩
      (by rw [Fin.lt_def]; exact hij) (by rw [Fin.lt_def]; exact hjk)

lemma exists_genPos_or_collinear (M ℓ : ℕ) (hM : 2 ≤ M) (hℓ : 3 ≤ ℓ) :
    ∀ S : Finset P, M + ℓ * M * M ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)) ∨
      (∃ G ⊆ S, M ≤ G.card ∧ GeneralPosition G) := by
  classical
  intro S hS
  by_cases hcol : ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)
  · exact Or.inl hcol
  · right
    let fam := S.powerset.filter GeneralPosition
    have hempty : (∅ : Finset P) ∈ fam := by
      simp only [fam, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.empty_subset S, fun T hT hT3 => by simp [Finset.subset_empty.mp hT] at hT3⟩
    obtain ⟨G, hGfam, hGmax⟩ := Finset.exists_max_image fam Finset.card ⟨∅, hempty⟩
    simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hGfam hGmax
    rcases hGfam with ⟨hGS, hGgp⟩
    by_cases hGM : M ≤ G.card
    · exact ⟨G, hGS, hGM, hGgp⟩
    · exfalso
      have hG2 : 2 ≤ G.card := by
        have hS2 : 2 ≤ S.card := by omega
        obtain ⟨P2, hP2S, hP2_card⟩ := Finset.exists_subset_card_eq hS2
        have hP2_gp : GeneralPosition P2 := by
          intro T hTP2 hT3
          have := Finset.card_le_card hTP2
          omega
        have hle := hGmax P2 ⟨hP2S, hP2_gp⟩
        omega
      let pairs : Finset (P × P) := (G ×ˢ G).filter (fun ab => ab.1 ≠ ab.2)
      let lineOf : P × P → Finset P := fun ab => S.filter (fun x => side ab.1 ab.2 x = 0)
      have hcov : S ⊆ G ∪ pairs.biUnion lineOf := by
        intro x hxS
        by_cases hxG : x ∈ G
        · exact Finset.mem_union_left _ hxG
        · apply Finset.mem_union_right
          have hnot_gp : ¬ GeneralPosition (insert x G) := by
            intro hgp_ins
            have hle := hGmax (insert x G) ⟨Finset.insert_subset hxS hGS, hgp_ins⟩
            rw [Finset.card_insert_of_notMem hxG] at hle
            omega
          unfold GeneralPosition at hnot_gp
          push Not at hnot_gp
          obtain ⟨T, hT_ins, hT3, hT_col⟩ := hnot_gp
          have hxT : x ∈ T := by
            by_contra hxT
            have hTG : T ⊆ G := fun y hy => by
              rcases Finset.mem_insert.mp (hT_ins hy) with rfl | hyG
              · exact absurd hy hxT
              · exact hyG
            exact hGgp T hTG hT3 hT_col
          have hcard_er : (T.erase x).card = 2 := by
            rw [Finset.card_erase_of_mem hxT, hT3]
          obtain ⟨a, b, hab, her_eq⟩ := Finset.card_eq_two.mp hcard_er
          have ha_er : a ∈ T.erase x := by rw [her_eq]; simp
          have hb_er : b ∈ T.erase x := by rw [her_eq]; simp
          have haT : a ∈ T := Finset.mem_of_mem_erase ha_er
          have hbT : b ∈ T := Finset.mem_of_mem_erase hb_er
          have hax : a ≠ x := Finset.ne_of_mem_erase ha_er
          have hbx : b ≠ x := Finset.ne_of_mem_erase hb_er
          have haG : a ∈ G := by
            rcases Finset.mem_insert.mp (hT_ins haT) with rfl | h
            · exact absurd rfl hax
            · exact h
          have hbG : b ∈ G := by
            rcases Finset.mem_insert.mp (hT_ins hbT) with rfl | h
            · exact absurd rfl hbx
            · exact h
          have hside0 : side a b x = 0 := by
            apply side_eq_zero_of_collinear
            refine hT_col.subset ?_
            intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            rcases hy with rfl | rfl | rfl <;> simpa using ‹_›
          rw [Finset.mem_biUnion]
          exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haG, hbG⟩, hab⟩,
            Finset.mem_filter.mpr ⟨hxS, hside0⟩⟩
      have hline_lt : ∀ ab ∈ pairs, (lineOf ab).card ≤ ℓ := by
        intro ab hab
        have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
        have hcol_ab : Collinear ℝ ((lineOf ab : Finset P) : Set P) := by
          refine (collinear_setOf_side_eq_zero hne).subset ?_
          intro x hx
          exact (Finset.mem_filter.mp hx).2
        by_contra hgt
        obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq (show ℓ ≤ (lineOf ab).card by omega)
        exact hcol ⟨L, hL_sub.trans (Finset.filter_subset _ S), hL_card,
          hcol_ab.subset (Finset.coe_subset.mpr hL_sub)⟩
      have hpairs_le : pairs.card ≤ G.card * G.card := by
        calc pairs.card ≤ (G ×ˢ G).card := Finset.card_filter_le _ _
          _ = G.card * G.card := Finset.card_product G G
      have hbi_le : (pairs.biUnion lineOf).card ≤ pairs.card * ℓ := by
        calc (pairs.biUnion lineOf).card ≤ ∑ ab ∈ pairs, (lineOf ab).card := Finset.card_biUnion_le
          _ ≤ ∑ _ab ∈ pairs, ℓ := Finset.sum_le_sum hline_lt
          _ = pairs.card * ℓ := by simp
      have htot_le : S.card ≤ G.card + G.card * G.card * ℓ := by
        calc S.card ≤ (G ∪ pairs.biUnion lineOf).card := Finset.card_le_card hcov
          _ ≤ G.card + (pairs.biUnion lineOf).card := Finset.card_union_le _ _
          _ ≤ G.card + pairs.card * ℓ := by omega
          _ ≤ G.card + G.card * G.card * ℓ := by nlinarith
      have hGM_lt : G.card < M := by omega
      have hGsq : G.card * G.card < M * M := Nat.mul_lt_mul'' hGM_lt hGM_lt
      nlinarith

lemma strict_erdos_szekeres (m ℓ : ℕ) (hm : 3 ≤ m) (hℓ : 3 ≤ ℓ) :
    ∃ N : ℕ, ∀ S : Finset P, N ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)) ∨
      (∃ v : Fin m → P, (∀ i, v i ∈ S) ∧ IsStrictConvexPoly m v) := by
  obtain ⟨M, hM⟩ := erdos_szekeres_genPos m hm
  let M' := max M 2
  refine ⟨M' + ℓ * M' * M', fun S hS => ?_⟩
  rcases exists_genPos_or_collinear M' ℓ (le_max_right M 2) hℓ S hS with hcol | ⟨G, hGS, hGM', hGgp⟩
  · exact Or.inl hcol
  · right
    obtain ⟨v, hvG, hv_sc⟩ := hM G ((le_max_left M 2).trans hGM') hGgp
    exact ⟨v, fun i => hGS (hvG i), hv_sc⟩

/-! ### Section 4: Extreme Points, Supporting Half-Planes & Cyclic Boundary Layer Structure -/

lemma collinear_side_scale {a b p q : P}
    (hp : side a b p = 0) (hq : side a b q = 0) (x : P) :
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * side p q x =
      ((b 0 - a 0) * (q 0 - p 0) + (b 1 - a 1) * (q 1 - p 1)) * side a b x := by
  have id0 : (b 0 - a 0) * side p q x - (q 0 - p 0) * side a b x =
      (x 0 - q 0) * side a b p - (x 0 - p 0) * side a b q := by unfold side; ring
  have id1 : (b 1 - a 1) * side p q x - (q 1 - p 1) * side a b x =
      (x 1 - q 1) * side a b p - (x 1 - p 1) * side a b q := by unfold side; ring
  rw [hp, hq] at id0 id1
  linear_combination (b 0 - a 0) * id0 + (b 1 - a 1) * id1

lemma norm_sq_pos_of_ne {a b : P} (hab : a ≠ b) :
    0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
  by_contra hle
  have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  apply hab
  ext i
  fin_cases i
  · change a 0 = b 0; linarith
  · change a 1 = b 1; linarith

lemma fan_step_exists {m : ℕ} (hm : 3 ≤ m) (s : Fin m → ℝ)
    (h1 : 0 ≤ s ⟨1, by omega⟩) (hm1 : s ⟨m - 1, by omega⟩ ≤ 0) :
    ∃ (j : ℕ) (hj : j + 1 < m),
      1 ≤ j ∧ 0 ≤ s ⟨j, Nat.lt_of_succ_lt hj⟩ ∧ s ⟨j + 1, hj⟩ ≤ 0 := by
  suffices haux : ∀ (k : ℕ) (hkm : k < m), 2 ≤ k → s ⟨k, hkm⟩ ≤ 0 →
      ∃ (j : ℕ) (hj : j + 1 < m),
        1 ≤ j ∧ 0 ≤ s ⟨j, Nat.lt_of_succ_lt hj⟩ ∧ s ⟨j + 1, hj⟩ ≤ 0 by
    exact haux (m - 1) (by omega) (by omega) hm1
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k' ih =>
    intro hkm hk2 hsk
    by_cases hk'1 : k' = 1
    · subst hk'1
      exact ⟨1, hkm, le_rfl, h1, hsk⟩
    · have hk'2 : 2 ≤ k' := by omega
      by_cases hsk' : s ⟨k', Nat.lt_of_succ_lt hkm⟩ ≤ 0
      · exact ih (Nat.lt_of_succ_lt hkm) hk'2 hsk'
      · exact ⟨k', hkm, by omega, le_of_not_ge hsk', hsk⟩

lemma inClosedPoly_iff_mem_convexHull {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e) (w : P) :
    InClosedPoly m e w ↔
      w ∈ convexHull ℝ (((by classical exact Finset.univ.image e) : Finset P) : Set P) := by
  classical
  let E : Finset P := Finset.univ.image e
  change InClosedPoly m e w ↔ w ∈ convexHull ℝ ((E : Finset P) : Set P)
  constructor
  · intro hw
    let s : Fin m → ℝ := fun j => side (e ⟨0, by omega⟩) (e j) w
    have hs1 : 0 ≤ s ⟨1, by omega⟩ := by
      have h := hw ⟨0, by omega⟩
      have hcs : cycSucc (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := by
        ext; dsimp [cycSucc]; exact Nat.mod_eq_of_lt (by omega)
      rw [hcs] at h; exact h
    have hsm1 : s ⟨m - 1, by omega⟩ ≤ 0 := by
      have h := hw ⟨m - 1, by omega⟩
      have hcs : cycSucc (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := by
        ext; dsimp [cycSucc]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      rw [hcs, side_swap12] at h
      dsimp only [s]; linarith
    obtain ⟨j, hj_lt, hj1, hsj, hsj1⟩ := fan_step_exists hm s hs1 hsm1
    let i0 : Fin m := ⟨0, by omega⟩
    let ij : Fin m := ⟨j, Nat.lt_of_succ_lt hj_lt⟩
    let ij1 : Fin m := ⟨j + 1, hj_lt⟩
    have htri_pos : 0 < side (e i0) (e ij) (e ij1) :=
      he i0 ij ij1 (by change 0 < j; omega) (by change j < j + 1; omega)
    have hw_a : 0 ≤ side w (e ij) (e ij1) := by
      rw [side_rot2 (e ij) (e ij1) w]
      have h := hw ij
      have hcs : cycSucc ij = ij1 := by
        ext; dsimp [cycSucc, ij, ij1]; exact Nat.mod_eq_of_lt hj_lt
      rw [hcs] at h; exact h
    have hw_b : 0 ≤ side (e i0) w (e ij1) := by
      rw [side_swap23]; dsimp only [s] at hsj1; linarith
    have hw_c : 0 ≤ side (e i0) (e ij) w := hsj
    have hmem3 := mem_convexHull_three_of_bary htri_pos hw_a hw_b hw_c
    refine convexHull_mono ?_ hmem3
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Finset.mem_coe]
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem e (Finset.mem_univ _)
  · intro hw i
    rw [mem_finset_convexHull_iff] at hw
    obtain ⟨c, hc_nn, hc_sum, rfl⟩ := hw
    rw [side_sum_smul3 hc_sum]
    refine Finset.sum_nonneg fun y hy => mul_nonneg (hc_nn y hy) ?_
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
    exact he.side_cycSucc_nonneg i r

lemma not_inOpenPoly_of_supporting_line {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e)
    {a b w : P} (hab : a ≠ b)
    (hsupp : ∀ r : Fin m, 0 ≤ side a b (e r))
    (hw0 : side a b w = 0) :
    ¬ InOpenPoly m e w := by
  intro hw
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let s : Fin m → ℝ := fun j => side (e i0) (e j) w
  have hs1 : 0 < s i1 := by
    have h := hw i0
    have hcs : cycSucc i0 = i1 := by
      ext; dsimp [cycSucc, i0, i1]; exact Nat.mod_eq_of_lt (by omega)
    rw [hcs] at h; exact h
  have hsm1 : s im1 < 0 := by
    have h := hw im1
    have hcs : cycSucc im1 = i0 := by
      ext; dsimp [cycSucc, im1, i0]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    rw [hcs, side_swap12] at h
    dsimp only [s]; linarith
  obtain ⟨j, hj_lt, hj1, hsj, hsj1⟩ := fan_step_exists hm s hs1.le hsm1.le
  let ij : Fin m := ⟨j, Nat.lt_of_succ_lt hj_lt⟩
  let ij1 : Fin m := ⟨j + 1, hj_lt⟩
  have hΔ : 0 < side (e i0) (e ij) (e ij1) :=
    he i0 ij ij1 (by change 0 < j; omega) (by change j < j + 1; omega)
  have hw_a : 0 < side w (e ij) (e ij1) := by
    rw [side_rot2 (e ij) (e ij1) w]
    have h := hw ij
    have hcs : cycSucc ij = ij1 := by
      ext; dsimp [cycSucc, ij, ij1]; exact Nat.mod_eq_of_lt hj_lt
    rw [hcs] at h; exact h
  have hw_b : 0 ≤ side (e i0) w (e ij1) := by
    rw [side_swap23]; dsimp only [s] at hsj1; linarith
  have hw_c : 0 ≤ side (e i0) (e ij) w := hsj
  have hex_bary : ∃ wa wb wc : ℝ,
      wa = side w (e ij) (e ij1) / side (e i0) (e ij) (e ij1) ∧
      wb = side (e i0) w (e ij1) / side (e i0) (e ij) (e ij1) ∧
      wc = side (e i0) (e ij) w / side (e i0) (e ij) (e ij1) := ⟨_, _, _, rfl, rfl, rfl⟩
  obtain ⟨wa, wb, wc, hwa_def, hwb_def, hwc_def⟩ := hex_bary
  have hwa_pos : 0 < wa := hwa_def ▸ div_pos hw_a hΔ
  have hwb_nn : 0 ≤ wb := hwb_def ▸ div_nonneg hw_b hΔ.le
  have hwc_nn : 0 ≤ wc := hwc_def ▸ div_nonneg hw_c hΔ.le
  have hw_sum : wa + wb + wc = 1 := by
    rw [hwa_def, hwb_def, hwc_def]
    have hcs := cramer_sum w (e i0) (e ij) (e ij1); field_simp; linarith
  have hw_eq : wa • e i0 + wb • e ij + wc • e ij1 = w := by
    ext k
    fin_cases k
    · dsimp; rw [hwa_def, hwb_def, hwc_def]
      have hc0 := cramer_coord0 w (e i0) (e ij) (e ij1); field_simp; linarith
    · dsimp; rw [hwa_def, hwb_def, hwc_def]
      have hc1 := cramer_coord1 w (e i0) (e ij) (e ij1); field_simp; linarith
  have hlin : wa * side a b (e i0) + wb * side a b (e ij) + wc * side a b (e ij1) = 0 := by
    have h0_eq : (wa • e i0 + wb • e ij + wc • e ij1) 0 = w 0 := congrArg (· 0) hw_eq
    have h1_eq : (wa • e i0 + wb • e ij + wc • e ij1) 1 = w 1 := congrArg (· 1) hw_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0_eq h1_eq
    have hwc_sub : wc = 1 - wa - wb := by linarith
    calc wa * side a b (e i0) + wb * side a b (e ij) + wc * side a b (e ij1)
        = side a b w := by unfold side; rw [← h0_eq, ← h1_eq, hwc_sub]; ring
      _ = 0 := hw0
  have ht0_nn : 0 ≤ wa * side a b (e i0) := mul_nonneg hwa_pos.le (hsupp i0)
  have htj_nn : 0 ≤ wb * side a b (e ij) := mul_nonneg hwb_nn (hsupp ij)
  have htj1_nn : 0 ≤ wc * side a b (e ij1) := mul_nonneg hwc_nn (hsupp ij1)
  have he0_z : side a b (e i0) = 0 :=
    (mul_eq_zero.mp (show wa * side a b (e i0) = 0 by linarith)).resolve_left (ne_of_gt hwa_pos)
  have diag_contra : ∀ d : Fin m, 1 < d.1 → d.1 < m - 1 → side a b (e d) = 0 → False := by
    intro d hd1 hdm hd_z
    have hD := norm_sq_pos_of_ne hab
    have hsc1 := collinear_side_scale he0_z hd_z (e i1)
    have hscm := collinear_side_scale he0_z hd_z (e im1)
    have hs_neg : side (e i0) (e d) (e i1) < 0 := by
      rw [side_swap23]
      linarith [he i0 i1 d (by change 0 < 1; omega) (by change 1 < d.1; exact hd1)]
    have hs_pos : 0 < side (e i0) (e d) (e im1) :=
      he i0 d im1 (by change 0 < d.1; omega) (by change d.1 < m - 1; exact hdm)
    have hmul_neg :
        (((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * side (e i0) (e d) (e i1)) *
          (((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * side (e i0) (e d) (e im1)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hs_neg) (mul_pos hD hs_pos)
    rw [hsc1, hscm] at hmul_neg
    let C := (b 0 - a 0) * (e d 0 - e i0 0) + (b 1 - a 1) * (e d 1 - e i0 1)
    have hmul_eq :
        (C * side a b (e i1)) * (C * side a b (e im1)) =
          C ^ 2 * (side a b (e i1) * side a b (e im1)) := by ring
    change (C * side a b (e i1)) * (C * side a b (e im1)) < 0 at hmul_neg
    rw [hmul_eq] at hmul_neg
    have hmul_nn : 0 ≤ C ^ 2 * (side a b (e i1) * side a b (e im1)) :=
      mul_nonneg (sq_nonneg C) (mul_nonneg (hsupp i1) (hsupp im1))
    linarith
  rcases eq_or_lt_of_le hwb_nn with hwb0 | hwb_pos
  · rcases eq_or_lt_of_le hwc_nn with hwc0 | hwc_pos
    · have hwa1 : wa = 1 := by linarith
      have hwe0 : w = e i0 := by rw [← hw_eq, hwa1, ← hwb0, ← hwc0]; simp
      dsimp only [s] at hs1
      rw [hwe0, side_self_mid] at hs1
      linarith
    · have hej1_z : side a b (e ij1) = 0 :=
        (mul_eq_zero.mp (show wc * side a b (e ij1) = 0 by linarith)).resolve_left (ne_of_gt hwc_pos)
      have hsj1_z : s ij1 = 0 := by
        have : side (e i0) w (e ij1) = 0 := by
          rw [hwb_def] at hwb0
          exact (div_eq_zero_iff.mp hwb0.symm).resolve_right (ne_of_gt hΔ)
        rw [side_swap23] at this; dsimp only [s]; linarith
      have hj1_ne_m1 : j + 1 < m - 1 := by
        by_contra hge
        have heq : ij1 = im1 := Fin.ext (by dsimp only [ij1, im1]; omega)
        rw [heq] at hsj1_z
        linarith
      exact diag_contra ij1 (by dsimp only [ij1]; omega) (by dsimp only [ij1]; exact hj1_ne_m1) hej1_z
  · rcases eq_or_lt_of_le hwc_nn with hwc0 | hwc_pos
    · have hej_z : side a b (e ij) = 0 :=
        (mul_eq_zero.mp (show wb * side a b (e ij) = 0 by linarith)).resolve_left (ne_of_gt hwb_pos)
      have hsj_z : s ij = 0 := by
        rw [hwc_def] at hwc0
        dsimp only [s]
        exact (div_eq_zero_iff.mp hwc0.symm).resolve_right (ne_of_gt hΔ)
      have hj_gt1 : 1 < j := by
        by_contra hle
        have heq : ij = i1 := Fin.ext (by dsimp only [ij, i1]; omega)
        rw [heq] at hsj_z
        linarith
      exact diag_contra ij hj_gt1 (by dsimp only [ij]; omega) hej_z
    · have hej_z : side a b (e ij) = 0 :=
        (mul_eq_zero.mp (show wb * side a b (e ij) = 0 by linarith)).resolve_left (ne_of_gt hwb_pos)
      have hej1_z : side a b (e ij1) = 0 :=
        (mul_eq_zero.mp (show wc * side a b (e ij1) = 0 by linarith)).resolve_left (ne_of_gt hwc_pos)
      have hcol3 : Collinear ℝ ({e i0, e ij, e ij1} : Set P) := by
        refine (collinear_setOf_side_eq_zero hab).subset ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      exact absurd (side_eq_zero_of_collinear hcol3) (ne_of_gt hΔ)

open Classical in
noncomputable def extremePoints (T : Finset P) : Finset P :=
  T.filter (fun v => v ∉ convexHull ℝ ((T.erase v : Finset P) : Set P))

def IsSupportingEdge (E : Finset P) (a b : P) : Prop :=
  a ∈ E ∧ b ∈ E ∧ a ≠ b ∧ ∀ u ∈ E, 0 ≤ side a b u

open Classical in
noncomputable def hullBoundary (T : Finset P) : Finset P :=
  T.filter (fun x => ¬ ∀ a b : P, IsSupportingEdge (extremePoints T) a b → 0 < side a b x)

lemma collinear_convexHull_of_collinear {S : Set P} (h : Collinear ℝ S) :
    Collinear ℝ (convexHull ℝ S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p₀, v₀, hv⟩ := h
  refine ⟨p₀, v₀, ?_⟩
  let L : Set P := {x | ∃ r : ℝ, x = r • v₀ +ᵥ p₀}
  have hconv : Convex ℝ L := by
    intro x ⟨rx, hrx⟩ y ⟨ry, hry⟩ a b _ _ hab
    refine ⟨a * rx + b * ry, ?_⟩
    have hb : b = 1 - a := by linarith
    rw [hrx, hry, hb]
    ext i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact convexHull_min hv hconv

lemma extremePoints_hull_eq (T : Finset P) :
    convexHull ℝ ((extremePoints T : Finset P) : Set P) =
      convexHull ℝ ((T : Finset P) : Set P) := by
  classical
  apply Set.Subset.antisymm
  · exact convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ T))
  · let fam := T.powerset.filter (fun E => (T : Set P) ⊆ convexHull ℝ ((E : Finset P) : Set P))
    have hT_mem : T ∈ fam := by
      simp only [fam, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.refl T, subset_convexHull ℝ _⟩
    obtain ⟨E₀, hE₀fam, hE₀min⟩ := Finset.exists_min_image fam Finset.card ⟨T, hT_mem⟩
    simp only [fam, Finset.mem_filter, Finset.mem_powerset] at hE₀fam hE₀min
    have hsub_ext : E₀ ⊆ extremePoints T := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨hE₀fam.1 hv,
        extreme_of_mem_min_hull hE₀fam.1 hE₀fam.2 (fun E' h1 h2 => hE₀min E' ⟨h1, h2⟩) hv⟩
    exact convexHull_min
      (hE₀fam.2.trans (convexHull_mono (Finset.coe_subset.mpr hsub_ext)))
      (convex_convexHull ℝ _)

lemma card_extremePoints_ge_three {T : Finset P} (hnc : ¬ Collinear ℝ (T : Set P)) :
    3 ≤ (extremePoints T).card := by
  by_contra hlt
  have hcolE : Collinear ℝ ((extremePoints T : Finset P) : Set P) :=
    collinear_of_card_le_two (extremePoints T) (by omega)
  have hcol_hull : Collinear ℝ (convexHull ℝ ((T : Finset P) : Set P)) := by
    rw [← extremePoints_hull_eq T]
    exact collinear_convexHull_of_collinear hcolE
  exact hnc (hcol_hull.subset (subset_convexHull ℝ _))

lemma genPos_extremePoints (T : Finset P) :
    GeneralPosition (extremePoints T) := by
  classical
  intro Q hQE hQ3 hcol
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hQ3
  have haE : a ∈ extremePoints T := hQE (by simp)
  have hbE : b ∈ extremePoints T := hQE (by simp)
  have hcE : c ∈ extremePoints T := hQE (by simp)
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v₀, hv⟩ := hcol
  obtain ⟨ra, rfl⟩ := hv a (by simp)
  obtain ⟨rb, rfl⟩ := hv b (by simp)
  obtain ⟨rc, rfl⟩ := hv c (by simp)
  have hrab : ra ≠ rb := fun h => hab (h ▸ rfl)
  have hrac : ra ≠ rc := fun h => hac (h ▸ rfl)
  have hrbc : rb ≠ rc := fun h => hbc (h ▸ rfl)
  have between_mem : ∀ {x y z : P} {rx ry rz : ℝ},
      rx < ry → ry < rz →
      x = rx • v₀ +ᵥ p₀ → y = ry • v₀ +ᵥ p₀ → z = rz • v₀ +ᵥ p₀ →
      x ∈ T → z ∈ T → y ∈ extremePoints T → False := by
    intro x y z rx ry rz hxy hyz hx hy hz hxT hzT hyE
    have hy_not := (Finset.mem_filter.mp hyE).2
    apply hy_not
    have hxy_ne : y ≠ x := by
      intro h; rw [hx, hy] at h
      have hv0 : v₀ ≠ 0 := by
        intro hv0; apply hab; simp [hv0]
      have := smul_left_injective ℝ hv0 (vadd_right_cancel p₀ h)
      linarith
    have hyz_ne : y ≠ z := by
      intro h; rw [hz, hy] at h
      have hv0 : v₀ ≠ 0 := by
        intro hv0; apply hab; simp [hv0]
      have := smul_left_injective ℝ hv0 (vadd_right_cancel p₀ h)
      linarith
    let t := (ry - rx) / (rz - rx)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hy_seg : y ∈ segment ℝ x z := by
      refine ⟨1 - t, t, ht1, ht0, by ring, ?_⟩
      rw [hx, hy, hz]
      simp only [vadd_eq_add, smul_add, smul_smul]
      have hcoef : (1 - t) * rx + t * rz = ry := by
        have hne : rz - rx ≠ 0 := by linarith
        apply mul_right_cancel₀ hne
        dsimp only [t]
        calc ((1 - (ry - rx) / (rz - rx)) * rx + (ry - rx) / (rz - rx) * rz) * (rz - rx)
            = rx * (rz - rx) - (ry - rx) / (rz - rx) * (rz - rx) * rx +
                (ry - rx) / (rz - rx) * (rz - rx) * rz := by ring
          _ = rx * (rz - rx) - (ry - rx) * rx + (ry - rx) * rz := by rw [div_mul_cancel₀ _ hne]
          _ = ry * (rz - rx) := by ring
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination v₀ i * hcoef
    have hseg_sub : segment ℝ x z ⊆ convexHull ℝ ((T.erase y : Finset P) : Set P) :=
      (segment_subset_convexHull
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy_ne.symm, hxT⟩))
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyz_ne.symm, hzT⟩)))
    exact hseg_sub hy_seg
  have haT : ra • v₀ +ᵥ p₀ ∈ T := (Finset.mem_filter.mp haE).1
  have hbT : rb • v₀ +ᵥ p₀ ∈ T := (Finset.mem_filter.mp hbE).1
  have hcT : rc • v₀ +ᵥ p₀ ∈ T := (Finset.mem_filter.mp hcE).1
  rcases lt_or_gt_of_ne hrab with hab' | hba' <;>
    rcases lt_or_gt_of_ne hrac with hac' | hca' <;>
    rcases lt_or_gt_of_ne hrbc with hbc' | hcb'
  · exact between_mem hab' hbc' rfl rfl rfl haT hcT hbE
  · exact between_mem hac' hcb' rfl rfl rfl haT hbT hcE
  · linarith
  · exact between_mem hca' hab' rfl rfl rfl hcT hbT haE
  · exact between_mem hba' hac' rfl rfl rfl hbT hcT haE
  · linarith
  · exact between_mem hbc' hca' rfl rfl rfl hbT haT hcE
  · exact between_mem hcb' hba' rfl rfl rfl hcT haT hbE

lemma exists_strictConvex_ordering_extremePoints {T : Finset P}
    (hnc : ¬ Collinear ℝ (T : Set P)) :
    let m := (extremePoints T).card
    3 ≤ m ∧ ∃ e : Fin m → P,
      Function.Injective e ∧
      (by classical exact Finset.univ.image e) = extremePoints T ∧
      IsStrictConvexPoly m e := by
  classical
  let E := extremePoints T
  let m := E.card
  have hm : 3 ≤ m := card_extremePoints_ge_three hnc
  refine ⟨hm, ?_⟩
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := hE_ne
  have he₀_not : e₀ ∉ convexHull ℝ ((E.erase e₀ : Finset P) : Set P) := by
    intro hmem
    exact (Finset.mem_filter.mp he₀).2
      (convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset_erase e₀ (Finset.filter_subset _ T))) hmem)
  obtain ⟨a, b, hsep⟩ := exists_sep_linForm he₀_not
  have hgpE : GeneralPosition E := genPos_extremePoints T
  let E' := E.erase e₀
  have hE'_card : E'.card = m - 1 := Finset.card_erase_of_mem he₀
  let f := raySlope a b e₀
  have hinj_f : ∀ x ∈ E', ∀ y ∈ E', f x = f y → x = y := raySlope_injOn hgpE he₀ hsep
  have himg := image_finsetRank_eq_range hinj_f
  have hex_k : ∀ k : Fin (m - 1), ∃ x ∈ E', finsetRank E' f x = k.1 := by
    intro k
    have hk_mem : k.1 ∈ E'.image (finsetRank E' f) := by
      rw [himg, Finset.mem_range, hE'_card]; exact k.2
    exact Finset.mem_image.mp hk_mem
  let g : Fin (m - 1) → P := fun k => Classical.choose (hex_k k)
  have hg_mem : ∀ k, g k ∈ E' := fun k => (Classical.choose_spec (hex_k k)).1
  have hg_rk : ∀ k, finsetRank E' f (g k) = k.1 := fun k => (Classical.choose_spec (hex_k k)).2
  let e : Fin m → P := fun i => if h0 : i.1 = 0 then e₀ else g ⟨i.1 - 1, by omega⟩
  have he_mem : ∀ i, e i ∈ E := by
    intro i
    by_cases h0 : i.1 = 0
    · simp [e, h0, he₀]
    · simp [e, h0, Finset.mem_of_mem_erase (hg_mem _)]
  have he_inj : Function.Injective e := by
    intro i j hij
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [e, dif_pos hi0, dif_neg hj0] at hij
      exact (Finset.ne_of_mem_erase (hg_mem _)) hij.symm
    · exfalso
      simp only [e, dif_neg hi0, dif_pos hj0] at hij
      exact (Finset.ne_of_mem_erase (hg_mem _)) hij
    · simp only [e, dif_neg hi0, dif_neg hj0] at hij
      have hrk_eq := congrArg (finsetRank E' f) hij
      rw [hg_rk, hg_rk] at hrk_eq
      dsimp only at hrk_eq
      exact Fin.ext (by omega)
  have he_img : Finset.univ.image e = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact he_mem i
    · rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]
  refine ⟨e, he_inj, he_img, fun i j k hij hjk => ?_⟩
  have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
  have hk0 : k.1 ≠ 0 := by have : j.1 < k.1 := hjk; omega
  have hf_lt : ∀ u v : Fin m, u.1 ≠ 0 → v.1 ≠ 0 → u < v → f (e u) < f (e v) := by
    intro u v hu0 hv0 huv
    simp only [e, dif_neg hu0, dif_neg hv0]
    rw [← finsetRank_lt_iff hinj_f (hg_mem _) (hg_mem _), hg_rk, hg_rk]
    dsimp only
    have : u.1 < v.1 := huv
    omega
  have he0_side : ∀ u v : Fin m, u.1 ≠ 0 → v.1 ≠ 0 → u < v → 0 < side e₀ (e u) (e v) := by
    intro u v hu0 hv0 huv
    have hsu : e u ∈ E' := by simp [e, hu0, hg_mem]
    have hsv : e v ∈ E' := by simp [e, hv0, hg_mem]
    exact (side_pos_iff_raySlope_lt (hsep _ hsu) (hsep _ hsv)).mpr (hf_lt u v hu0 hv0 huv)
  by_cases hi0 : i.1 = 0
  · have hei : e i = e₀ := by simp [e, hi0]
    rw [hei]
    exact he0_side j k hj0 hk0 hjk
  · have h0_ij : 0 < side e₀ (e i) (e j) := he0_side i j hi0 hj0 hij
    have h0_jk : 0 < side e₀ (e j) (e k) := he0_side j k hj0 hk0 hjk
    have h0_ik : 0 < side e₀ (e i) (e k) := he0_side i k hi0 hk0 (lt_trans hij hjk)
    have hne_ijk : side (e i) (e j) (e k) ≠ 0 :=
      side_ne_zero_of_genPos hgpE (he_mem i) (he_mem j) (he_mem k)
        (he_inj.ne (ne_of_lt hij)) (he_inj.ne (ne_of_lt (lt_trans hij hjk))) (he_inj.ne (ne_of_lt hjk))
    rcases lt_or_gt_of_ne hne_ijk with hneg | hpos
    · exfalso
      have h_jik : 0 ≤ side (e j) (e i) (e k) := by rw [side_swap12]; linarith
      have h_0jk : 0 ≤ side e₀ (e j) (e k) := h0_jk.le
      have h_0ij : 0 ≤ side e₀ (e i) (e j) := h0_ij.le
      have hmem3 := mem_convexHull_three_of_bary h0_ik h_jik h_0jk h_0ij
      have hsub_er : ({e₀, e i, e k} : Set P) ⊆ ((T.erase (e j) : Finset P) : Set P) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rw [Finset.mem_coe, Finset.mem_erase]
        rcases hx with rfl | rfl | rfl
        · refine ⟨?_, (Finset.mem_filter.mp he₀).1⟩
          have he0_eq : e ⟨0, by omega⟩ = x := by simp [e]
          rw [← he0_eq]; exact he_inj.ne (by intro h; exact hj0 (congrArg Fin.val h).symm)
        · exact ⟨he_inj.ne (ne_of_lt hij), (Finset.mem_filter.mp (he_mem i)).1⟩
        · exact ⟨he_inj.ne (ne_of_gt hjk), (Finset.mem_filter.mp (he_mem k)).1⟩
      exact (Finset.mem_filter.mp (he_mem j)).2
        (convexHull_mono hsub_er hmem3)
    · exact hpos

lemma isSupportingEdge_iff_cycSucc {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e) {a b : P} :
    IsSupportingEdge (by classical exact Finset.univ.image e) a b ↔
      ∃ r : Fin m, a = e r ∧ b = e (cycSucc r) := by
  classical
  let E := Finset.univ.image e
  change IsSupportingEdge E a b ↔ _
  have hinj := he.injective hm
  constructor
  · rintro ⟨ha, hb, hab, hsupp⟩
    obtain ⟨ra, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨rb, -, rfl⟩ := Finset.mem_image.mp hb
    have hrab : ra ≠ rb := fun h => hab (h ▸ rfl)
    by_cases hcs : rb = cycSucc ra
    · exact ⟨ra, rfl, hcs ▸ rfl⟩
    · exfalso
      by_cases hlt : ra < rb
      · have hra_lt : ra.1 + 1 < rb.1 := by
          have hne : rb.1 ≠ ra.1 + 1 := by
            intro h
            apply hcs; ext; dsimp [cycSucc]
            rw [Nat.mod_eq_of_lt (by have := rb.2; omega), h]
          have : ra.1 < rb.1 := hlt; omega
        let mid : Fin m := ⟨ra.1 + 1, by have := rb.2; omega⟩
        have hpos := he ra mid rb (by change ra.1 < ra.1 + 1; omega) (by exact hra_lt)
        have hnn := hsupp (e mid) (Finset.mem_image_of_mem e (Finset.mem_univ mid))
        rw [side_swap23] at hpos
        linarith
      · have hgt : rb < ra := lt_of_le_of_ne (le_of_not_gt hlt) hrab.symm
        by_cases hrb0 : 0 < rb.1
        · let u0 : Fin m := ⟨0, by omega⟩
          have hpos := he u0 rb ra hrb0 hgt
          have hnn := hsupp (e u0) (Finset.mem_image_of_mem e (Finset.mem_univ u0))
          rw [← side_rot, side_swap12] at hpos
          linarith
        · have hra_lt_m : ra.1 + 1 < m := by
            by_contra hge
            apply hcs; ext; dsimp [cycSucc]
            rw [show ra.1 + 1 = m by omega, Nat.mod_self]
            omega
          let ua1 : Fin m := ⟨ra.1 + 1, hra_lt_m⟩
          have hpos := he rb ra ua1 hgt (by change ra.1 < ra.1 + 1; omega)
          have hnn := hsupp (e ua1) (Finset.mem_image_of_mem e (Finset.mem_univ ua1))
          rw [side_swap12] at hpos
          linarith
  · rintro ⟨r, rfl, rfl⟩
    refine ⟨Finset.mem_image_of_mem e (Finset.mem_univ r),
      Finset.mem_image_of_mem e (Finset.mem_univ (cycSucc r)),
      hinj.ne (by
        intro h
        have heq := congrArg Fin.val h
        dsimp [cycSucc] at heq
        by_cases hr : r.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hr] at heq; omega
        · rw [show r.1 + 1 = m by omega, Nat.mod_self] at heq; omega),
      fun u hu => ?_⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu
    exact he.side_cycSucc_nonneg r s

noncomputable def edgeParam (a b x : P) : ℝ :=
  ((x 0 - a 0) * (b 0 - a 0) + (x 1 - a 1) * (b 1 - a 1)) /
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)

def inHalfOpenEdge (a b x : P) : Prop :=
  0 ≤ edgeParam a b x ∧ edgeParam a b x < 1 ∧
    x = (1 - edgeParam a b x) • a + edgeParam a b x • b

lemma edgeParam_self_left (a b : P) : edgeParam a b a = 0 := by
  unfold edgeParam; simp

lemma edgeParam_of_affine {a b : P} (hab : a ≠ b) (t : ℝ) :
    edgeParam a b ((1 - t) • a + t • b) = t := by
  have hD := ne_of_gt (norm_sq_pos_of_ne hab)
  unfold edgeParam
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

lemma inHalfOpenEdge_self (a b : P) : inHalfOpenEdge a b a := by
  unfold inHalfOpenEdge
  rw [edgeParam_self_left a b]
  simp

lemma mem_segment_of_inClosedPoly_side_zero {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e) {r : Fin m} {w : P}
    (hw : InClosedPoly m e w) (hz : side (e r) (e (cycSucc r)) w = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = (1 - t) • e r + t • e (cycSucc r) := by
  classical
  have hinj := he.injective hm
  have hmem := (inClosedPoly_iff_mem_convexHull hm he w).mp hw
  rw [mem_finset_convexHull_iff] at hmem
  obtain ⟨c, hc_nn, hc_sum, rfl⟩ := hmem
  rw [side_sum_smul3 hc_sum] at hz
  let E := Finset.univ.image e
  have hall_z : ∀ y ∈ E, y ≠ e r → y ≠ e (cycSucc r) → c y = 0 := by
    intro y hy hy1 hy2
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
    have hs1 : s ≠ r := fun h => hy1 (h ▸ rfl)
    have hs2 : s ≠ cycSucc r := fun h => hy2 (h ▸ rfl)
    have hpos := he.side_cycSucc_pos r s hs1 hs2
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu
      exact mul_nonneg (hc_nn _ hu) (he.side_cycSucc_nonneg r q)).mp hz
    have h0 := hsum0 (e s) (Finset.mem_image_of_mem e (Finset.mem_univ s))
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpos)
  have hrcs_ne : r ≠ cycSucc r := by
    intro h; have heq := congrArg Fin.val h; dsimp [cycSucc] at heq
    by_cases hr : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hr] at heq; omega
    · rw [show r.1 + 1 = m by omega, Nat.mod_self] at heq; omega
  have her_ne : e r ≠ e (cycSucc r) := hinj.ne hrcs_ne
  have her_mem : e r ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ r)
  have hecs_mem : e (cycSucc r) ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ (cycSucc r))
  have hsum2 : c (e r) + c (e (cycSucc r)) = 1 := by
    rw [← hc_sum, ← Finset.add_sum_erase E c her_mem]
    have hcs_er : e (cycSucc r) ∈ E.erase (e r) := Finset.mem_erase.mpr ⟨her_ne.symm, hecs_mem⟩
    rw [← Finset.add_sum_erase (E.erase (e r)) c hcs_er]
    have hrest : ∑ x ∈ (E.erase (e r)).erase (e (cycSucc r)), c x = 0 :=
      Finset.sum_eq_zero fun x hx =>
        hall_z x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)
    rw [hrest, add_zero]
  have hvec2 : ∑ y ∈ E, c y • y = c (e r) • e r + c (e (cycSucc r)) • e (cycSucc r) := by
    rw [← Finset.add_sum_erase E (fun y => c y • y) her_mem]
    have hcs_er : e (cycSucc r) ∈ E.erase (e r) := Finset.mem_erase.mpr ⟨her_ne.symm, hecs_mem⟩
    rw [← Finset.add_sum_erase (E.erase (e r)) (fun y => c y • y) hcs_er]
    have hrest : ∑ x ∈ (E.erase (e r)).erase (e (cycSucc r)), c x • x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [hall_z x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx), zero_smul]
    rw [hrest, add_zero]
  refine ⟨c (e (cycSucc r)), hc_nn _ hecs_mem, by linarith [hc_nn _ her_mem], ?_⟩
  rw [hvec2, show 1 - c (e (cycSucc r)) = c (e r) by linarith]

lemma halfOpenEdge_unique {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e) {r s : Fin m} {w : P}
    (hr : inHalfOpenEdge (e r) (e (cycSucc r)) w)
    (hs : inHalfOpenEdge (e s) (e (cycSucc s)) w) : r = s := by
  by_contra hrs
  have hinj := he.injective hm
  rcases hr with ⟨htr0, htr1, hwr⟩
  rcases hs with ⟨hts0, hts1, hws⟩
  let tr := edgeParam (e r) (e (cycSucc r)) w
  let ts := edgeParam (e s) (e (cycSucc s)) w
  have hz_r : side (e r) (e (cycSucc r)) w = 0 := by
    rw [hwr, side_affine3 (by ring), side_self_mid, side_self_right]; ring
  rw [hws, side_affine3 (by ring)] at hz_r
  have h1ts : 0 < 1 - ts := by linarith
  have hnn1 := he.side_cycSucc_nonneg r s
  have hnn2 := he.side_cycSucc_nonneg r (cycSucc s)
  have hs_z : side (e r) (e (cycSucc r)) (e s) = 0 := by nlinarith
  have hs_eq_cs : s = cycSucc r := by
    by_contra hne
    exact absurd hs_z (ne_of_gt (he.side_cycSucc_pos r s (Ne.symm hrs) hne))
  have hts_zero : ts = 0 := by
    by_contra hts_ne
    have hts_pos : 0 < ts := lt_of_le_of_ne hts0 (Ne.symm hts_ne)
    have hcs_z : side (e r) (e (cycSucc r)) (e (cycSucc s)) = 0 := by nlinarith
    have hcs_ne_r : cycSucc s ≠ r := by
      intro h
      have h1 := congrArg Fin.val hs_eq_cs
      have h2 := congrArg Fin.val h
      dsimp [cycSucc] at h1 h2
      by_cases hr_lt : r.1 + 1 < m <;> by_cases hs_lt : s.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hr_lt] at h1; rw [Nat.mod_eq_of_lt hs_lt] at h2; omega
      · rw [Nat.mod_eq_of_lt hr_lt] at h1; rw [show s.1 + 1 = m by omega, Nat.mod_self] at h2; omega
      · rw [show r.1 + 1 = m by omega, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hs_lt] at h2; omega
      · omega
    have hcs_ne_cs : cycSucc s ≠ cycSucc r := by
      rw [← hs_eq_cs]
      intro h; have heq := congrArg Fin.val h; dsimp [cycSucc] at heq
      by_cases hs_lt : s.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hs_lt] at heq; omega
      · rw [show s.1 + 1 = m by omega, Nat.mod_self] at heq; omega
    exact absurd hcs_z (ne_of_gt (he.side_cycSucc_pos r (cycSucc s) hcs_ne_r hcs_ne_cs))
  have hw_eq_es : w = e (cycSucc r) := by
    rw [hws, show edgeParam (e s) (e (cycSucc s)) w = 0 from hts_zero, hs_eq_cs]; simp
  have her_ne : e r ≠ e (cycSucc r) := hinj.ne (by rw [← hs_eq_cs]; exact hrs)
  have hparam1 : tr = 1 := by
    dsimp [tr]; rw [hw_eq_es]
    simpa using edgeParam_of_affine her_ne 1
  linarith

lemma exists_halfOpenEdge_of_boundary {m : ℕ} {e : Fin m → P}
    (hm : 3 ≤ m) (he : IsStrictConvexPoly m e) {w : P}
    (hw_closed : InClosedPoly m e w) (hw_not_open : ¬ InOpenPoly m e w) :
    ∃ r : Fin m, inHalfOpenEdge (e r) (e (cycSucc r)) w := by
  unfold InOpenPoly at hw_not_open
  push Not at hw_not_open
  obtain ⟨r₀, hr₀_le⟩ := hw_not_open
  have hz : side (e r₀) (e (cycSucc r₀)) w = 0 := le_antisymm hr₀_le (hw_closed r₀)
  obtain ⟨t, ht0, ht1, hw_eq⟩ := mem_segment_of_inClosedPoly_side_zero hm he hw_closed hz
  have hinj := he.injective hm
  have hr_ne : ∀ r : Fin m, e r ≠ e (cycSucc r) := fun r => hinj.ne (by
    intro h; have heq := congrArg Fin.val h; dsimp [cycSucc] at heq
    by_cases hr : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hr] at heq; omega
    · rw [show r.1 + 1 = m by omega, Nat.mod_self] at heq; omega)
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
  · simp only [sub_self, zero_smul, one_smul, zero_add] at hw_eq
    subst hw_eq
    exact ⟨cycSucc r₀, inHalfOpenEdge_self _ _⟩
  · refine ⟨r₀, ?_⟩
    unfold inHalfOpenEdge
    have hp_eq : edgeParam (e r₀) (e (cycSucc r₀)) w = t := by
      rw [hw_eq]; exact edgeParam_of_affine (hr_ne r₀) t
    rw [hp_eq]
    exact ⟨ht0, ht_lt1, hw_eq⟩

structure LayerPoly (T A : Finset P) where
  N : ℕ
  hN : 3 ≤ N
  p : Fin N → P
  hp_inj : Function.Injective p
  hA_eq : A = (by classical exact Finset.univ.image p)
  hAT : A ⊆ T
  hconv_eq : convexHull ℝ ((A : Finset P) : Set P) = convexHull ℝ ((T : Finset P) : Set P)
  hclosed_iff : ∀ w : P, w ∈ convexHull ℝ ((T : Finset P) : Set P) ↔ InClosedPoly N p w
  hopen_sdiff : (by classical exact T \ A) = (by classical exact T.filter (fun w => InOpenPoly N p w))
  hweak : ∀ i j k : Fin N, i < j → j < k → 0 ≤ side (p i) (p j) (p k)
  harc_empty : ∀ u : Fin N, ∀ w ∈ T, w ∉ openSegment ℝ (p u) (p (cycSucc u))
  harc_cover : ∀ w : P, InClosedPoly N p w → ¬ InOpenPoly N p w →
    ∃ u : Fin N, w ∈ segment ℝ (p u) (p (cycSucc u))
  harc_disj_open : ∀ u v : Fin N, u ≠ v →
    Disjoint (openSegment ℝ (p u) (p (cycSucc u))) (openSegment ℝ (p v) (p (cycSucc v)))

lemma tri_affine_nonneg {e0 e1 f0 f1 g0 g1 : P} {t u v : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h000 : 0 ≤ side e0 f0 g0) (h001 : 0 ≤ side e0 f0 g1)
    (h010 : 0 ≤ side e0 f1 g0) (h011 : 0 ≤ side e0 f1 g1)
    (h100 : 0 ≤ side e1 f0 g0) (h101 : 0 ≤ side e1 f0 g1)
    (h110 : 0 ≤ side e1 f1 g0) (h111 : 0 ≤ side e1 f1 g1) :
    0 ≤ side ((1 - t) • e0 + t • e1) ((1 - u) • f0 + u • f1) ((1 - v) • g0 + v • g1) := by
  rw [side_affine1 (by ring),
    side_affine2 (by ring), side_affine2 (by ring),
    side_affine3 (by ring), side_affine3 (by ring),
    side_affine3 (by ring), side_affine3 (by ring)]
  have ht1' : 0 ≤ 1 - t := by linarith
  have hu1' : 0 ≤ 1 - u := by linarith
  have hv1' : 0 ≤ 1 - v := by linarith
  positivity

lemma exists_layerPoly {T : Finset P}
    (hnc : ¬ Collinear ℝ (T : Set P)) : Nonempty (LayerPoly T (hullBoundary T)) := by
  classical
  obtain ⟨hm, e, he_inj, he_img, he_sc⟩ := exists_strictConvex_ordering_extremePoints hnc
  let m := (extremePoints T).card
  have hr_ne : ∀ r : Fin m, e r ≠ e (cycSucc r) := fun r => he_inj.ne (by
    intro h; have heq := congrArg Fin.val h; dsimp [cycSucc] at heq
    by_cases hr : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hr] at heq; omega
    · rw [show r.1 + 1 = m by omega, Nat.mod_self] at heq; omega)
  let A := hullBoundary T
  have hT_inClosed : ∀ x ∈ T, InClosedPoly m e x := by
    intro x hx
    rw [inClosedPoly_iff_mem_convexHull hm he_sc, he_img, extremePoints_hull_eq]
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
  have hsupp_iff : ∀ a b : P,
      IsSupportingEdge (extremePoints T) a b ↔ ∃ r : Fin m, a = e r ∧ b = e (cycSucc r) := by
    intro a b
    conv_lhs => rw [← he_img]
    exact isSupportingEdge_iff_cycSucc hm he_sc
  have hA_iff : ∀ x : P, x ∈ A ↔ x ∈ T ∧ ¬ InOpenPoly m e x := by
    intro x
    simp only [A, hullBoundary, Finset.mem_filter]
    refine and_congr_right fun _ => not_congr ?_
    constructor
    · intro h r
      exact h (e r) (e (cycSucc r)) ((hsupp_iff _ _).mpr ⟨r, rfl, rfl⟩)
    · intro h a b hsupp
      obtain ⟨r, rfl, rfl⟩ := (hsupp_iff a b).mp hsupp
      exact h r
  have hEA : extremePoints T ⊆ A := by
    intro v hv
    have hvT : v ∈ T := (Finset.mem_filter.mp hv).1
    rw [← he_img] at hv
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hv
    rw [hA_iff]
    refine ⟨hvT, fun hopen => ?_⟩
    have := hopen r
    rw [side_self_mid] at this; linarith
  have hex_edge : ∀ x : P, ∃ r : Fin m, x ∈ A → inHalfOpenEdge (e r) (e (cycSucc r)) x := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨r, hr⟩ := exists_halfOpenEdge_of_boundary hm he_sc
        (hT_inClosed x ((hA_iff x).mp hx).1) ((hA_iff x).mp hx).2
      exact ⟨r, fun _ => hr⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hx⟩
  choose edgeIdx hedgeIdx_spec using hex_edge
  have hedgeIdx_eq : ∀ {x : P} (hx : x ∈ A) (r : Fin m),
      inHalfOpenEdge (e r) (e (cycSucc r)) x → edgeIdx x = r :=
    fun hx r hr => halfOpenEdge_unique hm he_sc (hedgeIdx_spec _ hx) hr
  have hex_bKey : ∃ bKey : P → ℝ, ∀ x : P,
      bKey x = ((edgeIdx x).1 : ℝ) + edgeParam (e (edgeIdx x)) (e (cycSucc (edgeIdx x))) x :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨bKey, hbKey_def⟩ := hex_bKey
  have hbKey_er : ∀ r : Fin m, e r ∈ A ∧ edgeIdx (e r) = r ∧ bKey (e r) = (r.1 : ℝ) := by
    intro r
    have herA : e r ∈ A := hEA (by rw [← he_img]; exact Finset.mem_image_of_mem e (Finset.mem_univ r))
    have hidx : edgeIdx (e r) = r := hedgeIdx_eq herA r (inHalfOpenEdge_self _ _)
    refine ⟨herA, hidx, ?_⟩
    rw [hbKey_def, hidx, edgeParam_self_left, add_zero]
  have hbKey_bounds : ∀ x ∈ A,
      ((edgeIdx x).1 : ℝ) ≤ bKey x ∧ bKey x < ((edgeIdx x).1 : ℝ) + 1 := by
    intro x hx
    have hsp := hedgeIdx_spec x hx
    rw [hbKey_def]
    exact ⟨by linarith [hsp.1], by linarith [hsp.2.1]⟩
  have hbKey_lt_iff : ∀ x ∈ A, ∀ y ∈ A,
      bKey x < bKey y ↔
        edgeIdx x < edgeIdx y ∨
          (edgeIdx x = edgeIdx y ∧
            edgeParam (e (edgeIdx x)) (e (cycSucc (edgeIdx x))) x <
              edgeParam (e (edgeIdx y)) (e (cycSucc (edgeIdx y))) y) := by
    intro x hx y hy
    obtain ⟨hx_lo, hx_hi⟩ := hbKey_bounds x hx
    obtain ⟨hy_lo, hy_hi⟩ := hbKey_bounds y hy
    constructor
    · intro hlt
      rcases lt_trichotomy (edgeIdx x) (edgeIdx y) with hidx_lt | hidx_eq | hidx_gt
      · exact Or.inl hidx_lt
      · right; refine ⟨hidx_eq, ?_⟩
        rw [hbKey_def x, hbKey_def y, hidx_eq] at hlt
        rw [hidx_eq]; linarith
      · exfalso
        have hnat : (edgeIdx y).1 + 1 ≤ (edgeIdx x).1 := hidx_gt
        have hcast : ((edgeIdx y).1 : ℝ) + 1 ≤ ((edgeIdx x).1 : ℝ) := by exact_mod_cast hnat
        linarith
    · rintro (hidx_lt | ⟨hidx_eq, hparam_lt⟩)
      · have hnat : (edgeIdx x).1 + 1 ≤ (edgeIdx y).1 := hidx_lt
        have hcast : ((edgeIdx x).1 : ℝ) + 1 ≤ ((edgeIdx y).1 : ℝ) := by exact_mod_cast hnat
        linarith
      · rw [hbKey_def x, hbKey_def y]
        rw [hidx_eq] at hparam_lt ⊢
        linarith
  have hbKey_inj : ∀ x ∈ A, ∀ y ∈ A, bKey x = bKey y → x = y := by
    intro x hx y hy heq
    have hidx : edgeIdx x = edgeIdx y := by
      rcases lt_trichotomy (edgeIdx x) (edgeIdx y) with hlt | h | hgt
      · have := (hbKey_lt_iff x hx y hy).mpr (Or.inl hlt); linarith
      · exact h
      · have := (hbKey_lt_iff y hy x hx).mpr (Or.inl hgt); linarith
    have hp_eq : edgeParam (e (edgeIdx x)) (e (cycSucc (edgeIdx x))) x =
        edgeParam (e (edgeIdx y)) (e (cycSucc (edgeIdx y))) y := by
      rw [hbKey_def x, hbKey_def y, hidx] at heq
      rw [hidx]; linarith
    have hsp_x := (hedgeIdx_spec x hx).2.2
    have hsp_y := (hedgeIdx_spec y hy).2.2
    rw [hsp_x, hsp_y, hp_eq, hidx]
  let N := A.card
  have hN : 3 ≤ N := le_trans hm (Finset.card_le_card hEA)
  have himg_rk := image_finsetRank_eq_range hbKey_inj
  have hex_p : ∀ i : Fin N, ∃ x : P, x ∈ A ∧ finsetRank A bKey x = i.1 := by
    intro i
    have hmem : i.1 ∈ A.image (finsetRank A bKey) := by
      rw [himg_rk, Finset.mem_range]; exact i.2
    obtain ⟨x, hx, hrk⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx, hrk⟩
  choose p hp_mem hp_rk using hex_p
  have hp_inj : Function.Injective p := by
    intro i j hij
    have hrk := congrArg (finsetRank A bKey) hij
    rw [hp_rk, hp_rk] at hrk
    exact Fin.ext hrk
  have hp_lt_iff : ∀ i j : Fin N, i < j ↔ bKey (p i) < bKey (p j) := by
    intro i j
    rw [← finsetRank_lt_iff hbKey_inj (hp_mem i) (hp_mem j), hp_rk, hp_rk, Fin.lt_def]
  have hA_eq : A = Finset.univ.image p := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hp_mem i
    · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  have hp0_eq_e0 : p ⟨0, by omega⟩ = e ⟨0, by omega⟩ := by
    obtain ⟨he0A, _, hb0⟩ := hbKey_er ⟨0, by omega⟩
    apply hbKey_inj _ (hp_mem ⟨0, by omega⟩) _ he0A
    rcases lt_trichotomy (bKey (p ⟨0, by omega⟩)) (bKey (e ⟨0, by omega⟩)) with hlt | heq | hgt
    · obtain ⟨hlo, _⟩ := hbKey_bounds (p ⟨0, by omega⟩) (hp_mem ⟨0, by omega⟩)
      rw [hb0] at hlt
      change bKey (p ⟨0, by omega⟩) < ((0 : ℕ) : ℝ) at hlt
      push_cast at hlt
      have hnn : (0 : ℝ) ≤ ((edgeIdx (p ⟨0, by omega⟩)).1 : ℝ) := Nat.cast_nonneg _
      linarith
    · exact heq
    · have hrk := finsetRank_strictMono he0A hgt
      rw [hp_rk] at hrk
      dsimp only at hrk
      omega
  have harc_sub : ∀ u : Fin N,
      let r := edgeIdx (p u)
      let tu := edgeParam (e r) (e (cycSucc r)) (p u)
      ∃ su : ℝ, tu < su ∧ su ≤ 1 ∧ (u.1 + 1 = N → su = 1) ∧
        p (cycSucc u) = (1 - su) • e r + su • e (cycSucc r) ∧
        ∀ x ∈ A, ¬ ((r.1 : ℝ) + tu < bKey x ∧ bKey x < (r.1 : ℝ) + su) := by
    intro u
    let r := edgeIdx (p u)
    let tu := edgeParam (e r) (e (cycSucc r)) (p u)
    obtain ⟨htu0, htu1, hpu_eq⟩ := hedgeIdx_spec (p u) (hp_mem u)
    have hb_pu : bKey (p u) = (r.1 : ℝ) + tu := hbKey_def (p u)
    by_cases hu_lt : u.1 + 1 < N
    · have hcs_u : cycSucc u = ⟨u.1 + 1, hu_lt⟩ := by
        ext; dsimp [cycSucc]; exact Nat.mod_eq_of_lt hu_lt
      let u1 : Fin N := ⟨u.1 + 1, hu_lt⟩
      have hb_lt : bKey (p u) < bKey (p u1) := (hp_lt_iff u u1).mp (by change u.1 < u.1 + 1; omega)
      have hno_between : ∀ x ∈ A, ¬ (bKey (p u) < bKey x ∧ bKey x < bKey (p u1)) := by
        intro x hx ⟨h1, h2⟩
        rw [hA_eq] at hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        have hk1 : u < k := (hp_lt_iff u k).mpr h1
        have hk2 : k < u1 := (hp_lt_iff k u1).mpr h2
        have : u.1 < k.1 := hk1
        have : k.1 < u.1 + 1 := hk2
        omega
      by_cases hr_lt : r.1 + 1 < m
      · let r1 : Fin m := ⟨r.1 + 1, hr_lt⟩
        obtain ⟨her1A, _, hb_er1⟩ := hbKey_er r1
        have hb_pu_lt_r1 : bKey (p u) < bKey (e r1) := by
          rw [hb_pu, hb_er1]; change (r.1 : ℝ) + tu < ((r.1 + 1 : ℕ) : ℝ); push_cast; linarith
        have hb_u1_le_r1 : bKey (p u1) ≤ bKey (e r1) := by
          by_contra hgt
          exact hno_between (e r1) her1A ⟨hb_pu_lt_r1, lt_of_not_ge hgt⟩
        rcases eq_or_lt_of_le hb_u1_le_r1 with heq_r1 | hlt_r1
        · have hpu1_eq : p u1 = e r1 := hbKey_inj _ (hp_mem u1) _ her1A heq_r1
          have hcs_r : cycSucc r = r1 := by
            ext; dsimp [cycSucc, r1]; exact Nat.mod_eq_of_lt hr_lt
          refine ⟨1, htu1, le_rfl, fun _ => rfl, ?_, ?_⟩
          · rw [hcs_u, hpu1_eq, hcs_r]; simp
          · intro x hx ⟨h1, h2⟩
            apply hno_between x hx
            have hbr1 : bKey (e r1) = (r.1 : ℝ) + 1 := by
              rw [hb_er1]; change ((r.1 + 1 : ℕ) : ℝ) = _; push_cast; rfl
            exact ⟨by linarith, by linarith⟩
        · have hbr1 : bKey (e r1) = (r.1 : ℝ) + 1 := by
            rw [hb_er1]; change ((r.1 + 1 : ℕ) : ℝ) = _; push_cast; rfl
          have hidx_u1 : edgeIdx (p u1) = r := by
            rcases (hbKey_lt_iff (p u) (hp_mem u) (p u1) (hp_mem u1)).mp hb_lt with hidx_gt | ⟨heq, _⟩
            · exfalso
              obtain ⟨hlo, _⟩ := hbKey_bounds (p u1) (hp_mem u1)
              have hnat : r.1 + 1 ≤ (edgeIdx (p u1)).1 := hidx_gt
              have hcast : (r.1 : ℝ) + 1 ≤ ((edgeIdx (p u1)).1 : ℝ) := by exact_mod_cast hnat
              linarith
            · exact heq.symm
          let su := edgeParam (e r) (e (cycSucc r)) (p u1)
          obtain ⟨_, hsu1, hpu1_eq⟩ := hedgeIdx_spec (p u1) (hp_mem u1)
          rw [hidx_u1] at hpu1_eq hsu1
          have hb_pu1 : bKey (p u1) = (r.1 : ℝ) + su := by
            rw [hbKey_def, hidx_u1]
          refine ⟨su, by linarith, hsu1.le, fun h => by omega, by rw [hcs_u]; exact hpu1_eq, ?_⟩
          intro x hx ⟨h1, h2⟩
          exact hno_between x hx ⟨by linarith, by linarith⟩
      · have hrm : r.1 + 1 = m := by omega
        have hidx_u1 : edgeIdx (p u1) = r := by
          rcases (hbKey_lt_iff (p u) (hp_mem u) (p u1) (hp_mem u1)).mp hb_lt with hidx_gt | ⟨heq, _⟩
          · exfalso; have := (edgeIdx (p u1)).2; omega
          · exact heq.symm
        let su := edgeParam (e r) (e (cycSucc r)) (p u1)
        obtain ⟨_, hsu1, hpu1_eq⟩ := hedgeIdx_spec (p u1) (hp_mem u1)
        rw [hidx_u1] at hpu1_eq hsu1
        have hb_pu1 : bKey (p u1) = (r.1 : ℝ) + su := by rw [hbKey_def, hidx_u1]
        refine ⟨su, by linarith, hsu1.le, fun h => by omega, by rw [hcs_u]; exact hpu1_eq, ?_⟩
        intro x hx ⟨h1, h2⟩
        exact hno_between x hx ⟨by linarith, by linarith⟩
    · have hum : u.1 + 1 = N := by omega
      have hcs_u : cycSucc u = ⟨0, by omega⟩ := by
        ext; dsimp [cycSucc]; rw [hum, Nat.mod_self]
      obtain ⟨hem1A, _, hb_em1⟩ := hbKey_er ⟨m - 1, by omega⟩
      have hb_max : ∀ x ∈ A, bKey x ≤ bKey (p u) := by
        intro x hx
        rw [hA_eq] at hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        rcases eq_or_lt_of_le (show k.1 ≤ u.1 by omega) with heq | hlt
        · rw [show k = u from Fin.ext heq]
        · exact ((hp_lt_iff k u).mp hlt).le
      have hle_m1 := hb_max (e ⟨m - 1, by omega⟩) hem1A
      rw [hb_em1] at hle_m1
      change ((m - 1 : ℕ) : ℝ) ≤ bKey (p u) at hle_m1
      obtain ⟨_, hhi_u⟩ := hbKey_bounds (p u) (hp_mem u)
      have hr_eq_m1 : r = ⟨m - 1, by omega⟩ := by
        by_contra hne
        have hlt_m1 : r.1 + 1 ≤ m - 1 := by
          have : r.1 ≠ m - 1 := fun h => hne (Fin.ext h)
          have := r.2; omega
        have hcast : (r.1 : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hlt_m1
        linarith
      have hcs_r : cycSucc r = ⟨0, by omega⟩ := by
        ext; dsimp [cycSucc]; rw [hr_eq_m1]; dsimp
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      refine ⟨1, htu1, le_rfl, fun _ => rfl, ?_, ?_⟩
      · rw [hcs_u, hp0_eq_e0, hcs_r]; simp
      · intro x hx ⟨h1, _⟩
        have := hb_max x hx
        linarith
  have harc_pos_scale : ∀ u : Fin N, ∃ r : Fin m, ∃ δ : ℝ, 0 < δ ∧ r = edgeIdx (p u) ∧
      ∀ w : P, side (p u) (p (cycSucc u)) w = δ * side (e r) (e (cycSucc r)) w := by
    intro u
    let r := edgeIdx (p u)
    let tu := edgeParam (e r) (e (cycSucc r)) (p u)
    have hpu_eq := (hedgeIdx_spec (p u) (hp_mem u)).2.2
    obtain ⟨su, htu_lt, _, _, hpu1_eq, _⟩ := harc_sub u
    refine ⟨r, su - tu, by linarith, rfl, fun w => ?_⟩
    rw [hpu_eq, hpu1_eq]
    unfold side
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have harc_covers_r : ∀ r : Fin m, ∃ u : Fin N, edgeIdx (p u) = r := by
    intro r
    obtain ⟨herA, hidx, _⟩ := hbKey_er r
    rw [hA_eq] at herA
    obtain ⟨u, -, heq⟩ := Finset.mem_image.mp herA
    exact ⟨u, heq.symm ▸ hidx⟩
  have hClosed_equiv : ∀ w : P, InClosedPoly N p w ↔ InClosedPoly m e w := by
    intro w
    constructor
    · intro hw r
      obtain ⟨u, rfl⟩ := harc_covers_r r
      obtain ⟨r', δ, hδ, hr', hsc⟩ := harc_pos_scale u
      subst hr'
      have h := hw u; rw [hsc] at h; nlinarith
    · intro hw u
      obtain ⟨r, δ, hδ, _, hsc⟩ := harc_pos_scale u
      rw [hsc]; exact mul_nonneg hδ.le (hw r)
  have hOpen_equiv : ∀ w : P, InOpenPoly N p w ↔ InOpenPoly m e w := by
    intro w
    constructor
    · intro hw r
      obtain ⟨u, rfl⟩ := harc_covers_r r
      obtain ⟨r', δ, hδ, hr', hsc⟩ := harc_pos_scale u
      subst hr'
      have h := hw u; rw [hsc] at h; nlinarith
    · intro hw u
      obtain ⟨r, δ, hδ, _, hsc⟩ := harc_pos_scale u
      rw [hsc]; exact mul_pos hδ (hw r)
  have hconv_eq : convexHull ℝ ((A : Finset P) : Set P) =
      convexHull ℝ ((T : Finset P) : Set P) := by
    apply Set.Subset.antisymm
    · exact convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ T))
    · rw [← extremePoints_hull_eq T]
      exact convexHull_mono (Finset.coe_subset.mpr hEA)
  refine ⟨
    { N := N
      hN := hN
      p := p
      hp_inj := hp_inj
      hA_eq := hA_eq
      hAT := Finset.filter_subset _ T
      hconv_eq := hconv_eq
      hclosed_iff := fun w => by
        rw [hClosed_equiv, inClosedPoly_iff_mem_convexHull hm he_sc, he_img, extremePoints_hull_eq]
      hopen_sdiff := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_filter, hA_iff, hOpen_equiv]
        tauto
      hweak := ?_
      harc_empty := ?_
      harc_cover := ?_
      harc_disj_open := ?_ }⟩
  · intro i j k hij hjk
    let ri := edgeIdx (p i)
    let rj := edgeIdx (p j)
    let rk := edgeIdx (p k)
    let ti := edgeParam (e ri) (e (cycSucc ri)) (p i)
    let tj := edgeParam (e rj) (e (cycSucc rj)) (p j)
    let tk := edgeParam (e rk) (e (cycSucc rk)) (p k)
    obtain ⟨hti0, hti1, hpi_eq⟩ := hedgeIdx_spec (p i) (hp_mem i)
    obtain ⟨htj0, htj1, hpj_eq⟩ := hedgeIdx_spec (p j) (hp_mem j)
    obtain ⟨htk0, htk1, hpk_eq⟩ := hedgeIdx_spec (p k) (hp_mem k)
    have hbij := (hbKey_lt_iff (p i) (hp_mem i) (p j) (hp_mem j)).mp ((hp_lt_iff i j).mp hij)
    have hbjk := (hbKey_lt_iff (p j) (hp_mem j) (p k) (hp_mem k)).mp ((hp_lt_iff j k).mp hjk)
    by_cases hrij : ri = rj
    · have hlt_t : ti < tj := by
        rcases hbij with hlt | ⟨_, ht⟩
        · exact absurd hrij (ne_of_lt hlt)
        · exact ht
      have hscale : side (p i) (p j) (p k) =
          (tj - ti) * side (e ri) (e (cycSucc ri)) (p k) := by
        have hpi_eq' : p i = (1 - ti) • e rj + ti • e (cycSucc rj) := by
          dsimp only [ri, rj, ti] at hrij ⊢; rw [← hrij]; exact hpi_eq
        have hpj_eq' : p j = (1 - tj) • e rj + tj • e (cycSucc rj) := hpj_eq
        change side (p i) (p j) (p k) = (tj - ti) * side (e ri) (e (cycSucc ri)) (p k)
        rw [hrij, hpi_eq', hpj_eq']
        unfold side
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hscale]
      exact mul_nonneg (by linarith) (hT_inClosed (p k) ((Finset.filter_subset _ T) (hp_mem k)) ri)
    · by_cases hrjk : rj = rk
      · have hlt_t : tj < tk := by
          rcases hbjk with hlt | ⟨_, ht⟩
          · exact absurd hrjk (ne_of_lt hlt)
          · exact ht
        have hscale : side (p j) (p k) (p i) =
            (tk - tj) * side (e rj) (e (cycSucc rj)) (p i) := by
          have hpj_eq' : p j = (1 - tj) • e rk + tj • e (cycSucc rk) := by
            dsimp only [rj, rk, tj] at hrjk ⊢; rw [← hrjk]; exact hpj_eq
          have hpk_eq' : p k = (1 - tk) • e rk + tk • e (cycSucc rk) := hpk_eq
          change side (p j) (p k) (p i) = (tk - tj) * side (e rj) (e (cycSucc rj)) (p i)
          rw [hrjk, hpj_eq', hpk_eq']
          unfold side
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [← side_rot (p i) (p j) (p k), hscale]
        exact mul_nonneg (by linarith) (hT_inClosed (p i) ((Finset.filter_subset _ T) (hp_mem i)) rj)
      · have hri_lt_rj : ri < rj := hbij.resolve_right (fun h => hrij h.1)
        have hrj_lt_rk : rj < rk := hbjk.resolve_right (fun h => hrjk h.1)
        have hcorner_nn : ∀ a ∈ ({ri, cycSucc ri} : Finset (Fin m)),
            ∀ b ∈ ({rj, cycSucc rj} : Finset (Fin m)),
            ∀ c ∈ ({rk, cycSucc rk} : Finset (Fin m)),
            0 ≤ side (e a) (e b) (e c) := by
          intro a ha b hb c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
          have ha_le_b : a ≤ b := by
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact hri_lt_rj.le
            · have hcs : (cycSucc rj).1 = rj.1 + 1 :=
                Nat.mod_eq_of_lt (by have : rj.1 < rk.1 := hrj_lt_rk; have := rk.2; omega)
              rw [Fin.le_def, hcs]; have : ri.1 < rj.1 := hri_lt_rj; omega
            · have hcs : (cycSucc ri).1 = ri.1 + 1 :=
                Nat.mod_eq_of_lt (by have : ri.1 < rj.1 := hri_lt_rj; have := rj.2; omega)
              rw [Fin.le_def, hcs]; have : ri.1 < rj.1 := hri_lt_rj; omega
            · have hcs1 : (cycSucc ri).1 = ri.1 + 1 :=
                Nat.mod_eq_of_lt (by have : ri.1 < rj.1 := hri_lt_rj; have := rj.2; omega)
              have hcs2 : (cycSucc rj).1 = rj.1 + 1 :=
                Nat.mod_eq_of_lt (by have : rj.1 < rk.1 := hrj_lt_rk; have := rk.2; omega)
              rw [Fin.le_def, hcs1, hcs2]; have : ri.1 < rj.1 := hri_lt_rj; omega
          by_cases hab_eq : a = b
          · subst hab_eq; simp [side_self_left]
          · have hab_lt : a < b := lt_of_le_of_ne ha_le_b hab_eq
            rcases hc with rfl | rfl
            · have hbc_le : b ≤ rk := by
                rcases hb with rfl | rfl
                · exact hrj_lt_rk.le
                · have hcs : (cycSucc rj).1 = rj.1 + 1 :=
                    Nat.mod_eq_of_lt (by have : rj.1 < rk.1 := hrj_lt_rk; have := rk.2; omega)
                  rw [Fin.le_def, hcs]; have : rj.1 < rk.1 := hrj_lt_rk; omega
              by_cases hbc_eq : b = rk
              · subst hbc_eq; simp [side_self_right]
              · exact (he_sc a b rk hab_lt (lt_of_le_of_ne hbc_le hbc_eq)).le
            · by_cases hrk_lt : rk.1 + 1 < m
              · have hcs_k : (cycSucc rk).1 = rk.1 + 1 := Nat.mod_eq_of_lt hrk_lt
                have hbc_lt : b < cycSucc rk := by
                  rcases hb with rfl | rfl
                  · rw [Fin.lt_def, hcs_k]; have : rj.1 < rk.1 := hrj_lt_rk; omega
                  · have hcs_j : (cycSucc rj).1 = rj.1 + 1 :=
                      Nat.mod_eq_of_lt (by have : rj.1 < rk.1 := hrj_lt_rk; omega)
                    rw [Fin.lt_def, hcs_j, hcs_k]; have : rj.1 < rk.1 := hrj_lt_rk; omega
                exact (he_sc a b (cycSucc rk) hab_lt hbc_lt).le
              · have hcs_k0 : cycSucc rk = ⟨0, by omega⟩ := by
                  ext; dsimp [cycSucc]; rw [show rk.1 + 1 = m by omega, Nat.mod_self]
                rw [hcs_k0]
                by_cases ha0 : a = ⟨0, by omega⟩
                · rw [ha0, side_self_mid]
                · rw [side_rot (e ⟨0, by omega⟩) (e a) (e b)]
                  exact (he_sc ⟨0, by omega⟩ a b
                    (by change 0 < a.1; have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h); omega) hab_lt).le
        change 0 ≤ side (p i) (p j) (p k)
        rw [hpi_eq, hpj_eq, hpk_eq]
        exact tri_affine_nonneg hti0 hti1.le htj0 htj1.le htk0 htk1.le
          (hcorner_nn ri (by simp) rj (by simp) rk (by simp))
          (hcorner_nn ri (by simp) rj (by simp) (cycSucc rk) (by simp))
          (hcorner_nn ri (by simp) (cycSucc rj) (by simp) rk (by simp))
          (hcorner_nn ri (by simp) (cycSucc rj) (by simp) (cycSucc rk) (by simp))
          (hcorner_nn (cycSucc ri) (by simp) rj (by simp) rk (by simp))
          (hcorner_nn (cycSucc ri) (by simp) rj (by simp) (cycSucc rk) (by simp))
          (hcorner_nn (cycSucc ri) (by simp) (cycSucc rj) (by simp) rk (by simp))
          (hcorner_nn (cycSucc ri) (by simp) (cycSucc rj) (by simp) (cycSucc rk) (by simp))
  · intro u w hwT hw_seg
    let r := edgeIdx (p u)
    let tu := edgeParam (e r) (e (cycSucc r)) (p u)
    have hpu_eq := (hedgeIdx_spec (p u) (hp_mem u)).2.2
    obtain ⟨htu0, _⟩ := hedgeIdx_spec (p u) (hp_mem u)
    obtain ⟨su, htu_lt, hsu_le1, _, hpu1_eq, hno_bet⟩ := harc_sub u
    obtain ⟨α, β, hα, hβ, hαβ, hw_eq⟩ := hw_seg
    let tw := α * tu + β * su
    have htw_gt : tu < tw := by dsimp only [tw]; nlinarith
    have htw_lt : tw < su := by dsimp only [tw]; nlinarith
    have htw0 : 0 ≤ tw := by linarith
    have htw1 : tw < 1 := by linarith
    have hw_edge : w = (1 - tw) • e r + tw • e (cycSucc r) := by
      have hβ_eq : β = 1 - α := by linarith
      rw [← hw_eq, hpu_eq, hpu1_eq]
      dsimp only [tu, tw, r]
      rw [hβ_eq]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hw_ho : inHalfOpenEdge (e r) (e (cycSucc r)) w := by
      unfold inHalfOpenEdge
      have hp_w : edgeParam (e r) (e (cycSucc r)) w = tw := by
        rw [hw_edge]; exact edgeParam_of_affine (hr_ne r) tw
      rw [hp_w]; exact ⟨htw0, htw1, hw_edge⟩
    have hwA : w ∈ A := by
      rw [hA_iff]
      refine ⟨hwT, fun hopen => ?_⟩
      have h := hopen r
      rw [hw_edge, side_affine3 (by ring), side_self_mid, side_self_right] at h
      linarith
    have hidx_w : edgeIdx w = r := hedgeIdx_eq hwA r hw_ho
    have hbw : bKey w = (r.1 : ℝ) + tw := by
      rw [hbKey_def, hidx_w, hw_edge, edgeParam_of_affine (hr_ne r) tw]
    exact hno_bet w hwA ⟨by linarith, by linarith⟩
  · intro w hw_cl hw_nop
    rw [hClosed_equiv] at hw_cl
    rw [hOpen_equiv] at hw_nop
    obtain ⟨r, hho_w⟩ := exists_halfOpenEdge_of_boundary hm he_sc hw_cl hw_nop
    let tw := edgeParam (e r) (e (cycSucc r)) w
    rcases hho_w with ⟨htw0, htw1, hw_eq⟩
    let cand := Finset.univ.filter (fun u : Fin N => bKey (p u) ≤ (r.1 : ℝ) + tw)
    obtain ⟨herA, _, hb_er⟩ := hbKey_er r
    rw [hA_eq] at herA
    obtain ⟨u_er, -, hu_er_eq⟩ := Finset.mem_image.mp herA
    have hcand_ne : cand.Nonempty := ⟨u_er, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hu_er_eq, hb_er]; linarith⟩⟩
    obtain ⟨u, hu_cand, hu_max⟩ := Finset.exists_max_image cand (fun k => bKey (p k)) hcand_ne
    have hbu_le : bKey (p u) ≤ (r.1 : ℝ) + tw := (Finset.mem_filter.mp hu_cand).2
    have hbu_ge_r : (r.1 : ℝ) ≤ bKey (p u) := by
      have := hu_max u_er (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu_er_eq, hb_er]; linarith⟩)
      rw [hu_er_eq, hb_er] at this; exact this
    have hidx_u : edgeIdx (p u) = r := by
      obtain ⟨hlo, hhi⟩ := hbKey_bounds (p u) (hp_mem u)
      rcases lt_trichotomy (edgeIdx (p u)) r with hlt | heq | hgt
      · have hnat : (edgeIdx (p u)).1 + 1 ≤ r.1 := hlt
        have hcast : ((edgeIdx (p u)).1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hnat
        linarith
      · exact heq
      · have hnat : r.1 + 1 ≤ (edgeIdx (p u)).1 := hgt
        have hcast : (r.1 : ℝ) + 1 ≤ ((edgeIdx (p u)).1 : ℝ) := by exact_mod_cast hnat
        linarith
    let tu := edgeParam (e r) (e (cycSucc r)) (p u)
    have hpu_eq : p u = (1 - tu) • e r + tu • e (cycSucc r) := by
      have h := (hedgeIdx_spec (p u) (hp_mem u)).2.2
      rwa [hidx_u] at h
    have hb_pu : bKey (p u) = (r.1 : ℝ) + tu := by rw [hbKey_def, hidx_u]
    have htu_le_tw : tu ≤ tw := by linarith
    obtain ⟨su, htu_lt_su, hsu_le1, hsu_last, hpu1_eq, _⟩ := harc_sub u
    have htu_lt_su' : tu < su := by dsimp only [tu]; rwa [hidx_u] at htu_lt_su
    have hpu1_eq' : p (cycSucc u) = (1 - su) • e r + su • e (cycSucc r) := by rwa [hidx_u] at hpu1_eq
    have htw_le_su : tw ≤ su := by
      by_cases hu_lt : u.1 + 1 < N
      · let u1 : Fin N := ⟨u.1 + 1, hu_lt⟩
        have hcs_u : cycSucc u = u1 := by ext; dsimp [cycSucc, u1]; exact Nat.mod_eq_of_lt hu_lt
        rw [hcs_u] at hpu1_eq'
        have hbu1_gt : (r.1 : ℝ) + tw < bKey (p u1) := by
          by_contra hle
          have hu1_cand : u1 ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩
          have hle_max := hu_max u1 hu1_cand
          have hlt_u1 := (hp_lt_iff u u1).mp (by change u.1 < u.1 + 1; omega)
          linarith
        rcases eq_or_lt_of_le hsu_le1 with rfl | hsu_lt1
        · linarith
        · have hho_u1 : inHalfOpenEdge (e r) (e (cycSucc r)) (p u1) := by
            unfold inHalfOpenEdge
            have hp_u1 : edgeParam (e r) (e (cycSucc r)) (p u1) = su := by
              rw [hpu1_eq']; exact edgeParam_of_affine (hr_ne r) su
            rw [hp_u1]
            have htu0 : 0 ≤ tu := by have h := (hedgeIdx_spec (p u) (hp_mem u)).1; rwa [hidx_u] at h
            exact ⟨by linarith, hsu_lt1, hpu1_eq'⟩
          have hidx_u1 : edgeIdx (p u1) = r := hedgeIdx_eq (hp_mem u1) r hho_u1
          have hb_u1 : bKey (p u1) = (r.1 : ℝ) + su := by
            rw [hbKey_def, hidx_u1, hpu1_eq', edgeParam_of_affine (hr_ne r) su]
          linarith
      · have hsu1 : su = 1 := hsu_last (by omega)
        linarith
    refine ⟨u, ?_⟩
    let lam := (tw - tu) / (su - tu)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : 0 ≤ 1 - lam := by
      dsimp only [lam]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    refine ⟨1 - lam, lam, hlam1, hlam0, by ring, ?_⟩
    rw [hpu_eq, hpu1_eq', hw_eq]
    have hcoef : (1 - lam) * tu + lam * su = tw := by
      have hne : su - tu ≠ 0 := by linarith
      apply mul_right_cancel₀ hne
      dsimp only [lam]
      calc ((1 - (tw - tu) / (su - tu)) * tu + (tw - tu) / (su - tu) * su) * (su - tu)
          = tu * (su - tu) - (tw - tu) / (su - tu) * (su - tu) * tu +
              (tw - tu) / (su - tu) * (su - tu) * su := by ring
        _ = tu * (su - tu) - (tw - tu) * tu + (tw - tu) * su := by rw [div_mul_cancel₀ _ hne]
        _ = tw * (su - tu) := by ring
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (e (cycSucc r) k - e r k) * hcoef
  · intro u v huv
    rw [Set.disjoint_left]
    intro w hwu hwv
    let ru := edgeIdx (p u)
    let rv := edgeIdx (p v)
    let tu := edgeParam (e ru) (e (cycSucc ru)) (p u)
    let tv := edgeParam (e rv) (e (cycSucc rv)) (p v)
    obtain ⟨htu0, _, hpu_eq⟩ := hedgeIdx_spec (p u) (hp_mem u)
    obtain ⟨htv0, _, hpv_eq⟩ := hedgeIdx_spec (p v) (hp_mem v)
    obtain ⟨su, htu_lt_su, hsu_le1, _, hpu1_eq, hno_u⟩ := harc_sub u
    obtain ⟨sv, htv_lt_sv, hsv_le1, _, hpv1_eq, hno_v⟩ := harc_sub v
    obtain ⟨αu, βu, hαu, hβu, hαβu, hwu_eq⟩ := hwu
    obtain ⟨αv, βv, hαv, hβv, hαβv, hwv_eq⟩ := hwv
    let twu := αu * tu + βu * su
    let twv := αv * tv + βv * sv
    have htwu_in : tu < twu ∧ twu < su := ⟨by dsimp only [twu]; nlinarith, by dsimp only [twu]; nlinarith⟩
    have htwv_in : tv < twv ∧ twv < sv := ⟨by dsimp only [twv]; nlinarith, by dsimp only [twv]; nlinarith⟩
    have hwu_edge : w = (1 - twu) • e ru + twu • e (cycSucc ru) := by
      have hβu_eq : βu = 1 - αu := by linarith
      rw [← hwu_eq, hpu_eq, hpu1_eq]; dsimp only [tu, twu, ru]; rw [hβu_eq]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hwv_edge : w = (1 - twv) • e rv + twv • e (cycSucc rv) := by
      have hβv_eq : βv = 1 - αv := by linarith
      rw [← hwv_eq, hpv_eq, hpv1_eq]; dsimp only [tv, twv, rv]; rw [hβv_eq]
      ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hho_u : inHalfOpenEdge (e ru) (e (cycSucc ru)) w := by
      unfold inHalfOpenEdge
      rw [hwu_edge, edgeParam_of_affine (hr_ne ru) twu]
      exact ⟨by linarith, by linarith, rfl⟩
    have hho_v : inHalfOpenEdge (e rv) (e (cycSucc rv)) w := by
      unfold inHalfOpenEdge
      rw [hwv_edge, edgeParam_of_affine (hr_ne rv) twv]
      exact ⟨by linarith, by linarith, rfl⟩
    have hru_eq_rv : ru = rv := halfOpenEdge_unique hm he_sc hho_u hho_v
    have htw_eq : twu = twv := by
      have h1 : edgeParam (e ru) (e (cycSucc ru)) w = twu := by
        rw [hwu_edge]; exact edgeParam_of_affine (hr_ne ru) twu
      have h2 : edgeParam (e rv) (e (cycSucc rv)) w = twv := by
        rw [hwv_edge]; exact edgeParam_of_affine (hr_ne rv) twv
      rw [hru_eq_rv] at h1; linarith
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hb_uv := (hp_lt_iff u v).mp hlt
      have hb_pu : bKey (p u) = (ru.1 : ℝ) + tu := hbKey_def (p u)
      have hb_pv : bKey (p v) = (ru.1 : ℝ) + tv := by
        rw [hbKey_def (p v)]; dsimp only [tv, ru, rv] at hru_eq_rv ⊢; rw [hru_eq_rv]
      exact hno_u (p v) (hp_mem v) ⟨by linarith, by linarith⟩
    · have hb_vu := (hp_lt_iff v u).mp hgt
      have hb_pv : bKey (p v) = (rv.1 : ℝ) + tv := hbKey_def (p v)
      have hb_pu : bKey (p u) = (rv.1 : ℝ) + tu := by
        rw [hbKey_def (p u)]; dsimp only [tu, ru, rv] at hru_eq_rv ⊢; rw [hru_eq_rv]
      exact hno_v (p u) (hp_mem u) ⟨by linarith, by linarith⟩

/-! ### Section 5A: Layer Interface Helpers, Consecutive-Block Bound & Fan Disjointness -/

lemma LayerPoly.mem_A {T A : Finset P} (L : LayerPoly T A) (i : Fin L.N) : L.p i ∈ A := by
  classical
  have hmem : L.p i ∈ Finset.univ.image L.p := Finset.mem_image_of_mem L.p (Finset.mem_univ i)
  exact Eq.mp (congrArg (L.p i ∈ ·) L.hA_eq.symm) hmem

lemma LayerPoly.mem_T {T A : Finset P} (L : LayerPoly T A) (i : Fin L.N) : L.p i ∈ T :=
  L.hAT (L.mem_A i)

lemma LayerPoly.card_eq {T A : Finset P} (L : LayerPoly T A) : A.card = L.N := by
  classical
  calc A.card = (Finset.univ.image L.p).card := congrArg Finset.card L.hA_eq
    _ = L.N := by rw [Finset.card_image_of_injective _ L.hp_inj, Finset.card_fin]

lemma LayerPoly.inClosed_of_mem_T {T A : Finset P} (L : LayerPoly T A) {x : P} (hx : x ∈ T) :
    InClosedPoly L.N L.p x :=
  (L.hclosed_iff x).mp (subset_convexHull ℝ _ (Finset.mem_coe.mpr hx))

lemma LayerPoly.arc_ne {T A : Finset P} (L : LayerPoly T A) (u : Fin L.N) :
    L.p u ≠ L.p (cycSucc u) := by
  refine L.hp_inj.ne fun h => ?_
  have heq := congrArg Fin.val h
  dsimp [cycSucc] at heq
  have hN := L.hN
  by_cases hu : u.1 + 1 < L.N
  · rw [Nat.mod_eq_of_lt hu] at heq; omega
  · rw [show u.1 + 1 = L.N by omega, Nat.mod_self] at heq; omega

lemma LayerPoly.side_cycSucc_nonneg {T A : Finset P} (L : LayerPoly T A) (u i : Fin L.N) :
    0 ≤ side (L.p u) (L.p (cycSucc u)) (L.p i) :=
  L.inClosed_of_mem_T (L.mem_T i) u

lemma exists_five_strict_in_boundary_subset {T A B : Finset P} {ℓ : ℕ}
    (L : LayerPoly T A) (hBA : B ⊆ A) (hB_card : 4 * ℓ ≤ B.card) (hℓ : 4 ≤ ℓ)
    (hno_col : ¬ ∃ Q ⊆ B, Q.card = ℓ ∧ Collinear ℝ (Q : Set P)) :
    ∃ v : Fin 5 → P, (∀ i, v i ∈ B) ∧ IsStrictConvexPoly 5 v := by
  classical
  have hB_nc : ¬ Collinear ℝ (B : Set P) := by
    intro hcol
    obtain ⟨Q, hQB, hQ_card⟩ := Finset.exists_subset_card_eq (show ℓ ≤ B.card by omega)
    exact hno_col ⟨Q, hQB, hQ_card, hcol.subset (Finset.coe_subset.mpr hQB)⟩
  obtain ⟨hmB, eB, _, heB_img, heB_sc⟩ := exists_strictConvex_ordering_extremePoints hB_nc
  let mB := (extremePoints B).card
  have hB_in_edges : B ⊆ Finset.univ.biUnion
      (fun r : Fin mB => B.filter (fun x => side (eB r) (eB (cycSucc r)) x = 0)) := by
    intro x hxB
    have hxA : x ∈ A := hBA hxB
    have hxT : x ∈ T := L.hAT hxA
    have hx_not_openL : ¬ InOpenPoly L.N L.p x := by
      intro hopen
      have hmem_sdiff : x ∈ T \ A := by
        rw [L.hopen_sdiff]
        exact Finset.mem_filter.mpr ⟨hxT, hopen⟩
      exact (Finset.mem_sdiff.mp hmem_sdiff).2 hxA
    unfold InOpenPoly at hx_not_openL
    push Not at hx_not_openL
    obtain ⟨u, hu_le⟩ := hx_not_openL
    have hu_z : side (L.p u) (L.p (cycSucc u)) x = 0 :=
      le_antisymm hu_le (L.inClosed_of_mem_T hxT u)
    have hsupp_eB : ∀ r : Fin mB, 0 ≤ side (L.p u) (L.p (cycSucc u)) (eB r) := by
      intro r
      have herE : eB r ∈ extremePoints B := by
        rw [← heB_img]; exact Finset.mem_image_of_mem eB (Finset.mem_univ r)
      have herB : eB r ∈ B := (Finset.mem_filter.mp herE).1
      exact L.inClosed_of_mem_T (L.hAT (hBA herB)) u
    have hx_not_openB : ¬ InOpenPoly mB eB x :=
      not_inOpenPoly_of_supporting_line hmB heB_sc (L.arc_ne u) hsupp_eB hu_z
    have hx_closedB : InClosedPoly mB eB x := by
      rw [inClosedPoly_iff_mem_convexHull hmB heB_sc, heB_img, extremePoints_hull_eq]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hxB)
    obtain ⟨r, _, _, hx_eq⟩ := exists_halfOpenEdge_of_boundary hmB heB_sc hx_closedB hx_not_openB
    have hside_z : side (eB r) (eB (cycSucc r)) x = 0 := by
      rw [hx_eq, side_affine3 (by ring), side_self_mid, side_self_right]; ring
    rw [Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨hxB, hside_z⟩⟩
  have hedge_le : ∀ r ∈ (Finset.univ : Finset (Fin mB)),
      (B.filter (fun x => side (eB r) (eB (cycSucc r)) x = 0)).card ≤ ℓ - 1 := by
    intro r _
    have hinj := heB_sc.injective hmB
    have hr_ne : eB r ≠ eB (cycSucc r) := hinj.ne (by
      intro h; have heq := congrArg Fin.val h; dsimp [cycSucc] at heq
      by_cases hr : r.1 + 1 < mB
      · rw [Nat.mod_eq_of_lt hr] at heq; omega
      · rw [show r.1 + 1 = mB by omega, Nat.mod_self] at heq; omega)
    let F := B.filter (fun x => side (eB r) (eB (cycSucc r)) x = 0)
    have hcolF : Collinear ℝ ((F : Finset P) : Set P) := by
      refine (collinear_setOf_side_eq_zero hr_ne).subset ?_
      intro x hx; exact (Finset.mem_filter.mp hx).2
    by_contra hgt
    have hFl : ℓ ≤ F.card := by dsimp only [F]; omega
    obtain ⟨Q, hQF, hQ_card⟩ := Finset.exists_subset_card_eq hFl
    exact hno_col ⟨Q, hQF.trans (Finset.filter_subset _ B), hQ_card,
      hcolF.subset (Finset.coe_subset.mpr hQF)⟩
  have hB_le : B.card ≤ mB * (ℓ - 1) := by
    calc B.card
        ≤ (Finset.univ.biUnion
            (fun r : Fin mB => B.filter (fun x => side (eB r) (eB (cycSucc r)) x = 0))).card :=
          Finset.card_le_card hB_in_edges
      _ ≤ ∑ r ∈ (Finset.univ : Finset (Fin mB)),
            (B.filter (fun x => side (eB r) (eB (cycSucc r)) x = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ (Finset.univ : Finset (Fin mB)), (ℓ - 1) := Finset.sum_le_sum hedge_le
      _ = mB * (ℓ - 1) := by simp
  have hmB5 : 5 ≤ mB := by
    by_contra hlt
    have hmB_le4 : mB ≤ 4 := by omega
    have hmul_le : mB * (ℓ - 1) ≤ 4 * (ℓ - 1) := Nat.mul_le_mul_right _ hmB_le4
    omega
  let v : Fin 5 → P := fun i => eB ⟨i.1, by omega⟩
  refine ⟨v, fun i => ?_, fun i j k hij hjk => ?_⟩
  · have hvE : v i ∈ extremePoints B := by
      rw [← heB_img]; exact Finset.mem_image_of_mem eB (Finset.mem_univ _)
    exact (Finset.mem_filter.mp hvE).1
  · exact heB_sc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨k.1, by omega⟩
      (by rw [Fin.lt_def]; exact hij) (by rw [Fin.lt_def]; exact hjk)

lemma openPent_in_layer_open {T A : Finset P} (L : LayerPoly T A)
    {v : Fin 5 → P} (hvA : ∀ i, v i ∈ A) (hv_sc : IsStrictConvexPoly 5 v)
    {w : P} (hw : InOpenPoly 5 v w) :
    InOpenPoly L.N L.p w := by
  classical
  have hw_cl5 : InClosedPoly 5 v w := fun i => (hw i).le
  have hw_hull5 : w ∈ convexHull ℝ ((Finset.univ.image v : Finset P) : Set P) :=
    (inClosedPoly_iff_mem_convexHull (by decide) hv_sc w).mp hw_cl5
  have hv_sub_T : (Finset.univ.image v : Set P) ⊆ (T : Set P) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_coe.mp hx |> Finset.mem_image.mp
    exact Finset.mem_coe.mpr (L.hAT (hvA i))
  have hw_clL : InClosedPoly L.N L.p w :=
    (L.hclosed_iff w).mp (convexHull_mono hv_sub_T hw_hull5)
  by_contra hnot_open
  unfold InOpenPoly at hnot_open
  push Not at hnot_open
  obtain ⟨u, hu_le⟩ := hnot_open
  have hu_z : side (L.p u) (L.p (cycSucc u)) w = 0 := le_antisymm hu_le (hw_clL u)
  have hsupp_v : ∀ r : Fin 5, 0 ≤ side (L.p u) (L.p (cycSucc u)) (v r) :=
    fun r => L.inClosed_of_mem_T (L.hAT (hvA r)) u
  exact not_inOpenPoly_of_supporting_line (by decide) hv_sc (L.arc_ne u) hsupp_v hu_z hw

lemma openPent_in_interval_chord_neg {T A : Finset P} (L : LayerPoly T A)
    {a b : Fin L.N} (hab : a < b)
    {v : Fin 5 → P} (hv_int : ∀ i, ∃ idx : Fin L.N, a ≤ idx ∧ idx ≤ b ∧ v i = L.p idx)
    (hv_sc : IsStrictConvexPoly 5 v)
    {w : P} (hw : InOpenPoly 5 v w) :
    side (L.p a) (L.p b) w < 0 := by
  classical
  have hsupp_v : ∀ i : Fin 5, 0 ≤ side (L.p b) (L.p a) (v i) := by
    intro i
    obtain ⟨idx, ha_le, hb_le, hv_eq⟩ := hv_int i
    rw [hv_eq]
    by_cases hia : idx = a
    · subst hia; simp [side_self_right]
    · by_cases hib : idx = b
      · subst hib; simp [side_self_mid]
      · have h1 : a < idx := lt_of_le_of_ne ha_le (Ne.symm hia)
        have h2 : idx < b := lt_of_le_of_ne hb_le hib
        have hpos := L.hweak a idx b h1 h2
        rw [side_swap12, side_swap23]
        linarith
  have hw_cl5 : InClosedPoly 5 v w := fun i => (hw i).le
  have hw_hull5 : w ∈ convexHull ℝ ((Finset.univ.image v : Finset P) : Set P) :=
    (inClosedPoly_iff_mem_convexHull (by decide) hv_sc w).mp hw_cl5
  rw [mem_finset_convexHull_iff] at hw_hull5
  obtain ⟨c, hc_nn, hc_sum, hcw_eq⟩ := hw_hull5
  have hba_nn : 0 ≤ side (L.p b) (L.p a) w := by
    rw [← hcw_eq, side_sum_smul3 hc_sum]
    refine Finset.sum_nonneg fun y hy => mul_nonneg (hc_nn y hy) ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hsupp_v i
  have hba_ne : side (L.p b) (L.p a) w ≠ 0 := by
    intro hz
    exact not_inOpenPoly_of_supporting_line (by decide) hv_sc
      (L.hp_inj.ne (ne_of_gt hab)) hsupp_v hz hw
  have hba_pos : 0 < side (L.p b) (L.p a) w := lt_of_le_of_ne hba_nn hba_ne.symm
  rw [side_swap12] at hba_pos
  linarith

lemma exists_scale_of_side_zero {a b p q : P} (hab : a ≠ b)
    (hp : side a b p = 0) (hq : side a b q = 0) :
    ∃ κ : ℝ, ∀ x : P, side p q x = κ * side a b x := by
  have hD := ne_of_gt (norm_sq_pos_of_ne hab)
  refine ⟨((b 0 - a 0) * (q 0 - p 0) + (b 1 - a 1) * (q 1 - p 1)) /
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), fun x => ?_⟩
  have hsc := collinear_side_scale hp hq x
  rw [div_mul_eq_mul_div, eq_div_iff hD, mul_comm (side p q x)]
  exact hsc

lemma disjoint_interval_halfplanes {T A : Finset P} (L : LayerPoly T A) {ℓ : ℕ}
    (_hℓ : 4 ≤ ℓ)
    (hno_col : ¬ ∃ Q ⊆ T, Q.card = ℓ ∧ Collinear ℝ (Q : Set P))
    {a1 b1 a2 b2 : Fin L.N}
    (hab1 : a1 < b1) (hb1a2 : b1 < a2) (hab2 : a2 < b2)
    (hb2_lt : b2.1 + 1 < L.N)
    (hgap12 : ℓ ≤ b2.1 - b1.1)
    {v2 : Fin 5 → P}
    (hv2_int : ∀ i, ∃ idx : Fin L.N, a2 ≤ idx ∧ idx ≤ b2 ∧ v2 i = L.p idx)
    (hv2_sc : IsStrictConvexPoly 5 v2)
    {w1 w2 : P}
    (hw1_open : InOpenPoly L.N L.p w1) (hw1_neg : side (L.p a1) (L.p b1) w1 < 0)
    (hw2_open : InOpenPoly L.N L.p w2) (hw2_neg : side (L.p a2) (L.p b2) w2 < 0)
    {u : P} (hu_cl : InClosedPoly L.N L.p u)
    (hu1 : side (L.p a1) (L.p b1) u < 0) (hu2 : side (L.p a2) (L.p b2) u < 0) :
    False := by
  classical
  have hb1_lt : b1.1 + 1 < L.N := by
    have : b1.1 < a2.1 := hb1a2; have : a2.1 < b2.1 := hab2; omega
  let c1 : Fin L.N := ⟨b1.1 + 1, hb1_lt⟩
  let c2 : Fin L.N := ⟨b2.1 + 1, hb2_lt⟩
  have hcs1 : cycSucc b1 = c1 := by ext; dsimp [cycSucc, c1]; exact Nat.mod_eq_of_lt hb1_lt
  have hcs2 : cycSucc b2 = c2 := by ext; dsimp [cycSucc, c2]; exact Nat.mod_eq_of_lt hb2_lt
  have hb1c1 : b1 < c1 := by change b1.1 < b1.1 + 1; omega
  have hc1a2 : c1 ≤ a2 := by rw [Fin.le_def]; dsimp [c1]; have : b1.1 < a2.1 := hb1a2; omega
  have hb2c2 : b2 < c2 := by change b2.1 < b2.1 + 1; omega
  have hb1c1_ne : L.p b1 ≠ L.p c1 := hcs1 ▸ L.arc_ne b1
  have hb2c2_ne : L.p b2 ≠ L.p c2 := hcs2 ▸ L.arc_ne b2
  -- 1. Show 0 < side (L.p a1) (L.p b1) (L.p c1)
  have ha1b1c1_pos : 0 < side (L.p a1) (L.p b1) (L.p c1) := by
    have hnn := L.hweak a1 b1 c1 hab1 hb1c1
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hz' : side (L.p b1) (L.p c1) (L.p a1) = 0 := by
      rw [side_rot (L.p a1) (L.p b1) (L.p c1)]; exact hz.symm
    obtain ⟨κ, hκ⟩ := exists_scale_of_side_zero hb1c1_ne hz' (side_self_mid (L.p b1) (L.p c1))
    have hw1_b1c1 : 0 < side (L.p b1) (L.p c1) w1 := by rw [← hcs1]; exact hw1_open b1
    have hκ_w1 := hκ w1
    have hκ_neg : κ < 0 := by nlinarith
    have hv2_on : ∀ i : Fin 5, side (L.p b1) (L.p c1) (v2 i) = 0 := by
      intro i
      obtain ⟨idx, ha2_le, _, hv_eq⟩ := hv2_int i
      rw [hv_eq]
      have h1 : b1 < idx := lt_of_lt_of_le hb1a2 ha2_le
      have h_a1b1_nn : 0 ≤ side (L.p a1) (L.p b1) (L.p idx) := L.hweak a1 b1 idx hab1 h1
      have h_b1c1_nn : 0 ≤ side (L.p b1) (L.p c1) (L.p idx) := by
        rw [← hcs1]; exact L.side_cycSucc_nonneg b1 idx
      have := hκ (L.p idx)
      nlinarith
    have hcol3 : Collinear ℝ ({v2 0, v2 1, v2 2} : Set P) := by
      refine (collinear_setOf_side_eq_zero hb1c1_ne).subset ?_
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact hv2_on _
    exact absurd (side_eq_zero_of_collinear hcol3) (ne_of_gt (hv2_sc 0 1 2 (by decide) (by decide)))
  -- 2. Show 0 < side (L.p b1) (L.p c1) (L.p b2)
  have hb1c1b2_pos : 0 < side (L.p b1) (L.p c1) (L.p b2) := by
    have hc1b2 : c1 < b2 := lt_of_le_of_lt hc1a2 hab2
    have hnn : 0 ≤ side (L.p b1) (L.p c1) (L.p b2) := by
      rw [← hcs1]; exact L.side_cycSucc_nonneg b1 b2
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hc1b2_ne : L.p c1 ≠ L.p b2 := L.hp_inj.ne (ne_of_lt hc1b2)
    obtain ⟨κ, hκ⟩ := exists_scale_of_side_zero hb1c1_ne (side_self_right (L.p b1) (L.p c1)) hz.symm
    by_cases hκ_nn : 0 ≤ κ
    · let rangeSet : Finset (Fin L.N) := Finset.univ.filter (fun k => c1 ≤ k ∧ k ≤ b2)
      let Q0 : Finset P := rangeSet.image L.p
      have hQ0_sub : Q0 ⊆ T := by
        intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact L.mem_T k
      have hQ0_col : Collinear ℝ ((Q0 : Finset P) : Set P) := by
        refine (collinear_setOf_side_eq_zero hc1b2_ne).subset ?_
        intro x hx
        obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨_, hc1_le, hkb2_le⟩ := Finset.mem_filter.mp hk_mem
        change side (L.p c1) (L.p b2) (L.p k) = 0
        have h_c1b2_le : side (L.p c1) (L.p b2) (L.p k) ≤ 0 := by
          by_cases hkc1 : k = c1
          · rw [hkc1, side_self_mid]
          · by_cases hkb2 : k = b2
            · subst hkb2; simp [side_self_right]
            · have := L.hweak c1 k b2 (lt_of_le_of_ne hc1_le (Ne.symm hkc1))
                (lt_of_le_of_ne hkb2_le hkb2)
              rw [side_swap23] at this; linarith
        have h_b1c1_nn : 0 ≤ side (L.p b1) (L.p c1) (L.p k) := by
          rw [← hcs1]; exact L.side_cycSucc_nonneg b1 k
        have := hκ (L.p k)
        nlinarith
      have hrange_card : ℓ ≤ rangeSet.card := by
        let f_inj : Fin ℓ → Fin L.N := fun t => ⟨c1.1 + t.1, by dsimp [c1]; have := b2.2; omega⟩
        have hf_inj : Function.Injective f_inj := fun x y h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [f_inj] at this; omega)
        have hf_sub : Finset.univ.image f_inj ⊆ rangeSet := by
          intro k hk
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [Fin.le_def]; dsimp [f_inj, c1]; omega
          · rw [Fin.le_def]; dsimp [f_inj, c1]; omega
        have hle := Finset.card_le_card hf_sub
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hle
        exact hle
      have hQ0_card : ℓ ≤ Q0.card := by
        dsimp [Q0]; rw [Finset.card_image_of_injective _ L.hp_inj]; exact hrange_card
      obtain ⟨Q, hQQ0, hQ_card⟩ := Finset.exists_subset_card_eq hQ0_card
      exact hno_col ⟨Q, hQQ0.trans hQ0_sub, hQ_card,
        hQ0_col.subset (Finset.coe_subset.mpr hQQ0)⟩
    · have hκ_neg : κ < 0 := lt_of_not_ge hκ_nn
      have h_a1_nn : 0 ≤ side (L.p c1) (L.p b2) (L.p a1) := by
        rw [side_rot (L.p a1) (L.p c1) (L.p b2)]
        exact L.hweak a1 c1 b2 (lt_trans hab1 hb1c1) hc1b2
      have h_b1c1_a1_nn : 0 ≤ side (L.p b1) (L.p c1) (L.p a1) := by
        rw [← hcs1]; exact L.side_cycSucc_nonneg b1 a1
      have := hκ (L.p a1)
      have hz_a1 : side (L.p b1) (L.p c1) (L.p a1) = 0 := by nlinarith
      rw [side_rot (L.p a1) (L.p b1) (L.p c1)] at hz_a1
      linarith
  -- 3. Show 0 < side (L.p a2) (L.p b2) (L.p c2)
  have ha2b2c2_pos : 0 < side (L.p a2) (L.p b2) (L.p c2) := by
    have hnn := L.hweak a2 b2 c2 hab2 hb2c2
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hz' : side (L.p b2) (L.p c2) (L.p a2) = 0 := by
      rw [side_rot (L.p a2) (L.p b2) (L.p c2)]; exact hz.symm
    obtain ⟨κ, hκ⟩ := exists_scale_of_side_zero hb2c2_ne hz' (side_self_mid (L.p b2) (L.p c2))
    have hw2_b2c2 : 0 < side (L.p b2) (L.p c2) w2 := by rw [← hcs2]; exact hw2_open b2
    have := hκ w2
    have hκ_neg : κ < 0 := by nlinarith
    have hon : ∀ idx : Fin L.N, idx < a2 → side (L.p b2) (L.p c2) (L.p idx) = 0 := by
      intro idx hidx
      have h1 : 0 ≤ side (L.p a2) (L.p b2) (L.p idx) := by
        rw [side_rot (L.p idx) (L.p a2) (L.p b2)]; exact L.hweak idx a2 b2 hidx hab2
      have h2 : 0 ≤ side (L.p b2) (L.p c2) (L.p idx) := by
        rw [← hcs2]; exact L.side_cycSucc_nonneg b2 idx
      have := hκ (L.p idx)
      nlinarith
    have hz_a1 := hon a1 (lt_trans hab1 hb1a2)
    have hz_b1 := hon b1 hb1a2
    have hz_c1 : side (L.p b2) (L.p c2) (L.p c1) = 0 := by
      by_cases hc1_eq : c1 = a2
      · rw [hc1_eq]; exact hz'
      · exact hon c1 (lt_of_le_of_ne hc1a2 hc1_eq)
    have hcol3 : Collinear ℝ ({L.p a1, L.p b1, L.p c1} : Set P) := by
      refine (collinear_setOf_side_eq_zero hb2c2_ne).subset ?_
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact absurd (side_eq_zero_of_collinear hcol3) (ne_of_gt ha1b1c1_pos)
  -- 4. Show 0 < side (L.p b2) (L.p c2) (L.p b1)
  have hb2c2b1_pos : 0 < side (L.p b2) (L.p c2) (L.p b1) := by
    have hb1b2 : b1 < b2 := lt_trans hb1a2 hab2
    have hnn : 0 ≤ side (L.p b2) (L.p c2) (L.p b1) := by
      rw [← hcs2]; exact L.side_cycSucc_nonneg b2 b1
    refine lt_of_le_of_ne hnn fun hz => ?_
    have hb1b2_ne : L.p b1 ≠ L.p b2 := L.hp_inj.ne (ne_of_lt hb1b2)
    have hz_b1 : side (L.p b2) (L.p c2) (L.p b1) = 0 := hz.symm
    obtain ⟨κ, hκ⟩ := exists_scale_of_side_zero hb2c2_ne hz_b1 (side_self_mid (L.p b2) (L.p c2))
    by_cases hκ_nn : 0 ≤ κ
    · have hv2_on : ∀ i : Fin 5, side (L.p b1) (L.p b2) (v2 i) = 0 := by
        intro i
        obtain ⟨idx, ha2_le, hb2_le, hv_eq⟩ := hv2_int i
        rw [hv_eq]
        have hb1_idx : b1 < idx := lt_of_lt_of_le hb1a2 ha2_le
        have h_b1b2_le : side (L.p b1) (L.p b2) (L.p idx) ≤ 0 := by
          by_cases hidx_b2 : idx = b2
          · subst hidx_b2; simp [side_self_right]
          · have := L.hweak b1 idx b2 hb1_idx (lt_of_le_of_ne hb2_le hidx_b2)
            rw [side_swap23] at this; linarith
        have h_b2c2_nn : 0 ≤ side (L.p b2) (L.p c2) (L.p idx) := by
          rw [← hcs2]; exact L.side_cycSucc_nonneg b2 idx
        have := hκ (L.p idx)
        nlinarith
      have hcol3 : Collinear ℝ ({v2 0, v2 1, v2 2} : Set P) := by
        refine (collinear_setOf_side_eq_zero hb1b2_ne).subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> exact hv2_on _
      exact absurd (side_eq_zero_of_collinear hcol3) (ne_of_gt (hv2_sc 0 1 2 (by decide) (by decide)))
    · have hκ_neg : κ < 0 := lt_of_not_ge hκ_nn
      have h_a1_nn : 0 ≤ side (L.p b1) (L.p b2) (L.p a1) := by
        rw [side_rot (L.p a1) (L.p b1) (L.p b2)]; exact L.hweak a1 b1 b2 hab1 hb1b2
      have h_b2c2_a1 : 0 ≤ side (L.p b2) (L.p c2) (L.p a1) := by
        rw [← hcs2]; exact L.side_cycSucc_nonneg b2 a1
      have := hκ (L.p a1)
      have hz_a1 : side (L.p b2) (L.p c2) (L.p a1) = 0 := by nlinarith
      obtain ⟨κ2, hκ2⟩ := exists_scale_of_side_zero hb2c2_ne hz_a1 hz_b1
      have hw1_b2c2 : 0 < side (L.p b2) (L.p c2) w1 := by rw [← hcs2]; exact hw1_open b2
      have := hκ2 w1
      have hκ2_neg : κ2 < 0 := by nlinarith
      have := hκ2 (L.p c1)
      have h_b2c2_c1 : 0 ≤ side (L.p b2) (L.p c2) (L.p c1) := by
        rw [← hcs2]; exact L.side_cycSucc_nonneg b2 c1
      nlinarith
  -- 5. Now apply Plücker at b1 and at b2 to u!
  have hpl1 : side (L.p a1) (L.p b1) (L.p c1) * side (L.p b2) (L.p b1) u +
      side (L.p b2) (L.p a1) (L.p b1) * side (L.p b1) (L.p c1) u =
      side (L.p b1) (L.p c1) (L.p b2) * side (L.p a1) (L.p b1) u := by
    have hp := plucker_vertex (L.p b1) (L.p a1) (L.p b2) (L.p c1) u
    unfold side at hp ⊢; linarith
  have hpl2 : side (L.p a2) (L.p b2) (L.p c2) * side (L.p b1) (L.p b2) u +
      side (L.p b1) (L.p a2) (L.p b2) * side (L.p b2) (L.p c2) u =
      side (L.p b2) (L.p c2) (L.p b1) * side (L.p a2) (L.p b2) u := by
    have hp := plucker_vertex (L.p b2) (L.p a2) (L.p b1) (L.p c2) u
    unfold side at hp ⊢; linarith
  have hb2a1b1_nn : 0 ≤ side (L.p b2) (L.p a1) (L.p b1) := by
    rw [side_rot2 (L.p a1) (L.p b1) (L.p b2)]; exact L.hweak a1 b1 b2 hab1 (lt_trans hb1a2 hab2)
  have hb1a2b2_nn : 0 ≤ side (L.p b1) (L.p a2) (L.p b2) := L.hweak b1 a2 b2 hb1a2 hab2
  have hu_b1c1_nn : 0 ≤ side (L.p b1) (L.p c1) u := by rw [← hcs1]; exact hu_cl b1
  have hu_b2c2_nn : 0 ≤ side (L.p b2) (L.p c2) u := by rw [← hcs2]; exact hu_cl b2
  have hb2b1_neg : side (L.p b2) (L.p b1) u < 0 := by nlinarith
  have hb1b2_neg : side (L.p b1) (L.p b2) u < 0 := by nlinarith
  rw [side_swap12] at hb2b1_neg
  linarith

def InOpenTri (a b c w : P) : Prop :=
  0 < side a b w ∧ 0 < side b c w ∧ 0 < side c a w

def InClosedTri (a b c w : P) : Prop :=
  0 ≤ side a b w ∧ 0 ≤ side b c w ∧ 0 ≤ side c a w

lemma disjoint_open_fan_triangles {T A : Finset P} (L : LayerPoly T A)
    {z : P} (hz : InOpenPoly L.N L.p z)
    {u v : Fin L.N} (huv : u ≠ v) {w : P}
    (hwu : InOpenTri (L.p u) (L.p (cycSucc u)) z w)
    (hwv : InOpenTri (L.p v) (L.p (cycSucc v)) z w) :
    False := by
  have haux : ∀ {a b : Fin L.N}, a ≠ b →
      ∀ wa wb wc va vb vc : ℝ,
      0 < wa → 0 < wb → 0 < wc → wa + wb + wc = 1 →
      wa • L.p a + wb • L.p (cycSucc a) + wc • z = w →
      0 < va → 0 < vb → 0 < vc → va + vb + vc = 1 →
      va • L.p b + vb • L.p (cycSucc b) + vc • z = w →
      wc ≤ vc → False := by
    intro a b hab wa wb wc va vb vc hwa hwb hwc hw_sum hw_eq hva hvb hvc hv_sum hv_eq hle_c
    have hside_a : side (L.p a) (L.p (cycSucc a)) w = wc * side (L.p a) (L.p (cycSucc a)) z := by
      have hw0 : w 0 = wa * L.p a 0 + wb * L.p (cycSucc a) 0 + wc * z 0 := by
        rw [← hw_eq]; simp
      have hw1 : w 1 = wa * L.p a 1 + wb * L.p (cycSucc a) 1 + wc * z 1 := by
        rw [← hw_eq]; simp
      have hwb_eq : wb = 1 - wa - wc := by linarith
      unfold side; rw [hw0, hw1, hwb_eq]; ring
    have hside_b : side (L.p a) (L.p (cycSucc a)) w =
        va * side (L.p a) (L.p (cycSucc a)) (L.p b) +
        vb * side (L.p a) (L.p (cycSucc a)) (L.p (cycSucc b)) +
        vc * side (L.p a) (L.p (cycSucc a)) z := by
      have hw0 : w 0 = va * L.p b 0 + vb * L.p (cycSucc b) 0 + vc * z 0 := by
        rw [← hv_eq]; simp
      have hw1 : w 1 = va * L.p b 1 + vb * L.p (cycSucc b) 1 + vc * z 1 := by
        rw [← hv_eq]; simp
      have hvc_eq : vc = 1 - va - vb := by linarith
      unfold side; rw [hw0, hw1, hvc_eq]; ring
    have hz_pos : 0 < side (L.p a) (L.p (cycSucc a)) z := hz a
    have hnn1 := L.side_cycSucc_nonneg a b
    have hnn2 := L.side_cycSucc_nonneg a (cycSucc b)
    have hwc_eq_vc : wc = vc := by nlinarith
    have h1mc_pos : 0 < 1 - wc := by linarith
    let q : P := (wa / (1 - wc)) • L.p a + (wb / (1 - wc)) • L.p (cycSucc a)
    have hq_seg_a : q ∈ openSegment ℝ (L.p a) (L.p (cycSucc a)) :=
      ⟨wa / (1 - wc), wb / (1 - wc), div_pos hwa h1mc_pos, div_pos hwb h1mc_pos,
        by have : 1 - wc ≠ 0 := ne_of_gt h1mc_pos; field_simp; linarith, rfl⟩
    have hq_seg_b : q ∈ openSegment ℝ (L.p b) (L.p (cycSucc b)) := by
      refine ⟨va / (1 - wc), vb / (1 - wc), div_pos hva h1mc_pos, div_pos hvb h1mc_pos,
        by have : 1 - wc ≠ 0 := ne_of_gt h1mc_pos; field_simp; linarith, ?_⟩
      ext k
      have hk : (wa • L.p a + wb • L.p (cycSucc a) + wc • z) k =
          (va • L.p b + vb • L.p (cycSucc b) + vc • z) k := by rw [hw_eq, hv_eq]
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      rw [hwc_eq_vc] at hk
      have hne : 1 - vc ≠ 0 := by linarith
      rw [hwc_eq_vc]
      field_simp
      linarith
    exact Set.disjoint_left.mp (L.harc_disj_open a b hab) hq_seg_a hq_seg_b
  obtain ⟨wa, wb, wc, hwa, hwb, hwc, hw_sum, hw_eq, _, _, _⟩ :=
    open_triangle_bary (hz u) (by rw [side_rot2 (L.p (cycSucc u)) z w]; exact hwu.2.1)
      (by rw [side_rot z (L.p u) w]; exact hwu.2.2) hwu.1
  obtain ⟨va, vb, vc, hva, hvb, hvc, hv_sum, hv_eq, _, _, _⟩ :=
    open_triangle_bary (hz v) (by rw [side_rot2 (L.p (cycSucc v)) z w]; exact hwv.2.1)
      (by rw [side_rot z (L.p v) w]; exact hwv.2.2) hwv.1
  rcases le_total wc vc with hle | hge
  · exact haux huv wa wb wc va vb vc hwa hwb hwc hw_sum hw_eq hva hvb hvc hv_sum hv_eq hle
  · exact haux huv.symm va vb vc wa wb wc hva hvb hvc hv_sum hv_eq hwa hwb hwc hw_sum hw_eq hge

/-! ### Section 5B: Convex Layers, Followers, Claims B & C, Alignment Chain & Main Theorem -/

open Classical in
noncomputable def stepA (T : Finset P) : Finset P :=
  if Collinear ℝ ((T : Finset P) : Set P) then T else hullBoundary T

open Classical in
noncomputable def layerS (S0 : Finset P) : ℕ → Finset P
  | 0 => S0
  | t + 1 => layerS S0 t \ stepA (layerS S0 t)

open Classical in
noncomputable def layerA (S0 : Finset P) (ℓ t : ℕ) : Finset P :=
  if t = ℓ - 1 then layerS S0 t else stepA (layerS S0 t)

def IsSaturated (S T : Finset P) : Prop :=
  T ⊆ S ∧ ∀ x ∈ S, x ∈ convexHull ℝ ((T : Finset P) : Set P) → x ∈ T

lemma layerS_subset_succ (S0 : Finset P) (t : ℕ) :
    layerS S0 (t + 1) ⊆ layerS S0 t := by
  classical
  rw [layerS]
  exact Finset.sdiff_subset

lemma layerS_antitone (S0 : Finset P) {a b : ℕ} (hab : a ≤ b) :
    layerS S0 b ⊆ layerS S0 a := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (layerS_subset_succ S0 _).trans ih

lemma stepA_subset (T : Finset P) : stepA T ⊆ T := by
  classical
  unfold stepA
  split_ifs
  · exact Finset.Subset.refl T
  · exact Finset.filter_subset _ T

lemma layerA_subset_layerS (S0 : Finset P) (ℓ t : ℕ) :
    layerA S0 ℓ t ⊆ layerS S0 t := by
  classical
  unfold layerA
  split_ifs
  · exact Finset.Subset.refl _
  · exact stepA_subset _

lemma isSaturated_step {S T : Finset P} (hSat : IsSaturated S T) :
    IsSaturated S (by classical exact T \ stepA T) := by
  classical
  by_cases hcol : Collinear ℝ ((T : Finset P) : Set P)
  · have hA : stepA T = T := by simp [stepA, hcol]
    rw [hA, Finset.sdiff_self]
    refine ⟨Finset.empty_subset S, fun x _ hx => ?_⟩
    simp at hx
  · have hA : stepA T = hullBoundary T := by simp [stepA, hcol]
    rw [hA]
    obtain ⟨L⟩ := exists_layerPoly hcol
    have hsdiff_eq : T \ hullBoundary T = T.filter (fun w => InOpenPoly L.N L.p w) := L.hopen_sdiff
    refine ⟨Finset.sdiff_subset.trans hSat.1, fun x hxS hx_hull => ?_⟩
    rw [hsdiff_eq, Finset.mem_filter]
    have hxT : x ∈ T :=
      hSat.2 x hxS (convexHull_mono (Finset.coe_subset.mpr Finset.sdiff_subset) hx_hull)
    refine ⟨hxT, ?_⟩
    rw [mem_finset_convexHull_iff] at hx_hull
    obtain ⟨c, hc_nn, hc_sum, rfl⟩ := hx_hull
    obtain ⟨y₀, hy₀_mem, hcy₀_pos⟩ : ∃ y₀ ∈ T \ hullBoundary T, 0 < c y₀ := by
      by_contra hall
      have h0 : ∑ y ∈ T \ hullBoundary T, c y = 0 :=
        Finset.sum_eq_zero fun y hy =>
          le_antisymm (le_of_not_gt fun hp => hall ⟨y, hy, hp⟩) (hc_nn y hy)
      linarith
    intro u
    rw [side_sum_smul3 hc_sum]
    have hy₀_open : InOpenPoly L.N L.p y₀ := by
      rw [hsdiff_eq, Finset.mem_filter] at hy₀_mem; exact hy₀_mem.2
    have hpos₀ : 0 < c y₀ * side (L.p u) (L.p (cycSucc u)) y₀ :=
      mul_pos hcy₀_pos (hy₀_open u)
    have hle₀ : c y₀ * side (L.p u) (L.p (cycSucc u)) y₀ ≤
        ∑ y ∈ T \ hullBoundary T, c y * side (L.p u) (L.p (cycSucc u)) y :=
      Finset.single_le_sum (fun y hy => by
        have hy' := hy
        rw [hsdiff_eq, Finset.mem_filter] at hy'
        exact mul_nonneg (hc_nn y hy) (hy'.2 u).le) hy₀_mem
    exact lt_of_lt_of_le hpos₀ hle₀

lemma isSaturated_layerS {S S0 : Finset P} (hSat : IsSaturated S S0) (t : ℕ) :
    IsSaturated S (layerS S0 t) := by
  induction t with
  | zero => exact hSat
  | succ t ih => exact isSaturated_step ih

lemma layerS_succ_eq_filter_open {S S0 : Finset P} (hSat : IsSaturated S S0) {t : ℕ}
    {L : LayerPoly (layerS S0 t) (hullBoundary (layerS S0 t))}
    (hnc : ¬ Collinear ℝ ((layerS S0 t : Finset P) : Set P)) :
    layerS S0 (t + 1) = (by classical exact S.filter (fun w => InOpenPoly L.N L.p w)) := by
  classical
  have hSat_t := isSaturated_layerS hSat t
  have hstep : stepA (layerS S0 t) = hullBoundary (layerS S0 t) := by simp [stepA, hnc]
  change layerS S0 t \ stepA (layerS S0 t) = S.filter (fun w => InOpenPoly L.N L.p w)
  rw [hstep, L.hopen_sdiff]
  ext w
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hwT, hw_open⟩ => ⟨hSat_t.1 hwT, hw_open⟩, fun ⟨hwS, hw_open⟩ => ?_⟩
  have hw_cl : InClosedPoly L.N L.p w := fun u => (hw_open u).le
  exact ⟨hSat_t.2 w hwS ((L.hclosed_iff w).mpr hw_cl), hw_open⟩

lemma layer_card_step {S S0 : Finset P} {ℓ t : ℕ}
    (hSat : IsSaturated S S0) (hℓ : 4 ≤ ℓ) (ht : t < ℓ - 1)
    (hno_col : ¬ ∃ Q ⊆ S, Q.card = ℓ ∧ Collinear ℝ (Q : Set P))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w) :
    (layerA S0 ℓ t).card < 12 * ℓ * ((layerA S0 ℓ (t + 1)).card + 1) := by
  classical
  let T := layerS S0 t
  let A := layerA S0 ℓ t
  let T' := layerS S0 (t + 1)
  let A' := layerA S0 ℓ (t + 1)
  have hSat_t := isSaturated_layerS hSat t
  have hA_def : A = stepA T := by dsimp [A, layerA, T]; rw [if_neg (by omega)]
  by_cases hcolT : Collinear ℝ ((T : Finset P) : Set P)
  · have hAT_eq : A = T := by rw [hA_def]; simp [stepA, hcolT]
    have hcard_lt : A.card < ℓ := by
      by_contra hge
      obtain ⟨Q, hQA, hQ_card⟩ := Finset.exists_subset_card_eq (show ℓ ≤ A.card by omega)
      rw [hAT_eq] at hQA
      exact hno_col ⟨Q, hQA.trans hSat_t.1, hQ_card, hcolT.subset (Finset.coe_subset.mpr hQA)⟩
    dsimp [A, A'] at hcard_lt ⊢
    nlinarith
  · have hA_hb : A = hullBoundary T := by rw [hA_def]; simp [stepA, hcolT]
    obtain ⟨L⟩ := exists_layerPoly hcolT
    have hA_card : A.card = L.N := by rw [hA_hb]; exact L.card_eq
    have hT'_eq : T' = S.filter (fun w => InOpenPoly L.N L.p w) :=
      layerS_succ_eq_filter_open hSat (L := L) hcolT
    have hA'_nonempty_of_T' : T'.Nonempty → 1 ≤ A'.card := by
      intro ⟨w0, hw0⟩
      dsimp [A', layerA]
      split_ifs
      · exact Finset.card_pos.mpr ⟨w0, hw0⟩
      · unfold stepA
        split_ifs with hcol'
        · exact Finset.card_pos.mpr ⟨w0, hw0⟩
        · obtain ⟨L'⟩ := exists_layerPoly hcol'
          rw [L'.card_eq]; have := L'.hN; omega
    by_cases hlt4 : A.card < 4 * ℓ
    · dsimp [A, A'] at hlt4 ⊢
      nlinarith
    · by_cases hlt12 : A.card < 12 * ℓ
      · have hBA : hullBoundary T ⊆ hullBoundary T := Finset.Subset.refl _
        have hno_col_hb : ¬ ∃ Q ⊆ hullBoundary T, Q.card = ℓ ∧ Collinear ℝ (Q : Set P) := by
          rintro ⟨Q, hQ, hQc, hQcol⟩
          exact hno_col ⟨Q, hQ.trans (L.hAT.trans hSat_t.1), hQc, hQcol⟩
        obtain ⟨v, hv_hb, hv_sc⟩ :=
          exists_five_strict_in_boundary_subset L hBA (by rw [← hA_hb]; omega) hℓ hno_col_hb
        obtain ⟨w, hwS, hw_open5⟩ := hno5 v (fun i => hSat_t.1 (L.hAT (hv_hb i))) hv_sc
        have hw_openL := openPent_in_layer_open L hv_hb hv_sc hw_open5
        have hwT' : w ∈ T' := by rw [hT'_eq]; exact Finset.mem_filter.mpr ⟨hwS, hw_openL⟩
        have h1 : 1 ≤ A'.card := hA'_nonempty_of_T' ⟨w, hwT'⟩
        dsimp [A, A'] at hlt12 h1 ⊢
        nlinarith
      · -- 12 * ℓ ≤ A.card = L.N
        have hLN12 : 12 * ℓ ≤ L.N := by omega
        let m := L.N / (4 * ℓ) - 1
        have hm2 : 2 ≤ m := by
          have hdiv : 3 ≤ L.N / (4 * ℓ) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          dsimp [m]; omega
        let ak : Fin m → Fin L.N := fun k => ⟨4 * ℓ * k.1, by
          have hk2 : k.1 + 2 ≤ L.N / (4 * ℓ) := by have := k.2; dsimp [m] at this; omega
          have hmul := Nat.div_mul_le_self L.N (4 * ℓ); nlinarith⟩
        let bk : Fin m → Fin L.N := fun k => ⟨4 * ℓ * k.1 + (4 * ℓ - 1), by
          have hk2 : k.1 + 2 ≤ L.N / (4 * ℓ) := by have := k.2; dsimp [m] at this; omega
          have hsub1 : 4 * ℓ - 1 < 4 * ℓ := by omega
          have hmul := Nat.div_mul_le_self L.N (4 * ℓ); nlinarith⟩
        have hbk_lt : ∀ k : Fin m, (bk k).1 + 1 < L.N := by
          intro k
          have hk2 : k.1 + 2 ≤ L.N / (4 * ℓ) := by have := k.2; dsimp [m] at this; omega
          have hsub1 : (4 * ℓ - 1) + 1 = 4 * ℓ := by omega
          have hmul := Nat.div_mul_le_self L.N (4 * ℓ)
          dsimp [bk]; nlinarith
        have habk_lt : ∀ k : Fin m, ak k < bk k := by
          intro k; rw [Fin.lt_def]; dsimp [ak, bk]; omega
        have hex_block : ∀ k : Fin m,
            ∃ (vk : Fin 5 → P) (wk uk : P),
              (∀ i, ∃ idx : Fin L.N, ak k ≤ idx ∧ idx ≤ bk k ∧ vk i = L.p idx) ∧
              IsStrictConvexPoly 5 vk ∧
              InOpenPoly L.N L.p wk ∧ side (L.p (ak k)) (L.p (bk k)) wk < 0 ∧
              uk ∈ A' ∧ InClosedPoly L.N L.p uk ∧ side (L.p (ak k)) (L.p (bk k)) uk < 0 := by
          intro k
          let Ik : Finset (Fin L.N) := Finset.univ.filter (fun idx => ak k ≤ idx ∧ idx ≤ bk k)
          let Bk : Finset P := Ik.image L.p
          have hBk_sub : Bk ⊆ hullBoundary T := by
            intro x hx; obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hx; exact L.mem_A idx
          have hIk_card : 4 * ℓ ≤ Ik.card := by
            let f_in : Fin (4 * ℓ) → Fin L.N := fun j => ⟨4 * ℓ * k.1 + j.1, by
              have := hbk_lt k; dsimp [bk] at this; omega⟩
            have hfinj : Function.Injective f_in := fun x y h => Fin.ext (by
              have := congrArg Fin.val h; dsimp [f_in] at this; omega)
            have hfsub : Finset.univ.image f_in ⊆ Ik := by
              intro idx hidx
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hidx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [Fin.le_def]; dsimp [ak, f_in]; omega
              · rw [Fin.le_def]; dsimp [bk, f_in]; omega
            have hle := Finset.card_le_card hfsub
            rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin] at hle
            exact hle
          have hBk_card : 4 * ℓ ≤ Bk.card := by
            dsimp [Bk]; rw [Finset.card_image_of_injective _ L.hp_inj]; exact hIk_card
          have hno_col_Bk : ¬ ∃ Q ⊆ Bk, Q.card = ℓ ∧ Collinear ℝ (Q : Set P) := by
            rintro ⟨Q, hQ, hQc, hQcol⟩
            exact hno_col ⟨Q, hQ.trans (hBk_sub.trans (L.hAT.trans hSat_t.1)), hQc, hQcol⟩
          obtain ⟨vk, hvkB, hvk_sc⟩ :=
            exists_five_strict_in_boundary_subset L hBk_sub hBk_card hℓ hno_col_Bk
          have hvk_int : ∀ i, ∃ idx : Fin L.N, ak k ≤ idx ∧ idx ≤ bk k ∧ vk i = L.p idx := by
            intro i
            obtain ⟨idx, hidx_mem, hveq⟩ := Finset.mem_image.mp (hvkB i)
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hidx_mem
            exact ⟨idx, h1, h2, hveq.symm⟩
          obtain ⟨wk, hwkS, hwk_open5⟩ :=
            hno5 vk (fun i => hSat_t.1 (L.hAT (hBk_sub (hvkB i)))) hvk_sc
          have hwk_openL := openPent_in_layer_open L (fun i => hBk_sub (hvkB i)) hvk_sc hwk_open5
          have hwk_neg := openPent_in_interval_chord_neg L (habk_lt k) hvk_int hvk_sc hwk_open5
          have hwk_T' : wk ∈ T' := by rw [hT'_eq]; exact Finset.mem_filter.mpr ⟨hwkS, hwk_openL⟩
          have hex_uk : ∃ uk ∈ A', InClosedPoly L.N L.p uk ∧
              side (L.p (ak k)) (L.p (bk k)) uk < 0 := by
            have hA'_sub_T' : A' ⊆ T' := layerA_subset_layerS S0 ℓ (t + 1)
            by_cases hA'_eq : A' = T'
            · exact ⟨wk, hA'_eq ▸ hwk_T', fun u => (hwk_openL u).le, hwk_neg⟩
            · have ht1_ne : t + 1 ≠ ℓ - 1 := fun h => hA'_eq (by simp [A', layerA, T', h])
              have hA'_step : A' = stepA T' := by simp [A', layerA, T', ht1_ne]
              have hnc_T' : ¬ Collinear ℝ ((T' : Finset P) : Set P) := fun hc =>
                hA'_eq (by rw [hA'_step]; simp [stepA, hc])
              have hA'_hb : A' = hullBoundary T' := by rw [hA'_step]; simp [stepA, hnc_T']
              obtain ⟨L'⟩ := exists_layerPoly hnc_T'
              have hwk_hull : wk ∈ convexHull ℝ ((A' : Finset P) : Set P) := by
                rw [hA'_hb, L'.hconv_eq]
                exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hwk_T')
              rw [mem_finset_convexHull_iff] at hwk_hull
              obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := hwk_hull
              by_contra hall
              have hnn : 0 ≤ side (L.p (ak k)) (L.p (bk k)) wk := by
                rw [← hc_eq, side_sum_smul3 hc_sum]
                refine Finset.sum_nonneg fun y hy => mul_nonneg (hc_nn y hy) ?_
                have hyT' : y ∈ T' := hA'_sub_T' hy
                have hy_cl : InClosedPoly L.N L.p y := by
                  rw [hT'_eq, Finset.mem_filter] at hyT'
                  exact fun u => (hyT'.2 u).le
                exact le_of_not_gt fun hneg => hall ⟨y, hy, hy_cl, hneg⟩
              linarith
          obtain ⟨uk, hukA', huk_cl, huk_neg⟩ := hex_uk
          exact ⟨vk, wk, uk, hvk_int, hvk_sc, hwk_openL, hwk_neg, hukA', huk_cl, huk_neg⟩
        choose vk wk uk hvk_int hvk_sc hwk_open hwk_neg hukA' huk_cl huk_neg using hex_block
        have hno_col_T : ¬ ∃ Q ⊆ T, Q.card = ℓ ∧ Collinear ℝ (Q : Set P) := by
          rintro ⟨Q, hQ, hQc, hQcol⟩
          exact hno_col ⟨Q, hQ.trans hSat_t.1, hQc, hQcol⟩
        have huk_inj : Function.Injective uk := by
          intro k1 k2 heq
          rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
          · exfalso
            have hk12 : k1.1 + 1 ≤ k2.1 := hlt
            have hsub1 : 4 * ℓ - 1 < 4 * ℓ := by omega
            have hb1a2 : bk k1 < ak k2 := by
              rw [Fin.lt_def]; dsimp [bk, ak]; nlinarith
            have hgap' : (bk k1).1 + 4 * ℓ ≤ (bk k2).1 := by
              dsimp [bk]; nlinarith
            have hgap : ℓ ≤ (bk k2).1 - (bk k1).1 := by omega
            exact disjoint_interval_halfplanes L hℓ hno_col_T
              (habk_lt k1) hb1a2 (habk_lt k2) (hbk_lt k2) hgap
              (hvk_int k2) (hvk_sc k2)
              (hwk_open k1) (hwk_neg k1) (hwk_open k2) (hwk_neg k2)
              (huk_cl k1) (huk_neg k1) (heq ▸ huk_neg k2)
          · rfl
          · exfalso
            have hk21 : k2.1 + 1 ≤ k1.1 := hgt
            have hsub1 : 4 * ℓ - 1 < 4 * ℓ := by omega
            have hb2a1 : bk k2 < ak k1 := by
              rw [Fin.lt_def]; dsimp [bk, ak]; nlinarith
            have hgap' : (bk k2).1 + 4 * ℓ ≤ (bk k1).1 := by
              dsimp [bk]; nlinarith
            have hgap : ℓ ≤ (bk k1).1 - (bk k2).1 := by omega
            exact disjoint_interval_halfplanes L hℓ hno_col_T
              (habk_lt k2) hb2a1 (habk_lt k1) (hbk_lt k1) hgap
              (hvk_int k1) (hvk_sc k1)
              (hwk_open k2) (hwk_neg k2) (hwk_open k1) (hwk_neg k1)
              (huk_cl k2) (huk_neg k2) (heq.symm ▸ huk_neg k1)
        have hm_le_A' : m ≤ A'.card := by
          have hsub : Finset.univ.image uk ⊆ A' := by
            intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx; exact hukA' k
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ huk_inj, Finset.card_fin] at hle
          exact hle
        have hdiv_lt : L.N < 4 * ℓ * (L.N / (4 * ℓ) + 1) := by
          have hmod := Nat.div_add_mod L.N (4 * ℓ)
          have hlt_m := Nat.mod_lt L.N (show 0 < 4 * ℓ by omega)
          nlinarith
        have hLN_lt : L.N < 4 * ℓ * (m + 2) := by
          have hm_add : m + 2 = L.N / (4 * ℓ) + 1 := by
            have hdiv : 1 ≤ L.N / (4 * ℓ) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            dsimp [m]; omega
          rw [hm_add]; exact hdiv_lt
        dsimp [A, A'] at hA_card hm_le_A' ⊢
        nlinarith

def layerBound (ℓ : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 12 * ℓ * (layerBound ℓ d + 1)

lemma layerA_nonempty_last {S S0 : Finset P} {ℓ : ℕ}
    (hSat : IsSaturated S S0) (hℓ : 4 ≤ ℓ)
    (hno_col : ¬ ∃ Q ⊆ S, Q.card = ℓ ∧ Collinear ℝ (Q : Set P))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w)
    (hbig : layerBound ℓ (ℓ - 1) ≤ (layerA S0 ℓ 0).card) :
    (layerA S0 ℓ (ℓ - 1)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : (layerA S0 ℓ (ℓ - 1)).card = 0 := by rw [hemp]; rfl
  have hbound : ∀ d : ℕ, d ≤ ℓ - 1 → (layerA S0 ℓ (ℓ - 1 - d)).card < layerBound ℓ d := by
    intro d
    induction d with
    | zero => intro _; simp [layerBound, hzero]
    | succ d ih =>
      intro hd
      have hd' : d ≤ ℓ - 1 := by omega
      have hih := ih hd'
      have ht : ℓ - 1 - (d + 1) < ℓ - 1 := by omega
      have hsucc_eq : ℓ - 1 - (d + 1) + 1 = ℓ - 1 - d := by omega
      have hstep := layer_card_step hSat hℓ ht hno_col hno5
      rw [hsucc_eq] at hstep
      simp only [layerBound]
      nlinarith
  have h0 := hbound (ℓ - 1) le_rfl
  rw [Nat.sub_self] at h0
  omega

lemma exists_follower_arc {T0 A0 T1 A1 : Finset P}
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1)
    (hT1_open : ∀ q ∈ T1, InOpenPoly L0.N L0.p q)
    {z : P} (hz0 : InOpenPoly L0.N L0.p z) (hz1 : InOpenPoly L1.N L1.p z)
    {u : Fin L0.N}
    (hemp : ∀ w ∈ A1, ¬ InOpenTri (L0.p u) (L0.p (cycSucc u)) z w) :
    ∃ v : Fin L1.N, ∃ w : P,
      w ∈ openSegment ℝ (L1.p v) (L1.p (cycSucc v)) ∧
      InOpenTri (L0.p u) (L0.p (cycSucc u)) z w := by
  classical
  let x := L0.p u
  let y := L0.p (cycSucc u)
  let mxy : P := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmxy_z : side x y mxy = 0 := by
    dsimp [mxy]; rw [side_affine3 (by norm_num), side_self_mid, side_self_right]; ring
  have hmxy_not_cl1 : ¬ InClosedPoly L1.N L1.p mxy := by
    intro hcl
    have hhull := (L1.hclosed_iff mxy).mpr hcl
    rw [mem_finset_convexHull_iff] at hhull
    obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := hhull
    obtain ⟨q0, hq0, hcq0⟩ : ∃ q0 ∈ T1, 0 < c q0 := by
      by_contra hall
      have h0 : ∑ q ∈ T1, c q = 0 :=
        Finset.sum_eq_zero fun q hq =>
          le_antisymm (le_of_not_gt fun hp => hall ⟨q, hq, hp⟩) (hc_nn q hq)
      linarith
    have hpos : 0 < side x y mxy := by
      rw [← hc_eq, side_sum_smul3 hc_sum]
      have hp0 : 0 < c q0 * side x y q0 := mul_pos hcq0 (hT1_open q0 hq0 u)
      have hle0 : c q0 * side x y q0 ≤ ∑ q ∈ T1, c q * side x y q :=
        Finset.single_le_sum (fun q hq => mul_nonneg (hc_nn q hq) (hT1_open q hq u).le) hq0
      exact lt_of_lt_of_le hp0 hle0
    linarith
  let negArcs := Finset.univ.filter (fun r : Fin L1.N => side (L1.p r) (L1.p (cycSucc r)) mxy < 0)
  have hneg_ne : negArcs.Nonempty := by
    unfold InClosedPoly at hmxy_not_cl1
    push Not at hmxy_not_cl1
    obtain ⟨r, hr⟩ := hmxy_not_cl1
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let θf : Fin L1.N → ℝ := fun r =>
    side (L1.p r) (L1.p (cycSucc r)) z /
      (side (L1.p r) (L1.p (cycSucc r)) z - side (L1.p r) (L1.p (cycSucc r)) mxy)
  obtain ⟨r0, hr0_mem, hr0_min⟩ := Finset.exists_min_image negArcs θf hneg_ne
  have hr0_neg : side (L1.p r0) (L1.p (cycSucc r0)) mxy < 0 := (Finset.mem_filter.mp hr0_mem).2
  have hθ_pos : 0 < θf r0 := div_pos (hz1 r0) (by linarith [hz1 r0])
  have hθ_lt1 : θf r0 < 1 := (div_lt_one (by linarith [hz1 r0])).mpr (by linarith)
  let θ := θf r0
  let w : P := (1 - θ) • z + θ • mxy
  have hw_tri : InOpenTri x y z w := by
    have hxyz : 0 < side x y z := hz0 u
    refine ⟨?_, ?_, ?_⟩
    · dsimp [w]; rw [side_affine3 (by ring), hmxy_z, mul_zero, add_zero]
      exact mul_pos (by linarith) hxyz
    · dsimp [w]; rw [side_affine3 (by ring), side_self_right, mul_zero, zero_add]
      dsimp [mxy]; rw [side_affine3 (by norm_num), side_self_mid, side_rot x y z]
      nlinarith
    · dsimp [w]; rw [side_affine3 (by ring), side_self_mid, mul_zero, zero_add]
      dsimp [mxy]; rw [side_affine3 (by norm_num), side_self_right, side_rot2 x y z]
      nlinarith
  have hw_cl1 : InClosedPoly L1.N L1.p w := by
    intro r
    let sz := side (L1.p r) (L1.p (cycSucc r)) z
    let sm := side (L1.p r) (L1.p (cycSucc r)) mxy
    have hsz : 0 < sz := hz1 r
    have hlin : side (L1.p r) (L1.p (cycSucc r)) w = (1 - θ) * sz + θ * sm := by
      dsimp [w]; exact side_affine3 (by ring)
    rw [hlin]
    by_cases hsm : 0 ≤ sm
    · nlinarith
    · have hr_neg : r ∈ negArcs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, lt_of_not_ge hsm⟩
      have hle : θ ≤ sz / (sz - sm) := hr0_min r hr_neg
      have hden : 0 < sz - sm := by linarith
      have hmul : θ * (sz - sm) ≤ sz := (le_div_iff₀ hden).mp hle
      linarith
  have hw_nop1 : ¬ InOpenPoly L1.N L1.p w := by
    intro hop
    have h0 := hop r0
    let sz := side (L1.p r0) (L1.p (cycSucc r0)) z
    let sm := side (L1.p r0) (L1.p (cycSucc r0)) mxy
    have hden : sz - sm ≠ 0 := by dsimp [sz, sm]; linarith [hz1 r0]
    have hlin : side (L1.p r0) (L1.p (cycSucc r0)) w = (1 - (sz / (sz - sm))) * sz + (sz / (sz - sm)) * sm := by
      dsimp [w, θ, θf, sz, sm]; exact side_affine3 (by ring)
    have hz_eq : (1 - (sz / (sz - sm))) * sz + (sz / (sz - sm)) * sm = 0 := by
      field_simp; ring
    linarith
  obtain ⟨v, α, β, hα0, hβ0, hαβ, hw_seg⟩ := L1.harc_cover w hw_cl1 hw_nop1
  have hα_pos : 0 < α := lt_of_le_of_ne hα0 fun h0 => by
    subst h0; simp only [zero_smul, zero_add] at hw_seg
    have hβ1 : β = 1 := by linarith
    rw [hβ1, one_smul] at hw_seg
    exact hemp (L1.p (cycSucc v)) (L1.mem_A (cycSucc v)) (hw_seg ▸ hw_tri)
  have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 fun h0 => by
    subst h0; simp only [zero_smul, add_zero] at hw_seg
    have hα1 : α = 1 := by linarith
    rw [hα1, one_smul] at hw_seg
    exact hemp (L1.p v) (L1.mem_A v) (hw_seg ▸ hw_tri)
  exact ⟨v, w, ⟨α, β, hα_pos, hβ_pos, hαβ, hw_seg⟩, hw_tri⟩

lemma follower_quad_signs {x y p q z w : P}
    (hp_xy : 0 < side x y p) (hq_xy : 0 < side x y q)
    (hpq_z : 0 < side p q z)
    (hp_not : ¬ InOpenTri x y z p) (hq_not : ¬ InOpenTri x y z q)
    (hw_seg : w ∈ openSegment ℝ p q) (hw_tri : InOpenTri x y z w) :
    0 < side x y z ∧
    side z x p ≤ 0 ∧ 0 < side y z p ∧
    side y z q ≤ 0 ∧ 0 < side z x q ∧
    0 < side x q p ∧ 0 < side y q p ∧
    IsStrictConvexPoly 4 ![x, y, q, p] := by
  obtain ⟨α, β, hα, hβ, hαβ, hw_eq⟩ := hw_seg
  have hxyz' : 0 < side x y z := by
    have hcs := cramer_sum w x y z
    rw [side_rot2 y z w, side_rot z x w] at hcs
    linarith [hw_tri.1, hw_tri.2.1, hw_tri.2.2]
  have hp_or : side y z p ≤ 0 ∨ side z x p ≤ 0 := by
    by_contra hboth; push Not at hboth
    exact hp_not ⟨hp_xy, hboth.1, hboth.2⟩
  have hq_or : side y z q ≤ 0 ∨ side z x q ≤ 0 := by
    by_contra hboth; push Not at hboth
    exact hq_not ⟨hq_xy, hboth.1, hboth.2⟩
  have hzx_w : α * side z x p + β * side z x q = side z x w := by
    rw [← hw_eq, side_affine3 hαβ]
  have hyz_w : α * side y z p + β * side y z q = side y z w := by
    rw [← hw_eq, side_affine3 hαβ]
  have hnot_both_zx : ¬ (side z x p ≤ 0 ∧ side z x q ≤ 0) := by
    rintro ⟨h1, h2⟩; nlinarith [hw_tri.2.2]
  have hnot_both_yz : ¬ (side y z p ≤ 0 ∧ side y z q ≤ 0) := by
    rintro ⟨h1, h2⟩; nlinarith [hw_tri.2.1]
  have hp_zx_le : side z x p ≤ 0 := by
    rcases hp_or with hp_yz | hp_zx
    · exfalso
      have hq_zx : side z x q ≤ 0 := hq_or.resolve_left (fun hq_yz => hnot_both_yz ⟨hp_yz, hq_yz⟩)
      have hp_zx_pos : 0 < side z x p := lt_of_not_ge (fun hp_zx => hnot_both_zx ⟨hp_zx, hq_zx⟩)
      have hzpw_pos : 0 < side z p w := by
        rw [← hw_eq, side_affine3 hαβ, side_self_right, mul_zero, zero_add, side_rot2 p q z]
        exact mul_pos hβ hpq_z
      have hpl : side z x y * side z p w =
          side z x w * side y z p - side y z w * side z x p := by
        unfold side; ring
      have hzx_y : 0 < side z x y := by rw [side_rot2]; exact hxyz'
      nlinarith [hw_tri.2.1, hw_tri.2.2]
    · exact hp_zx
  have hq_yz_le : side y z q ≤ 0 := hq_or.resolve_right (fun hq_zx => hnot_both_zx ⟨hp_zx_le, hq_zx⟩)
  have hq_zx_pos : 0 < side z x q := by nlinarith [hw_tri.2.2]
  have hp_yz_pos : 0 < side y z p := by nlinarith [hw_tri.2.1]
  have h_xqp : 0 < side x q p := by
    have hbx := bary_det_x x y z p q
    have hpqx_neg : side p q x < 0 := by nlinarith
    rw [side_rot2, side_swap12]; linarith
  have h_yqp : 0 < side y q p := by
    have hby := bary_det_y x y z p q
    have hpqy_neg : side p q y < 0 := by nlinarith
    rw [side_rot2, side_swap12]; linarith
  refine ⟨hxyz', hp_zx_le, hp_yz_pos, hq_yz_le, hq_zx_pos, h_xqp, h_yqp, ?_⟩
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    try (exfalso; revert hij hjk; decide)
  · exact hq_xy
  · exact hp_xy
  · exact h_xqp
  · exact h_yqp

lemma quad_not_in_S_below_pq {S T0 A0 T1 A1 : Finset P}
    (_hSat0 : IsSaturated S T0)
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1)
    (hT1_eq : T1 = (by classical exact S.filter (fun u => InOpenPoly L0.N L0.p u)))
    {u0 : Fin L0.N} {v1 : Fin L1.N}
    (hquad_sc : IsStrictConvexPoly 4 ![L0.p u0, L0.p (cycSucc u0), L1.p (cycSucc v1), L1.p v1])
    {r w : P} (hwS : w ∈ S)
    (hxy_w : 0 < side (L0.p u0) (L0.p (cycSucc u0)) w)
    (hyq_w : 0 < side (L0.p (cycSucc u0)) (L1.p (cycSucc v1)) w)
    (hpx_w : 0 < side (L1.p v1) (L0.p u0) w)
    (hpq_w_le : side (L1.p v1) (L1.p (cycSucc v1)) w ≤ 0)
    (hpq_r : 0 < side (L1.p v1) (L1.p (cycSucc v1)) r)
    (hqr_w : 0 < side (L1.p (cycSucc v1)) r w)
    (hrp_w : 0 < side r (L1.p v1) w) :
    False := by
  classical
  let x := L0.p u0
  let y := L0.p (cycSucc u0)
  let p := L1.p v1
  let q := L1.p (cycSucc v1)
  let q4 : Fin 4 → P := ![x, y, q, p]
  have hw_cl4 : InClosedPoly 4 q4 w := by
    intro i
    fin_cases i
    · exact hxy_w.le
    · exact hyq_w.le
    · change 0 ≤ side q p w; rw [side_swap12]; linarith
    · exact hpx_w.le
  have hw_hull4 := (inClosedPoly_iff_mem_convexHull (by decide) hquad_sc w).mp hw_cl4
  rw [mem_finset_convexHull_iff] at hw_hull4
  obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := hw_hull4
  have hp_T1 : p ∈ T1 := L1.mem_T v1
  have hq_T1 : q ∈ T1 := L1.mem_T (cycSucc v1)
  have hp_open0 : InOpenPoly L0.N L0.p p := by
    have hp' : p ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) := hT1_eq ▸ hp_T1
    exact (Finset.mem_filter.mp hp').2
  have hq_open0 : InOpenPoly L0.N L0.p q := by
    have hq' : q ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) := hT1_eq ▸ hq_T1
    exact (Finset.mem_filter.mp hq').2
  have h_mem_open0 : ∀ z0 ∈ Finset.univ.image q4, z0 ≠ x → z0 ≠ y → InOpenPoly L0.N L0.p z0 := by
    intro z0 hz0 hzx hzy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz0
    fin_cases i
    · exact absurd rfl hzx
    · exact absurd rfl hzy
    · exact hq_open0
    · exact hp_open0
  have hex_pq : ∃ z0 ∈ Finset.univ.image q4, (z0 ≠ x ∧ z0 ≠ y) ∧ 0 < c z0 := by
    by_contra hall
    have hxy_z : side x y w = 0 := by
      rw [← hc_eq, side_sum_smul3 hc_sum]
      refine Finset.sum_eq_zero fun z0 hz0 => ?_
      by_cases hzx : z0 = x
      · rw [hzx, side_self_mid, mul_zero]
      · by_cases hzy : z0 = y
        · rw [hzy, side_self_right, mul_zero]
        · have hc0 : c z0 = 0 :=
            le_antisymm (le_of_not_gt fun hp => hall ⟨z0, hz0, ⟨hzx, hzy⟩, hp⟩) (hc_nn z0 hz0)
          rw [hc0, zero_mul]
    linarith
  obtain ⟨z0, hz0_mem, ⟨hz0x, hz0y⟩, hcz0_pos⟩ := hex_pq
  have hw_open0 : InOpenPoly L0.N L0.p w := by
    intro u
    rw [← hc_eq, side_sum_smul3 hc_sum]
    have hp0 : 0 < c z0 * side (L0.p u) (L0.p (cycSucc u)) z0 :=
      mul_pos hcz0_pos (h_mem_open0 z0 hz0_mem hz0x hz0y u)
    have hle0 : c z0 * side (L0.p u) (L0.p (cycSucc u)) z0 ≤
        ∑ a ∈ Finset.univ.image q4, c a * side (L0.p u) (L0.p (cycSucc u)) a :=
      Finset.single_le_sum (fun a ha => mul_nonneg (hc_nn a ha) (by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        fin_cases i
        · exact L0.side_cycSucc_nonneg u u0
        · exact L0.side_cycSucc_nonneg u (cycSucc u0)
        · exact (hq_open0 u).le
        · exact (hp_open0 u).le)) hz0_mem
    exact lt_of_lt_of_le hp0 hle0
  have hw_T1 : w ∈ T1 := by
    rw [hT1_eq]; exact Finset.mem_filter.mpr ⟨hwS, hw_open0⟩
  have hpq_w_nn : 0 ≤ side p q w := L1.inClosed_of_mem_T hw_T1 v1
  have hpq_w_z : side p q w = 0 := le_antisymm hpq_w_le hpq_w_nn
  -- Now cramer on (p, q, r) shows w ∈ openSegment ℝ p q!
  have hpqr_ne : side p q r ≠ 0 := ne_of_gt hpq_r
  let wp := side w q r / side p q r
  let wq := side p w r / side p q r
  have hwp_pos : 0 < wp := div_pos (by rw [side_rot2]; exact hqr_w) hpq_r
  have hwq_pos : 0 < wq := div_pos (by rw [side_rot]; exact hrp_w) hpq_r
  have hwpq_sum : wp + wq = 1 := by
    dsimp [wp, wq]
    have hcs := cramer_sum w p q r
    rw [hpq_w_z, add_zero] at hcs
    field_simp [hpqr_ne]; linarith
  have hwpq_eq : wp • p + wq • q = w := by
    ext k
    fin_cases k
    · dsimp [wp, wq]
      have hc0 := cramer_coord0 w p q r
      rw [hpq_w_z, zero_mul, add_zero] at hc0
      field_simp [hpqr_ne]; linarith
    · dsimp [wp, wq]
      have hc1 := cramer_coord1 w p q r
      rw [hpq_w_z, zero_mul, add_zero] at hc1
      field_simp [hpqr_ne]; linarith
  exact L1.harc_empty v1 w hw_T1 ⟨wp, wq, hwp_pos, hwq_pos, hwpq_sum, hwpq_eq⟩

lemma pentagon_from_top_vertex {S T0 A0 T1 A1 : Finset P}
    (hSat0 : IsSaturated S T0)
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1)
    (hT1_eq : T1 = (by classical exact S.filter (fun u => InOpenPoly L0.N L0.p u)))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w)
    {u0 : Fin L0.N} {v1 : Fin L1.N}
    (hq_xy : 0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p (cycSucc v1)))
    (hp_xy : 0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p v1))
    (hxqp : 0 < side (L0.p u0) (L1.p (cycSucc v1)) (L1.p v1))
    (hyqp : 0 < side (L0.p (cycSucc u0)) (L1.p (cycSucc v1)) (L1.p v1))
    (hquad_sc : IsStrictConvexPoly 4 ![L0.p u0, L0.p (cycSucc u0), L1.p (cycSucc v1), L1.p v1])
    {r : P} (hrS : r ∈ S)
    (hpqr : 0 < side (L1.p v1) (L1.p (cycSucc v1)) r)
    (hyqr : 0 < side (L0.p (cycSucc u0)) (L1.p (cycSucc v1)) r)
    (hpxr : 0 < side (L1.p v1) (L0.p u0) r)
    (hxyr : 0 < side (L0.p u0) (L0.p (cycSucc u0)) r)
    (hxqr : 0 < side (L0.p u0) (L1.p (cycSucc v1)) r)
    (hyrp : 0 < side (L0.p (cycSucc u0)) r (L1.p v1))
    (htri_emp : ∀ w ∈ S, ¬ InOpenTri (L1.p v1) (L1.p (cycSucc v1)) r w) :
    False := by
  classical
  let x := L0.p u0
  let y := L0.p (cycSucc u0)
  let p := L1.p v1
  let q := L1.p (cycSucc v1)
  let g : Fin 5 → P := ![x, y, q, r, p]
  have hpS : p ∈ S := by
    have hp' : p ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
      Eq.mp (congrArg (p ∈ ·) hT1_eq) (L1.mem_T v1)
    exact (Finset.mem_filter.mp hp').1
  have hqS : q ∈ S := by
    have hq' : q ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
      Eq.mp (congrArg (q ∈ ·) hT1_eq) (L1.mem_T (cycSucc v1))
    exact (Finset.mem_filter.mp hq').1
  have hgS : ∀ i, g i ∈ S := by
    intro i; fin_cases i
    · exact hSat0.1 (L0.mem_T u0)
    · exact hSat0.1 (L0.mem_T (cycSucc u0))
    · exact hqS
    · exact hrS
    · exact hpS
  have hg_sc : IsStrictConvexPoly 5 g := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      try (exfalso; revert hij hjk; decide)
    · exact hq_xy
    · exact hxyr
    · exact hp_xy
    · exact hxqr
    · exact hxqp
    · change 0 < side x r p; rw [side_rot p x r]; exact hpxr
    · exact hyqr
    · exact hyqp
    · exact hyrp
    · change 0 < side q r p; rw [side_rot p q r]; exact hpqr
  obtain ⟨w, hwS, hw_open5⟩ := hno5 g hgS hg_sc
  have h0 := hw_open5 0
  have h1 := hw_open5 1
  have h2 := hw_open5 2
  have h3 := hw_open5 3
  have h4 := hw_open5 4
  change 0 < side x y w at h0
  change 0 < side y q w at h1
  change 0 < side q r w at h2
  change 0 < side r p w at h3
  change 0 < side p x w at h4
  by_cases hpqw : side p q w ≤ 0
  · exact quad_not_in_S_below_pq hSat0 L0 L1 hT1_eq hquad_sc hwS h0 h1 h4 hpqw hpqr h2 h3
  · exact htri_emp w hwS ⟨lt_of_not_ge hpqw, h2, h3⟩

lemma claim_B_and_C {S T0 A0 T1 A1 : Finset P}
    (hSat0 : IsSaturated S T0)
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1)
    (hT1_eq : T1 = (by classical exact S.filter (fun u => InOpenPoly L0.N L0.p u)))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w)
    {z : P} (hzS : z ∈ S) (_hz0 : InOpenPoly L0.N L0.p z) (hz1 : InOpenPoly L1.N L1.p z)
    {u0 : Fin L0.N} {v1 : Fin L1.N}
    (hemp0 : ∀ w ∈ A1, ¬ InOpenTri (L0.p u0) (L0.p (cycSucc u0)) z w)
    (hfoll : ∃ w ∈ openSegment ℝ (L1.p v1) (L1.p (cycSucc v1)),
      InOpenTri (L0.p u0) (L0.p (cycSucc u0)) z w) :
    let x := L0.p u0
    let y := L0.p (cycSucc u0)
    let p := L1.p v1
    let q := L1.p (cycSucc v1)
    (0 < side x y p ∧ 0 < side x y q ∧ 0 < side x y z ∧ 0 < side p q z ∧
      side z x p ≤ 0 ∧ 0 < side y z p ∧
      side y z q ≤ 0 ∧ 0 < side z x q ∧
      0 < side x q p ∧ 0 < side y q p ∧
      IsStrictConvexPoly 4 ![x, y, q, p]) ∧
    (∀ w ∈ S, ¬ InOpenTri p q z w) ∧
    (side z x p = 0 ∨ side y z q = 0) := by
  classical
  intro x y p q
  have hp_open0 : InOpenPoly L0.N L0.p p := by
    have hp' : p ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) := hT1_eq ▸ L1.mem_T v1
    exact (Finset.mem_filter.mp hp').2
  have hq_open0 : InOpenPoly L0.N L0.p q := by
    have hq' : q ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) := hT1_eq ▸ L1.mem_T (cycSucc v1)
    exact (Finset.mem_filter.mp hq').2
  have hp_xy : 0 < side x y p := hp_open0 u0
  have hq_xy : 0 < side x y q := hq_open0 u0
  have hpq_z : 0 < side p q z := hz1 v1
  obtain ⟨w0, hw0_seg, hw0_tri⟩ := hfoll
  obtain ⟨hxyz, hp_zx_le, hp_yz_pos, hq_yz_le, hq_zx_pos, hxqp, hyqp, hquad_sc⟩ :=
    follower_quad_signs hp_xy hq_xy hpq_z
      (hemp0 p (L1.mem_A v1)) (hemp0 q (L1.mem_A (cycSucc v1))) hw0_seg hw0_tri
  refine ⟨⟨hp_xy, hq_xy, hxyz, hpq_z, hp_zx_le, hp_yz_pos, hq_yz_le, hq_zx_pos,
    hxqp, hyqp, hquad_sc⟩, ?_, ?_⟩
  · -- Claim B: ∀ w ∈ S, ¬ InOpenTri p q z w
    intro w_bad hw_badS hw_bad_tri
    let D := S.filter (fun u => InOpenTri p q z u)
    have hD_ne : D.Nonempty := ⟨w_bad, Finset.mem_filter.mpr ⟨hw_badS, hw_bad_tri⟩⟩
    obtain ⟨r, hrD, hr_min⟩ := Finset.exists_min_image D (fun u => side p q u) hD_ne
    obtain ⟨hrS, hr_tri⟩ := Finset.mem_filter.mp hrD
    obtain ⟨cp, cq, cz, hcp, hcq, hcz, hc_sum, hr_eq, _, _, hcz_eq⟩ :=
      open_triangle_bary hpq_z (by rw [side_rot2]; exact hr_tri.2.1)
        (by rw [side_rot]; exact hr_tri.2.2) hr_tri.1
    have haff : ∀ a b : P, side a b r = cp * side a b p + cq * side a b q + cz * side a b z := by
      intro a b
      have hr0 : r 0 = cp * p 0 + cq * q 0 + cz * z 0 := by rw [← hr_eq]; simp
      have hr1 : r 1 = cp * p 1 + cq * q 1 + cz * z 1 := by rw [← hr_eq]; simp
      have hcz' : cz = 1 - cp - cq := by linarith
      unfold side; rw [hr0, hr1, hcz']; ring
    have hpqr : 0 < side p q r := hr_tri.1
    have hyqr : 0 < side y q r := by
      rw [haff, side_self_right, mul_zero, add_zero]
      have hyqz : 0 ≤ side y q z := by rw [side_swap23]; linarith
      exact add_pos_of_pos_of_nonneg (mul_pos hcp hyqp) (mul_nonneg hcz.le hyqz)
    have hpxr : 0 < side p x r := by
      rw [haff, side_self_mid, mul_zero, zero_add]
      have hpxq : 0 < side p x q := by rw [side_rot2]; exact hxqp
      have hpxz : 0 ≤ side p x z := by rw [side_swap13]; linarith
      exact add_pos_of_pos_of_nonneg (mul_pos hcq hpxq) (mul_nonneg hcz.le hpxz)
    have hxyr : 0 < side x y r := by
      rw [haff]
      exact add_pos (add_pos (mul_pos hcp hp_xy) (mul_pos hcq hq_xy)) (mul_pos hcz hxyz)
    have hxqr : 0 < side x q r := by
      rw [haff, side_self_right, mul_zero, add_zero]
      have hxqz : 0 < side x q z := by rw [side_rot z x q]; exact hq_zx_pos
      exact add_pos (mul_pos hcp hxqp) (mul_pos hcz hxqz)
    have hyrp : 0 < side y r p := by
      rw [side_swap23, haff, side_self_right, mul_zero, zero_add]
      have hypq : side y p q < 0 := by rw [side_swap23]; linarith
      have hypz : side y p z < 0 := by rw [side_swap23]; linarith
      have hneg := add_neg (mul_neg_of_pos_of_neg hcq hypq) (mul_neg_of_pos_of_neg hcz hypz)
      linarith
    have htri_emp : ∀ w ∈ S, ¬ InOpenTri p q r w := by
      intro w hwS hw_tri
      obtain ⟨bp, bq, br, hbp, hbq, hbr, hb_sum, hw_eq, _, _, hbr_eq⟩ :=
        open_triangle_bary hpqr (by rw [side_rot2]; exact hw_tri.2.1)
          (by rw [side_rot]; exact hw_tri.2.2) hw_tri.1
      have hw_aff : ∀ a b : P, side a b w = bp * side a b p + bq * side a b q + br * side a b r := by
        intro a b
        have hw0 : w 0 = bp * p 0 + bq * q 0 + br * r 0 := by rw [← hw_eq]; simp
        have hw1 : w 1 = bp * p 1 + bq * q 1 + br * r 1 := by rw [← hw_eq]; simp
        have hbr' : br = 1 - bp - bq := by linarith
        unfold side; rw [hw0, hw1, hbr']; ring
      have hw_pqr_tri : InOpenTri p q z w := by
        refine ⟨hw_tri.1, ?_, ?_⟩
        · rw [hw_aff, side_self_mid, mul_zero, add_zero]
          have hqzp : 0 < side q z p := by rw [side_rot p q z]; exact hpq_z
          exact add_pos (mul_pos hbp hqzp) (mul_pos hbr hr_tri.2.1)
        · rw [hw_aff, side_self_right, mul_zero, zero_add]
          have hzpq : 0 < side z p q := by rw [side_rot2 p q z]; exact hpq_z
          exact add_pos (mul_pos hbq hzpq) (mul_pos hbr hr_tri.2.2)
      have hwD : w ∈ D := Finset.mem_filter.mpr ⟨hwS, hw_pqr_tri⟩
      have hle_min := hr_min w hwD
      have hbr_lt1 : br < 1 := by linarith
      have hpqw_eq : side p q w = br * side p q r := by
        rw [hbr_eq]; have : side p q r ≠ 0 := ne_of_gt hpqr; field_simp
      have hpqw_lt : side p q w < side p q r := by
        rw [hpqw_eq]; exact mul_lt_of_lt_one_left hpqr hbr_lt1
      exact absurd hpqw_lt (not_lt_of_ge hle_min)
    exact pentagon_from_top_vertex hSat0 L0 L1 hT1_eq hno5
      hq_xy hp_xy hxqp hyqp hquad_sc hrS hpqr hyqr hpxr hxyr hxqr hyrp htri_emp
  · -- Claim C: side z x p = 0 ∨ side y z q = 0
    by_contra hnot_al
    push Not at hnot_al
    have hp_zx_lt : side z x p < 0 := lt_of_le_of_ne hp_zx_le hnot_al.1
    have hq_yz_lt : side y z q < 0 := lt_of_le_of_ne hq_yz_le hnot_al.2
    let D := S.filter (fun u => InClosedTri p q z u ∧ 0 < side p q u)
    have hzD : z ∈ D := Finset.mem_filter.mpr ⟨hzS,
      ⟨hpq_z.le, by simp [side_self_right], by simp [side_self_mid]⟩, hpq_z⟩
    obtain ⟨r, hrD, hr_min⟩ := Finset.exists_min_image D (fun u => side p q u) ⟨z, hzD⟩
    obtain ⟨hrS, hr_cl, hpqr⟩ := Finset.mem_filter.mp hrD
    obtain ⟨cp, cq, cz, hcp, hcq, hcz, hc_sum, hr_eq⟩ :
        ∃ cp cq cz : ℝ, 0 ≤ cp ∧ 0 ≤ cq ∧ 0 < cz ∧ cp + cq + cz = 1 ∧
          cp • p + cq • q + cz • z = r := by
      have hpqz_ne : side p q z ≠ 0 := ne_of_gt hpq_z
      refine ⟨side r q z / side p q z, side p r z / side p q z, side p q r / side p q z,
        div_nonneg (by rw [side_rot2]; exact hr_cl.2.1) hpq_z.le,
        div_nonneg (by rw [side_rot]; exact hr_cl.2.2) hpq_z.le,
        div_pos hpqr hpq_z, ?_, ?_⟩
      · have hcs := cramer_sum r p q z; field_simp [hpqz_ne]; linarith
      · ext k
        fin_cases k
        · dsimp; have hc0 := cramer_coord0 r p q z; field_simp [hpqz_ne]; linarith
        · dsimp; have hc1 := cramer_coord1 r p q z; field_simp [hpqz_ne]; linarith
    have haff : ∀ a b : P, side a b r = cp * side a b p + cq * side a b q + cz * side a b z := by
      intro a b
      have hr0 : r 0 = cp * p 0 + cq * q 0 + cz * z 0 := by rw [← hr_eq]; simp
      have hr1 : r 1 = cp * p 1 + cq * q 1 + cz * z 1 := by rw [← hr_eq]; simp
      have hcz' : cz = 1 - cp - cq := by linarith
      unfold side; rw [hr0, hr1, hcz']; ring
    have hyqr : 0 < side y q r := by
      rw [haff, side_self_right, mul_zero, add_zero]
      have hyqz : 0 < side y q z := by rw [side_swap23]; linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hcp hyqp.le) (mul_pos hcz hyqz)
    have hpxr : 0 < side p x r := by
      rw [haff, side_self_mid, mul_zero, zero_add]
      have hpxq : 0 < side p x q := by rw [side_rot2]; exact hxqp
      have hpxz : 0 < side p x z := by rw [side_swap13]; linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hcq hpxq.le) (mul_pos hcz hpxz)
    have hxyr : 0 < side x y r := by
      rw [haff]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hcp hp_xy.le) (mul_nonneg hcq hq_xy.le))
        (mul_pos hcz hxyz)
    have hxqr : 0 < side x q r := by
      rw [haff, side_self_right, mul_zero, add_zero]
      have hxqz : 0 < side x q z := by rw [side_rot z x q]; exact hq_zx_pos
      exact add_pos_of_nonneg_of_pos (mul_nonneg hcp hxqp.le) (mul_pos hcz hxqz)
    have hyrp : 0 < side y r p := by
      rw [side_swap23, haff, side_self_right, mul_zero, zero_add]
      have hypq : side y p q < 0 := by rw [side_swap23]; linarith
      have hypz : side y p z < 0 := by rw [side_swap23]; linarith
      have h1 : cq * side y p q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcq hypq.le
      have h2 : cz * side y p z < 0 := mul_neg_of_pos_of_neg hcz hypz
      linarith
    have htri_emp : ∀ w ∈ S, ¬ InOpenTri p q r w := by
      intro w hwS hw_tri
      obtain ⟨bp, bq, br, hbp, hbq, hbr, hb_sum, hw_eq, _, _, hbr_eq⟩ :=
        open_triangle_bary hpqr (by rw [side_rot2]; exact hw_tri.2.1)
          (by rw [side_rot]; exact hw_tri.2.2) hw_tri.1
      have hw_aff : ∀ a b : P, side a b w = bp * side a b p + bq * side a b q + br * side a b r := by
        intro a b
        have hw0 : w 0 = bp * p 0 + bq * q 0 + br * r 0 := by rw [← hw_eq]; simp
        have hw1 : w 1 = bp * p 1 + bq * q 1 + br * r 1 := by rw [← hw_eq]; simp
        have hbr' : br = 1 - bp - bq := by linarith
        unfold side; rw [hw0, hw1, hbr']; ring
      have hw_cl_z : InClosedTri p q z w := by
        refine ⟨hw_tri.1.le, ?_, ?_⟩
        · rw [hw_aff, side_self_mid, mul_zero, add_zero]
          have hqzp : 0 < side q z p := by rw [side_rot p q z]; exact hpq_z
          exact add_nonneg (mul_pos hbp hqzp).le (mul_nonneg hbr.le hr_cl.2.1)
        · rw [hw_aff, side_self_right, mul_zero, zero_add]
          have hzpq : 0 < side z p q := by rw [side_rot2 p q z]; exact hpq_z
          exact add_nonneg (mul_pos hbq hzpq).le (mul_nonneg hbr.le hr_cl.2.2)
      have hwD : w ∈ D := Finset.mem_filter.mpr ⟨hwS, hw_cl_z, hw_tri.1⟩
      have hle_min := hr_min w hwD
      have hbr_lt1 : br < 1 := by linarith
      have hpqw_eq : side p q w = br * side p q r := by
        rw [hbr_eq]; have : side p q r ≠ 0 := ne_of_gt hpqr; field_simp
      have hpqw_lt : side p q w < side p q r := by
        rw [hpqw_eq]; exact mul_lt_of_lt_one_left hpqr hbr_lt1
      exact absurd hpqw_lt (not_lt_of_ge hle_min)
    exact pentagon_from_top_vertex hSat0 L0 L1 hT1_eq hno5
      hq_xy hp_xy hxqp hyqp hquad_sc hrS hpqr hyqr hpxr hxyr hxqr hyrp htri_emp

lemma aligned_left_convex_comb {x y z p : P}
    (hxyz : 0 < side x y z) (hxy_p : 0 < side x y p) (hyz_p : 0 < side y z p)
    (hzx_p : side z x p = 0) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ p = (1 - α) • x + α • z := by
  have hxyz_ne : side x y z ≠ 0 := ne_of_gt hxyz
  let α := side x y p / side x y z
  have h1mα : 1 - α = side y z p / side x y z := by
    dsimp [α]
    have hcs := cramer_sum p x y z
    rw [show side p y z = side y z p from side_rot2 y z p,
      show side x p z = side z x p from side_rot z x p, hzx_p, add_zero] at hcs
    field_simp [hxyz_ne]; linarith
  have hα_pos : 0 < α := div_pos hxy_p hxyz
  have hα_lt1 : α < 1 := by have : 0 < 1 - α := h1mα ▸ div_pos hyz_p hxyz; linarith
  refine ⟨α, hα_pos, hα_lt1, ?_⟩
  rw [h1mα]
  dsimp [α]
  have hp_z : side x p z = 0 := by rw [side_rot z x p]; exact hzx_p
  ext k
  fin_cases k
  · dsimp
    have hc0 := cramer_coord0 p x y z
    rw [hp_z, zero_mul, add_zero, side_rot2 y z p] at hc0
    field_simp [hxyz_ne]; linarith
  · dsimp
    have hc1 := cramer_coord1 p x y z
    rw [hp_z, zero_mul, add_zero, side_rot2 y z p] at hc1
    field_simp [hxyz_ne]; linarith

lemma aligned_right_convex_comb {x y z q : P}
    (hxyz : 0 < side x y z) (hxy_q : 0 < side x y q) (hzx_q : 0 < side z x q)
    (hyz_q : side y z q = 0) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ q = (1 - β) • y + β • z := by
  have hxyz_ne : side x y z ≠ 0 := ne_of_gt hxyz
  let β := side x y q / side x y z
  have h1mβ : 1 - β = side z x q / side x y z := by
    dsimp [β]
    have hcs := cramer_sum q x y z
    rw [show side q y z = side y z q from side_rot2 y z q, hyz_q, zero_add,
      show side x q z = side z x q from side_rot z x q] at hcs
    field_simp [hxyz_ne]; linarith
  have hβ_pos : 0 < β := div_pos hxy_q hxyz
  have hβ_lt1 : β < 1 := by have : 0 < 1 - β := h1mβ ▸ div_pos hzx_q hxyz; linarith
  refine ⟨β, hβ_pos, hβ_lt1, ?_⟩
  rw [h1mβ]
  dsimp [β]
  have hq_z : side q y z = 0 := by rw [side_rot2 y z q]; exact hyz_q
  ext k
  fin_cases k
  · dsimp
    have hc0 := cramer_coord0 q x y z
    rw [hq_z, zero_mul, zero_add, side_rot z x q] at hc0
    field_simp [hxyz_ne]; linarith
  · dsimp
    have hc1 := cramer_coord1 q x y z
    rw [hq_z, zero_mul, zero_add, side_rot z x q] at hc1
    field_simp [hxyz_ne]; linarith

lemma transition_left_to_right_contra {S T0 A0 T1 A1 T2 A2 : Finset P}
    (hSat0 : IsSaturated S T0)
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1) (L2 : LayerPoly T2 A2)
    (hT1_eq : T1 = (by classical exact S.filter (fun u => InOpenPoly L0.N L0.p u)))
    (hT2_eq : T2 = (by classical exact S.filter (fun u => InOpenPoly L1.N L1.p u)))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w)
    {z : P}
    {u0 : Fin L0.N} {u1 : Fin L1.N} {u2 : Fin L2.N}
    (hs1 : 0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p u1) ∧
      0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) ∧
      0 < side (L0.p u0) (L0.p (cycSucc u0)) z ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) z ∧
      side z (L0.p u0) (L1.p u1) ≤ 0 ∧
      0 < side (L0.p (cycSucc u0)) z (L1.p u1) ∧
      side (L0.p (cycSucc u0)) z (L1.p (cycSucc u1)) ≤ 0 ∧
      0 < side z (L0.p u0) (L1.p (cycSucc u1)) ∧
      0 < side (L0.p u0) (L1.p (cycSucc u1)) (L1.p u1) ∧
      0 < side (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) (L1.p u1) ∧
      IsStrictConvexPoly 4 ![L0.p u0, L0.p (cycSucc u0), L1.p (cycSucc u1), L1.p u1])
    (hs2 : 0 < side (L1.p u1) (L1.p (cycSucc u1)) (L2.p u2) ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) z ∧
      0 < side (L2.p u2) (L2.p (cycSucc u2)) z ∧
      side z (L1.p u1) (L2.p u2) ≤ 0 ∧
      0 < side (L1.p (cycSucc u1)) z (L2.p u2) ∧
      side (L1.p (cycSucc u1)) z (L2.p (cycSucc u2)) ≤ 0 ∧
      0 < side z (L1.p u1) (L2.p (cycSucc u2)) ∧
      0 < side (L1.p u1) (L2.p (cycSucc u2)) (L2.p u2) ∧
      0 < side (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) (L2.p u2) ∧
      IsStrictConvexPoly 4 ![L1.p u1, L1.p (cycSucc u1), L2.p (cycSucc u2), L2.p u2])
    (hL0 : side z (L0.p u0) (L1.p u1) = 0)
    (hnotR0 : side (L0.p (cycSucc u0)) z (L1.p (cycSucc u1)) ≠ 0)
    (hR1 : side (L1.p (cycSucc u1)) z (L2.p (cycSucc u2)) = 0) :
    False := by
  classical
  let x0 := L0.p u0
  let y0 := L0.p (cycSucc u0)
  let x1 := L1.p u1
  let y1 := L1.p (cycSucc u1)
  let x2 := L2.p u2
  let y2 := L2.p (cycSucc u2)
  rcases hs1 with ⟨hx1_xy0, hy1_xy0, hxy0_z, hxy1_z, _, hyz0_x1, hyz0_y1_le, hzx0_y1,
    hx0y1x1, hy0y1x1, hquad0⟩
  rcases hs2 with ⟨_, hy2_xy1, _, _, _, _, _, hzx1_y2, hx1y2x2, hy1y2x2, _⟩
  have hyz0_y1_lt : side y0 z y1 < 0 := lt_of_le_of_ne hyz0_y1_le hnotR0
  obtain ⟨α, hα0, hα1, hx1_eq⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ x1 = (1 - α) • x0 + α • z :=
    aligned_left_convex_comb hxy0_z hx1_xy0 hyz0_x1 hL0
  obtain ⟨β, hβ0, hβ1, hy2_eq⟩ : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ y2 = (1 - β) • y1 + β • z :=
    aligned_right_convex_comb hxy1_z hy2_xy1 hzx1_y2 hR1
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  let g : Fin 5 → P := ![x0, y0, y1, y2, x1]
  have hx1_f : x1 ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
    Eq.mp (congrArg (x1 ∈ ·) hT1_eq) (L1.mem_T u1)
  have hy1_f : y1 ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
    Eq.mp (congrArg (y1 ∈ ·) hT1_eq) (L1.mem_T (cycSucc u1))
  have hy2_f : y2 ∈ S.filter (fun u => InOpenPoly L1.N L1.p u) :=
    Eq.mp (congrArg (y2 ∈ ·) hT2_eq) (L2.mem_T (cycSucc u2))
  have hx1S : x1 ∈ S := (Finset.mem_filter.mp hx1_f).1
  have hy1S : y1 ∈ S := (Finset.mem_filter.mp hy1_f).1
  have hy2S : y2 ∈ S := (Finset.mem_filter.mp hy2_f).1
  have hgS : ∀ i, g i ∈ S := by
    intro i; fin_cases i
    · exact hSat0.1 (L0.mem_T u0)
    · exact hSat0.1 (L0.mem_T (cycSucc u0))
    · exact hy1S
    · exact hy2S
    · exact hx1S
  have hg_sc : IsStrictConvexPoly 5 g := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      try (exfalso; revert hij hjk; decide)
    · exact hy1_xy0
    · change 0 < side x0 y0 y2
      rw [hy2_eq, side_affine3 (by ring)]
      change 0 < (1 - β) * side (L0.p u0) (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) +
        β * side (L0.p u0) (L0.p (cycSucc u0)) z
      nlinarith
    · exact hx1_xy0
    · change 0 < side x0 y1 y2
      rw [hy2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add, side_rot z x0 y1]
      exact mul_pos hβ0 hzx0_y1
    · exact hx0y1x1
    · change 0 < side x0 y2 x1
      rw [side_swap23, hx1_eq, side_affine2 (by ring), side_self_left, mul_zero, zero_add,
        hy2_eq, side_affine3 (by ring), side_self_right, mul_zero, add_zero, side_swap12 z x0 y1]
      have hpos : 0 < α * (1 - β) := mul_pos hα0 h1mβ
      change 0 < -(α * ((1 - β) * -side z (L0.p u0) (L1.p (cycSucc u1))))
      nlinarith
    · change 0 < side y0 y1 y2
      rw [hy2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add, side_swap23]
      nlinarith
    · exact hy0y1x1
    · change 0 < side y0 y2 x1
      rw [side_rot x1 y0 y2, hy2_eq, side_affine3 (by ring)]
      have h1 : side x1 y0 y1 = side (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) (L1.p u1) :=
        side_rot2 y0 y1 x1
      have h2 : side x1 y0 z = (1 - α) * side (L0.p u0) (L0.p (cycSucc u0)) z := by
        rw [hx1_eq, side_affine1 (by ring), side_self_mid, mul_zero, add_zero]
      rw [h1, h2]
      exact add_pos (mul_pos h1mβ hy0y1x1) (mul_pos hβ0 (mul_pos h1mα hxy0_z))
    · change 0 < side y1 y2 x1
      rw [side_rot x1 y1 y2, hy2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add]
      exact mul_pos hβ0 hxy1_z
  obtain ⟨w, hwS, hw_open5⟩ := hno5 g hgS hg_sc
  have h0 := hw_open5 0; change 0 < side x0 y0 w at h0
  have h1 := hw_open5 1; change 0 < side y0 y1 w at h1
  have h2 := hw_open5 2; change 0 < side y1 y2 w at h2
  have h3 := hw_open5 3; change 0 < side y2 x1 w at h3
  have h4 := hw_open5 4; change 0 < side x1 x0 w at h4
  have hx1y1_y2 : 0 < side x1 y1 y2 := by
    rw [hy2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add]
    exact mul_pos hβ0 hxy1_z
  by_cases hpqw : side x1 y1 w ≤ 0
  · exact quad_not_in_S_below_pq hSat0 L0 L1 hT1_eq hquad0 hwS h0 h1 h4 hpqw hx1y1_y2 h2 h3
  · have htri : InOpenTri x1 y1 y2 w := ⟨lt_of_not_ge hpqw, h2, h3⟩
    obtain ⟨bp, bq, br, hbp, hbq, hbr, hb_sum, hw_eq, _, _, _⟩ :=
      open_triangle_bary hx1y1_y2 (by rw [side_rot2]; exact h2)
        (by rw [side_rot]; exact h3) htri.1
    have hy2_open1 : InOpenPoly L1.N L1.p y2 := (Finset.mem_filter.mp hy2_f).2
    have hw_open1 : InOpenPoly L1.N L1.p w := by
      intro u
      have hw_aff : side (L1.p u) (L1.p (cycSucc u)) w =
          bp * side (L1.p u) (L1.p (cycSucc u)) x1 +
          bq * side (L1.p u) (L1.p (cycSucc u)) y1 +
          br * side (L1.p u) (L1.p (cycSucc u)) y2 := by
        have hw0 : w 0 = bp * x1 0 + bq * y1 0 + br * y2 0 := by rw [← hw_eq]; simp
        have hw1 : w 1 = bp * x1 1 + bq * y1 1 + br * y2 1 := by rw [← hw_eq]; simp
        have hbr' : br = 1 - bp - bq := by linarith
        unfold side; rw [hw0, hw1, hbr']; ring
      rw [hw_aff]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hbp.le (L1.side_cycSucc_nonneg u u1))
          (mul_nonneg hbq.le (L1.side_cycSucc_nonneg u (cycSucc u1))))
        (mul_pos hbr (hy2_open1 u))
    have hw_T2 : w ∈ T2 := by rw [hT2_eq]; exact Finset.mem_filter.mpr ⟨hwS, hw_open1⟩
    have hx2y2_w_nn : 0 ≤ side x2 y2 w := L2.inClosed_of_mem_T hw_T2 u2
    have hx2y2_aff : side x2 y2 w =
        bp * side x2 y2 x1 + bq * side x2 y2 y1 + br * side x2 y2 y2 := by
      have hw0 : w 0 = bp * x1 0 + bq * y1 0 + br * y2 0 := by rw [← hw_eq]; simp
      have hw1 : w 1 = bp * x1 1 + bq * y1 1 + br * y2 1 := by rw [← hw_eq]; simp
      have hbr' : br = 1 - bp - bq := by linarith
      unfold side; rw [hw0, hw1, hbr']; ring
    have hx2y2_x1_neg : side x2 y2 x1 < 0 := by
      rw [side_swap13]; change -side (L1.p u1) (L2.p (cycSucc u2)) (L2.p u2) < 0; linarith
    have hx2y2_y1_neg : side x2 y2 y1 < 0 := by
      rw [side_swap13]; change -side (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) (L2.p u2) < 0; linarith
    rw [side_self_right, mul_zero, add_zero] at hx2y2_aff
    have hneg : side x2 y2 w < 0 := by
      rw [hx2y2_aff]
      exact add_neg (mul_neg_of_pos_of_neg hbp hx2y2_x1_neg) (mul_neg_of_pos_of_neg hbq hx2y2_y1_neg)
    exact absurd hneg (not_lt_of_ge hx2y2_w_nn)

lemma transition_right_to_left_contra {S T0 A0 T1 A1 T2 A2 : Finset P}
    (hSat0 : IsSaturated S T0)
    (L0 : LayerPoly T0 A0) (L1 : LayerPoly T1 A1) (L2 : LayerPoly T2 A2)
    (hT1_eq : T1 = (by classical exact S.filter (fun u => InOpenPoly L0.N L0.p u)))
    (hT2_eq : T2 = (by classical exact S.filter (fun u => InOpenPoly L1.N L1.p u)))
    (hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
      ∃ w ∈ S, InOpenPoly 5 v w)
    {z : P}
    {u0 : Fin L0.N} {u1 : Fin L1.N} {u2 : Fin L2.N}
    (hs1 : 0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p u1) ∧
      0 < side (L0.p u0) (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) ∧
      0 < side (L0.p u0) (L0.p (cycSucc u0)) z ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) z ∧
      side z (L0.p u0) (L1.p u1) ≤ 0 ∧
      0 < side (L0.p (cycSucc u0)) z (L1.p u1) ∧
      side (L0.p (cycSucc u0)) z (L1.p (cycSucc u1)) ≤ 0 ∧
      0 < side z (L0.p u0) (L1.p (cycSucc u1)) ∧
      0 < side (L0.p u0) (L1.p (cycSucc u1)) (L1.p u1) ∧
      0 < side (L0.p (cycSucc u0)) (L1.p (cycSucc u1)) (L1.p u1) ∧
      IsStrictConvexPoly 4 ![L0.p u0, L0.p (cycSucc u0), L1.p (cycSucc u1), L1.p u1])
    (hs2 : 0 < side (L1.p u1) (L1.p (cycSucc u1)) (L2.p u2) ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) ∧
      0 < side (L1.p u1) (L1.p (cycSucc u1)) z ∧
      0 < side (L2.p u2) (L2.p (cycSucc u2)) z ∧
      side z (L1.p u1) (L2.p u2) ≤ 0 ∧
      0 < side (L1.p (cycSucc u1)) z (L2.p u2) ∧
      side (L1.p (cycSucc u1)) z (L2.p (cycSucc u2)) ≤ 0 ∧
      0 < side z (L1.p u1) (L2.p (cycSucc u2)) ∧
      0 < side (L1.p u1) (L2.p (cycSucc u2)) (L2.p u2) ∧
      0 < side (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) (L2.p u2) ∧
      IsStrictConvexPoly 4 ![L1.p u1, L1.p (cycSucc u1), L2.p (cycSucc u2), L2.p u2])
    (hR0 : side (L0.p (cycSucc u0)) z (L1.p (cycSucc u1)) = 0)
    (hnotL0 : side z (L0.p u0) (L1.p u1) ≠ 0)
    (hL1 : side z (L1.p u1) (L2.p u2) = 0) :
    False := by
  classical
  let x0 := L0.p u0
  let y0 := L0.p (cycSucc u0)
  let x1 := L1.p u1
  let y1 := L1.p (cycSucc u1)
  let x2 := L2.p u2
  let y2 := L2.p (cycSucc u2)
  rcases hs1 with ⟨hx1_xy0, hy1_xy0, hxy0_z, hxy1_z, hzx0_x1_le, hyz0_x1, _, hzx0_y1,
    hx0y1x1, hy0y1x1, hquad0⟩
  rcases hs2 with ⟨hx2_xy1, _, _, _, _, hyz1_x2, _, _, hx1y2x2, hy1y2x2, _⟩
  have hzx0_x1_lt : side z x0 x1 < 0 := lt_of_le_of_ne hzx0_x1_le hnotL0
  obtain ⟨α, hα0, hα1, hy1_eq⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ y1 = (1 - α) • y0 + α • z :=
    aligned_right_convex_comb hxy0_z hy1_xy0 hzx0_y1 hR0
  obtain ⟨β, hβ0, hβ1, hx2_eq⟩ : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ x2 = (1 - β) • x1 + β • z :=
    aligned_left_convex_comb hxy1_z hx2_xy1 hyz1_x2 hL1
  have h1mα : 0 < 1 - α := by linarith
  have h1mβ : 0 < 1 - β := by linarith
  let g : Fin 5 → P := ![x0, y0, y1, x2, x1]
  have hx1_f : x1 ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
    Eq.mp (congrArg (x1 ∈ ·) hT1_eq) (L1.mem_T u1)
  have hy1_f : y1 ∈ S.filter (fun u => InOpenPoly L0.N L0.p u) :=
    Eq.mp (congrArg (y1 ∈ ·) hT1_eq) (L1.mem_T (cycSucc u1))
  have hx2_f : x2 ∈ S.filter (fun u => InOpenPoly L1.N L1.p u) :=
    Eq.mp (congrArg (x2 ∈ ·) hT2_eq) (L2.mem_T u2)
  have hx1S : x1 ∈ S := (Finset.mem_filter.mp hx1_f).1
  have hy1S : y1 ∈ S := (Finset.mem_filter.mp hy1_f).1
  have hx2S : x2 ∈ S := (Finset.mem_filter.mp hx2_f).1
  have hgS : ∀ i, g i ∈ S := by
    intro i; fin_cases i
    · exact hSat0.1 (L0.mem_T u0)
    · exact hSat0.1 (L0.mem_T (cycSucc u0))
    · exact hy1S
    · exact hx2S
    · exact hx1S
  have hg_sc : IsStrictConvexPoly 5 g := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      try (exfalso; revert hij hjk; decide)
    · exact hy1_xy0
    · change 0 < side x0 y0 x2
      rw [hx2_eq, side_affine3 (by ring)]
      change 0 < (1 - β) * side (L0.p u0) (L0.p (cycSucc u0)) (L1.p u1) +
        β * side (L0.p u0) (L0.p (cycSucc u0)) z
      nlinarith
    · exact hx1_xy0
    · change 0 < side x0 y1 x2
      rw [hx2_eq, side_affine3 (by ring)]
      have h2 : side x0 y1 z = (1 - α) * side (L0.p u0) (L0.p (cycSucc u0)) z := by
        rw [hy1_eq, side_affine2 (by ring), side_self_right, mul_zero, add_zero]
      rw [h2]
      exact add_pos (mul_pos h1mβ hx0y1x1) (mul_pos hβ0 (mul_pos h1mα hxy0_z))
    · exact hx0y1x1
    · change 0 < side x0 x2 x1
      rw [side_swap23, hx2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add]
      have hxz : side x0 x1 z = side z x0 x1 := side_rot z x0 x1
      nlinarith
    · change 0 < side y0 y1 x2
      rw [hy1_eq, side_affine2 (by ring), side_self_left, mul_zero, zero_add,
        hx2_eq, side_affine3 (by ring), side_self_right, mul_zero, add_zero]
      exact mul_pos hα0 (mul_pos h1mβ hyz0_x1)
    · exact hy0y1x1
    · change 0 < side y0 x2 x1
      rw [side_swap23, hx2_eq, side_affine3 (by ring), side_self_right, mul_zero, zero_add]
      have hyx1z : side y0 x1 z = -side (L0.p (cycSucc u0)) z (L1.p u1) := side_swap23 y0 z x1
      nlinarith
    · change 0 < side y1 x2 x1
      rw [side_rot x1 y1 x2, hx2_eq, side_affine3 (by ring), side_self_mid, mul_zero, zero_add]
      exact mul_pos hβ0 hxy1_z
  obtain ⟨w, hwS, hw_open5⟩ := hno5 g hgS hg_sc
  have h0 := hw_open5 0; change 0 < side x0 y0 w at h0
  have h1 := hw_open5 1; change 0 < side y0 y1 w at h1
  have h2 := hw_open5 2; change 0 < side y1 x2 w at h2
  have h3 := hw_open5 3; change 0 < side x2 x1 w at h3
  have h4 := hw_open5 4; change 0 < side x1 x0 w at h4
  have hx1y1_x2 : 0 < side x1 y1 x2 := by
    rw [hx2_eq, side_affine3 (by ring), side_self_mid, mul_zero, zero_add]
    exact mul_pos hβ0 hxy1_z
  by_cases hpqw : side x1 y1 w ≤ 0
  · exact quad_not_in_S_below_pq hSat0 L0 L1 hT1_eq hquad0 hwS h0 h1 h4 hpqw hx1y1_x2 h2 h3
  · have htri : InOpenTri x1 y1 x2 w := ⟨lt_of_not_ge hpqw, h2, h3⟩
    obtain ⟨bp, bq, br, hbp, hbq, hbr, hb_sum, hw_eq, _, _, _⟩ :=
      open_triangle_bary hx1y1_x2 (by rw [side_rot2]; exact h2)
        (by rw [side_rot]; exact h3) htri.1
    have hx2_open1 : InOpenPoly L1.N L1.p x2 := (Finset.mem_filter.mp hx2_f).2
    have hw_open1 : InOpenPoly L1.N L1.p w := by
      intro u
      have hw_aff : side (L1.p u) (L1.p (cycSucc u)) w =
          bp * side (L1.p u) (L1.p (cycSucc u)) x1 +
          bq * side (L1.p u) (L1.p (cycSucc u)) y1 +
          br * side (L1.p u) (L1.p (cycSucc u)) x2 := by
        have hw0 : w 0 = bp * x1 0 + bq * y1 0 + br * x2 0 := by rw [← hw_eq]; simp
        have hw1 : w 1 = bp * x1 1 + bq * y1 1 + br * x2 1 := by rw [← hw_eq]; simp
        have hbr' : br = 1 - bp - bq := by linarith
        unfold side; rw [hw0, hw1, hbr']; ring
      rw [hw_aff]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hbp.le (L1.side_cycSucc_nonneg u u1))
          (mul_nonneg hbq.le (L1.side_cycSucc_nonneg u (cycSucc u1))))
        (mul_pos hbr (hx2_open1 u))
    have hw_T2 : w ∈ T2 := by rw [hT2_eq]; exact Finset.mem_filter.mpr ⟨hwS, hw_open1⟩
    have hx2y2_w_nn : 0 ≤ side x2 y2 w := L2.inClosed_of_mem_T hw_T2 u2
    have hx2y2_aff : side x2 y2 w =
        bp * side x2 y2 x1 + bq * side x2 y2 y1 + br * side x2 y2 x2 := by
      have hw0 : w 0 = bp * x1 0 + bq * y1 0 + br * x2 0 := by rw [← hw_eq]; simp
      have hw1 : w 1 = bp * x1 1 + bq * y1 1 + br * x2 1 := by rw [← hw_eq]; simp
      have hbr' : br = 1 - bp - bq := by linarith
      unfold side; rw [hw0, hw1, hbr']; ring
    have hx2y2_x1_neg : side x2 y2 x1 < 0 := by
      rw [side_swap13]; change -side (L1.p u1) (L2.p (cycSucc u2)) (L2.p u2) < 0; linarith
    have hx2y2_y1_neg : side x2 y2 y1 < 0 := by
      rw [side_swap13]; change -side (L1.p (cycSucc u1)) (L2.p (cycSucc u2)) (L2.p u2) < 0; linarith
    rw [side_self_mid, mul_zero, add_zero] at hx2y2_aff
    have hneg : side x2 y2 w < 0 := by
      rw [hx2y2_aff]
      exact add_neg (mul_neg_of_pos_of_neg hbp hx2y2_x1_neg) (mul_neg_of_pos_of_neg hbq hx2y2_y1_neg)
    exact absurd hneg (not_lt_of_ge hx2y2_w_nn)

lemma bool_chain_dichotomy {m : ℕ} (hm : 1 ≤ m) {Lp Rp : Fin m → Prop}
    (hor : ∀ t : Fin m, Lp t ∨ Rp t)
    (hlr : ∀ (s : ℕ) (hs : s + 1 < m),
      Lp ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ ¬ Rp ⟨s, Nat.lt_of_succ_lt hs⟩ → ¬ Rp ⟨s + 1, hs⟩)
    (hrl : ∀ (s : ℕ) (hs : s + 1 < m),
      Rp ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ ¬ Lp ⟨s, Nat.lt_of_succ_lt hs⟩ → ¬ Lp ⟨s + 1, hs⟩) :
    (∀ t : Fin m, Lp t) ∨ (∀ t : Fin m, Rp t) := by
  have hup_L : ∀ (a d : ℕ) (had : a + d < m),
      Lp ⟨a, by omega⟩ ∧ ¬ Rp ⟨a, by omega⟩ → Lp ⟨a + d, had⟩ ∧ ¬ Rp ⟨a + d, had⟩ := by
    intro a d
    induction d with
    | zero => intro had h; simpa using h
    | succ d ih =>
      intro had h
      have had' : a + d < m := by omega
      have hprev := ih had' h
      have hnotR : ¬ Rp ⟨a + d + 1, had⟩ := hlr (a + d) had hprev
      have hL : Lp ⟨a + d + 1, had⟩ := (hor ⟨a + d + 1, had⟩).resolve_right hnotR
      exact ⟨hL, hnotR⟩
  have hup_R : ∀ (a d : ℕ) (had : a + d < m),
      Rp ⟨a, by omega⟩ ∧ ¬ Lp ⟨a, by omega⟩ → Rp ⟨a + d, had⟩ ∧ ¬ Lp ⟨a + d, had⟩ := by
    intro a d
    induction d with
    | zero => intro had h; simpa using h
    | succ d ih =>
      intro had h
      have had' : a + d < m := by omega
      have hprev := ih had' h
      have hnotL : ¬ Lp ⟨a + d + 1, had⟩ := hrl (a + d) had hprev
      have hR : Rp ⟨a + d + 1, had⟩ := (hor ⟨a + d + 1, had⟩).resolve_left hnotL
      exact ⟨hR, hnotL⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨t1, hnotL1⟩, ⟨t2, hnotR2⟩⟩ := hneither
  have hR1 : Rp t1 := (hor t1).resolve_left hnotL1
  have hL2 : Lp t2 := (hor t2).resolve_right hnotR2
  have hm1 : m - 1 < m := by omega
  have h_at_last_R : Rp ⟨m - 1, hm1⟩ ∧ ¬ Lp ⟨m - 1, hm1⟩ := by
    have heq : t1.1 + (m - 1 - t1.1) = m - 1 := by have := t1.2; omega
    have h := hup_R t1.1 (m - 1 - t1.1) (by omega) ⟨hR1, hnotL1⟩
    simpa [heq] using h
  have h_at_last_L : Lp ⟨m - 1, hm1⟩ ∧ ¬ Rp ⟨m - 1, hm1⟩ := by
    have heq : t2.1 + (m - 1 - t2.1) = m - 1 := by have := t2.2; omega
    have h := hup_L t2.1 (m - 1 - t2.1) (by omega) ⟨hL2, hnotR2⟩
    simpa [heq] using h
  exact h_at_last_R.2 h_at_last_L.1

lemma ray_chain_collinear {m : ℕ} (hm : 1 ≤ m) {z : P} {pts : Fin (m + 1) → P}
    (hne_z : ∀ t : Fin (m + 1), z ≠ pts t)
    (hstep : ∀ (t : ℕ) (ht : t + 1 < m + 1),
      side z (pts ⟨t, Nat.lt_of_succ_lt ht⟩) (pts ⟨t + 1, ht⟩) = 0) :
    ∀ t : Fin (m + 1), side z (pts ⟨0, by omega⟩) (pts t) = 0 := by
  have hrec : ∀ (t : ℕ) (ht : t < m + 1), side z (pts ⟨0, by omega⟩) (pts ⟨t, ht⟩) = 0 := by
    intro t
    induction t with
    | zero => intro _; exact side_self_right z _
    | succ t ih =>
      intro ht
      have ht' : t < m + 1 := Nat.lt_of_succ_lt ht
      have hprev := ih ht'
      have hprev_sw : side z (pts ⟨t, ht'⟩) (pts ⟨0, by omega⟩) = 0 := by
        rw [side_swap23]; linarith
      obtain ⟨κ, hκ⟩ := exists_scale_of_side_zero (hne_z ⟨t, ht'⟩)
        (side_self_mid z (pts ⟨t, ht'⟩)) hprev_sw
      rw [hκ (pts ⟨t + 1, ht⟩), hstep t ht, mul_zero]
  intro t
  exact hrec t.1 t.2

lemma h1_five (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    ∃ n : ℕ, ∀ S : Finset P, n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)) ∨
      (∃ C ⊆ S, C.card = 5 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q) := by
  classical
  let K : ℕ := max 5 (layerBound ℓ (ℓ - 1))
  have hK3 : 3 ≤ K := by dsimp [K]; omega
  obtain ⟨N0, hN0⟩ := strict_erdos_szekeres K ℓ hK3 (by omega)
  refine ⟨N0, fun S hS => ?_⟩
  by_cases hcol : ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P)
  · exact Or.inl hcol
  · by_cases hempty5 : ∃ v : Fin 5 → P, (∀ i, v i ∈ S) ∧ IsStrictConvexPoly 5 v ∧
        ∀ w ∈ S, ¬ InOpenPoly 5 v w
    · obtain ⟨v, hvS, hv_sc, hv_emp⟩ := hempty5
      exact Or.inr (exists_visible_five_of_empty_open_pent hvS hv_sc hv_emp)
    · exfalso
      have hno5 : ∀ v : Fin 5 → P, (∀ i, v i ∈ S) → IsStrictConvexPoly 5 v →
          ∃ w ∈ S, InOpenPoly 5 v w := by
        intro v hvS hv_sc
        by_contra hnot
        push Not at hnot
        exact hempty5 ⟨v, hvS, hv_sc, hnot⟩
      rcases hN0 S hS with hcol' | ⟨vK, hvKS, hvK_sc⟩
      · exact hcol hcol'
      -- Construct k-minimal convexly saturated set S0 ∈ fam
      let fam := S.powerset.filter (fun T =>
        IsSaturated S T ∧ ¬ Collinear ℝ ((T : Finset P) : Set P) ∧ K ≤ (hullBoundary T).card)
      have hfam_ne : fam.Nonempty := by
        let X0 : Finset P := Finset.univ.image vK
        let T_init : Finset P := S.filter (fun x => x ∈ convexHull ℝ ((X0 : Finset P) : Set P))
        have hX0_sub : X0 ⊆ T_init := by
          intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨hvKS i, subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)⟩
        have hSat_init : IsSaturated S T_init := by
          refine ⟨Finset.filter_subset _ S, fun x hxS hxhull => Finset.mem_filter.mpr ⟨hxS, ?_⟩⟩
          have hsub : (T_init : Set P) ⊆ convexHull ℝ ((X0 : Finset P) : Set P) :=
            fun y hy => (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          exact convexHull_min hsub (convex_convexHull ℝ _) hxhull
        have hnc_init : ¬ Collinear ℝ ((T_init : Finset P) : Set P) := by
          intro hc
          have hsub3 : ({vK ⟨0, by omega⟩, vK ⟨1, by omega⟩, vK ⟨2, by omega⟩} : Set P) ⊆
              (T_init : Set P) := by
            intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl <;>
              exact Finset.mem_coe.mpr (hX0_sub (Finset.mem_image_of_mem vK (Finset.mem_univ _)))
          exact absurd (side_eq_zero_of_collinear (hc.subset hsub3))
            (ne_of_gt (hvK_sc ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by change 0 < 1; omega) (by change 1 < 2; omega)))
        have hX0_hb : X0 ⊆ hullBoundary T_init := by
          intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
          have hv_in_T : vK i ∈ T_init := hX0_sub hx
          have hv_ext : vK i ∈ extremePoints T_init := by
            refine Finset.mem_filter.mpr ⟨hv_in_T, fun hhull => ?_⟩
            rw [mem_finset_convexHull_iff] at hhull
            obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hhull
            -- Every a ∈ T_init.erase (vK i) lies in conv(X0), and has side (vK i) (vK (cycSucc i)) ≥ 0;
            -- even simpler: vK i has a strict separating line from X0.erase (vK i), or look at
            -- side (vK (cycPred)) (vK (cycSucc)): in IsStrictConvexPoly K vK, rotate so i = 0!
            let u := rotPoly i.1 vK
            have hu_sc : IsStrictConvexPoly K u := hvK_sc.rotPoly i.1
            have hiter : ∀ (d : ℕ) (f : Fin K → P) (t : Fin K),
                Nat.iterate (fun g s => g (cycSucc s)) d f t =
                  f ⟨(t.1 + d) % K, Nat.mod_lt _ (by omega)⟩ := by
              intro d
              induction d with
              | zero => intro f t; simp [Nat.mod_eq_of_lt t.2]
              | succ d ih =>
                intro f t
                rw [Function.iterate_succ_apply, ih]
                dsimp [cycSucc]
                congr 1; ext; dsimp
                rw [Nat.mod_add_mod, Nat.add_assoc]
            have hu0 : u ⟨0, by omega⟩ = vK i := by
              dsimp [u, rotPoly]
              rw [hiter]; congr 1; ext; dsimp
              rw [zero_add, Nat.mod_eq_of_lt i.2]
            let u1 : Fin K := ⟨1, by omega⟩
            let um1 : Fin K := ⟨K - 1, by omega⟩
            have hsupp_rest : ∀ y ∈ X0.erase (vK i), 0 ≤ side (u um1) (u u1) y := by
              intro y hy
              obtain ⟨hy_ne, hyX0⟩ := Finset.mem_erase.mp hy
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hyX0
              let r : Fin K := ⟨(j.1 + K - i.1) % K, Nat.mod_lt _ (by omega)⟩
              have hur : u r = vK j := by
                dsimp [u, rotPoly]
                rw [hiter]; congr 1; ext; dsimp [r]
                rw [Nat.mod_add_mod]
                by_cases hij : i.1 ≤ j.1
                · have : j.1 + K - i.1 + i.1 = j.1 + K := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
                · have : j.1 + K - i.1 + i.1 = j.1 + K := by have := i.2; omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
              rw [← hur]
              have hr0 : r.1 ≠ 0 := by
                intro hr0_eq
                apply hy_ne
                rw [← hur, ← hu0]; congr 1; exact Fin.ext hr0_eq
              by_cases hr1 : r = u1
              · rw [hr1, side_self_right]
              · by_cases hrm : r = um1
                · rw [hrm, side_self_mid]
                · have h1r : u1 < r := by
                    rw [Fin.lt_def]; dsimp [u1]
                    have : r.1 ≠ 1 := fun h => hr1 (Fin.ext h); omega
                  have hrm' : r < um1 := by
                    rw [Fin.lt_def]; dsimp [um1]
                    have : r.1 ≠ K - 1 := fun h => hrm (Fin.ext h); have := r.2; omega
                  rw [side_rot2]
                  exact (hu_sc u1 r um1 h1r hrm').le
            have hu0_neg : side (u um1) (u u1) (vK i) < 0 := by
              rw [← hu0, side_swap12, side_rot (u ⟨0, by omega⟩) (u u1) (u um1)]
              have := hu_sc ⟨0, by omega⟩ u1 um1 (by change 0 < 1; omega)
                (by change 1 < K - 1; dsimp [K] at hK3 ⊢; omega)
              linarith
            -- Every a ∈ T_init.erase (vK i) has side (u um1) (u u1) a > side (u um1) (u u1) (vK i)!
            have ha_gt : ∀ a ∈ T_init.erase (vK i),
                side (u um1) (u u1) (vK i) < side (u um1) (u u1) a := by
              intro a ha
              obtain ⟨ha_ne, haT⟩ := Finset.mem_erase.mp ha
              have ha_hull := (Finset.mem_filter.mp haT).2
              rw [mem_finset_convexHull_iff] at ha_hull
              obtain ⟨ca, hca_nn, hca_sum, hca_eq⟩ := ha_hull
              have hca_lt1 : ca (vK i) < 1 := by
                by_contra hge
                have hvi_X0 : vK i ∈ X0 := Finset.mem_image_of_mem vK (Finset.mem_univ i)
                have hsp := Finset.add_sum_erase X0 ca hvi_X0
                rw [hca_sum] at hsp
                have hrest_nn : 0 ≤ ∑ y ∈ X0.erase (vK i), ca y :=
                  Finset.sum_nonneg fun y hy => hca_nn y (Finset.mem_of_mem_erase hy)
                have hca_eq1 : ca (vK i) = 1 := by linarith
                have hrest0 : ∑ y ∈ X0.erase (vK i), ca y = 0 := by linarith
                have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
                  hca_nn y (Finset.mem_of_mem_erase hy)).mp hrest0
                have ha_eq : a = vK i := by
                  rw [← hca_eq, ← Finset.add_sum_erase X0 (fun y => ca y • y) hvi_X0,
                    hca_eq1, one_smul]
                  have hz : ∑ y ∈ X0.erase (vK i), ca y • y = 0 :=
                    Finset.sum_eq_zero fun y hy => by rw [hall0 y hy, zero_smul]
                  rw [hz, add_zero]
                exact ha_ne ha_eq
              have hvi_X0 : vK i ∈ X0 := Finset.mem_image_of_mem vK (Finset.mem_univ i)
              rw [← hca_eq, side_sum_smul3 hca_sum,
                ← Finset.add_sum_erase X0 (fun y => ca y * side (u um1) (u u1) y) hvi_X0]
              have hrest_nn : 0 ≤ ∑ y ∈ X0.erase (vK i), ca y * side (u um1) (u u1) y :=
                Finset.sum_nonneg fun y hy =>
                  mul_nonneg (hca_nn y (Finset.mem_of_mem_erase hy)) (hsupp_rest y hy)
              nlinarith
            obtain ⟨a0, ha0_mem, hwa0_pos⟩ : ∃ a0 ∈ T_init.erase (vK i), 0 < w a0 := by
              by_contra hall
              have h0 : ∑ a ∈ T_init.erase (vK i), w a = 0 :=
                Finset.sum_eq_zero fun a ha =>
                  le_antisymm (le_of_not_gt fun hp => hall ⟨a, ha, hp⟩) (hw_nn a ha)
              linarith
            have hsum_gt : side (u um1) (u u1) (vK i) < side (u um1) (u u1) (vK i) := by
              conv_rhs => rw [← hw_eq, side_sum_smul3 hw_sum]
              calc side (u um1) (u u1) (vK i)
                  = ∑ a ∈ T_init.erase (vK i), w a * side (u um1) (u u1) (vK i) := by
                    rw [← Finset.sum_mul, hw_sum, one_mul]
                _ < ∑ a ∈ T_init.erase (vK i), w a * side (u um1) (u u1) a :=
                    Finset.sum_lt_sum
                      (fun a ha => mul_le_mul_of_nonneg_left (ha_gt a ha).le (hw_nn a ha))
                      ⟨a0, ha0_mem, mul_lt_mul_of_pos_left (ha_gt a0 ha0_mem) hwa0_pos⟩
            exact lt_irrefl _ hsum_gt
          -- Every extreme point of T_init is in hullBoundary T_init!
          obtain ⟨hm_i, e_i, _, he_i_img, he_i_sc⟩ := exists_strictConvex_ordering_extremePoints hnc_init
          rw [hullBoundary, Finset.mem_filter]
          refine ⟨hv_in_T, fun hall_pos => ?_⟩
          rw [← he_i_img] at hv_ext
          obtain ⟨r, -, hr_eq⟩ := Finset.mem_image.mp hv_ext
          have hsupp_img : IsSupportingEdge (Finset.univ.image e_i) (e_i r) (e_i (cycSucc r)) :=
            (isSupportingEdge_iff_cycSucc hm_i he_i_sc).mpr ⟨r, rfl, rfl⟩
          have hsupp_r : IsSupportingEdge (extremePoints T_init) (e_i r) (e_i (cycSucc r)) :=
            Eq.mp (congrArg (fun E => IsSupportingEdge E (e_i r) (e_i (cycSucc r))) he_i_img) hsupp_img
          have := hall_pos _ _ hsupp_r
          rw [← hr_eq, side_self_mid] at this; linarith
        refine ⟨T_init, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSat_init.1,
          hSat_init, hnc_init, ?_⟩⟩
        have hX0_card : X0.card = K := by
          dsimp [X0]; rw [Finset.card_image_of_injective _ (hvK_sc.injective hK3), Finset.card_fin]
        exact hX0_card ▸ Finset.card_le_card hX0_hb
      obtain ⟨S0, hS0_fam, hS0_min⟩ := Finset.exists_min_image fam Finset.card hfam_ne
      obtain ⟨_, hSat0, hnc0, hK_le_A0⟩ := Finset.mem_filter.mp hS0_fam
      have hA0_eq : layerA S0 ℓ 0 = hullBoundary S0 := by
        dsimp [layerA, layerS]; rw [if_neg (by omega)]; simp [stepA, hnc0]
      have hbig : layerBound ℓ (ℓ - 1) ≤ (layerA S0 ℓ 0).card := by
        rw [hA0_eq]; exact le_trans (le_max_right 5 _) hK_le_A0
      obtain ⟨z, hz_last⟩ := layerA_nonempty_last hSat0 hℓ hcol hno5 hbig
      have hz_S_last : z ∈ layerS S0 (ℓ - 1) := by
        dsimp [layerA] at hz_last; rwa [if_pos rfl] at hz_last
      have hzS : z ∈ S := (isSaturated_layerS hSat0 (ℓ - 1)).1 hz_S_last
      -- Every layer 0 .. ℓ - 2 is non-collinear (since layerS S0 (ℓ - 1) is nonempty!)
      have hnc_layer : ∀ t : ℕ, t < ℓ - 1 → ¬ Collinear ℝ ((layerS S0 t : Finset P) : Set P) := by
        intro t ht hcol_t
        have hnext_emp : layerS S0 (t + 1) = ∅ := by
          dsimp [layerS]; simp [stepA, hcol_t]
        have hsub_last : layerS S0 (ℓ - 1) ⊆ layerS S0 (t + 1) :=
          layerS_antitone S0 (by omega)
        rw [hnext_emp] at hsub_last
        exact Finset.notMem_empty z (hsub_last hz_S_last)
      have hex_LP : ∀ t : Fin (ℓ - 1),
          ∃ L : LayerPoly (layerS S0 t.1) (hullBoundary (layerS S0 t.1)), True := by
        intro t
        obtain ⟨L⟩ := exists_layerPoly (hnc_layer t.1 t.2)
        exact ⟨L, trivial⟩
      choose LP _ using hex_LP
      have hS_next_eq : ∀ (t : ℕ) (ht : t < ℓ - 1),
          layerS S0 (t + 1) = S.filter (fun w => InOpenPoly (LP ⟨t, ht⟩).N (LP ⟨t, ht⟩).p w) :=
        fun t ht => layerS_succ_eq_filter_open hSat0 (L := LP ⟨t, ht⟩) (hnc_layer t ht)
      have hz_open : ∀ t : Fin (ℓ - 1), InOpenPoly (LP t).N (LP t).p z := by
        intro t
        have hz_t1 : z ∈ layerS S0 (t.1 + 1) :=
          layerS_antitone S0 (by have := t.2; omega) hz_S_last
        rw [hS_next_eq t.1 t.2] at hz_t1
        exact (Finset.mem_filter.mp hz_t1).2
      -- Step 1: Some arc of A_0 is empty (by minimality of S0.card in fam!)
      let i0 : Fin (ℓ - 1) := ⟨0, by omega⟩
      have hex_empty_arc0 : ∃ u0 : Fin (LP i0).N,
          ∀ w ∈ hullBoundary (layerS S0 1),
            ¬ InOpenTri ((LP i0).p u0) ((LP i0).p (cycSucc u0)) z w := by
        by_contra hnone
        push Not at hnone
        choose w_arc hw_arc_mem hw_arc_tri using hnone
        have hw_inj : Function.Injective w_arc := by
          intro u v huv
          by_contra hne
          exact disjoint_open_fan_triangles (LP i0) (hz_open i0) hne
            (hw_arc_tri u) (huv ▸ hw_arc_tri v)
        have hA1_ge_A0 : (LP i0).N ≤ (hullBoundary (layerS S0 1)).card := by
          have hsub : Finset.univ.image w_arc ⊆ hullBoundary (layerS S0 1) := by
            intro x hx; obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx; exact hw_arc_mem u
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin] at hle
          exact hle
        have hK_le_A1 : K ≤ (hullBoundary (layerS S0 1)).card := by
          have h0c : (hullBoundary S0).card = (LP i0).N := (LP i0).card_eq
          omega
        have hS1_fam : layerS S0 1 ∈ fam := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (isSaturated_layerS hSat0 1).1,
            isSaturated_layerS hSat0 1, hnc_layer 1 (by omega), hK_le_A1⟩
        have hle_min := hS0_min (layerS S0 1) hS1_fam
        have hS1_eq : layerS S0 1 = S0 \ hullBoundary S0 := by
          dsimp [layerS]; simp [stepA, hnc0]
        have hhb_sub : hullBoundary S0 ⊆ S0 := (LP i0).hAT
        have hsum_card := Finset.card_sdiff_add_card_eq_card hhb_sub
        rw [← hS1_eq] at hsum_card
        have hhb_pos : 0 < (hullBoundary S0).card := by omega
        omega
      obtain ⟨u_init, hu_init_emp⟩ := hex_empty_arc0
      -- Build chain of empty arcs inductively via ℕ-valued indices (avoiding dependent casts)!
      have hchain : ∀ (k : ℕ) (hk : k < ℓ - 1),
          ∃ (arcN : ℕ → ℕ) (harc_lt : ∀ (s : ℕ) (hs : s < k + 1), arcN s < (LP ⟨s, by omega⟩).N),
            arcN 0 = u_init.1 ∧
            (∀ (s : ℕ) (hs : s < k + 1),
              s + 1 < ℓ - 1 →
              ∀ w ∈ hullBoundary (layerS S0 (s + 1)),
                ¬ InOpenTri ((LP ⟨s, by omega⟩).p ⟨arcN s, harc_lt s hs⟩)
                  ((LP ⟨s, by omega⟩).p (cycSucc ⟨arcN s, harc_lt s hs⟩)) z w) ∧
            (∀ (s : ℕ) (hs : s + 1 < k + 1),
              ∃ w ∈ openSegment ℝ
                ((LP ⟨s + 1, by omega⟩).p ⟨arcN (s + 1), harc_lt (s + 1) hs⟩)
                ((LP ⟨s + 1, by omega⟩).p (cycSucc ⟨arcN (s + 1), harc_lt (s + 1) hs⟩)),
                InOpenTri ((LP ⟨s, by omega⟩).p ⟨arcN s, harc_lt s (Nat.lt_of_succ_lt hs)⟩)
                  ((LP ⟨s, by omega⟩).p (cycSucc ⟨arcN s, harc_lt s (Nat.lt_of_succ_lt hs)⟩)) z w) := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨fun _ => u_init.1, fun s hs => by
            have hs0 : s = 0 := by omega
            subst hs0; exact u_init.2, rfl, ?_, ?_⟩
          · intro s hs _hs1
            have hs0 : s = 0 := by omega
            subst hs0
            exact hu_init_emp
          · intro s hs; omega
        | succ k ih =>
          intro hk
          have hk' : k < ℓ - 1 := Nat.lt_of_succ_lt hk
          obtain ⟨arcN0, harc0_lt, harc0_zero, harc0_emp, harc0_foll⟩ := ih hk'
          let lk : Fin (ℓ - 1) := ⟨k, hk'⟩
          let lk1 : Fin (ℓ - 1) := ⟨k + 1, hk⟩
          have hT_k1 : ∀ q ∈ layerS S0 (k + 1), InOpenPoly (LP lk).N (LP lk).p q := by
            intro q hq
            rw [hS_next_eq k hk'] at hq
            exact (Finset.mem_filter.mp hq).2
          let uk_prev : Fin (LP lk).N := ⟨arcN0 k, harc0_lt k (by omega)⟩
          have hemp_k : ∀ w ∈ hullBoundary (layerS S0 (k + 1)),
              ¬ InOpenTri ((LP lk).p uk_prev) ((LP lk).p (cycSucc uk_prev)) z w :=
            harc0_emp k (by omega) hk
          obtain ⟨v_next, w_next, hw_seg, hw_tri⟩ :=
            exists_follower_arc (LP lk) (LP lk1) hT_k1 (hz_open lk) (hz_open lk1) hemp_k
          let arcN1 : ℕ → ℕ := fun s => if s < k + 1 then arcN0 s else v_next.1
          have harc1_lt : ∀ (s : ℕ) (hs : s < k + 2), arcN1 s < (LP ⟨s, by omega⟩).N := by
            intro s hs
            dsimp [arcN1]
            split_ifs with hsk
            · exact harc0_lt s hsk
            · have hseq : s = k + 1 := by omega
              subst hseq; exact v_next.2
          refine ⟨arcN1, harc1_lt, ?_, ?_, ?_⟩
          · dsimp [arcN1]; exact harc0_zero
          · intro s hs hs1_lt
            by_cases hsk : s < k + 1
            · have hval : (⟨arcN1 s, harc1_lt s hs⟩ : Fin (LP ⟨s, by omega⟩).N) =
                  ⟨arcN0 s, harc0_lt s hsk⟩ := by
                ext; dsimp [arcN1]; rw [if_pos hsk]
              rw [hval]
              exact harc0_emp s hsk hs1_lt
            · have hseq : s = k + 1 := by omega
              subst hseq
              have hval : (⟨arcN1 (k + 1), harc1_lt (k + 1) hs⟩ : Fin (LP lk1).N) = v_next := by
                ext; dsimp [arcN1]; rw [if_neg (by omega)]
              rw [hval]
              obtain ⟨_, hemp_all, _⟩ := claim_B_and_C (isSaturated_layerS hSat0 k)
                (LP lk) (LP lk1) (hS_next_eq k hk') hno5 hzS (hz_open lk) (hz_open lk1)
                hemp_k ⟨w_next, hw_seg, hw_tri⟩
              intro w hw
              exact hemp_all w ((isSaturated_layerS hSat0 (k + 2)).1 ((LP ⟨k + 2, hs1_lt⟩).hAT hw))
          · intro s hs
            by_cases hsk : s + 1 < k + 1
            · have hsk0 : s < k + 1 := by omega
              have hv0 : (⟨arcN1 s, harc1_lt s (Nat.lt_of_succ_lt hs)⟩ : Fin (LP ⟨s, by omega⟩).N) =
                  ⟨arcN0 s, harc0_lt s hsk0⟩ := by
                ext; dsimp [arcN1]; rw [if_pos hsk0]
              have hv1 : (⟨arcN1 (s + 1), harc1_lt (s + 1) hs⟩ : Fin (LP ⟨s + 1, by omega⟩).N) =
                  ⟨arcN0 (s + 1), harc0_lt (s + 1) hsk⟩ := by
                ext; dsimp [arcN1]; rw [if_pos hsk]
              rw [hv0, hv1]
              exact harc0_foll s hsk
            · have hseq : s = k := by omega
              subst hseq
              have hv0 : (⟨arcN1 s, harc1_lt s (Nat.lt_of_succ_lt hs)⟩ : Fin (LP lk).N) = uk_prev := by
                ext; dsimp [arcN1, uk_prev]; rw [if_pos (by omega)]
              have hv1 : (⟨arcN1 (s + 1), harc1_lt (s + 1) hs⟩ : Fin (LP lk1).N) = v_next := by
                ext; dsimp [arcN1]; rw [if_neg (by omega)]
              rw [hv0, hv1]
              exact ⟨w_next, hw_seg, hw_tri⟩
      obtain ⟨arcN, harc_lt, _, harc_emp, harc_foll⟩ := hchain (ℓ - 2) (by omega)
      let xPt : Fin (ℓ - 1) → P := fun t =>
        (LP t).p ⟨arcN t.1, harc_lt t.1 (by omega)⟩
      let yPt : Fin (ℓ - 1) → P := fun t =>
        (LP t).p (cycSucc ⟨arcN t.1, harc_lt t.1 (by omega)⟩)
      let Lp : Fin (ℓ - 2) → Prop := fun t =>
        side z (xPt ⟨t.1, by omega⟩) (xPt ⟨t.1 + 1, by omega⟩) = 0
      let Rp : Fin (ℓ - 2) → Prop := fun t =>
        side (yPt ⟨t.1, by omega⟩) z (yPt ⟨t.1 + 1, by omega⟩) = 0
      have hstep_claims : ∀ (t : ℕ) (ht : t < ℓ - 2),
          let t0 : Fin (ℓ - 1) := ⟨t, by omega⟩
          let t1 : Fin (ℓ - 1) := ⟨t + 1, by omega⟩
          (0 < side (xPt t0) (yPt t0) (xPt t1) ∧
            0 < side (xPt t0) (yPt t0) (yPt t1) ∧
            0 < side (xPt t0) (yPt t0) z ∧
            0 < side (xPt t1) (yPt t1) z ∧
            side z (xPt t0) (xPt t1) ≤ 0 ∧
            0 < side (yPt t0) z (xPt t1) ∧
            side (yPt t0) z (yPt t1) ≤ 0 ∧
            0 < side z (xPt t0) (yPt t1) ∧
            0 < side (xPt t0) (yPt t1) (xPt t1) ∧
            0 < side (yPt t0) (yPt t1) (xPt t1) ∧
            IsStrictConvexPoly 4 ![xPt t0, yPt t0, yPt t1, xPt t1]) ∧
          (Lp ⟨t, ht⟩ ∨ Rp ⟨t, ht⟩) := by
        intro t ht
        have hbc := claim_B_and_C (isSaturated_layerS hSat0 t)
          (LP ⟨t, by omega⟩) (LP ⟨t + 1, by omega⟩) (hS_next_eq t (by omega)) hno5 hzS
          (hz_open ⟨t, by omega⟩) (hz_open ⟨t + 1, by omega⟩)
          (harc_emp t (by omega) (by omega)) (harc_foll t (by omega))
        exact ⟨hbc.1, hbc.2.2⟩
      have hor_all : ∀ t : Fin (ℓ - 2), Lp t ∨ Rp t := fun t => (hstep_claims t.1 t.2).2
      have hlr_all : ∀ (s : ℕ) (hs : s + 1 < ℓ - 2),
          Lp ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ ¬ Rp ⟨s, Nat.lt_of_succ_lt hs⟩ → ¬ Rp ⟨s + 1, hs⟩ := by
        intro s hs ⟨hLs, hnotRs⟩ hRs1
        exact transition_left_to_right_contra (isSaturated_layerS hSat0 s)
          (LP ⟨s, by omega⟩) (LP ⟨s + 1, by omega⟩) (LP ⟨s + 2, by omega⟩)
          (hS_next_eq s (by omega)) (hS_next_eq (s + 1) (by omega)) hno5
          (hstep_claims s (Nat.lt_of_succ_lt hs)).1 (hstep_claims (s + 1) hs).1
          hLs hnotRs hRs1
      have hrl_all : ∀ (s : ℕ) (hs : s + 1 < ℓ - 2),
          Rp ⟨s, Nat.lt_of_succ_lt hs⟩ ∧ ¬ Lp ⟨s, Nat.lt_of_succ_lt hs⟩ → ¬ Lp ⟨s + 1, hs⟩ := by
        intro s hs ⟨hRs, hnotLs⟩ hLs1
        exact transition_right_to_left_contra (isSaturated_layerS hSat0 s)
          (LP ⟨s, by omega⟩) (LP ⟨s + 1, by omega⟩) (LP ⟨s + 2, by omega⟩)
          (hS_next_eq s (by omega)) (hS_next_eq (s + 1) (by omega)) hno5
          (hstep_claims s (Nat.lt_of_succ_lt hs)).1 (hstep_claims (s + 1) hs).1
          hRs hnotLs hLs1
      have build_collinear : ∀ fPt : Fin (ℓ - 1) → P,
          (∀ t : Fin (ℓ - 1), fPt t ∈ hullBoundary (layerS S0 t.1)) →
          (∀ (t : ℕ) (ht : t < ℓ - 2),
            side z (fPt ⟨t, by omega⟩) (fPt ⟨t + 1, by omega⟩) = 0) →
          ∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set P) := by
        intro fPt hf_mem hf_step
        let pts : Fin ℓ → P := fun i =>
          if hi : i.1 < ℓ - 1 then fPt ⟨i.1, hi⟩ else z
        have hpts_layer : ∀ i : Fin ℓ,
            pts i ∈ layerS S0 i.1 ∧ (i.1 < ℓ - 1 → pts i ∉ layerS S0 (i.1 + 1)) := by
          intro i
          by_cases hi : i.1 < ℓ - 1
          · simp only [pts, dif_pos hi]
            have hmem_hb := hf_mem ⟨i.1, hi⟩
            refine ⟨(LP ⟨i.1, hi⟩).hAT hmem_hb, fun _ hmem_next => ?_⟩
            have hstep_i : stepA (layerS S0 i.1) = hullBoundary (layerS S0 i.1) := by
              simp [stepA, hnc_layer i.1 hi]
            change fPt ⟨i.1, hi⟩ ∈ layerS S0 i.1 \ stepA (layerS S0 i.1) at hmem_next
            rw [hstep_i] at hmem_next
            exact (Finset.mem_sdiff.mp hmem_next).2 hmem_hb
          · have hieq : i.1 = ℓ - 1 := by omega
            simp only [pts, dif_neg hi, hieq]
            exact ⟨hz_S_last, fun h => by omega⟩
        have hpts_inj : Function.Injective pts := by
          intro i j hij
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exfalso
            have hi_lt : i.1 < ℓ - 1 := by have : i.1 < j.1 := hlt; omega
            have hj_in : pts j ∈ layerS S0 (i.1 + 1) :=
              layerS_antitone S0 (show i.1 + 1 ≤ j.1 by have : i.1 < j.1 := hlt; omega)
                (hpts_layer j).1
            exact (hpts_layer i).2 hi_lt (hij ▸ hj_in)
          · rfl
          · exfalso
            have hj_lt : j.1 < ℓ - 1 := by have : j.1 < i.1 := hgt; omega
            have hi_in : pts i ∈ layerS S0 (j.1 + 1) :=
              layerS_antitone S0 (show j.1 + 1 ≤ i.1 by have : j.1 < i.1 := hgt; omega)
                (hpts_layer i).1
            exact (hpts_layer j).2 hj_lt (hij.symm ▸ hi_in)
        let pts' : Fin ((ℓ - 2) + 1) → P := fun t => fPt ⟨t.1, by omega⟩
        have hne_z : ∀ t : Fin ((ℓ - 2) + 1), z ≠ pts' t := by
          intro t h
          have hz_in : z ∈ layerS S0 (t.1 + 1) :=
            layerS_antitone S0 (by omega) hz_S_last
          have hmem_hb := hf_mem ⟨t.1, by omega⟩
          have hstep_t : stepA (layerS S0 t.1) = hullBoundary (layerS S0 t.1) := by
            simp [stepA, hnc_layer t.1 (by omega)]
          change z ∈ layerS S0 t.1 \ stepA (layerS S0 t.1) at hz_in
          rw [hstep_t, h] at hz_in
          exact (Finset.mem_sdiff.mp hz_in).2 hmem_hb
        have hall_on_line := ray_chain_collinear (m := ℓ - 2) (by omega) hne_z
          (fun t ht => hf_step t (by omega))
        let Lset : Finset P := Finset.univ.image pts
        refine ⟨Lset, ?_, ?_, ?_⟩
        · intro w hw
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
          exact (isSaturated_layerS hSat0 i.1).1 (hpts_layer i).1
        · dsimp [Lset]
          rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
        · refine (collinear_setOf_side_eq_zero (hne_z ⟨0, by omega⟩)).subset ?_
          intro w hw
          obtain ⟨i, -, rfl⟩ := Finset.mem_coe.mp hw |> Finset.mem_image.mp
          change side z (pts' ⟨0, by omega⟩) (pts i) = 0
          by_cases hi : i.1 < ℓ - 1
          · simp only [pts, dif_pos hi]
            exact hall_on_line ⟨i.1, by omega⟩
          · simp only [pts, dif_neg hi, side_self_mid]
      rcases bool_chain_dichotomy (by omega) hor_all hlr_all hrl_all with hallL | hallR
      · exact hcol (build_collinear xPt
          (fun t => (LP t).mem_A _)
          (fun t ht => hallL ⟨t, ht⟩))
      · exact hcol (build_collinear yPt
          (fun t => (LP t).mem_A _)
          (fun t ht => by
            have h := hallR ⟨t, ht⟩
            dsimp [Rp] at h
            rw [side_swap12] at h
            linarith))

end BigLineBigCliqueH1

/-- Every sufficiently large planar point set contains `ℓ` collinear points or `k` pairwise
visible points for `1 ≤ k ≤ 5` and `4 ≤ ℓ`. -/
theorem OMA.solution : OMA.R_wp_big_line_big_clique_conjecture_R1.H1 := by
  intro k ℓ _hk0 hk5 hℓ4
  obtain ⟨n5, hn5⟩ := BigLineBigCliqueH1.h1_five ℓ hℓ4
  refine ⟨n5, fun S hS => ?_⟩
  rcases hn5 S hS with hcol | ⟨C5, hC5S, hC5_card, hC5_vis⟩
  · exact Or.inl hcol
  · right
    obtain ⟨C, hCC5, hC_card⟩ := Finset.exists_subset_card_eq (show k ≤ C5.card by omega)
    exact ⟨C, hCC5.trans hC5S, hC_card,
      fun p hp q hq hpq => hC5_vis p (hCC5 hp) q (hCC5 hq) hpq⟩
