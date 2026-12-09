import OMAStatements.S_mo_354649

namespace OMA.X_mo_354649

open OMA.S_mo_354649

/-- perspective of the truncated potential -/
noncomputable def G (c a b : ℝ) : ℝ :=
  if c * a ≤ b then a * Real.log a - a * Real.log b else a * (1 - Real.log c) - b / c

/-- supporting linear function -/
noncomputable def Lr (r a b : ℝ) : ℝ := a * (1 - Real.log r) - b / r

lemma G_zero (c b : ℝ) (hb : 0 ≤ b) : G c 0 b = 0 := by
  unfold G; simp [hb]

lemma Lr_le_G (c r a b : ℝ) (hc : 0 < c) (hr : c ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Lr r a b ≤ G c a b := by
  have hr0 : 0 < r := lt_of_lt_of_le hc hr
  unfold Lr G
  split_ifs with h
  · rcases ha.lt_or_eq with ha | ha
    · have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hc ha) h
      have key := Real.log_le_sub_one_of_pos (show 0 < b / (a * r) by positivity)
      rw [Real.log_div hb0.ne' (by positivity), Real.log_mul ha.ne' hr0.ne'] at key
      have e : a * (b / (a * r)) = b / r := by field_simp
      have := mul_le_mul_of_nonneg_left key ha.le
      nlinarith [this, e]
    · subst ha
      simp
      positivity
  · push Not at h
    have key := Real.log_le_sub_one_of_pos (show 0 < c / r by positivity)
    rw [Real.log_div hc.ne' hr0.ne'] at key
    have hu : 0 ≤ 1 / c - 1 / r := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hc hr
    have h1 : b * (1 / c - 1 / r) ≤ c * a * (1 / c - 1 / r) :=
      mul_le_mul_of_nonneg_right h.le hu
    have h2 : c * a * (1 / c - 1 / r) = a - a * (c / r) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left key ha
    have h4 : b / r = b * (1 / r) := by ring
    have h5 : b / c = b * (1 / c) := by ring
    nlinarith [h1, h2, h3, h4, h5]

lemma Lr_add (r a0 a1 b0 b1 : ℝ) : Lr r (a0 + a1) (b0 + b1) = Lr r a0 b0 + Lr r a1 b1 := by
  unfold Lr; ring

lemma G_eq_Lr (c a b : ℝ) (ha : 0 < a) (h : c * a ≤ b) (hc : 0 < c) :
    G c a b = Lr (b / a) a b := by
  have hb : 0 < b := lt_of_lt_of_le (mul_pos hc ha) h
  unfold G Lr
  rw [if_pos h, Real.log_div hb.ne' ha.ne']
  field_simp
  ring

lemma G_eq_Lc (c a b : ℝ) (h : ¬ c * a ≤ b) : G c a b = Lr c a b := by
  unfold G Lr; rw [if_neg h]

lemma gain_nonneg (c a0 a1 b0 b1 : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    G c (a0 + a1) (b0 + b1) ≤ G c a0 b0 + G c a1 b1 := by
  by_cases h : c * (a0 + a1) ≤ b0 + b1
  · rcases (add_nonneg ha0 ha1).lt_or_eq with ha | ha
    · have hr : c ≤ (b0 + b1) / (a0 + a1) := by rw [le_div_iff₀ ha]; linarith
      rw [G_eq_Lr c _ _ ha h hc, Lr_add]
      exact add_le_add (Lr_le_G c _ _ _ hc hr ha0 hb0) (Lr_le_G c _ _ _ hc hr ha1 hb1)
    · have e0 : a0 = 0 := by linarith
      have e1 : a1 = 0 := by linarith
      subst e0; subst e1
      simp only [add_zero]
      rw [G_zero c _ (by linarith), G_zero c _ hb0, G_zero c _ hb1]; simp
  · rw [G_eq_Lc c _ _ h, Lr_add]
    exact add_le_add (Lr_le_G c _ _ _ hc le_rfl ha0 hb0) (Lr_le_G c _ _ _ hc le_rfl ha1 hb1)

lemma scalar (t : ℝ) (ht : 1 ≤ t) : (t - 1) ^ 2 ≤ 4 * t * (t - 1 - Real.log t) := by
  set u := Real.sqrt t with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg t
  have hut : u ^ 2 = t := Real.sq_sqrt (by linarith)
  have hu1 : 1 ≤ u := by
    rw [hu]; calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hlog : Real.log t = 2 * Real.log u := by
    rw [hu, Real.log_sqrt (by linarith)]; ring
  have hl := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
  rw [hlog, ← hut]
  have h1 : u ^ 2 - 1 - 2 * Real.log u ≥ (u - 1) ^ 2 := by nlinarith
  have h2 : (u ^ 2 - 1) ^ 2 ≤ 4 * u ^ 2 * (u - 1) ^ 2 := by
    have : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    have e : (u ^ 2 - 1) ^ 2 = (u - 1) ^ 2 * (u + 1) ^ 2 := by ring
    rw [e]; nlinarith [sq_nonneg (u - 1)]
  have h3 : 4 * u ^ 2 * (u - 1) ^ 2 ≤ 4 * u ^ 2 * (u ^ 2 - 1 - 2 * Real.log u) := by
    apply mul_le_mul_of_nonneg_left h1; positivity
  linarith

/-- the child that gains -/
lemma child (c a b ai bi : ℝ) (hc : 0 < c) (ha : 0 < a) (hab : c * a ≤ b)
    (hai : 0 ≤ ai) (hbi : 0 ≤ bi) (hbib : bi ≤ b) (hord : ai * b ≤ bi * a) :
    a * (ai / a - bi / b) ^ 2 / 4 ≤ G c ai bi - Lr (b / a) ai bi := by
  have hb : 0 < b := lt_of_lt_of_le (mul_pos hc ha) hab
  rcases hai.lt_or_eq with hai | hai
  · have hbi0 : 0 < bi := by
      have : 0 < ai * b := mul_pos hai hb
      have : 0 < bi * a := lt_of_lt_of_le this hord
      exact pos_of_mul_pos_left this ha.le
    have hcb : c * ai ≤ bi := by
      have h1 : c * ai * b ≤ bi * b := by
        calc c * ai * b = ai * (c * b) := by ring
          _ ≤ ai * (b * b / a) := by
              apply mul_le_mul_of_nonneg_left _ hai.le
              rw [le_div_iff₀ ha]; nlinarith
          _ = (ai * b) * b / a := by ring
          _ ≤ (bi * a) * b / a := by
              apply div_le_div_of_nonneg_right _ ha.le
              exact mul_le_mul_of_nonneg_right hord hb.le
          _ = bi * b := by field_simp
      exact le_of_mul_le_mul_right h1 hb
    set t := bi * a / (ai * b) with ht
    have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ (by positivity)]; linarith
    have hlogt : Real.log t = Real.log bi + Real.log a - Real.log ai - Real.log b := by
      rw [ht, Real.log_div (by positivity) (by positivity), Real.log_mul hbi0.ne' ha.ne',
        Real.log_mul hai.ne' hb.ne']; ring
    have hGL : G c ai bi - Lr (b / a) ai bi = ai * (t - 1 - Real.log t) := by
      unfold G Lr
      rw [if_pos hcb, hlogt, Real.log_div hb.ne' ha.ne', ht]
      field_simp
      ring
    rw [hGL]
    have hs := scalar t ht1
    have htpos : 0 < t := by linarith
    have step1 : ai * (t - 1) ^ 2 / (4 * t) ≤ ai * (t - 1 - Real.log t) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hs hai.le]
    have e2 : ai * (t - 1) ^ 2 / (4 * t) = (bi * a - ai * b) ^ 2 / (4 * b * bi * a) := by
      rw [ht]; field_simp
    have e3 : a * (ai / a - bi / b) ^ 2 / 4 = (bi * a - ai * b) ^ 2 / (4 * a * b * b) := by
      field_simp; ring
    rw [e3]
    refine le_trans ?_ (e2 ▸ step1)
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have : bi * a ≤ b * a := mul_le_mul_of_nonneg_right hbib ha.le
    nlinarith [mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 4 * b by positivity)]
  · subst hai
    rw [G_zero c _ hbi]
    unfold Lr
    have e : bi / (b / a) = a * (bi / b) := by field_simp
    rw [e]
    have hq : bi / b ≤ 1 := by rw [div_le_one hb]; exact hbib
    have hq0 : 0 ≤ bi / b := by positivity
    have : (0 / a - bi / b) ^ 2 = (bi / b) ^ 2 := by ring
    rw [this]
    have : (bi / b) ^ 2 ≤ bi / b := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this ha.le]

lemma gain_pos (c a0 a1 b0 b1 : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (ha : 0 < a0 + a1) (h : c * (a0 + a1) ≤ b0 + b1) :
    G c (a0 + a1) (b0 + b1) + (a0 + a1) * (a0 / (a0 + a1) - b0 / (b0 + b1)) ^ 2 / 4 ≤
      G c a0 b0 + G c a1 b1 := by
  set a := a0 + a1 with hadef
  set b := b0 + b1 with hbdef
  have hb : 0 < b := lt_of_lt_of_le (mul_pos hc ha) h
  have hr : c ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  rw [G_eq_Lr c _ _ ha h hc, Lr_add]
  have g0 := Lr_le_G c _ _ _ hc hr ha0 hb0
  have g1 := Lr_le_G c _ _ _ hc hr ha1 hb1
  have hsym : (a0 / a - b0 / b) ^ 2 = (a1 / a - b1 / b) ^ 2 := by
    have : a1 / a - b1 / b = -(a0 / a - b0 / b) := by
      have h1 : a0 / a + a1 / a = 1 := by rw [← add_div, ← hadef, div_self ha.ne']
      have h2 : b0 / b + b1 / b = 1 := by rw [← add_div, ← hbdef, div_self hb.ne']
      linarith
    rw [this]; ring
  rcases le_total (a0 * b) (b0 * a) with ho | ho
  · have := child c a b a0 b0 hc ha h ha0 hb0 (by linarith) ho
    linarith
  · have ho1 : a1 * b ≤ b1 * a := by
      have : a1 * b = a * b - a0 * b := by rw [hadef]; ring
      have : b1 * a = a * b - b0 * a := by rw [hbdef]; ring
      linarith
    have := child c a b a1 b1 hc ha h ha1 hb1 (by linarith) ho1
    rw [hsym]
    linarith


lemma G_le (c a b : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) : G c a b ≤ a * (1 - Real.log c) := by
  unfold G
  split_ifs with h
  · rcases ha.lt_or_eq with ha | ha
    · have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hc ha) h
      have : Real.log c ≤ Real.log b - Real.log a := by
        rw [← Real.log_div hb0.ne' ha.ne']
        apply Real.log_le_log hc
        rw [le_div_iff₀ ha]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this ha.le]
    · subst ha; simp
  · have : 0 ≤ b / c := by positivity
    linarith

/-- descendant potential sum at depth `n` below `x` -/
noncomputable def V (c : ℝ) (P Q : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, x => G c (P x) (Q x)
  | n + 1, x => V c P Q n (x ++ [false]) + V c P Q n (x ++ [true])

lemma V_le (c : ℝ) (hc : 0 < c) (P Q : List Bool → ℝ) (hP : IsTreeMeasure P)
    (hQ : IsTreeMeasure Q) : ∀ n x, V c P Q n x ≤ P x * (1 - Real.log c) := by
  intro n
  induction n with
  | zero => intro x; exact G_le c _ _ hc (hP.2.1 x) (hQ.2.1 x)
  | succ n ih =>
    intro x
    simp only [V]
    have := ih (x ++ [false]); have := ih (x ++ [true])
    rw [hP.2.2 x]; linarith

/-- all words of length `< n` -/
def W : ℕ → Finset (List Bool)
  | 0 => ∅
  | n + 1 => insert [] ((W n).image (List.cons false) ∪ (W n).image (List.cons true))

lemma mem_W : ∀ n (z : List Bool), z ∈ W n ↔ z.length < n := by
  intro n
  induction n with
  | zero => intro z; simp [W]
  | succ n ih =>
    intro z
    cases z with
    | nil => simp [W]
    | cons b w =>
      cases b <;> simp [W, ih]

lemma sum_W (n : ℕ) (f : List Bool → ℝ) :
    ∑ z ∈ W (n + 1), f z = f [] + ∑ z ∈ W n, f (false :: z) + ∑ z ∈ W n, f (true :: z) := by
  simp only [W]
  rw [Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · ring
  · intro a _ b _ h; exact List.cons_injective h
  · intro a _ b _ h; exact List.cons_injective h
  · rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨u, _, rfl⟩ := h1
    obtain ⟨v, _, hv⟩ := h2
    simp at hv
  · simp

open Classical in
/-- the weighted sum over words of `T` below `x` at relative depth `< n` -/
noncomputable def D (P Q : List Bool → ℝ) (T : Set (List Bool)) (n : ℕ) (x : List Bool) : ℝ :=
  ∑ z ∈ W n, if x ++ z ∈ T then term P Q (x ++ z) else 0

lemma key (c : ℝ) (hc : 0 < c) (P Q : List Bool → ℝ) (T : Set (List Bool))
    (hP : IsTreeMeasure P) (hQ : IsTreeMeasure Q) (hT : ∀ x ∈ T, c * P x ≤ Q x) :
    ∀ n x, G c (P x) (Q x) + D P Q T n x / 4 ≤ V c P Q n x := by
  classical
  intro n
  induction n with
  | zero => intro x; simp [D, W, V]
  | succ n ih =>
    intro x
    have hD : D P Q T (n + 1) x = (if x ∈ T then term P Q x else 0) +
        D P Q T n (x ++ [false]) + D P Q T n (x ++ [true]) := by
      unfold D
      rw [sum_W]
      simp [List.append_assoc]
    rw [hD]
    simp only [V]
    have i0 := ih (x ++ [false])
    have i1 := ih (x ++ [true])
    have hx := hP.2.2 x
    have hqx := hQ.2.2 x
    have hp0 := hP.2.1 (x ++ [false]); have hp1 := hP.2.1 (x ++ [true])
    have hq0 := hQ.2.1 (x ++ [false]); have hq1 := hQ.2.1 (x ++ [true])
    have gn := gain_nonneg c _ _ _ _ hc hp0 hp1 hq0 hq1
    rw [← hx, ← hqx] at gn
    by_cases hxT : x ∈ T
    · rw [if_pos hxT]
      rcases (hP.2.1 x).lt_or_eq with hpos | hzero
      · have hcx := hT x hxT
        have gp := gain_pos c _ _ _ _ hc hp0 hp1 hq0 hq1 (by rw [← hx]; exact hpos)
          (by rw [← hx, ← hqx]; exact hcx)
        rw [← hx, ← hqx] at gp
        have : term P Q x = P x * (P (x ++ [false]) / P x - Q (x ++ [false]) / Q x) ^ 2 := rfl
        linarith
      · have : term P Q x = 0 := by unfold term; rw [← hzero]; ring
        linarith
    · rw [if_neg hxT]; linarith

lemma partA (c : ℝ) (hc : 0 < c) (hc1 : c < Real.exp (-1)) : Bound 8 c := by
  classical
  intro P Q T hP hQ hTc
  have hT : ∀ x ∈ T, c * P x ≤ Q x := fun x hx => (hTc x hx).1
  have hlog : Real.log c < -1 := by
    rw [← Real.log_exp (-1)]; exact Real.log_lt_log hc hc1
  have hc1' : c ≤ 1 := by
    have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
    linarith
  have nonneg : ∀ x : T, 0 ≤ term P Q x := fun x => by
    unfold term; exact mul_nonneg (hP.2.1 _) (sq_nonneg _)
  have bound : ∀ u : Finset T, ∑ x ∈ u, term P Q x ≤ 8 * (-Real.log c) := by
    intro u
    set n := u.sup (fun x => x.1.length) + 1
    have h1 : ∑ x ∈ u, term P Q x =
        ∑ y ∈ u.map (Function.Embedding.subtype _), (if y ∈ T then term P Q y else 0) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      simp [x.2]
    have h2 : ∑ y ∈ u.map (Function.Embedding.subtype _), (if y ∈ T then term P Q y else 0) ≤
        D P Q T n [] := by
      unfold D
      simp only [List.nil_append]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy
        rw [Finset.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [mem_W]
        have : x.1.length ≤ u.sup (fun x => x.1.length) :=
          Finset.le_sup (f := fun x : T => x.1.length) hx
        simp only [Function.Embedding.subtype_apply]
        omega
      · intro y _ _
        split_ifs
        · unfold term; exact mul_nonneg (hP.2.1 _) (sq_nonneg _)
        · exact le_rfl
    have h3 := key c hc P Q T hP hQ hT n []
    have h4 := V_le c hc P Q hP hQ n []
    have hG : G c 1 1 = 0 := by
      unfold G; rw [if_pos (by linarith)]; simp
    rw [hP.1, hQ.1, hG] at h3
    rw [hP.1] at h4
    linarith
  have hs : Summable (fun x : T => term P Q x) := summable_of_sum_le nonneg bound
  exact ⟨hs, hs.tsum_le_of_sum_le bound⟩

/-- uniform measure -/
noncomputable def Pu (x : List Bool) : ℝ := (1 / 2) ^ x.length

/-- skewed first bit -/
noncomputable def Qs : List Bool → ℝ
  | [] => 1
  | b :: z => (if b then 1 / 4 else 3 / 4) * (1 / 2) ^ z.length

lemma Pu_tree : IsTreeMeasure Pu := by
  refine ⟨by simp [Pu], fun x => by unfold Pu; positivity, fun x => ?_⟩
  simp [Pu, List.length_append]; ring

lemma Qs_tree : IsTreeMeasure Qs := by
  refine ⟨rfl, fun x => ?_, fun x => ?_⟩
  · cases x with
    | nil => simp [Qs]
    | cons b z => cases b <;> simp [Qs]
  · cases x with
    | nil => simp [Qs]; norm_num
    | cons b z => cases b <;> simp [Qs, List.length_append] <;> ring

lemma partB : ¬ (∃ C : ℝ, ∀ c : ℝ, 0 < c → c < 1 → Bound C c) := by
  rintro ⟨C, hC⟩
  set ε : ℝ := 1 / (32 * (|C| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hc0 : 0 < Real.exp (-ε) := Real.exp_pos _
  have hc1 : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h := (hC _ hc0 hc1 Pu Qs ({[]} : Set (List Bool)) Pu_tree Qs_tree (by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [Pu, Qs]
    exact hε0.le)).2
  rw [tsum_singleton ([] : List Bool) (fun x => term Pu Qs x)] at h
  have ht : term Pu Qs [] = 1 / 16 := by
    simp [term, Pu, Qs]; norm_num
  rw [ht, Real.log_exp, neg_neg] at h
  have h2 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε0.le
  have h3 : |C| * ε < 1 / 32 := by
    rw [hε]
    have : 0 ≤ |C| := abs_nonneg C
    rw [show |C| * (1 / (32 * (|C| + 1))) = |C| / (32 * (|C| + 1)) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end OMA.X_mo_354649

theorem OMA.solution : type_of% @OMA.S_mo_354649.main := by
  refine ⟨⟨8, Real.exp (-1), Real.exp_pos _, fun c hc hc1 => OMA.X_mo_354649.partA c hc hc1⟩,
    OMA.X_mo_354649.partB⟩
