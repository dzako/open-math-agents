import OMAStatements.S_mo_142181
import Mathlib

namespace OMA.Aux142181
open OMA.S_mo_142181

lemma master (n : ℕ) (p : ℝ) (φ : Edge n → Bool → ℝ) :
    ∑ G : Sample n, mass p G * ∏ e, φ e (G e) = ∏ e, (p * φ e true + (1 - p) * φ e false) := by
  simp only [mass, ← Finset.prod_mul_distrib]
  have := Finset.prod_univ_sum (fun _ : Edge n => (Finset.univ : Finset Bool))
    (fun e b => (if b then p else 1 - p) * φ e b)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp [Fintype.sum_bool]

lemma mass_sum (n : ℕ) (p : ℝ) : ∑ G : Sample n, mass p G = 1 := by
  have := master n p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; simp

lemma mass_nonneg (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : Sample n) : 0 ≤ mass p G := by
  unfold mass
  refine Finset.prod_nonneg (fun e _ => ?_)
  split_ifs <;> linarith

def flip {n : ℕ} (e0 : Edge n) (G : Sample n) : Sample n := Function.update G e0 (!(G e0))

lemma flip_invol {n : ℕ} (e0 : Edge n) : Function.Involutive (flip e0) := by
  intro G
  unfold flip
  simp [Function.update_idem, Function.update_eq_self]

lemma inv_sum {n : ℕ} (e0 : Edge n) (g : Bool → ℝ) (K : Sample n → ℝ)
    (hK : ∀ G, K (flip e0 G) = K G) :
    2 * ∑ G, g (G e0) * K G = (g true + g false) * ∑ G, K G := by
  have h1 : ∑ G, g (G e0) * K G = ∑ G, g (!(G e0)) * K G := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (flip_invol e0))]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    show g (flip e0 G e0) * K (flip e0 G) = _
    rw [hK]
    simp [flip]
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  cases G e0 <;> simp <;> ring

lemma factor (n : ℕ) (p : ℝ) (e0 : Edge n) (c : Bool → ℝ) (R : Sample n → ℝ)
    (hR : ∀ G b, R (Function.update G e0 b) = R G) :
    ∑ G, mass p G * (c (G e0) * R G) = (p * c true + (1 - p) * c false) * ∑ G, mass p G * R G := by
  classical
  set m' : Sample n → ℝ := fun G => ∏ e ∈ Finset.univ.erase e0, (if G e then p else 1 - p)
  have hm : ∀ G, mass p G = (if G e0 then p else 1 - p) * m' G := by
    intro G; unfold mass; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e0)]
  have hm' : ∀ G, m' (flip e0 G) = m' G := by
    intro G
    refine Finset.prod_congr rfl (fun e he => ?_)
    rw [flip, Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hRf : ∀ G, R (flip e0 G) = R G := fun G => hR G _
  have A := inv_sum e0 (fun b => (if b then p else 1 - p) * c b) (fun G => m' G * R G)
    (fun G => by simp only [hm', hRf])
  have B := inv_sum e0 (fun b => (if b then p else 1 - p)) (fun G => m' G * R G)
    (fun G => by simp only [hm', hRf])
  simp only [if_true, if_false, Bool.false_eq_true] at A B
  have e1 : ∑ G, mass p G * (c (G e0) * R G) = ∑ G, ((if G e0 then p else 1 - p) * c (G e0)) * (m' G * R G) := by
    refine Finset.sum_congr rfl (fun G _ => ?_); rw [hm]; ring
  have e2 : ∑ G, mass p G * R G = ∑ G, (if G e0 then p else 1 - p) * (m' G * R G) := by
    refine Finset.sum_congr rfl (fun G _ => ?_); rw [hm]; ring
  rw [e1, e2]
  have : p + (1 - p) = (1 : ℝ) := by ring
  rw [this, one_mul] at B
  linear_combination (1/2 : ℝ) * A - (1/2 : ℝ) * (p * c true + (1 - p) * c false) * B


def mkE {n : ℕ} (a c : Fin n) (h : a ≠ c) : Edge n :=
  if hlt : a < c then ⟨(a, c), hlt⟩ else ⟨(c, a), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

lemma adj_mkE {n : ℕ} (G : Sample n) (a c : Fin n) (h : a ≠ c) : adj G a c = G (mkE a c h) := by
  unfold adj mkE
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

lemma mkE_ne {n : ℕ} {a c a' c' : Fin n} (h : a ≠ c) (h' : a' ≠ c')
    (H : ¬((a = a' ∧ c = c') ∨ (a = c' ∧ c = a'))) : mkE a c h ≠ mkE a' c' h' := by
  intro heq
  apply H
  unfold mkE at heq
  split_ifs at heq with h1 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at heq <;> tauto

lemma adj_upd {n : ℕ} (G : Sample n) (e : Edge n) (b : Bool) (a c : Fin n) (h : a ≠ c)
    (he : e ≠ mkE a c h) : adj (Function.update G e b) a c = adj G a c := by
  rw [adj_mkE _ a c h, adj_mkE _ a c h, Function.update_of_ne (Ne.symm he)]

lemma sp_prod (n : ℕ) (p : ℝ) (u v : Fin n) (huv : u ≠ v) : ∀ S : Finset (Fin n),
    (∀ w ∈ S, w ≠ u ∧ w ≠ v) →
    ∑ G : Sample n, mass p G * ∏ w ∈ S, (1 - (if adj G u w = true then (1:ℝ) else 0) *
      (if adj G w v = true then (1:ℝ) else 0)) = (1 - p ^ 2) ^ S.card := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp [mass_sum]
  | insert w0 S hw0 ih =>
    intro hS
    have hw := hS w0 (Finset.mem_insert_self _ _)
    have hS' : ∀ w ∈ S, w ≠ u ∧ w ≠ v := fun w hw => hS w (Finset.mem_insert_of_mem hw)
    rw [Finset.card_insert_of_notMem hw0, pow_succ, ← ih hS']
    set R : Sample n → ℝ := fun G => ∏ w ∈ S, (1 - (if adj G u w = true then (1:ℝ) else 0) *
      (if adj G w v = true then (1:ℝ) else 0)) with hRdef
    set Y : Sample n → ℝ := fun G => if adj G w0 v = true then (1:ℝ) else 0 with hYdef
    have e1 : ∀ G : Sample n, ∏ w ∈ insert w0 S, (1 - (if adj G u w = true then (1:ℝ) else 0) *
        (if adj G w v = true then (1:ℝ) else 0)) =
        R G - (if G (mkE u w0 hw.1.symm) = true then (1:ℝ) else 0) * (Y G * R G) := by
      intro G
      rw [Finset.prod_insert hw0, adj_mkE G u w0 hw.1.symm]
      simp only [hRdef, hYdef]; ring
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    have f1 := factor n p (mkE u w0 hw.1.symm) (fun b => if b = true then (1:ℝ) else 0)
      (fun G => Y G * R G) (by
        intro G b
        simp only [hYdef, hRdef]
        rw [adj_upd G _ b w0 v hw.2 (mkE_ne _ _ (by tauto))]
        congr 1
        refine Finset.prod_congr rfl (fun w hwS => ?_)
        have hw' := hS' w hwS
        have hne : w ≠ w0 := fun h => hw0 (h ▸ hwS)
        rw [adj_upd G _ b u w (Ne.symm hw'.1) (mkE_ne _ _ (by tauto)),
          adj_upd G _ b w v hw'.2 (mkE_ne _ _ (by tauto))])
    have f2 := factor n p (mkE w0 v hw.2) (fun b => if b = true then (1:ℝ) else 0)
      (fun G => R G) (by
        intro G b
        simp only [hRdef]
        refine Finset.prod_congr rfl (fun w hwS => ?_)
        have hw' := hS' w hwS
        have hne : w ≠ w0 := fun h => hw0 (h ▸ hwS)
        rw [adj_upd G _ b u w (Ne.symm hw'.1) (mkE_ne _ _ (by tauto)),
          adj_upd G _ b w v hw'.2 (mkE_ne _ _ (by tauto))])
    have hY : ∀ G : Sample n, Y G * R G = (if G (mkE w0 v hw.2) = true then (1:ℝ) else 0) * R G := by
      intro G; simp only [hYdef, adj_mkE G w0 v hw.2]
    simp only [if_true, if_false, Bool.false_eq_true, mul_one, mul_zero, add_zero] at f1 f2
    rw [f1]
    simp only [hY]
    rw [f2]
    ring


lemma perm_prod (n : ℕ) (p : ℝ) (σ : Edge n → Edge n) (hσ : Function.Injective σ) (a b : Bool) :
    ∀ T : Finset (Edge n),
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∏ e ∈ T,
      (1 - (if G e = a then (1:ℝ) else 0) * (if H (σ e) = b then (1:ℝ) else 0)) =
    (1 - (if a then p else 1 - p) * (if b then p else 1 - p)) ^ T.card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero]
    simp_rw [← Finset.mul_sum, mass_sum, mul_one, mass_sum]
  | insert e0 T he0 ih =>
    rw [Finset.card_insert_of_notMem he0, pow_succ, ← ih]
    set R : Sample n → Sample n → ℝ := fun G H => ∏ e ∈ T,
      (1 - (if G e = a then (1:ℝ) else 0) * (if H (σ e) = b then (1:ℝ) else 0)) with hRdef
    have e1 : ∀ G H : Sample n, mass p G * mass p H * ∏ e ∈ insert e0 T,
        (1 - (if G e = a then (1:ℝ) else 0) * (if H (σ e) = b then (1:ℝ) else 0)) =
        mass p G * mass p H * R G H -
          mass p G * ((if G e0 = a then (1:ℝ) else 0) *
            (mass p H * ((if H (σ e0) = b then (1:ℝ) else 0) * R G H))) := by
      intro G H
      rw [Finset.prod_insert he0]
      simp only [hRdef]; ring
    simp only [e1, Finset.sum_sub_distrib]
    have inner : ∀ G : Sample n, ∑ H : Sample n, mass p H * ((if H (σ e0) = b then (1:ℝ) else 0) * R G H)
        = (if b then p else 1 - p) * ∑ H : Sample n, mass p H * R G H := by
      intro G
      have f := factor n p (σ e0) (fun x => if x = b then (1:ℝ) else 0) (fun H => R G H) (by
        intro H x
        simp only [hRdef]
        refine Finset.prod_congr rfl (fun e heT => ?_)
        have hne : σ e ≠ σ e0 := fun h => he0 (hσ h ▸ heT)
        rw [Function.update_of_ne hne])
      rw [f]; cases b <;> simp
    simp_rw [← Finset.mul_sum, inner]
    have f2 := factor n p e0 (fun x => if x = a then (1:ℝ) else 0)
      (fun G => (if b then p else 1 - p) * ∑ H : Sample n, mass p H * R G H) (by
        intro G x
        congr 1
        refine Finset.sum_congr rfl (fun H _ => ?_)
        congr 1
        simp only [hRdef]
        refine Finset.prod_congr rfl (fun e heT => ?_)
        have hne : e ≠ e0 := fun h => he0 (h ▸ heT)
        rw [Function.update_of_ne hne])
    rw [f2]
    have : (p * (if true = a then (1:ℝ) else 0) + (1 - p) * (if false = a then (1:ℝ) else 0))
        = (if a then p else 1 - p) := by cases a <;> simp
    rw [this]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun H _ => ?_)
    simp only [hRdef]
    ring


lemma md_le_two {n : ℕ} (G : Sample n) (u v : Fin n) : metricDistance G u v ≤ 2 := by
  unfold metricDistance; split_ifs <;> omega

lemma md_pos {n : ℕ} (G : Sample n) (u v : Fin n) (h : u ≠ v) : 1 ≤ metricDistance G u v := by
  unfold metricDistance; split_ifs <;> omega

lemma lip_ok {n : ℕ} (G H : Sample n) (f : Equiv.Perm (Fin n)) (u v : Fin n) :
    metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
      metricDistance G u v ≤ 2 * metricDistance H (f u) (f v) := by
  by_cases h : u = v
  · subst h; simp [metricDistance]
  · have h' : f u ≠ f v := f.injective.ne h
    have := md_le_two G u v; have := md_le_two H (f u) (f v)
    have := md_pos G u v h; have := md_pos H (f u) (f v) h'
    omega

def sig {n : ℕ} (f : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  mkE (f e.1.1) (f e.1.2) (f.injective.ne (ne_of_lt e.2))

lemma sig_inj {n : ℕ} (f : Equiv.Perm (Fin n)) : Function.Injective (sig f) := by
  intro e e' heq
  have H : (f e.1.1 = f e'.1.1 ∧ f e.1.2 = f e'.1.2) ∨ (f e.1.1 = f e'.1.2 ∧ f e.1.2 = f e'.1.1) := by
    by_contra H
    exact mkE_ne _ _ H heq
  simp only [EmbeddingLike.apply_eq_iff_eq] at H
  have h1 := e.2; have h2 := e'.2
  rcases H with ⟨a, b⟩ | ⟨a, b⟩
  · exact Subtype.ext (Prod.ext a b)
  · exfalso; rw [a] at h1; rw [b] at h1; exact lt_asymm h1 h2

lemma mkE_self {n : ℕ} (e : Edge n) : mkE e.1.1 e.1.2 (ne_of_lt e.2) = e := by
  unfold mkE; rw [dif_pos e.2]

lemma adj_edge {n : ℕ} (G : Sample n) (e : Edge n) : adj G e.1.1 e.1.2 = G e := by
  rw [adj_mkE G _ _ (ne_of_lt e.2), mkE_self]

lemma adj_sig {n : ℕ} (H : Sample n) (f : Equiv.Perm (Fin n)) (e : Edge n) :
    adj H (f e.1.1) (f e.1.2) = H (sig f e) := adj_mkE _ _ _ _

lemma md_ne {n : ℕ} (G : Sample n) (u v : Fin n) (h : u ≠ v) :
    metricDistance G u v = if adj G u v = true then 1 else 2 := by
  unfold metricDistance; simp [h]

lemma nm1 {n : ℕ} (G H : Sample n) (f : Equiv.Perm (Fin n))
    (hn : ¬ ∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1) :
    ∏ e, (1 - (if G e = true then (1:ℝ) else 0) * (if H (sig f e) = false then (1:ℝ) else 0)) = 1 := by
  refine Finset.prod_eq_one (fun e _ => ?_)
  by_cases hG : G e = true
  · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hne' : f e.1.1 ≠ f e.1.2 := f.injective.ne hne
    have h1 : metricDistance G e.1.1 e.1.2 = 1 := by rw [md_ne G _ _ hne, adj_edge, hG]; rfl
    have h2 : metricDistance H (f e.1.1) (f e.1.2) ≠ 2 := fun h => hn ⟨_, _, h, h1⟩
    rw [md_ne H _ _ hne', adj_sig] at h2
    have h3 : H (sig f e) = true := by
      by_contra h4; simp [h4] at h2
    simp [h3]
  · simp [hG]

lemma nm2 {n : ℕ} (G H : Sample n) (f : Equiv.Perm (Fin n))
    (hn : ¬ ∃ u v, metricDistance G u v = 2 ∧ metricDistance H (f u) (f v) = 1) :
    ∏ e, (1 - (if G e = false then (1:ℝ) else 0) * (if H (sig f e) = true then (1:ℝ) else 0)) = 1 := by
  refine Finset.prod_eq_one (fun e _ => ?_)
  by_cases hG : G e = false
  · have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hne' : f e.1.1 ≠ f e.1.2 := f.injective.ne hne
    have h1 : metricDistance G e.1.1 e.1.2 = 2 := by rw [md_ne G _ _ hne, adj_edge, hG]; rfl
    have h2 : metricDistance H (f e.1.1) (f e.1.2) ≠ 1 := fun h => hn ⟨_, _, h1, h⟩
    rw [md_ne H _ _ hne', adj_sig] at h2
    have h3 : H (sig f e) = false := by
      by_contra h4; simp at h4; simp [h4] at h2
    simp [h3]
  · simp [hG]

def W {n : ℕ} (u v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v)

noncomputable def spT {n : ℕ} (G : Sample n) (u v : Fin n) : ℝ :=
  ∏ w ∈ W u v, (1 - (if adj G u w = true then (1:ℝ) else 0) * (if adj G w v = true then (1:ℝ) else 0))

lemma factor01 (x y : Bool) : 0 ≤ (1 - (if x = true then (1:ℝ) else 0) * (if y = true then (1:ℝ) else 0)) := by
  cases x <;> cases y <;> norm_num

lemma factor01' (x y : Bool) (a b : Bool) :
    0 ≤ (1 - (if x = a then (1:ℝ) else 0) * (if y = b then (1:ℝ) else 0)) := by
  by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp [h1, h2]

lemma spT_nonneg {n : ℕ} (G : Sample n) (u v : Fin n) : 0 ≤ spT G u v :=
  Finset.prod_nonneg (fun _ _ => factor01 _ _)

noncomputable def spSum {n : ℕ} (G : Sample n) : ℝ :=
  ∑ u, ∑ v, if u = v then 0 else spT G u v

lemma spSum_nonneg {n : ℕ} (G : Sample n) : 0 ≤ spSum G :=
  Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => by
    split_ifs
    · exact le_refl _
    · exact spT_nonneg G u v))

lemma sp_fail {n : ℕ} (G : Sample n) (h : ¬ HasShortPaths G) : 1 ≤ spSum G := by
  unfold HasShortPaths at h
  push Not at h
  obtain ⟨u, v, huv, hadj, hw⟩ := h
  have h1 : spT G u v = 1 := by
    refine Finset.prod_eq_one (fun w _ => ?_)
    by_cases h1 : adj G u w = true
    · have := hw w h1
      simp [h1, this]
    · simp [h1]
  have h2 : (if u = v then (0:ℝ) else spT G u v) = 1 := by rw [if_neg huv, h1]
  calc (1:ℝ) = if u = v then (0:ℝ) else spT G u v := h2.symm
    _ ≤ ∑ v', if u = v' then (0:ℝ) else spT G u v' :=
        Finset.single_le_sum (f := fun v' => if u = v' then (0:ℝ) else spT G u v')
          (fun v' _ => by split_ifs; exact le_refl _; exact spT_nonneg G u v') (Finset.mem_univ v)
    _ ≤ spSum G :=
        Finset.single_le_sum (f := fun u' => ∑ v', if u' = v' then (0:ℝ) else spT G u' v')
          (fun u' _ => Finset.sum_nonneg (fun v' _ => by
            split_ifs; exact le_refl _; exact spT_nonneg G u' v')) (Finset.mem_univ u)


lemma card_edge (n : ℕ) : 2 * Fintype.card (Edge n) = n * n - n := by
  classical
  rw [Fintype.card_subtype]
  have h1 : (Finset.univ : Finset (Fin n)).offDiag =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)) ∪
        (Finset.univ.filter (fun e : Fin n × Fin n => e.2 < e.1)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; exact lt_or_gt_of_ne h
    · rintro (h | h); exact ne_of_lt h; exact ne_of_gt h
  have h2 : (Finset.univ.filter (fun e : Fin n × Fin n => e.2 < e.1)).card =
      (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)).card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · intro e he; simpa using he
    · intro e _ e' _ h; simpa using h
    · intro e he; exact ⟨e.swap, by simpa using he, by simp⟩
  have h3 := Finset.offDiag_card (Finset.univ : Finset (Fin n))
  have hd : Disjoint (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2))
      (Finset.univ.filter (fun e : Fin n × Fin n => e.2 < e.1)) := by
    rw [Finset.disjoint_filter]; intro e _ h h'; exact lt_asymm h h'
  rw [h1, Finset.card_union_of_disjoint hd, h2] at h3
  simp only [Finset.card_univ, Fintype.card_fin] at h3
  omega

noncomputable def P1 {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : ℝ :=
  ∏ e, (1 - (if G e = true then (1:ℝ) else 0) * (if H (sig f e) = false then (1:ℝ) else 0))

noncomputable def P2 {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : ℝ :=
  ∏ e, (1 - (if G e = false then (1:ℝ) else 0) * (if H (sig f e) = true then (1:ℝ) else 0))

noncomputable def bad {n : ℕ} (G H : Sample n) : ℝ :=
  spSum G + spSum H + ∑ f : Equiv.Perm (Fin n), (P1 f G H + P2 f G H)

lemma P1_nonneg {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : 0 ≤ P1 f G H :=
  Finset.prod_nonneg (fun _ _ => factor01' _ _ _ _)

lemma P2_nonneg {n : ℕ} (f : Equiv.Perm (Fin n)) (G H : Sample n) : 0 ≤ P2 f G H :=
  Finset.prod_nonneg (fun _ _ => factor01' _ _ _ _)

lemma bad_nonneg {n : ℕ} (G H : Sample n) : 0 ≤ bad G H := by
  unfold bad
  have := spSum_nonneg G; have := spSum_nonneg H
  have : 0 ≤ ∑ f : Equiv.Perm (Fin n), (P1 f G H + P2 f G H) :=
    Finset.sum_nonneg (fun f _ => add_nonneg (P1_nonneg f G H) (P2_nonneg f G H))
  linarith

lemma not_hd_bad {n : ℕ} (G H : Sample n) (h : ¬ HasDistortion G H) : 1 ≤ bad G H := by
  have hs1 := spSum_nonneg G; have hs2 := spSum_nonneg H
  have hsum : 0 ≤ ∑ f : Equiv.Perm (Fin n), (P1 f G H + P2 f G H) :=
    Finset.sum_nonneg (fun f _ => add_nonneg (P1_nonneg f G H) (P2_nonneg f G H))
  unfold bad
  by_cases hG : HasShortPaths G
  · by_cases hH : HasShortPaths H
    · have : ¬ ∀ f : Equiv.Perm (Fin n),
          (∀ u v, metricDistance H (f u) (f v) ≤ 2 * metricDistance G u v ∧
            metricDistance G u v ≤ 2 * metricDistance H (f u) (f v)) ∧
          (∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1) ∧
          (∃ u v, metricDistance G u v = 2 ∧ metricDistance H (f u) (f v) = 1) :=
        fun hf => h ⟨hG, hH, hf⟩
      push Not at this
      obtain ⟨f, hf⟩ := this
      have hf1 : 1 ≤ P1 f G H + P2 f G H := by
        by_cases e1 : ∃ u v, metricDistance H (f u) (f v) = 2 ∧ metricDistance G u v = 1
        · have e2 := hf (fun u v => lip_ok G H f u v) e1
          have : P2 f G H = 1 := nm2 G H f (by
            rintro ⟨u, v, h1, h2⟩; exact e2 u v h1 h2)
          linarith [P1_nonneg f G H]
        · have : P1 f G H = 1 := nm1 G H f e1
          linarith [P2_nonneg f G H]
      have : P1 f G H + P2 f G H ≤ ∑ f : Equiv.Perm (Fin n), (P1 f G H + P2 f G H) :=
        Finset.single_le_sum (f := fun f => P1 f G H + P2 f G H)
          (fun f _ => add_nonneg (P1_nonneg f G H) (P2_nonneg f G H)) (Finset.mem_univ f)
      linarith
    · have := sp_fail H hH; linarith
  · have := sp_fail G hG; linarith


lemma W_card {n : ℕ} (u v : Fin n) : n ≤ (W u v).card + 2 := by
  classical
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ W u v ∪ {u, v} := by
    intro w _
    by_cases hu : w = u
    · simp [hu]
    · by_cases hv : w = v
      · simp [hv]
      · simp [W, hu, hv]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (W u v) {u, v}
  have h3 : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma exp_spSum (n : ℕ) (p : ℝ) :
    ∑ G : Sample n, mass p G * spSum G =
      ∑ u : Fin n, ∑ v : Fin n, if u = v then (0:ℝ) else (1 - p ^ 2) ^ (W u v).card := by
  have : ∀ G : Sample n, mass p G * spSum G =
      ∑ u, ∑ v, mass p G * (if u = v then (0:ℝ) else spT G u v) := by
    intro G; unfold spSum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_); rw [Finset.mul_sum]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, if_false]
    exact sp_prod n p u v huv (W u v) (by intro w hw; simpa [W] using hw)

lemma exp_P1 (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * P1 f G H =
      (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
  have := perm_prod n p (sig f) (sig_inj f) true false Finset.univ
  simpa [P1] using this

lemma exp_P2 (n : ℕ) (p : ℝ) (f : Equiv.Perm (Fin n)) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * P2 f G H =
      (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
  have := perm_prod n p (sig f) (sig_inj f) false true Finset.univ
  simp only [P2, Bool.false_eq_true, if_false, if_true, Finset.card_univ] at this ⊢
  rw [this]; ring

lemma exp_bad (n : ℕ) (p : ℝ) :
    ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * bad G H =
      2 * (∑ u : Fin n, ∑ v : Fin n, if u = v then (0:ℝ) else (1 - p ^ 2) ^ (W u v).card) +
        (n.factorial : ℝ) * (2 * (1 - p * (1 - p)) ^ Fintype.card (Edge n)) := by
  have hA : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * spSum G =
      ∑ G : Sample n, mass p G * spSum G := by
    refine Finset.sum_congr rfl (fun G _ => ?_)
    have : ∀ H : Sample n, mass p G * mass p H * spSum G = (mass p G * spSum G) * mass p H :=
      fun H => by ring
    simp_rw [this]; rw [← Finset.mul_sum, mass_sum, mul_one]
  have hB : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * spSum H =
      ∑ H : Sample n, mass p H * spSum H := by
    have : ∀ G H : Sample n, mass p G * mass p H * spSum H = mass p G * (mass p H * spSum H) :=
      fun G H => by ring
    simp_rw [this]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, mass_sum, one_mul]
  have hC1 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P1 f G H
      = (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
    calc ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P1 f G H
        = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n, mass p G * mass p H * P1 f G H := by
          refine Finset.sum_congr rfl (fun G _ => ?_)
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * P1 f G H :=
          Finset.sum_comm
      _ = _ := by
          simp_rw [exp_P1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hC2 : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P2 f G H
      = (n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (Edge n) := by
    calc ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P2 f G H
        = ∑ G : Sample n, ∑ f : Equiv.Perm (Fin n), ∑ H : Sample n, mass p G * mass p H * P2 f G H := by
          refine Finset.sum_congr rfl (fun G _ => ?_)
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ f : Equiv.Perm (Fin n), ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * P2 f G H :=
          Finset.sum_comm
      _ = _ := by
          simp_rw [exp_P2]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have e : ∀ G H : Sample n, mass p G * mass p H * bad G H =
      mass p G * mass p H * spSum G + mass p G * mass p H * spSum H +
        mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P1 f G H +
        mass p G * mass p H * ∑ f : Equiv.Perm (Fin n), P2 f G H := by
    intro G H; unfold bad; rw [Finset.sum_add_distrib]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [hA, hB, hC1, hC2, exp_spSum]
  ring


lemma prob_le_one (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : probability n p ≤ 1 := by
  have htot : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H = 1 := by
    simp_rw [← Finset.mul_sum, mass_sum, mul_one, mass_sum]
  rw [← htot]
  unfold probability
  apply Finset.sum_le_sum; intro G _
  apply Finset.sum_le_sum; intro H _
  split_ifs
  · exact le_refl _
  · exact mul_nonneg (mass_nonneg n p h0 h1 G) (mass_nonneg n p h0 h1 H)

lemma one_sub_prob_le (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    1 - probability n p ≤ ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H * bad G H := by
  have htot : ∑ G : Sample n, ∑ H : Sample n, mass p G * mass p H = 1 := by
    simp_rw [← Finset.mul_sum, mass_sum, mul_one, mass_sum]
  rw [← htot]
  unfold probability
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro G _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro H _
  have hm := mul_nonneg (mass_nonneg n p h0 h1 G) (mass_nonneg n p h0 h1 H)
  split_ifs with hd
  · simp only [sub_self]; exact mul_nonneg hm (bad_nonneg G H)
  · have := not_hd_bad G H hd
    nlinarith

lemma bound_sp (n : ℕ) (p : ℝ) (h0 : 0 < 1 - p ^ 2) (h1 : 1 - p ^ 2 ≤ 1) :
    (∑ u : Fin n, ∑ v : Fin n, if u = v then (0:ℝ) else (1 - p ^ 2) ^ (W u v).card) ≤
      (n:ℝ) ^ 2 * ((1 - p ^ 2) ^ n / (1 - p ^ 2) ^ 2) := by
  set r := 1 - p ^ 2 with hr
  have hc : 0 ≤ r ^ n / r ^ 2 := by positivity
  have hterm : ∀ u v : Fin n, (if u = v then (0:ℝ) else r ^ (W u v).card) ≤ r ^ n / r ^ 2 := by
    intro u v
    split_ifs
    · exact hc
    · have hk := W_card u v
      rw [le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le_one h0.le h1 hk
  calc (∑ u : Fin n, ∑ v : Fin n, if u = v then (0:ℝ) else r ^ (W u v).card)
      ≤ ∑ u : Fin n, ∑ v : Fin n, r ^ n / r ^ 2 :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hterm u v))
    _ = (n:ℝ) ^ 2 * (r ^ n / r ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma lim1 (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => (n:ℝ) ^ 2 * (r ^ n / r ^ 2)) Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (abs_lt.mpr ⟨by linarith, h1⟩)).div_const
    (r ^ 2)
  rw [zero_div] at h
  refine h.congr (fun n => ?_)
  ring

lemma lim2 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Filter.Tendsto (fun n : ℕ => (n.factorial : ℝ) * q ^ Fintype.card (Edge n)) Filter.atTop
      (nhds 0) := by
  set s := Real.sqrt q with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr h0
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; linarith
  have hsq : s ^ 2 = q := Real.sq_sqrt h0.le
  have key : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : ℝ) * q ^ Fintype.card (Edge n) ≤ ((n:ℝ) * s ^ (n - 1)) ^ n := by
    intro n hn
    have hc := card_edge n
    have he : 2 * Fintype.card (Edge n) = (n - 1) * n := by
      rw [hc]; cases n with
      | zero => omega
      | succ m => simp [Nat.succ_mul, Nat.mul_succ]
    have hq : q ^ Fintype.card (Edge n) = (s ^ (n - 1)) ^ n := by
      rw [← hsq, ← pow_mul, ← pow_mul, he]
    rw [hq, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have t : Filter.Tendsto (fun n : ℕ => (n:ℝ) * s ^ (n - 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (abs_lt.mpr ⟨by linarith, hs1⟩)).div_const s
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_one, pow_succ]
    field_simp
  have ev : ∀ᶠ n : ℕ in Filter.atTop, (n:ℝ) * s ^ (n - 1) < 1 / 2 :=
    t.eventually (gt_mem_nhds (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
  · exact Filter.Eventually.of_forall (fun n => by positivity)
  · filter_upwards [ev, Filter.eventually_ge_atTop 1] with n hn h1n
    calc (n.factorial : ℝ) * q ^ Fintype.card (Edge n) ≤ ((n:ℝ) * s ^ (n - 1)) ^ n := key n h1n
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) hn.le n

end OMA.Aux142181

open OMA.Aux142181 in
theorem OMA.solution : type_of% @OMA.S_mo_142181.main := by
  intro p hp0 hp1
  have hr0 : 0 < 1 - p ^ 2 := by nlinarith
  have hr1 : 1 - p ^ 2 < 1 := by nlinarith
  have hq0 : 0 < 1 - p * (1 - p) := by nlinarith
  have hq1 : 1 - p * (1 - p) < 1 := by nlinarith
  have hB : ∀ n : ℕ, 1 - OMA.S_mo_142181.probability n p ≤
      2 * ((n:ℝ) ^ 2 * ((1 - p ^ 2) ^ n / (1 - p ^ 2) ^ 2)) +
        2 * ((n.factorial : ℝ) * (1 - p * (1 - p)) ^ Fintype.card (OMA.S_mo_142181.Edge n)) := by
    intro n
    have h1 := one_sub_prob_le n p hp0.le hp1.le
    rw [exp_bad] at h1
    have h2 := bound_sp n p hr0 hr1.le
    linarith
  have hlim := ((lim1 _ hr0 hr1).const_mul 2).add ((lim2 _ hq0 hq1).const_mul 2)
  rw [mul_zero, add_zero] at hlim
  have h0 : Filter.Tendsto (fun n : ℕ => 1 - OMA.S_mo_142181.probability n p) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => by have := prob_le_one n p hp0.le hp1.le; linarith) hB
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h0
  rw [sub_zero] at h3
  refine h3.congr (fun n => ?_)
  ring
