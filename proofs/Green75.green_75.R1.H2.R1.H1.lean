import OMAReductions.R_Green75_green_75_R1_H2_R1

/-! Choose the median slope from a lexicographically minimal pivot. -/
open Finset Green75

private theorem medianKey {A B : Type} [LinearOrder B] (s : Finset A)
    (key : A → B) (hs : s.Nonempty) : ∃ q ∈ s,
    (s.filter (fun x => key x < key q)).card ≤ s.card / 2 ∧
    (s.filter (fun x => key q < key x)).card ≤ s.card / 2 := by
  classical
  let k := (s.card + 1) / 2
  let rises (x : A) := k ≤ (s.filter (fun y => key y ≤ key x)).card
  obtain ⟨v,hv,hmax⟩ := s.exists_max_image key hs
  have hfull : s.filter (fun y => key y ≤ key v) = s :=
    Finset.filter_true_of_mem hmax
  have hvr : rises v := by
    change k ≤ (s.filter (fun y => key y ≤ key v)).card
    rw [hfull]
    have := Finset.card_pos.mpr hs
    dsimp [k]
    omega
  obtain ⟨q,hq,hmin⟩ := (s.filter rises).exists_min_image key
    ⟨v,Finset.mem_filter.mpr ⟨hv,hvr⟩⟩
  obtain ⟨hqs,hqr⟩ := Finset.mem_filter.mp hq
  refine ⟨q,hqs,?_,?_⟩
  · let t := s.filter (fun x => key x < key q)
    change t.card ≤ s.card / 2
    by_contra hn
    have htk : k ≤ t.card := by dsimp [k]; omega
    have htn : t.Nonempty := Finset.card_pos.mp (by dsimp [k] at htk; omega)
    obtain ⟨r,hr,hrmax⟩ := t.exists_max_image key htn
    obtain ⟨hrs,hrlt⟩ := Finset.mem_filter.mp hr
    have hsub : t ⊆ s.filter (fun y => key y ≤ key r) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,hrmax y hy⟩
    have hrr : rises r := le_trans htk (Finset.card_le_card hsub)
    exact (not_lt_of_ge (hmin r (Finset.mem_filter.mpr ⟨hrs,hrr⟩))) hrlt
  · have h := Finset.card_filter_add_card_filter_not (s := s) (fun x => key x ≤ key q)
    simp only [not_le] at h
    change k ≤ (s.filter (fun y => key y ≤ key q)).card at hqr
    dsimp [k] at hqr
    omega

private noncomputable def codexMedianSlope75 (p x : ℝ × ℝ) : WithTop ℝ :=
  if x.1 = p.1 then ⊤ else ↑((x.2 - p.2) / (x.1 - p.1))

private theorem crossSlope {p q x : ℝ × ℝ}
    (hq : p.1 ≤ q.1) (hx : p.1 ≤ x.1)
    (hQ : q.1 = p.1 → p.2 < q.2) (hX : x.1 = p.1 → p.2 < x.2) :
    (cross p q x < 0 ↔ codexMedianSlope75 p x < codexMedianSlope75 p q) := by
  by_cases eqQ : q.1 = p.1 <;> by_cases eqX : x.1 = p.1
  · simp [cross,codexMedianSlope75,eqQ,eqX]
  · have h := mul_pos (sub_pos.mpr (hQ eqQ)) (sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm eqX)))
    simp [cross,codexMedianSlope75,eqQ,eqX,h]
  · have h := mul_pos (sub_pos.mpr (lt_of_le_of_ne hq (Ne.symm eqQ))) (sub_pos.mpr (hX eqX))
    simp [cross,codexMedianSlope75,eqQ,eqX,not_lt_of_ge h.le]
  · have dQ := sub_pos.mpr (lt_of_le_of_ne hq (Ne.symm eqQ))
    have dX := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm eqX))
    simp only [cross,codexMedianSlope75,eqQ,eqX,if_false,WithTop.coe_lt_coe]
    rw [div_lt_div_iff₀ dX dQ]
    constructor <;> intro h <;> nlinarith only [h]

private theorem partCount {A : Type} (s : Finset A) (f : A → ℝ) :
    (s.filter (fun x => f x < 0)).card + (s.filter (fun x => 0 < f x)).card +
      (s.filter (fun x => f x = 0)).card = s.card := by
  classical
  have h₁ := Finset.card_filter_add_card_filter_not (s := s) (fun x => f x < 0)
  have h₂ := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun x => ¬ f x < 0)) (fun x => f x = 0)
  have heq : (s.filter (fun x => ¬ f x < 0)).filter (fun x => f x = 0) =
      s.filter (fun x => f x = 0) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hs,_⟩,he⟩ => ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,by simp [he]⟩,he⟩
  have hgt : (s.filter (fun x => ¬ f x < 0)).filter (fun x => ¬ f x = 0) =
      s.filter (fun x => 0 < f x) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hs,hle⟩,hne⟩ => ⟨hs,lt_of_le_of_ne (le_of_not_gt hle) (Ne.symm hne)⟩
    · exact fun ⟨hs,hp⟩ => ⟨⟨hs,not_lt_of_ge hp.le⟩,ne_of_gt hp⟩
  rw [heq,hgt] at h₂
  omega

theorem OMA.solution : OMA.R_Green75_green_75_R1_H2_R1.H1 := by
  classical
  intro X hx hcol
  obtain ⟨p₀,hp₀,hmin₀⟩ := X.exists_min_image Prod.fst (Finset.card_pos.mp (by omega))
  obtain ⟨p,hp',hmin⟩ := (X.filter (fun x => x.1 = p₀.1)).exists_min_image Prod.snd
    ⟨p₀, Finset.mem_filter.mpr ⟨hp₀,rfl⟩⟩
  have ⟨hp,he⟩ := Finset.mem_filter.mp hp'
  let s := X.erase p
  have hsize : s.card = X.card - 1 := Finset.card_erase_of_mem hp
  have hfirst (x : ℝ × ℝ) (hx' : x ∈ s) : p.1 ≤ x.1 :=
    he.trans_le (hmin₀ x (Finset.mem_erase.mp hx').2)
  have hsecond (x : ℝ × ℝ) (hx' : x ∈ s) (h : x.1 = p.1) : p.2 < x.2 := by
    have hle := hmin x (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hx').2,h.trans he⟩)
    exact lt_of_le_of_ne hle fun hy => (Finset.mem_erase.mp hx').1 (Prod.ext h hy.symm)
  obtain ⟨q,hq,hlo,hhi⟩ := medianKey s (codexMedianSlope75 p) (Finset.card_pos.mp (by omega))
  have hqs := Finset.mem_erase.mp hq
  refine ⟨p,hp,q,hqs.2,hqs.1.symm,?_⟩
  have hlo' : X.filter (fun x => cross p q x < 0) = s.filter (fun x => codexMedianSlope75 p x < codexMedianSlope75 p q) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx',hlt⟩
      have hn : x ≠ p := by
        intro e
        subst x
        simpa [cross] using hlt
      have hs : x ∈ s := Finset.mem_erase.mpr ⟨hn,hx'⟩
      exact ⟨hs,(crossSlope (hfirst q hq) (hfirst x hs) (hsecond q hq) (hsecond x hs)).mp hlt⟩
    · rintro ⟨hs,hlt⟩
      exact ⟨(Finset.mem_erase.mp hs).2,
        (crossSlope (hfirst q hq) (hfirst x hs) (hsecond q hq) (hsecond x hs)).mpr hlt⟩
  have hhi' : X.filter (fun x => 0 < cross p q x) = s.filter (fun x => codexMedianSlope75 p q < codexMedianSlope75 p x) := by
    have flip (x : ℝ × ℝ) : cross p x q = -cross p q x := by unfold cross; ring
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx',hgt⟩
      have hn : x ≠ p := by
        intro e
        subst x
        simpa [cross] using hgt
      have hs : x ∈ s := Finset.mem_erase.mpr ⟨hn,hx'⟩
      exact ⟨hs,(crossSlope (hfirst x hs) (hfirst q hq) (hsecond x hs) (hsecond q hq)).mp
        (by rw [flip]; exact neg_neg_of_pos hgt)⟩
    · rintro ⟨hs,hgt⟩
      have hg := (crossSlope (hfirst x hs) (hfirst q hq) (hsecond x hs) (hsecond q hq)).mpr hgt
      rw [flip,neg_lt_zero] at hg
      exact ⟨(Finset.mem_erase.mp hs).2,hg⟩
  have hz := hcol p hp q hqs.2 hqs.1.symm
  have hpart := partCount X (cross p q)
  rw [hlo',hhi'] at hpart
  unfold imbalance leftCount rightCount
  rw [hlo',hhi',abs_le]
  omega
