import OMAStatements.S_arxiv_2410_17905

namespace OMA.S_arxiv_2410_17905

private lemma circ_distinct {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    {a b c : X} (h : R a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hcyc := hR.1
  have hasym := hR.2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact hasym a a c h h
  · rintro rfl; have h' := hcyc a b b h; exact hasym b b a h' h'
  · rintro rfl; have h' := hcyc a b a h; have h'' := hcyc b a a h'; exact hasym a a b h'' h''

private lemma circ_not_rev {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    {a b c : X} (h : R a b c) : ¬ R a c b :=
  fun h' => hR.2.1 b c a (hR.1 a b c h) (hR.1 a c b h')

private lemma circ_cyc2 {X : Type*} {R : X → X → X → Prop} (hR : IsCircularOrder R)
    {a b c : X} (h : R a b c) : R c a b :=
  hR.1 b c a (hR.1 a b c h)

private lemma circOfLt_total {X : Type*} (lt : X → X → Prop)
    (htr : ∀ a b c, lt a b → lt b c → lt a c)
    (htrich : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (hirr : ∀ a, ¬ lt a a)
    {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    circOfLt lt a b c ∨ circOfLt lt a c b := by
  have hlt_or_gt : ∀ x y, x ≠ y → lt x y ∨ lt y x := fun x y hxy => by
    rcases htrich x y with h | h | h
    · exact Or.inl h
    · exact absurd h hxy
    · exact Or.inr h
  unfold circOfLt
  rcases hlt_or_gt a b hab with h1 | h1 <;>
    rcases hlt_or_gt b c hbc with h2 | h2 <;>
    rcases hlt_or_gt a c hac with h3 | h3
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact absurd (htr a c a (htr a b c h1 h2) h3) (hirr a)
  · exact Or.inr (Or.inl ⟨h3, h2⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨h3, h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨h2, h3⟩))
  · exact absurd (htr c a c (htr c b a h2 h1) h3) (hirr c)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))

private lemma w_main :
    (∀ (X : Type*) [LinearOrder X], IsCircularOrder (circOfLt (fun x y : X => x < y))) ∧
    (∀ (X : Type*) (R : X → X → X → Prop), IsCircularOrder R → ∀ z : X,
      ((∀ a, ¬ cutLt R z a a) ∧
        (∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c) ∧
        (∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a)) ∧
      (∀ x, x ≠ z → cutLt R z z x) ∧
      (∀ x y w, circOfLt (cutLt R z) x y w ↔ R x y w) ∧
      (∀ c d, d ≠ z → ¬ R c z d → ∀ x, (cutLt R z c x ∧ cutLt R z x d ↔ R c x d))) := by
  constructor
  · intro X _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c h; unfold circOfLt at h ⊢; tauto
    · intro a b c h1 h2
      unfold circOfLt at h1 h2
      rcases h1 with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩ <;>
        rcases h2 with ⟨hba, hac⟩ | ⟨hac, hcb⟩ | ⟨hcb, hba⟩
      · exact lt_asymm hab hba
      · exact lt_asymm hbc hcb
      · exact lt_asymm hab hba
      · exact lt_asymm hca hac
      · exact lt_asymm hbc hcb
      · exact lt_asymm hbc hcb
      · exact lt_asymm hab hba
      · exact lt_asymm hca hac
      · exact lt_asymm hab hba
    · intro a b c d h1 h2
      unfold circOfLt at h1 h2 ⊢
      rcases h1 with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩ <;>
        rcases h2 with ⟨hac, hcd⟩ | ⟨hcd, hda⟩ | ⟨hda, hac⟩
      · exact Or.inl ⟨hab, lt_trans hbc hcd⟩
      · exact absurd (lt_trans hab hbc) (lt_asymm (lt_trans hcd hda))
      · exact Or.inr (Or.inr ⟨hda, hab⟩)
      · exact absurd hca (lt_asymm hac)
      · exact Or.inr (Or.inl ⟨lt_trans hbc hcd, hda⟩)
      · exact absurd hca (lt_asymm hac)
      · exact absurd hca (lt_asymm hac)
      · rcases lt_trichotomy b d with hbd | rfl | hdb
        · exact Or.inr (Or.inl ⟨hbd, hda⟩)
        · exact Or.inr (Or.inr ⟨hda, hab⟩)
        · exact Or.inr (Or.inr ⟨hda, hab⟩)
      · exact Or.inr (Or.inr ⟨hda, hab⟩)
    · intro a b c hab hbc hac
      exact circOfLt_total (fun x y : X => x < y) (fun _ _ _ => lt_trans) lt_trichotomy lt_irrefl hab hbc hac
  · intro X R hR z
    have hcyc := hR.1
    have hasym := hR.2.1
    have htrans := hR.2.2.1
    have htot := hR.2.2.2
    have hirr : ∀ a, ¬ cutLt R z a a := by
      intro a ha
      rcases ha with ⟨rfl, hne⟩ | ⟨_, _, hRaa⟩
      · exact hne rfl
      · exact (circ_distinct hR hRaa).2.1 rfl
    have htr : ∀ a b c, cutLt R z a b → cutLt R z b c → cutLt R z a c := by
      intro a b c hab hbc
      rcases hab with ⟨rfl, hbz⟩ | ⟨haz, hbz, hzab⟩
      · rcases hbc with ⟨rfl, _⟩ | ⟨_, hcz, _⟩
        · exact absurd rfl hbz
        · exact Or.inl ⟨rfl, hcz⟩
      · rcases hbc with ⟨rfl, _⟩ | ⟨_, hcz, hzbc⟩
        · exact absurd rfl hbz
        · exact Or.inr ⟨haz, hcz, htrans z a b c hzab hzbc⟩
    have htrich : ∀ a b, cutLt R z a b ∨ a = b ∨ cutLt R z b a := by
      intro a b
      by_cases hab : a = b
      · exact Or.inr (Or.inl hab)
      · by_cases haz : a = z
        · subst haz; exact Or.inl (Or.inl ⟨rfl, Ne.symm hab⟩)
        · by_cases hbz : b = z
          · subst hbz; exact Or.inr (Or.inr (Or.inl ⟨rfl, hab⟩))
          · rcases htot z a b (Ne.symm haz) hab (Ne.symm hbz) with h1 | h2
            · exact Or.inl (Or.inr ⟨haz, hbz, h1⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨hbz, haz, h2⟩))
    have hleast : ∀ x, x ≠ z → cutLt R z z x := fun x hx => Or.inl ⟨rfl, hx⟩
    have hcirc_iff : ∀ x y w, circOfLt (cutLt R z) x y w ↔ R x y w := by
      have hfwd : ∀ x y w, cutLt R z x y → cutLt R z y w → R x y w := by
        intro x y w hxy hyw
        rcases hxy with ⟨rfl, hyz⟩ | ⟨hxz, hyz, hzxy⟩
        · rcases hyw with ⟨rfl, _⟩ | ⟨_, hwz, hzyw⟩
          · exact absurd rfl hyz
          · exact hzyw
        · rcases hyw with ⟨rfl, _⟩ | ⟨_, hwz, hzyw⟩
          · exact absurd rfl hyz
          · have hzxw : R z x w := htrans z x y w hzxy hzyw
            have hdist := circ_distinct hR hzxy
            have hdist2 := circ_distinct hR hzyw
            have hdist3 := circ_distinct hR hzxw
            rcases htot x y w hdist.2.1 hdist2.2.1 hdist3.2.1 with h1 | h2
            · exact h1
            · have hyxz : R y x z := htrans y x w z (circ_cyc2 hR h2) (hcyc z y w hzyw)
              exact absurd (circ_cyc2 hR hyxz) (circ_not_rev hR hzxy)
      have hmp : ∀ x y w, circOfLt (cutLt R z) x y w → R x y w := by
        intro x y w h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hfwd x y w h1 h2
        · exact circ_cyc2 hR (hfwd y w x h1 h2)
        · exact hcyc w x y (hfwd w x y h1 h2)
      intro x y w
      refine ⟨hmp x y w, ?_⟩
      intro hRxyw
      have hdist := circ_distinct hR hRxyw
      rcases circOfLt_total (cutLt R z) htr htrich hirr hdist.1 hdist.2.1 hdist.2.2 with h1 | h2
      · exact h1
      · exact absurd (hmp x w y h2) (circ_not_rev hR hRxyw)
    refine ⟨⟨hirr, htr, htrich⟩, hleast, hcirc_iff, ?_⟩
    intro c d hdz hnczd x
    constructor
    · rintro ⟨hcx, hxd⟩
      exact (hcirc_iff c x d).mp (Or.inl ⟨hcx, hxd⟩)
    · intro hcxd
      have hdist := circ_distinct hR hcxd
      have hxz : x ≠ z := by rintro rfl; exact hnczd hcxd
      by_cases hcz : c = z
      · subst hcz
        exact ⟨Or.inl ⟨rfl, hxz⟩, Or.inr ⟨hxz, hdz, hcxd⟩⟩
      · have hzcd : R z c d := by
          rcases htot c z d hcz (Ne.symm hdz) hdist.2.2 with h1 | h2
          · exact absurd h1 hnczd
          · exact circ_cyc2 hR h2
        have hcxz : R c x z := htrans c x d z hcxd (hcyc z c d hzcd)
        have hdzx : R d z x := htrans d z c x (circ_cyc2 hR hzcd) (circ_cyc2 hR hcxd)
        exact ⟨Or.inr ⟨hcz, hxz, circ_cyc2 hR hcxz⟩, Or.inr ⟨hxz, hdz, hcyc d z x hdzx⟩⟩

end OMA.S_arxiv_2410_17905

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905.main := OMA.S_arxiv_2410_17905.w_main
