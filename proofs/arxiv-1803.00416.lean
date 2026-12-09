import OMAStatements.S_arxiv_1803_00416
import Mathlib

namespace OMA.P_arxiv_1803_00416

open OMA.S_arxiv_1803_00416

lemma gen_comm {V : Type} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (PresentedGroup.of u : ArtinGroup G) * PresentedGroup.of v
      = PresentedGroup.of v * PresentedGroup.of u := by
  have h1 := PresentedGroup.one_of_mem (rels := relations G) ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

lemma lift_rel_one {V : Type} {K : Type} [Group K] (G : SimpleGraph V) (f : V → K)
    (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u) :
    ∀ r ∈ relations G, FreeGroup.lift f r = 1 := by
  rintro r ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  exact mul_inv_eq_one.mpr (hf u v h)

noncomputable def phi {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) :
    ArtinGroup G →* ArtinGroup H :=
  PresentedGroup.toGroup (lift_rel_one G (fun v => (PresentedGroup.of (e v) : ArtinGroup H))
    (fun u v h => gen_comm H (e.map_rel_iff.mpr h)))

noncomputable def rhoF {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H)
    (w : W) : ArtinGroup G :=
  open Classical in
  if h : ∃ v, e v = w then PresentedGroup.of (Classical.choose h) else 1

lemma rhoF_e {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) (v : V) :
    rhoF G H e (e v) = PresentedGroup.of v := by
  have h : ∃ v', e v' = e v := ⟨v, rfl⟩
  unfold rhoF
  rw [dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

lemma rhoF_comm {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H)
    (a b : W) (hab : H.Adj a b) : rhoF G H e a * rhoF G H e b = rhoF G H e b * rhoF G H e a := by
  by_cases ha : ∃ v, e v = a
  · by_cases hb : ∃ v, e v = b
    · obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      rw [rhoF_e, rhoF_e]
      exact gen_comm G (e.map_rel_iff.mp hab)
    · have : rhoF G H e b = 1 := by unfold rhoF; rw [dif_neg hb]
      rw [this, mul_one, one_mul]
  · have : rhoF G H e a = 1 := by unfold rhoF; rw [dif_neg ha]
    rw [this, mul_one, one_mul]

noncomputable def rho {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) :
    ArtinGroup H →* ArtinGroup G :=
  PresentedGroup.toGroup (lift_rel_one H (rhoF G H e) (rhoF_comm G H e))

lemma rho_phi {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) :
    (rho G H e).comp (phi G H e) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, phi, rho, PresentedGroup.toGroup.of]
  exact rhoF_e G H e x

lemma phi_inj {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) :
    Function.Injective (phi G H e) := by
  intro a b hab
  have h := congrArg (rho G H e) hab
  have h2 := rho_phi G H e
  have ha : (rho G H e) (phi G H e a) = a := by
    rw [← MonoidHom.comp_apply, h2, MonoidHom.id_apply]
  have hb : (rho G H e) (phi G H e b) = b := by
    rw [← MonoidHom.comp_apply, h2, MonoidHom.id_apply]
  rw [← ha, ← hb, h]

noncomputable def vmap {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H)
    (a : ExtensionVertex G) : ExtensionVertex H :=
  ⟨phi G H e a.val, by
    obtain ⟨v, g, hg⟩ := a.property
    refine ⟨e v, phi G H e g, ?_⟩
    rw [hg, map_mul, map_mul, map_inv]
    simp only [phi, generator, PresentedGroup.toGroup.of]⟩

lemma vmap_inj {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) :
    Function.Injective (vmap G H e) := by
  intro a b hab
  apply Subtype.ext
  apply phi_inj G H e
  exact congrArg Subtype.val hab

theorem solution_main : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H e
  refine ⟨⟨⟨vmap G H e, vmap_inj G H e⟩, ?_⟩⟩
  intro a b
  show (vmap G H e a ≠ vmap G H e b ∧ Commute (phi G H e a.val) (phi G H e b.val))
    ↔ (a ≠ b ∧ Commute a.val b.val)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    apply phi_inj G H e
    rw [map_mul, map_mul]
    exact h2
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (vmap_inj G H e h), h2.map (phi G H e)⟩

end OMA.P_arxiv_1803_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main :=
  OMA.P_arxiv_1803_00416.solution_main
