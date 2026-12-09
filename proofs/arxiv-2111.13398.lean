import OMAStatements.S_arxiv_2111_13398
import Mathlib

namespace OMA.S_arxiv_2111_13398

theorem aux_two : periodicHomologyIs 2 0 2 := by
  let φ : (AddMonoidHom.mulLeft (0 : ℤ)).ker →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective z
    exact ⟨⟨k, by simp [AddMonoidHom.mem_ker]⟩, hk⟩
  have hker : (AddMonoidHom.mulLeft (2 : ℤ)).range.comap
      (AddMonoidHom.mulLeft (0 : ℤ)).ker.subtype = φ.ker := by
    ext x
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_range, AddMonoidHom.mem_ker, φ,
      AddMonoidHom.comp_apply, Int.coe_castAddHom, AddSubgroup.subtype_apply,
      AddMonoidHom.coe_mulLeft]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy]; rfl⟩
    · rintro ⟨y, hy⟩; exact ⟨y, by rw [hy]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)⟩

theorem aux_one : periodicHomologyIs 0 2 1 := by
  haveI hsub : Subsingleton (AddMonoidHom.mulLeft (2 : ℤ)).ker := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft] at ha hb
    show a = b
    omega
  haveI : Subsingleton (periodicHomology 0 2) :=
    (QuotientAddGroup.mk_surjective (s := (AddMonoidHom.mulLeft (0 : ℤ)).range.comap
        (AddMonoidHom.mulLeft (2 : ℤ)).ker.subtype)).subsingleton
  haveI : Unique (periodicHomology 0 2) := uniqueOfSubsingleton 0
  haveI : Unique (ZMod 1) := inferInstanceAs (Unique (Fin 1))
  exact ⟨AddEquiv.ofUnique⟩

end OMA.S_arxiv_2111_13398

open OMA.S_arxiv_2111_13398 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_13398.main := by
  intro n
  have h0 : Even (0 : ℤ) := by decide
  have h1 : ¬ Even (-1 : ℤ) := by decide
  by_cases hn : Even n
  · simp only [tateRealPlaceIs, conjugationSign, if_pos hn, if_pos h0, if_neg h1]
    norm_num
    exact ⟨aux_two, aux_one⟩
  · simp only [tateRealPlaceIs, conjugationSign, if_neg hn, if_pos h0, if_neg h1]
    norm_num
    exact ⟨aux_one, aux_two⟩
