import OMAStatements.S_mo_335819
import Mathlib

namespace OMA.P335819
open OMA.S_mo_335819

def zeroAns {n : ℕ} : (q : Query n) → Answer q
  | .component _ => (0 : ℝ)
  | .entry _ _ => (0 : ℝ)
  | .rowSupport _ => (∅ : Finset (Fin n))

def qidx {n : ℕ} : Query n → Fin n
  | .component i => i
  | .entry i _ => i
  | .rowSupport i => i

def zrun {n : ℕ} : {k : ℕ} → Program n k → ℝ
  | _, .stop v => v
  | _, .ask q next => zrun (next (zeroAns q))

def touched {n : ℕ} : {k : ℕ} → Program n k → Finset (Fin n)
  | _, .stop _ => ∅
  | _, .ask q next => insert (qidx q) (touched (next (zeroAns q)))

theorem card_touched {n : ℕ} : ∀ {k : ℕ} (p : Program n k), (touched p).card ≤ k
  | _, .stop _ => by simp [touched]
  | _, .ask q next => by
    have := card_touched (next (zeroAns q))
    simp only [touched]
    exact (Finset.card_insert_le _ _).trans (by omega)

theorem reply_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (q : Query n)
    (h : u (qidx q) = 0 ∧ ∀ j, M (qidx q) j = 0) : reply M u q = zeroAns q := by
  cases q with
  | component i => exact h.1
  | entry i j => exact h.2 j
  | rowSupport i =>
    show Finset.univ.filter (fun j => M i j ≠ 0) = ∅
    exact Finset.filter_eq_empty_iff.2 (fun j _ hne => hne (h.2 j))

theorem run_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    ∀ {k : ℕ} (p : Program n k), (∀ i ∈ touched p, u i = 0 ∧ ∀ j, M i j = 0) →
      p.run M u = zrun p
  | _, .stop _, _ => rfl
  | _, .ask q next, h => by
    have hq : reply M u q = zeroAns q :=
      reply_eq M u q (h _ (by simp [touched]))
    show (next (reply M u q)).run M u = zrun (next (zeroAns q))
    rw [hq]
    exact run_eq M u (next (zeroAns q)) (fun i hi => h i (by
      simp only [touched]; exact Finset.mem_insert_of_mem hi))

end OMA.P335819

open OMA.P335819 OMA.S_mo_335819 in
theorem OMA.solution : type_of% @OMA.S_mo_335819.main := by
  classical
  intro n m hm hmn p
  have hT := card_touched p
  have hc : m ≤ (touched p)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hc
  set c : ℝ := max (zrun p) 0 + 1 with hcdef
  have hc0 : 0 < c := by have := le_max_right (zrun p) 0; linarith
  have hcz : zrun p < c := by have := le_max_left (zrun p) 0; linarith
  let d : Fin n → ℝ := fun i => if i ∈ S then 1 else 0
  let u : Fin n → ℝ := fun i => if i ∈ S then c else 0
  refine ⟨Matrix.diagonal d, u, Matrix.isSymm_diagonal d, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have ha' : i = a := by
      by_contra hne; exact ha (Matrix.diagonal_apply_ne d hne)
    have hb' : i = b := by
      by_contra hne; exact hb (Matrix.diagonal_apply_ne d hne)
    rw [← ha', ← hb']
  · obtain ⟨s, hs⟩ : S.Nonempty := by
      rw [← Finset.card_pos, hSc]; omega
    intro hu
    have := congrFun hu s
    simp only [u, hs, if_true, Pi.zero_apply] at this
    linarith
  · ext i
    rw [Matrix.mulVec_diagonal]
    simp only [d, u]
    split_ifs <;> simp
  · -- eigenspace
    let E := Module.End.eigenspace (Matrix.toLin' (Matrix.diagonal d)) 1
    have hmem : ∀ v : Fin n → ℝ, v ∈ E ↔ ∀ i, i ∉ S → v i = 0 := by
      intro v
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, funext_iff]
      simp only [Matrix.mulVec_diagonal]
      constructor
      · intro h i hi
        have := h i
        simp only [d, hi, if_false, zero_mul] at this
        exact this.symm
      · intro h i
        by_cases hi : i ∈ S
        · simp [d, hi]
        · simp [d, hi, h i hi]
    let R : E →ₗ[ℝ] (S → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Subtype.val : S → Fin n)).comp E.subtype
    have hinj : Function.Injective R := by
      intro v w hvw
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · have := congrFun hvw ⟨i, hi⟩
        simpa [R, LinearMap.funLeft] using this
      · rw [(hmem v.1).1 v.2 i hi, (hmem w.1).1 w.2 i hi]
    have hsurj : Function.Surjective R := by
      intro g
      refine ⟨⟨fun i => if h : i ∈ S then g ⟨i, h⟩ else 0, (hmem _).2 (fun i hi => by simp [hi])⟩, ?_⟩
      funext x
      simp [R, LinearMap.funLeft, x.2]
    have e := LinearEquiv.ofBijective R ⟨hinj, hsurj⟩
    show Module.finrank ℝ E = m
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hSc]
  · rintro ⟨_, hmax⟩
    have hrun : p.run (Matrix.diagonal d) u = zrun p := by
      apply run_eq
      intro i hi
      have hiS : i ∉ S := fun h => (Finset.mem_compl.1 (hS h)) hi
      refine ⟨by simp [u, hiS], fun j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [d, hiS]
      · exact Matrix.diagonal_apply_ne d hij
    obtain ⟨s, hs⟩ : S.Nonempty := by
      rw [← Finset.card_pos, hSc]; omega
    have := hmax ⟨s, rfl⟩
    simp only [u, hs, if_true] at this
    rw [hrun] at this
    linarith
