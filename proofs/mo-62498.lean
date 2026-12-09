import OMAStatements.S_mo_62498
import Mathlib

namespace OMA.S_mo_62498

open Polynomial
open scoped BigOperators

private lemma samples_length :
    ∀ (xs : List BinaryPoly) (w : ℕ) (a : BinaryPoly),
      (samples xs w a).length = xs.length.choose w
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: xs, 0, a => by
    simp only [samples, List.length_cons, Nat.choose_zero_right]
    rw [samples_length xs 0 a, Nat.choose_zero_right]
  | x :: xs, k + 1, a => by
    simp only [samples, List.length_append, List.length_cons]
    rw [samples_length xs (k + 1) a, samples_length xs k (a + x), Nat.choose_succ_succ, add_comm]

private lemma monic_of_ne_zero_zmod2 {p : BinaryPoly} (hp : p ≠ 0) : p.Monic := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  change p.leadingCoeff = 1
  generalize p.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

private lemma isCoprime_modByMonic_iff {M a : BinaryPoly} :
    IsCoprime M (a %ₘ M) ↔ IsCoprime M a := by
  have hdiv : a %ₘ M + M * (a /ₘ M) = a := Polynomial.modByMonic_add_div a M
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u - v * (a /ₘ M), v, ?_⟩
    calc (u - v * (a /ₘ M)) * M + v * a
        = (u - v * (a /ₘ M)) * M + v * (a %ₘ M + M * (a /ₘ M)) := by rw [hdiv]
      _ = u * M + v * (a %ₘ M) := by ring
      _ = 1 := huv
  · rintro ⟨u, v, huv⟩
    refine ⟨u + v * (a /ₘ M), v, ?_⟩
    calc (u + v * (a /ₘ M)) * M + v * (a %ₘ M)
        = u * M + v * (a %ₘ M + M * (a /ₘ M)) := by ring
      _ = u * M + v * a := by rw [hdiv]
      _ = 1 := huv

private lemma add_modByMonic_modByMonic {M a x : BinaryPoly} (hM : M.Monic) :
    (a %ₘ M + x) %ₘ M = (a + x) %ₘ M := by
  have hmod_idem : (a %ₘ M) %ₘ M = a %ₘ M := by
    by_cases hM1 : M = 1
    · subst hM1; simp
    · exact (Polynomial.modByMonic_eq_self_iff hM).mpr (Polynomial.degree_modByMonic_lt a hM)
  rw [Polynomial.add_modByMonic, Polynomial.add_modByMonic, hmod_idem]

private lemma exists_dvd_iff_not_isCoprime {F : Finset BinaryPoly}
    (hF : ∀ p ∈ F, Irreducible p) (p : BinaryPoly) :
    (∃ q ∈ F, q ∣ p) ↔ ¬ IsCoprime (∏ q ∈ F, q) p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M : BinaryPoly := ∏ q ∈ F, q
  have hM_ne0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hF q hq).ne_zero
  constructor
  · rintro ⟨q, hqF, hqp⟩ hcop
    have hqM : q ∣ M := Finset.dvd_prod_of_mem _ hqF
    have hq1 : q ∣ 1 := by
      rcases hcop with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hqM u) (dvd_mul_of_dvd_right hqp v)
    exact (hF q hqF).not_isUnit (isUnit_of_dvd_one hq1)
  · intro hncop
    set g := EuclideanDomain.gcd M p
    have hgM : g ∣ M := EuclideanDomain.gcd_dvd_left M p
    have hgp : g ∣ p := EuclideanDomain.gcd_dvd_right M p
    have hg0 : g ≠ 0 := fun h => hM_ne0 (zero_dvd_iff.mp (h ▸ hgM))
    have hg_nu : ¬ IsUnit g := by
      intro hgu
      apply hncop
      rcases hgu.exists_right_inv with ⟨c, hc⟩
      refine ⟨c * EuclideanDomain.gcdA M p, c * EuclideanDomain.gcdB M p, ?_⟩
      have hbez : g = M * EuclideanDomain.gcdA M p + p * EuclideanDomain.gcdB M p :=
        EuclideanDomain.gcd_eq_gcd_ab M p
      calc c * EuclideanDomain.gcdA M p * M + c * EuclideanDomain.gcdB M p * p
          = (M * EuclideanDomain.gcdA M p + p * EuclideanDomain.gcdB M p) * c := by ring
        _ = g * c := by rw [← hbez]
        _ = 1 := hc
    obtain ⟨r, hrirr, hrg⟩ := WfDvdMonoid.exists_irreducible_factor hg_nu hg0
    have hrM : r ∣ M := dvd_trans hrg hgM
    have hrp : r ∣ p := dvd_trans hrg hgp
    have hrprime : Prime r := hrirr.prime
    obtain ⟨q, hqF, hrq⟩ := (hrprime.dvd_finsetProd_iff id).mp hrM
    have hqr : q ∣ r := by
      rcases hrq with ⟨u, hu⟩
      rcases (hF q hqF).isUnit_or_isUnit hu with hru | huu
      · exact absurd hru hrirr.not_isUnit
      · rcases huu.exists_right_inv with ⟨v, hv⟩
        dsimp only [id] at hu
        exact ⟨v, by rw [hu, mul_assoc, hv, mul_one]⟩
    exact ⟨q, hqF, dvd_trans hqr hrp⟩

open Classical in
private lemma filter_not_isCoprime_eq_countHits {M : BinaryPoly} (hM : M.Monic) :
    ∀ (xs : List BinaryPoly) (w : ℕ) (a : BinaryPoly),
      ((samples xs w a).filter (fun p => decide (¬ IsCoprime M p))).length =
        countHits M xs w (a %ₘ M)
  | [], 0, a => by
    simp only [samples, countHits, true_and]
    rw [isCoprime_modByMonic_iff]
    by_cases h : IsCoprime M a <;> simp [h]
  | [], _ + 1, _ => by
    simp [samples, countHits]
  | _ :: xs, 0, a => by
    simp only [samples, countHits]
    exact filter_not_isCoprime_eq_countHits hM xs 0 a
  | x :: xs, k + 1, a => by
    simp only [samples, List.filter_append, List.length_append, countHits]
    rw [filter_not_isCoprime_eq_countHits hM xs (k + 1) a,
      add_modByMonic_modByMonic hM,
      filter_not_isCoprime_eq_countHits hM xs k (a + x)]

open Classical in
private lemma main_proof :
    ∀ (lo hi d w : ℕ) (F : Finset BinaryPoly),
      (∀ p, p ∈ F ↔ Irreducible p ∧ lo ≤ p.natDegree ∧ p.natDegree ≤ hi) →
      let M := ∏ p ∈ F, p
      let powers : List BinaryPoly := (List.range d).map (fun i => X^i)
      let choices := samples powers w (X^d)
      choices.length = d.choose w ∧
      ((choices.filter (fun p => decide (∃ q ∈ F, q ∣ p))).length : ℚ) / (d.choose w : ℚ) =
        (countHits M powers w ((X^d) %ₘ M) : ℚ) / (d.choose w : ℚ) := by
  intro lo hi d w F hF
  have hFirred : ∀ p ∈ F, Irreducible p := fun p hp => ((hF p).mp hp).1
  set M : BinaryPoly := ∏ p ∈ F, p
  have hM_ne0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hFirred q hq).ne_zero
  have hM_monic : M.Monic := monic_of_ne_zero_zmod2 hM_ne0
  set powers : List BinaryPoly := (List.range d).map (fun i => X ^ i)
  have hplen : powers.length = d := by simp [powers]
  refine ⟨?_, ?_⟩
  · rw [samples_length, hplen]
  · congr 1
    have hpred : (fun p : BinaryPoly => decide (∃ q ∈ F, q ∣ p)) =
        (fun p : BinaryPoly => decide (¬ IsCoprime M p)) := by
      funext p
      exact decide_eq_decide.mpr (exists_dvd_iff_not_isCoprime hFirred p)
    rw [hpred, filter_not_isCoprime_eq_countHits hM_monic]

end OMA.S_mo_62498

theorem OMA.solution : type_of% @OMA.S_mo_62498.main :=
  OMA.S_mo_62498.main_proof
