import OMAStatements.S_mo_53847
import Mathlib

namespace OMA.P53847
open OMA.S_mo_53847

theorem part1 (T : Type*) [MetricSpace T] [TopologicalSpace.SeparableSpace T] (r : T) (V : Set T) :
    ¬ ActsFaithfully (S := Set (ℕ → ℝ)) r V := by
  rintro ⟨F, hF, -, -⟩
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  haveI : Countable D := hDc.to_subtype
  obtain ⟨y0, hy0, -⟩ := hDd.exists_dist_lt r one_pos
  haveI : Nonempty D := ⟨⟨y0, hy0⟩⟩
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat D
  obtain ⟨dec, hdec⟩ := exists_surjective_nat D
  have hseq : ∀ (x : T) (n : ℕ), ∃ d : D, dist x d < 1 / ((n:ℝ) + 1) := fun x n => by
    obtain ⟨y, hy, h⟩ := hDd.exists_dist_lt x (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1))
    exact ⟨⟨y, hy⟩, h⟩
  choose sq hsq using hseq
  have sq_inj : Function.Injective sq := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / dist x y)
    have h1 := hsq x n
    have h2 := hsq y n
    rw [hxy] at h1
    have h3 := dist_triangle_right x y (sq y n : T)
    have h5 : 2 / dist x y < (n:ℝ) + 1 := by linarith
    have h4 : 2 / ((n:ℝ) + 1) < dist x y := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hpos] at h5; linarith
    have h6 : dist x y < 2 / ((n:ℝ)+1) := by
      calc dist x y ≤ dist x (sq y n) + dist y (sq y n) := h3
        _ < 1/((n:ℝ)+1) + 1/((n:ℝ)+1) := add_lt_add h1 h2
        _ = 2 / ((n:ℝ)+1) := by ring
    linarith
  let code : C(T, T) → ℕ → ℝ := fun f m => (enc (sq (f (dec m.unpair.1)) m.unpair.2) : ℝ)
  have code_inj : Function.Injective code := by
    intro f g hfg
    have hD : Set.EqOn f g D := by
      intro x hx
      obtain ⟨k, hk⟩ := hdec ⟨x, hx⟩
      apply sq_inj
      funext n
      have h7 := congrFun hfg (Nat.pair k n)
      simp only [code, Nat.unpair_pair, hk] at h7
      exact henc (by exact_mod_cast h7)
    have h8 := Continuous.ext_on hDd f.continuous g.continuous hD
    exact ContinuousMap.ext fun x => congrFun h8 x
  exact Function.cantor_injective (code ∘ F) (code_inj.comp hF)

noncomputable def Lmap {A : Type*} [Fintype A] [DecidableEq A] [Mul A] (s : A) (v : A → ℝ) :
    A → ℝ :=
  fun b => ∑ a, (if s * a = b then (1:ℝ) else 0) * v a

theorem Lmap_single {A : Type*} [Fintype A] [DecidableEq A] [Mul A] (s a : A) (t : ℝ) :
    Lmap s (Pi.single a t) = Pi.single (s * a) t := by
  funext b
  simp only [Lmap]
  rw [Finset.sum_eq_single a]
  · rcases eq_or_ne b (s * a) with h | h
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem Lmap_zero {A : Type*} [Fintype A] [DecidableEq A] [Mul A] (s : A) :
    Lmap s 0 = 0 := by
  funext b; simp [Lmap]

theorem Lmap_cont {A : Type*} [Fintype A] [DecidableEq A] [Mul A] (s : A) :
    Continuous (Lmap s) :=
  continuous_pi fun b => continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_apply a)

theorem part2 (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)] :
    ∃ r : UnitStar (WithOne S), r.val = 0 ∧
      ActsFaithfully (S := S) r {v | StarVertex v.val} := by
  have mem : ∀ (s : WithOne S) (v : UnitStar (WithOne S)), Lmap s v.val ∈ UnitStar (WithOne S) := by
    rintro s ⟨v, a, t, ht, rfl⟩
    exact ⟨s * a, t, ht, Lmap_single s a t⟩
  let F : S → C(UnitStar (WithOne S), UnitStar (WithOne S)) := fun s =>
    ⟨fun v => ⟨Lmap (s : WithOne S) v.val, mem s v⟩,
      ((Lmap_cont (s : WithOne S)).comp continuous_subtype_val).subtype_mk _⟩
  have hF : ∀ s v, (F s v).val = Lmap (s : WithOne S) v.val := fun _ _ => rfl
  refine ⟨⟨0, 1, 0, ⟨le_rfl, zero_le_one⟩, (Pi.single_zero _).symm⟩, rfl, F, ?_, ?_, ?_⟩
  · intro s t hst
    let p : UnitStar (WithOne S) := ⟨Pi.single 1 1, 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h1 : (F s p).val = (F t p).val := by rw [hst]
    rw [hF, hF] at h1
    simp only [p, Lmap_single, mul_one] at h1
    have h2 := congrFun h1 (s : WithOne S)
    rw [Pi.single_eq_same] at h2
    rcases eq_or_ne (s : WithOne S) (t : WithOne S) with h | h
    · exact WithOne.coe_injective h
    · rw [Pi.single_eq_of_ne h] at h2; exact absurd h2 one_ne_zero
  · intro s t
    refine ContinuousMap.ext fun v => Subtype.ext ?_
    obtain ⟨a, τ, -, hv⟩ := v.2
    show Lmap ((s * t : S) : WithOne S) v.val = Lmap (s : WithOne S) (Lmap (t : WithOne S) v.val)
    rw [hv, Lmap_single, Lmap_single, Lmap_single, WithOne.coe_mul, mul_assoc]
  · intro s
    refine ⟨Subtype.ext ?_, ?_⟩
    · rw [hF]; exact Lmap_zero _
    · rintro v (h | ⟨a, h⟩)
      · left; show Lmap (s : WithOne S) v.val = 0; rw [h]; exact Lmap_zero _
      · right; exact ⟨s * a, by show Lmap (s : WithOne S) v.val = _; rw [h, Lmap_single]⟩

end OMA.P53847

theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ r V
    exact OMA.P53847.part1 T r V
  · intro S _ _ _
    exact OMA.P53847.part2 S
