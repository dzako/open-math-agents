import OMAStatements.S_mo_496436
import Mathlib

namespace OMA.Aux496436

open Filter Topology

def xs : ℕ → Bool
  | 0 => true
  | n + 1 => if n % 2 = 0 then !(xs (n / 2)) else true
termination_by n => n
decreasing_by omega

lemma xs_even (k : ℕ) : xs (2 * k) = true := by
  cases k with
  | zero => rw [Nat.mul_zero, xs]
  | succ j =>
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    rw [e, xs, if_neg (by omega)]

lemma xs_odd (k : ℕ) : xs (2 * k + 1) = !xs k := by
  rw [xs, if_pos (by omega), Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]

lemma xs_per : ∀ m n s : ℕ, n + 1 < 2 ^ m → xs (n + s * 2 ^ m) = xs n := by
  intro m
  induction m with
  | zero =>
    intro n s h
    rw [pow_zero] at h
    omega
  | succ m ih =>
    intro n s h
    rw [pow_succ] at h
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have e : 2 * k + s * 2 ^ (m + 1) = 2 * (k + s * 2 ^ m) := by rw [pow_succ]; ring
      rw [e, xs_even, xs_even]
    · have e : 2 * k + 1 + s * 2 ^ (m + 1) = 2 * (k + s * 2 ^ m) + 1 := by rw [pow_succ]; ring
      rw [e, xs_odd, xs_odd, ih k s (by omega)]

lemma xs_div : ∀ m n : ℕ, (∀ j < 2 ^ (m + 2), xs (n + j) = xs j) → 2 ^ m ∣ n := by
  intro m
  induction m with
  | zero =>
    intro n _
    simp
  | succ m ih =>
    intro n h
    have hp : 2 ^ (m + 1 + 2) = 2 ^ m * 8 := by ring
    have hp2 : 2 ^ (m + 2) = 2 ^ m * 4 := by ring
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have x0 : xs 0 = true := xs_even 0
    have x2 : xs 2 = true := xs_even 1
    have hev : n % 2 = 0 := by
      by_contra hodd
      obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      have a0 := h 0 (by omega)
      have a2 := h 2 (by omega)
      have e : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
      rw [Nat.add_zero, xs_odd, x0] at a0
      rw [e, xs_odd, x2] at a2
      rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
      · rw [xs_even] at a0
        simp at a0
      · have e2 : 2 * l + 1 + 1 = 2 * (l + 1) := by ring
        rw [e2, xs_even] at a2
        simp at a2
    obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have hn' : 2 ^ m ∣ n' := ih n' (fun j hj => by
      have a := h (2 * j + 1) (by omega)
      have e : 2 * n' + (2 * j + 1) = 2 * (n' + j) + 1 := by ring
      rw [e, xs_odd, xs_odd] at a
      simpa using a)
    obtain ⟨c, rfl⟩ := hn'
    exact ⟨c, by ring⟩

lemma xs_aper : ∀ n : ℕ, 0 < n → ∃ L, ∀ i, ¬ (∀ j < L, xs (i + j + n) = xs (i + j)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨n', rfl | rfl⟩
    · obtain ⟨L', hL'⟩ := ih n' (by omega) (by omega)
      refine ⟨2 * L' + 2, fun i hper => hL' (i / 2) (fun j' hj' => ?_)⟩
      have a := hper (2 * (i / 2) + 1 + 2 * j' - i) (by omega)
      have e1 : i + (2 * (i / 2) + 1 + 2 * j' - i) + 2 * n' = 2 * (i / 2 + j' + n') + 1 := by omega
      have e2 : i + (2 * (i / 2) + 1 + 2 * j' - i) = 2 * (i / 2 + j') + 1 := by omega
      rw [e1, e2, xs_odd, xs_odd] at a
      simpa using a
    · refine ⟨4, fun i hper => ?_⟩
      have a0 := hper (i % 2) (by omega)
      have a2 := hper (i % 2 + 2) (by omega)
      obtain ⟨q, hq⟩ : ∃ q, i + i % 2 = 2 * q := ⟨(i + i % 2) / 2, by omega⟩
      have e0 : i + i % 2 + (2 * n' + 1) = 2 * (q + n') + 1 := by omega
      have e2 : i + (i % 2 + 2) + (2 * n' + 1) = 2 * (q + n' + 1) + 1 := by omega
      have e2' : i + (i % 2 + 2) = 2 * (q + 1) := by omega
      rw [e0, hq, xs_odd, xs_even] at a0
      rw [e2, e2', xs_odd, xs_even] at a2
      rcases Nat.even_or_odd' (q + n') with ⟨l, hl | hl⟩
      · rw [hl, xs_even] at a0
        simp at a0
      · have e3 : q + n' + 1 = 2 * (l + 1) := by omega
        rw [e3, xs_even] at a2
        simp at a2

def K : Set (ℕ → Bool) := {u | ∀ J : ℕ, ∃ i : ℕ, ∀ j < J, u j = xs (i + j)}

lemma K_closed : IsClosed K := by
  refine isClosed_of_closure_subset fun u hu => ?_
  intro J
  rw [mem_closure_iff_nhds] at hu
  obtain ⟨v, hv, hvK⟩ := hu (Set.pi (Finset.range J : Set ℕ) fun j => {u j})
    (IsOpen.mem_nhds (isOpen_set_pi (Finset.finite_toSet _) fun j _ => isOpen_discrete _)
      (fun j _ => rfl))
  obtain ⟨i, hi⟩ := hvK J
  refine ⟨i, fun j hj => ?_⟩
  rw [← hi j hj]
  exact (hv j (by simpa using hj)).symm

noncomputable instance instMS : MetricSpace (ℕ → Bool) := PiNat.metricSpace

abbrev X0 : Type := {u : ℕ → Bool // u ∈ K}

instance instCS : CompactSpace X0 := isCompact_iff_compactSpace.mp K_closed.isCompact

def sh (u : X0) : X0 := ⟨fun n => u.val (n + 1), fun J => by
  obtain ⟨i, hi⟩ := u.2 (J + 1)
  exact ⟨i + 1, fun j hj => by
    show u.val (j + 1) = xs (i + 1 + j)
    rw [hi (j + 1) (by omega), show i + (j + 1) = i + 1 + j by omega]⟩⟩

lemma sh_iter (n : ℕ) (u : X0) (j : ℕ) : (sh^[n] u).val j = u.val (n + j) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    show u.val (n + j + 1) = u.val (n + 1 + j)
    rw [show n + j + 1 = n + 1 + j by omega]

lemma sh_cont : Continuous sh := by
  have h : Continuous (fun u : X0 => (fun n => u.val (n + 1) : ℕ → Bool)) :=
    continuous_pi fun n => (continuous_apply (n + 1)).comp continuous_subtype_val
  exact h.subtype_mk _

lemma tendsto_iff (f : ℕ → X0) (a : X0) :
    Tendsto f atTop (𝓝 a) ↔ ∀ j, ∀ᶠ k in atTop, (f k).val j = a.val j := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  refine forall_congr' fun j => ?_
  rw [nhds_discrete, tendsto_pure]

lemma sh_dense (u : X0) : Dense (Set.range fun n : ℕ => sh^[n] u) := by
  intro z
  have key : ∀ J : ℕ, ∃ t : ℕ, ∀ j < J, u.val (t + j) = z.val j := by
    intro J
    obtain ⟨i, hi⟩ := z.2 J
    have hm : i + J < 2 ^ (i + J) := Nat.lt_two_pow_self
    obtain ⟨i', hi'⟩ := u.2 (2 ^ (i + J) + i + J)
    have hmod : i' % 2 ^ (i + J) < 2 ^ (i + J) := Nat.mod_lt _ (by positivity)
    refine ⟨i + 2 ^ (i + J) - i' % 2 ^ (i + J), fun j hj => ?_⟩
    rw [hi' _ (by omega), hi j hj]
    have hdm := Nat.div_add_mod i' (2 ^ (i + J))
    have h1 : (i' / 2 ^ (i + J) + 1) * 2 ^ (i + J) = 2 ^ (i + J) * (i' / 2 ^ (i + J)) + 2 ^ (i + J) := by
      ring
    have e : i' + (i + 2 ^ (i + J) - i' % 2 ^ (i + J) + j) =
        (i + j) + (i' / 2 ^ (i + J) + 1) * 2 ^ (i + J) := by
      rw [h1]
      omega
    rw [e]
    exact xs_per _ _ _ (by omega)
  choose t ht using key
  refine mem_closure_of_tendsto (f := fun J => sh^[t J] u) (b := atTop) ?_
    (Eventually.of_forall fun J => ⟨t J, rfl⟩)
  rw [tendsto_iff]
  intro j
  filter_upwards [eventually_gt_atTop j] with J hJ
  rw [sh_iter]
  exact ht J j hJ

lemma sh_noper (u : X0) (n : ℕ) (hn : 0 < n) : sh^[n] u ≠ u := by
  intro h
  obtain ⟨L, hL⟩ := xs_aper n hn
  obtain ⟨i, hi⟩ := u.2 (L + n)
  apply hL i
  intro j hj
  have h1 : u.val (n + j) = u.val j := by rw [← sh_iter, h]
  have a := hi (j + n) (by omega)
  have b := hi j (by omega)
  rw [Nat.add_assoc, ← a, ← b, Nat.add_comm j n]
  exact h1

lemma sh_exp : OMA.S_mo_496436.expansive sh := by
  left
  refine ⟨1 / 2, by norm_num, fun u v huv => ?_⟩
  have hex : ∃ n, u.val n ≠ v.val n := by
    by_contra hcon
    exact huv (Subtype.ext (funext fun n => by_contra fun hne => hcon ⟨n, hne⟩))
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, ?_⟩
  by_contra hle
  have hlt : dist (sh^[n] u).val (sh^[n] v).val < (1 / 2 : ℝ) ^ 0 := by
    rw [pow_zero]
    have := not_lt.1 hle
    have e : dist (sh^[n] u) (sh^[n] v) = dist (sh^[n] u).val (sh^[n] v).val := rfl
    rw [e] at this
    linarith
  have h0 := PiNat.apply_eq_of_dist_lt hlt (le_refl 0)
  rw [sh_iter, sh_iter] at h0
  exact hn (by simpa using h0)

def x0 : X0 := ⟨xs, fun _ => ⟨0, fun j _ => by rw [Nat.zero_add]⟩⟩

lemma rec_x0 (n : ℕ → ℕ) (h1 : Tendsto (fun k => sh^[n k] x0) atTop (𝓝 x0)) :
    Tendsto (fun k => sh^[2 * n k] x0) atTop (𝓝 x0) := by
  rw [tendsto_iff] at h1 ⊢
  intro j
  have hall : ∀ᶠ k in atTop, ∀ j' ∈ Finset.range (2 ^ (j + 1 + 2)),
      (sh^[n k] x0).val j' = x0.val j' :=
    (Filter.eventually_all_finset _).2 fun j' _ => h1 j'
  filter_upwards [hall] with k hk
  have hdiv : 2 ^ (j + 1) ∣ n k := xs_div (j + 1) (n k) (fun j' hj' => by
    have h3 := hk j' (Finset.mem_range.2 hj')
    rwa [sh_iter] at h3)
  obtain ⟨c, hc⟩ := hdiv
  rw [sh_iter]
  show xs (2 * n k + j) = xs j
  have e : 2 * n k + j = j + (2 * c) * 2 ^ (j + 1) := by rw [hc]; ring
  rw [e]
  exact xs_per _ _ _ Nat.lt_two_pow_self

end OMA.Aux496436

open OMA.Aux496436 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := by
  intro h
  obtain ⟨y, hy, n, _, h1, h2⟩ := h X0 sh sh_cont sh_dense sh_noper sh_exp x0
  exact hy (tendsto_nhds_unique h2 (rec_x0 n h1))
