import OMAStatements.S_mo_460921

/-!
Sample points first, then repeatedly choose a point meeting at least t
of the remaining rows. Any rows still uncovered form a packing of load
less than t. The last question asks only for the expected size of such
packings after random deletions. The row family is indexed so repetitions
are allowed. This strengthens the graph problem to uniform hypergraphs.
-/

namespace OMA.R_mo_460921_R2
open SimpleGraph Finset OMA.S_mo_460921

private theorem prob (k : ℕ) (large : (10:ℝ)^10 + 3 ≤ Real.log (k:ℝ))
    (hk : 1 ≤ k) :
    let p := (Real.log (k:ℝ) - (10:ℝ)^10 - 3) / (k+1)
    0 ≤ p ∧ p ≤ 1 ∧ (1-p)^(k+1) ≤ 2*Real.exp ((10:ℝ)^10 + 3) / (k+1) := by
  intro p
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < k := by linarith
  have up : p ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (k:ℝ)+1)).mpr
    linarith [Real.log_le_sub_one_of_pos pos]
  refine ⟨div_nonneg (by linarith) (by positivity),up,?_⟩
  calc
    _ ≤ Real.exp (-p)^(k+1) := by
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp ((10:ℝ)^10 + 3 - Real.log (k:ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      unfold p
      field_simp
      ring
    _ = Real.exp ((10:ℝ)^10 + 3) / k := by rw [Real.exp_sub,Real.exp_log pos]
    _ ≤ _ := by
      rw [div_le_div_iff₀ pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left one (Real.exp_pos ((10:ℝ)^10 + 3)).le]

private theorem rows {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : G.minDegree = k) :
    ∃ B : Fin n → Finset (Fin n), (∀ i, (B i).card = k+1) ∧
      ∀ i, ∀ v ∈ B i, v = i ∨ G.Adj v i := by
  have enough (i : Fin n) : k+1 ≤ (insert i (G.neighborFinset i)).card := by
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,← deg]
    exact Nat.succ_le_succ (G.minDegree_le_degree i)
  choose B sub sz using fun i => exists_subset_card_eq (enough i)
  refine ⟨B,sz,fun i v hv => ?_⟩
  rcases mem_insert.mp (sub i hv) with e|e
  · exact Or.inl e
  exact Or.inr ((G.mem_neighborFinset i v).mp e).symm

/-- Greedy deletion until a family of bounded load remains. -/
def H1 : Prop := ∀ (n t : ℕ), 0 < t → ∀ (B : Fin n → Finset (Fin n)) (U : Finset (Fin n)),
    ∃ Z A : Finset (Fin n), A ⊆ U ∧
      (∀ v, (A.filter fun i => v ∈ B i).card < t) ∧
      t * Z.card ≤ U.card ∧ ∀ i ∈ U, i ∈ A ∨ ∃ v ∈ Z, v ∈ B i

/-- Independent sampling as weights on finite subsets. -/
def H2 : Prop := ∀ n : ℕ, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∃ w : Finset (Fin n) → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∑ S, w S * S.card) = p * n ∧
      ∀ D : Finset (Fin n),
        (∑ S, w S * (if Disjoint S D then (1:ℝ) else 0)) = (1-p)^D.card

/-- A random deletion problem. After deleting all rows meeting the sample,
a surviving subfamily may be chosen adaptively but each point has a load cap. -/
def H3 : Prop := ∃ t K : ℕ, Real.exp ((10:ℝ)^10 + 3) ≤ t ∧
    ∀ k ≥ K, ∀ n : ℕ, ∀ B : Fin n → Finset (Fin n), (∀ i, (B i).card = k+1) →
    let p := (Real.log (k:ℝ) - (10:ℝ)^10 - 3) / (k+1)
    ∀ w : Finset (Fin n) → ℝ, (∀ S, 0 ≤ w S) → (∑ S, w S) = 1 →
      (∀ D : Finset (Fin n),
        (∑ S, w S * (if Disjoint S D then (1:ℝ) else 0)) = (1-p)^D.card) →
      ∀ A : Finset (Fin n) → Finset (Fin n),
        (∀ S, ∀ i ∈ A S, Disjoint S (B i)) →
        (∀ S v, ((A S).filter fun i => v ∈ B i).card < t) →
        (∑ S, w S * (A S).card) ≤ (n:ℝ)/(k+1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_460921.main := by
  classical
  rintro greedy law ⟨t,K,ht,pack⟩
  have tp : (0:ℝ) < t := (Real.exp_pos _).trans_le ht
  have tn : 0 < t := by exact_mod_cast tp
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop ((10:ℝ)^10 + 3)))
  refine ⟨max (max K L) 1,fun k hk => ⟨0,fun n G _ deg => ?_⟩⟩
  let p := (Real.log (k:ℝ) - (10:ℝ)^10 - 3) / (k+1)
  obtain ⟨p0,p1,pm⟩ := prob k (hL k (by omega)) (by omega)
  obtain ⟨w,nonneg,total,avg,avoid⟩ := law n p p0 p1
  obtain ⟨B,sz,edge⟩ := rows G deg
  let U (S : Finset (Fin n)) := univ.filter (fun i => Disjoint S (B i))
  choose Z A contained load cost hit using fun S => greedy n t tn B (U S)
  have rest : (∑ S, w S * (A S).card) ≤ (n:ℝ)/(k+1) :=
    pack k (by omega) n B sz w nonneg total avoid A
      (fun S _ h => (mem_filter.mp (contained S h)).2) load
  have unhit : (∑ S, w S * (U S).card) = (n:ℝ) * (1-p)^(k+1) := by
    calc
      _ = ∑ S, ∑ i, w S * (if Disjoint S (B i) then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro S _
        rw [← mul_sum,sum_boole]
      _ = _ := by
        rw [sum_comm]
        simp only [avoid,sz,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have cleanup : (∑ S, w S * (Z S).card) ≤ 2*(n:ℝ)/(k+1) := by
    apply le_of_mul_le_mul_left _ tp
    rw [mul_sum]
    calc
      _ ≤ ∑ S, w S * (U S).card := by
        apply sum_le_sum
        intro S _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast cost S) (nonneg S)
      _ = _ := unhit
      _ ≤ (n:ℝ) * (2*(t:ℝ)/(k+1)) := by
        refine mul_le_mul_of_nonneg_left (pm.trans ?_) (by positivity)
        gcongr
      _ = _ := by ring
  let goal := (Real.log (k:ℝ) - (10:ℝ)^10) * n / (k+1)
  have mean : (∑ S, w S * ((S.card:ℝ) + (Z S).card + (A S).card)) ≤ goal := by
    simp only [mul_add,sum_add_distrib,avg]
    apply (add_le_add (add_le_add le_rfl cleanup) rest).trans
    unfold p goal
    exact le_of_eq (by ring)
  have someS : ∃ S : Finset (Fin n), (S.card:ℝ) + (Z S).card + (A S).card ≤ goal := by
    by_contra! h
    have someT : ∃ T, 0 < w T := by
      by_contra! hzero
      have z : ∑ S, w S ≤ 0 := sum_nonpos fun S _ => hzero S
      linarith
    obtain ⟨T,ht⟩ := someT
    apply mean.not_gt
    conv_lhs => rw [← one_mul goal,← total,sum_mul]
    exact sum_lt_sum (fun S _ => mul_le_mul_of_nonneg_left (h S).le (nonneg S))
      ⟨T,mem_univ _,mul_lt_mul_of_pos_left (h T) ht⟩
  obtain ⟨S,hS⟩ := someS
  refine ⟨S ∪ Z S ∪ A S,?_,?_⟩
  · intro i
    by_cases inside : i ∈ A S
    · exact Or.inl (mem_union_right _ inside)
    have meet : ∃ v ∈ S ∪ Z S, v ∈ B i := by
      by_cases dis : Disjoint S (B i)
      · obtain ⟨v,hv,hi⟩ := (hit S i (mem_filter.mpr ⟨mem_univ _,dis⟩)).resolve_left inside
        exact ⟨v,mem_union_right _ hv,hi⟩
      obtain ⟨v,hv,hi⟩ := not_disjoint_iff.mp dis
      exact ⟨v,mem_union_left _ hv,hi⟩
    obtain ⟨v,hv,hi⟩ := meet
    rcases edge i v hi with eq|e
    · exact Or.inl (eq ▸ mem_union_left _ hv)
    exact Or.inr ⟨v,mem_union_left _ hv,e⟩
  · rw [add_zero]
    apply le_trans _ hS
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end OMA.R_mo_460921_R2
