import OMAReductions.R_oeis_a369899_R1

open OMA.S_oeis_a369899

private theorem valid (n : ℕ) :
    0 < (terms n).sum ∧ ∀ x ∈ terms n, 0 < x ∧ x < (terms n).sum := by
  induction n with
  | zero =>
    simp [terms]
  | succ n ih =>
    have ex : {x : ℕ | 0 < x ∧ x ∉ terms n ∧
        List.IsInfix (dstr x) (dstr (terms n).sum)}.Nonempty :=
      ⟨_,ih.1,fun h => (lt_irrefl _) (ih.2 _ h).2,⟨[],[],by simp⟩⟩
    have hn : 0 < «next» (terms n) := (Nat.sInf_mem ex).1
    rw [terms, List.sum_cons]
    refine ⟨by omega,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|hx
    · exact ⟨hn,by omega⟩
    · exact ⟨(ih.2 x hx).1,lt_of_lt_of_le (ih.2 x hx).2 (Nat.le_add_left _ _)⟩

private theorem choice (n : ℕ) :
    0 < «next» (terms n) ∧ «next» (terms n) ∉ terms n ∧
      List.IsInfix (dstr («next» (terms n))) (dstr (terms n).sum) := by
  have v := valid n
  exact Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms n ∧
    List.IsInfix (dstr x) (dstr (terms n).sum)})
    ⟨_,v.1,fun h => (lt_irrefl _) (v.2 _ h).2,⟨[],[],by simp⟩⟩

private theorem subval {x y : ℕ} (h : List.IsInfix (dstr x) (dstr y)) : x ≤ y := by
  have he : (Nat.digits 10 x).length ≤ (Nat.digits 10 y).length := by
    simpa [dstr] using h.length_le
  rcases he.eq_or_lt with he|he
  · have hh := h.eq_of_length (by simpa [dstr] using he)
    exact (Nat.digits_inj_iff.mp (List.reverse_injective hh)).le
  · exact le_trans (Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)).le
      ((Nat.lt_digits_length_iff (by decide : 1 < 10) y).mp he)

private theorem divpart (x d : ℕ) :
    List.IsInfix (dstr (x / 10^d)) (dstr x) := by
  induction d with
  | zero => simp [dstr]
  | succ d ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    apply List.IsInfix.trans _ ih
    unfold dstr
    apply List.IsInfix.reverse
    by_cases hz : x / 10^d = 0
    · simp [hz]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz]
      exact ⟨[x / 10^d % 10],[],by simp⟩

private theorem fromdigits (L : List ℕ) (h : ∀ a ∈ L, a < 10) :
    List.IsPrefix (Nat.digits 10 (Nat.ofDigits 10 L)) L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases hz : Nat.ofDigits 10 (a::L) = 0
    · simp [hz]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, Nat.ofDigits_cons,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h a (by simp)),
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (h a (by simp)), zero_add]
      obtain ⟨l,hl⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
      exact ⟨l,by simp [hl]⟩

private theorem modpart (x d : ℕ) :
    List.IsInfix (dstr (x % 10^d)) (dstr x) := by
  unfold dstr
  apply List.IsInfix.reverse
  rw [Nat.self_mod_pow_eq_ofDigits_take d x (by decide : 2 ≤ 10)]
  have sub := List.take_prefix d (Nat.digits 10 x)
  exact ((fromdigits _ (fun _ hx => Nat.digits_lt_base (by decide) (sub.subset hx))).trans sub).isInfix

open Finset

private theorem avoid_count (m d t : ℕ) (hm : m < 10^d) :
    let B : ℕ := 10^d
    let A := fun u => (range u).filter (fun x => ¬ List.IsInfix (dstr m) (dstr x))
    (A (B^t)).card ≤ (B-1)^t := by
  intro B A
  have pos : 0 < B := by unfold B; positivity
  induction t with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (card_filter_le _ _).trans (by simp)
  | succ t ih =>
    let X := (range B).erase m
    let f := fun x : ℕ => (x/B,x%B)
    have inj : Set.InjOn f (↑(A (B^(t+1)))) := by
      intro x _ y _ h
      have a : x/B = y/B := congrArg Prod.fst h
      have b : x%B = y%B := congrArg Prod.snd h
      calc
        x = x%B+B*(x/B) := (Nat.mod_add_div x B).symm
        _ = y := by rw [a,b,Nat.mod_add_div]
    have maps : Set.MapsTo f (↑(A (B^(t+1)))) (↑(A (B^t) ×ˢ X)) := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have hu := mem_range.mp h1
      rw [pow_succ] at hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        ((Nat.div_lt_iff_lt_mul pos).mpr hu), fun h => h2 (h.trans (divpart x d))⟩,
        mem_erase.mpr ⟨?_,mem_range.mpr (Nat.mod_lt x pos)⟩⟩
      intro h
      change x % B = m at h
      apply h2
      rw [← h]
      exact modpart x d
    apply le_trans (card_le_card_of_injOn f maps inj)
    rw [card_product,show X.card = B-1 by
      unfold X; rw [card_erase_of_mem (mem_range.mpr (show m < B from hm)),card_range],
      pow_succ]
    exact Nat.mul_le_mul_right _ ih

private theorem grows : StrictMono (fun i => (terms i).sum) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [terms,List.sum_cons]
  exact Nat.lt_add_of_pos_left (choice i).1

private theorem fresh {i j : ℕ} (h : i < j) : «next» (terms i) ≠ «next» (terms j) := by
  have mem : «next» (terms i) ∈ terms j := by
    change i+1 ≤ j at h
    induction j,h using Nat.le_induction with
    | base => simp [terms]
    | succ k _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih
  intro e
  exact (choice j).2.1 (e ▸ mem)

theorem OMA.solution : OMA.R_oeis_a369899_R1.H2 := by
  intro m pos missing B t n hs
  let C := B^t
  have power : C = 10^((Nat.digits 10 m).length*t) := by
    dsimp [C,B]; rw [pow_mul]
  have pc : 0 < C := by rw [power]; positivity
  have sq : (terms n).sum < C*C := by
    rwa [two_mul,pow_add] at hs
  let A := (range C).filter (fun x => ¬ List.IsInfix (dstr m) (dstr x))
  have card : A.card ≤ (B-1)^t :=
    avoid_count m _ t (Nat.lt_base_pow_length_digits (by decide))
  let v := fun i => «next» (terms i)
  let S := fun i => (terms i).sum
  let f := fun i => if v i < C then (false,v i) else (true,S i/C)
  have no (i : ℕ) (h : List.IsInfix (dstr m) (dstr (S i))) : v i < m := by
    have le : v i ≤ m := Nat.sInf_le
      (s := {x : ℕ | 0 < x ∧ x ∉ terms i ∧ List.IsInfix (dstr x) (dstr (S i))})
      ⟨pos,missing i,h⟩
    exact lt_of_le_of_ne le (fun e => missing (i+1) (by rw [terms]; exact List.mem_cons.mpr (.inl e.symm)))
  have maps : Set.MapsTo f (↑(range n)) (↑((univ : Finset Bool) ×ˢ A)) := by
    intro i hi
    have lt : S i < C*C := lt_trans (grows (mem_range.mp hi)) sq
    have small : S i / C < C := (Nat.div_lt_iff_lt_mul pc).mpr lt
    unfold f
    split_ifs with h
    · refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr h,?_⟩⟩
      intro hx
      exact (no i (hx.trans (choice i).2.2)).not_ge (subval hx)
    · refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr small,?_⟩⟩
      intro hx
      change List.IsInfix (dstr m) (dstr (S i / C)) at hx
      have sub : List.IsInfix (dstr (S i/C)) (dstr (S i)) := by
        rw [power]; exact divpart _ _
      exact h (lt_trans (no i (hx.trans sub)) (lt_of_le_of_lt (subval hx) small))
  have sep {i j : ℕ} (h : i < j) : f i ≠ f j := by
    unfold f
    split_ifs with a b b
    · exact fun he => fresh h (congrArg Prod.snd he)
    · simp
    · simp
    · have cmp : S i+C ≤ S j := by
        apply le_trans _ (grows.monotone h : S (i+1) ≤ S j)
        dsimp only [S]
        rw [terms,List.sum_cons,add_comm]
        exact Nat.add_le_add_right (le_of_not_gt a) _
      have gt : (S i+C)/C ≤ S j/C := Nat.div_le_div_right cmp
      rw [Nat.add_div_right _ pc] at gt
      exact fun he => (Nat.ne_of_lt gt) (congrArg Prod.snd he)
  have inj : Set.InjOn f (↑(range n)) := by
    intro i _ j _ e
    exact le_antisymm (le_of_not_gt fun h => sep h e.symm) (le_of_not_gt fun h => sep h e)
  have le := card_le_card_of_injOn f maps inj
  rw [card_range,card_product,card_univ,Fintype.card_bool] at le
  exact le_trans le (Nat.mul_le_mul_left _ card)
