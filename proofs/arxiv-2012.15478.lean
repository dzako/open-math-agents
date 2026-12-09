import OMAStatements.S_arxiv_2012_15478

open OMA.S_arxiv_2012_15478

private lemma ex_exInv {Q : Type} [Rack Q] (x y : Q) : ex (exInv x y) y = x :=
  Rack.right_inv y x

private lemma exInv_ex {Q : Type} [Rack Q] (x y : Q) : exInv (ex x y) y = x :=
  Rack.left_inv y x

private lemma ex_distrib {Q : Type} [Rack Q] (x y z : Q) :
    ex (ex x y) z = ex (ex x z) (ex y z) :=
  Shelf.self_distrib

private lemma exIter_succ {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = ex (ex (exIter u v t x) u) v :=
  Function.iterate_succ_apply' _ t x

private lemma exIter_succ' {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x : Q) :
    exIter u v (t + 1) x = exIter u v t (ex (ex x u) v) :=
  Function.iterate_succ_apply _ t x

private lemma exIter_cancel {Q : Type} [Rack Q] (u v : Q)
    (hu : ∀ x : Q, ex (ex x u) u = x) (hv : ∀ x : Q, ex (ex x v) v = x) :
    ∀ (t : ℕ) (x : Q), exIter u v t (exIter v u t x) = x
  | 0, _ => rfl
  | t + 1, x => by
      rw [exIter_succ', exIter_succ, hu, hv, exIter_cancel u v hu hv t x]

private lemma exIter_distrib {Q : Type} [Rack Q] (u v : Q) :
    ∀ (t : ℕ) (x y : Q), exIter u v t (ex x y) = ex (exIter u v t x) (exIter u v t y)
  | 0, _, _ => rfl
  | t + 1, x, y => by
      rw [exIter_succ, exIter_succ, exIter_succ, exIter_distrib u v t x y]
      rw [ex_distrib _ _ u, ex_distrib _ _ v]

private lemma exIter_fix {Q : Type} [Rack Q] (u v c : Q)
    (hc : ex (ex c u) v = c) : ∀ t : ℕ, exIter u v t c = c
  | 0 => rfl
  | t + 1 => by
      rw [exIter_succ, exIter_fix u v c hc t, hc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha2 hb2 hR1 hR2 hR3
  have hc_ba : ex (ex c b) a = c := by
    have hcb : ex c b = ex c a := by
      calc
        ex c b = ex (ex (ex c a) b) b := by rw [hR1]
        _ = ex c a := hb2 _
    rw [hcb, ha2]
  have hc_iter_ab : ∀ k : ℕ, exIter a b k c = c := exIter_fix a b c hR1
  have hc_iter_ba : ∀ k : ℕ, exIter b a k c = c := exIter_fix b a c hc_ba
  have hP1 : exIter b a t (exInv a c) = b := by
    have h1 : exIter a b t b = exInv a c := by
      calc
        exIter a b t b = exInv (ex (exIter a b t b) c) c := (exInv_ex _ _).symm
        _ = exInv a c := by rw [hR3]
    rw [← h1, exIter_cancel b a hb2 ha2 t b]
  have hcomm_inv : exIter b a t (exInv a c) = exInv (exIter b a t a) c := by
    have h1 : ex (exIter b a t (exInv a c)) c = exIter b a t a := by
      calc
        ex (exIter b a t (exInv a c)) c
            = ex (exIter b a t (exInv a c)) (exIter b a t c) := by rw [hc_iter_ba]
        _ = exIter b a t (ex (exInv a c) c) := (exIter_distrib b a t (exInv a c) c).symm
        _ = exIter b a t a := by rw [ex_exInv]
    rw [← h1, exInv_ex]
  have hP2 : exInv (exIter b a t a) c = b := by
    rw [← hcomm_inv, hP1]
  have hbc : ex b c = exIter b a t a := by
    calc
      ex b c = ex (exInv (exIter b a t a) c) c := by rw [hP2]
      _ = exIter b a t a := ex_exInv _ _
  have hP4 : ex (ex (ex b c) b) c = b := by
    simpa [hbc] using hR2
  have hP3 : ex (ex (ex a c) a) c = a := by
    set x : Q := exIter b a t a
    have hb_eq : b = ex (ex x c) x := by
      calc
        b = ex (ex x b) c := hR2.symm
        _ = ex (ex x c) (ex b c) := ex_distrib x b c
        _ = ex (ex x c) x := by rw [hbc]
    have hab_b : exIter a b t b = ex (ex a c) a := by
      calc
        exIter a b t b = exIter a b t (ex (ex x c) x) := by rw [← hb_eq]
        _ = ex (exIter a b t (ex x c)) (exIter a b t x) := exIter_distrib a b t (ex x c) x
        _ = ex (ex (exIter a b t x) (exIter a b t c)) (exIter a b t x) := by
            rw [exIter_distrib a b t x c]
        _ = ex (ex a c) a := by
            have hxa : exIter a b t x = a := exIter_cancel a b ha2 hb2 t a
            rw [hxa, hc_iter_ab]
    rw [← hab_b, hR3]
  exact ⟨hP1, hP2, hP3, hP4⟩
