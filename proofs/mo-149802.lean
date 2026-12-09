import OMAStatements.S_mo_149802

theorem OMA.mo149802_evalFrom {α : Type} (r : List α → List α → Prop)
    (step : Quot r → α → Quot r)
    (hstep : ∀ u a, step (Quot.mk r u) a = Quot.mk r (u ++ [a])) :
    ∀ (w u : List α), List.foldl step (Quot.mk r u) w = Quot.mk r (u ++ w) := by
  intro w
  induction w with
  | nil => intro u; simp
  | cons a w ih =>
    intro u
    rw [List.foldl_cons, hstep, ih]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  constructor
  · rintro ⟨σ, hσ, M, rfl⟩
    refine ⟨fun u v => ∀ s, M.evalFrom s u = M.evalFrom s v, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun u s => rfl, fun h s => (h s).symm, fun h1 h2 s => (h1 s).trans (h2 s)⟩
    · intro x y u v h s
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
        DFA.evalFrom_of_append, h]
    · have hf : Function.Injective
          (Quot.lift (fun u : List α => fun s : σ => M.evalFrom s u)
            (fun u v h => funext h)) := by
        intro a b hab
        induction a using Quot.ind
        induction b using Quot.ind
        apply Quot.sound
        intro s
        exact congrFun hab s
      exact Finite.of_injective _ hf
    · intro u v h
      show M.evalFrom M.start u ∈ M.accept ↔ M.evalFrom M.start v ∈ M.accept
      rw [h M.start]
  · rintro ⟨r, hr, hc, hfin, hsat⟩
    have hstep : ∀ (a : α) (u v : List α), r u v → Quot.mk r (u ++ [a]) = Quot.mk r (v ++ [a]) := by
      intro a u v h
      apply Quot.sound
      have := hc [] [a] u v h
      simpa using this
    let step : Quot r → α → Quot r := fun q a =>
      Quot.lift (fun u => Quot.mk r (u ++ [a])) (hstep a) q
    have hst : ∀ u a, step (Quot.mk r u) a = Quot.mk r (u ++ [a]) := fun u a => rfl
    refine ⟨Quot r, Fintype.ofFinite _, ⟨step, Quot.mk r [], Quot.mk r '' L⟩, ?_⟩
    ext w
    rw [DFA.mem_accepts]
    have he : DFA.eval ⟨step, Quot.mk r [], Quot.mk r '' L⟩ w = Quot.mk r w := by
      show List.foldl step (Quot.mk r []) w = Quot.mk r w
      simpa using OMA.mo149802_evalFrom r step hst w []
    rw [he]
    constructor
    · rintro ⟨u, hu, huw⟩
      have : r u w := hr.eqvGen_iff.mp (Quot.eqvGen_exact huw)
      exact (hsat u w this).mp hu
    · intro hw
      exact ⟨w, hw, rfl⟩
