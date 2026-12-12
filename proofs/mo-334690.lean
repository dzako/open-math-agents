import OMAStatements.S_mo_334690

open OMA.S_mo_334690 FirstOrder FirstOrder.Language

namespace PredicativeProof

variable {L : FirstOrder.Language.{0, 0}}

def classes (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] : Relations M :=
  fun _ => {s | (Set.univ : Set M).Definable L s}

theorem expand (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] :
    Predicative L M (classes L M) := by
  unfold Predicative classes
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun _ _ h => h, fun _ _ h => h.compl,
    fun _ _ _ hs ht => hs.inter ht, fun _ _ _ _ hs hf => Set.Definable.preimage_map hf hs,
    fun _ _ _ i hs => hs.image_comp i⟩

theorem conservative (T : L.Theory) (law : Law L) (φ : L.Sentence) :
    Extension T law φ ↔ Base T law φ := by
  constructor
  · intro h M inst ne ht hl
    exact h M ht (classes L M) (expand L M) hl
  · intro h M inst ne ht C hc hl
    exact h M ht fun n s hs => hl n s (hc.1 n s hs)

theorem search (p : ℕ → ℕ → Bool) (hp : Computable₂ p) (h : ∀ n, ∃ d, p n d = true) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, p n (f n) = true := by
  have hh (n : ℕ) : ∃ d, d ∈ Nat.rfind (p n : ℕ →. Bool) := by
    obtain ⟨d, hd⟩ := h n
    obtain ⟨m, hm, _⟩ := Nat.rfind_min' hd
    exact ⟨m, hm⟩
  choose f hf using hh
  have hpart : Partrec (fun n => Nat.rfind (p n : ℕ →. Bool)) :=
    Partrec.rfind hp.partrec.to₂
  refine ⟨f, hpart.of_eq_tot hf, fun n => ?_⟩
  exact (Part.mem_some_iff.mp (Nat.rfind_spec (hf n))).symm

end PredicativeProof

open PredicativeProof

theorem OMA.solution : type_of% @OMA.S_mo_334690.main := by
  intro L T law
  refine ⟨conservative T law, ?_⟩
  intro claim high low hh hl sound complete
  let p := fun e d => cond (high e) (low e d) true
  have hp : Computable₂ p :=
    Computable.cond (hh.comp Computable.fst) hl (Computable.const true)
  have he (e : ℕ) : ∃ d, p e d = true := by
    cases h : high e with
    | false => exact ⟨0, by simp [p, h]⟩
    | true =>
      obtain ⟨d, hd⟩ := complete e ((conservative T law _).mp (sound e h))
      exact ⟨d, by simp [p, h, hd]⟩
  obtain ⟨f, hf, h⟩ := search p hp he
  exact ⟨f, hf, fun e he => by simpa [p, he] using h e⟩
