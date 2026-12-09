import OMAStatements.S_mo_93164
import Mathlib.LinearAlgebra.Eigenspace.Basic

-- Problem: Finding a maximal tableau for a sum of Jucys-Murphy elements (MathOverflow 93164)
-- Credit: @faddat

namespace OMA.Mo93164

open OMA.S_mo_93164 Finset Module

lemma mem_cornerList_iff (S : Shape) (b : Box) : b ∈ cornerList S ↔ corner S b := by
  unfold cornerList
  rw [List.mem_filter, List.mem_map]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, hb⟩
    exact hb
  · intro hb
    refine ⟨⟨Nat.pair b.1 b.2, ?_, Nat.unpair_pair b.1 b.2⟩, hb⟩
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨b, hb.1, rfl⟩

lemma exists_corner {S : Shape} (hne : S.Nonempty) : ∃ c, corner S c := by
  obtain ⟨b, hbS, hmax⟩ := Finset.exists_max_image S (fun p : Box => p.1 + p.2) hne
  refine ⟨b, hbS, fun c hcS h1 h2 => ?_⟩
  have hle : c.1 + c.2 ≤ b.1 + b.2 := hmax c hcS
  exact Prod.ext (by omega) (by omega)

lemma diagram_erase_corner {S : Shape} (hS : Diagram S) {c : Box} (hc : corner S c) :
    Diagram (S.erase c) := by
  intro d hd b h1 h2
  obtain ⟨hdc, hdS⟩ := Finset.mem_erase.mp hd
  refine Finset.mem_erase.mpr ⟨?_, hS d hdS b h1 h2⟩
  rintro rfl
  exact hdc (hc.2 d hdS h1 h2)

lemma idxOf_append_of_mem {u v : List Box} {x : Box} (hx : x ∈ u) :
    (u ++ v).idxOf x = u.idxOf x := by
  induction u with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hne : (a == x) = false := beq_false_of_ne hax
      rw [hne]
      simp only [cond_false]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact (hax rfl).elim
      · exact congrArg (· + 1) (ih hxt)

lemma idxOf_append_singleton_self {u : List Box} {c : Box} (hc : c ∉ u) :
    (u ++ [c]).idxOf c = u.length := by
  induction u with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    have hne : a ≠ c := fun h => hc (h ▸ List.mem_cons_self)
    have hbeq : (a == c) = false := beq_false_of_ne hne
    rw [hbeq]
    simp only [cond_false]
    have hct : c ∉ t := fun h => hc (List.mem_cons_of_mem _ h)
    rw [ih hct]

lemma standardTableau_append_corner {S : Shape} {c : Box} {u : List Box}
    (hc : corner S c) (hu : StandardTableau (S.erase c) u) :
    StandardTableau S (u ++ [c]) := by
  obtain ⟨hu_fin, hu_nodup, hu_row, hu_col⟩ := hu
  have hc_not_u : c ∉ u := by
    intro hcu
    have : c ∈ u.toFinset := List.mem_toFinset.mpr hcu
    rw [hu_fin] at this
    exact (Finset.mem_erase.mp this).1 rfl
  have hmem_u : ∀ x, x ∈ u ↔ x ∈ S.erase c := by
    intro x
    rw [← List.mem_toFinset, hu_fin]
  have hfin : (u ++ [c]).toFinset = S := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hmem_u, Finset.mem_erase]
    constructor
    · rintro (⟨_, hxS⟩ | rfl)
      · exact hxS
      · exact hc.1
    · intro hxS
      by_cases hxc : x = c
      · exact Or.inr hxc
      · exact Or.inl ⟨hxc, hxS⟩
  have hnodup : (u ++ [c]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hu_nodup, List.nodup_singleton c, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy
      subst hy; subst hxy; exact hc_not_u hx⟩
  have hlabel_u : ∀ x ∈ u, label (u ++ [c]) x = label u x := fun x hx => by
    unfold label
    rw [idxOf_append_of_mem hx]
  have hlabel_c : label (u ++ [c]) c = u.length + 1 := by
    unfold label
    rw [idxOf_append_singleton_self hc_not_u]
  have hlabel_lt : ∀ x ∈ u, label (u ++ [c]) x < label (u ++ [c]) c := by
    intro x hx
    rw [hlabel_u x hx, hlabel_c]
    unfold label
    have hlt : u.idxOf x < u.length := List.idxOf_lt_length_of_mem hx
    omega
  refine ⟨hfin, hnodup, ?_, ?_⟩
  · intro i j k hij hik hjk
    by_cases h1 : (i, j) = c
    · exfalso
      have heq := hc.2 (i, k) hik (by rw [← h1]) (by rw [← h1]; exact le_of_lt hjk)
      rw [← h1] at heq
      have : k = j := congrArg Prod.snd heq
      omega
    · have hij_u : (i, j) ∈ u := (hmem_u _).mpr (Finset.mem_erase.mpr ⟨h1, hij⟩)
      by_cases h2 : (i, k) = c
      · rw [h2]; exact hlabel_lt _ hij_u
      · have hik_u : (i, k) ∈ u := (hmem_u _).mpr (Finset.mem_erase.mpr ⟨h2, hik⟩)
        rw [hlabel_u _ hij_u, hlabel_u _ hik_u]
        exact hu_row i j k ((hmem_u _).mp hij_u) ((hmem_u _).mp hik_u) hjk
  · intro i j k hij hkj hik
    by_cases h1 : (i, j) = c
    · exfalso
      have heq := hc.2 (k, j) hkj (by rw [← h1]; exact le_of_lt hik) (by rw [← h1])
      rw [← h1] at heq
      have : k = i := congrArg Prod.fst heq
      omega
    · have hij_u : (i, j) ∈ u := (hmem_u _).mpr (Finset.mem_erase.mpr ⟨h1, hij⟩)
      by_cases h2 : (k, j) = c
      · rw [h2]; exact hlabel_lt _ hij_u
      · have hkj_u : (k, j) ∈ u := (hmem_u _).mpr (Finset.mem_erase.mpr ⟨h2, hkj⟩)
        rw [hlabel_u _ hij_u, hlabel_u _ hkj_u]
        exact hu_col i j k ((hmem_u _).mp hij_u) ((hmem_u _).mp hkj_u) hik

lemma standardTableau_decompose {S : Shape} (hS : Diagram S) (hne : S.Nonempty)
    {v : List Box} (hv : StandardTableau S v) :
    ∃ u c, v = u ++ [c] ∧ corner S c ∧ StandardTableau (S.erase c) u := by
  obtain ⟨hv_fin, hv_nodup, hv_row, hv_col⟩ := hv
  have hv_ne : v ≠ [] := by
    intro h
    rw [h, List.toFinset_nil] at hv_fin
    exact hne.ne_empty hv_fin.symm
  rcases List.eq_nil_or_concat v with rfl | ⟨u, c, rfl⟩
  · exact (hv_ne rfl).elim
  rw [List.concat_eq_append] at *
  rw [List.nodup_append] at hv_nodup
  obtain ⟨hu_nodup, _, hdisj⟩ := hv_nodup
  have hc_not_u : c ∉ u := fun hcu => hdisj c hcu c (List.mem_singleton_self c) rfl
  have hc_mem : c ∈ S := by
    rw [← hv_fin, List.mem_toFinset]
    simp
  have hlabel_c : label (u ++ [c]) c = u.length + 1 := by
    unfold label
    rw [idxOf_append_singleton_self hc_not_u]
  have hlabel_le : ∀ x ∈ S, label (u ++ [c]) x ≤ u.length + 1 := by
    intro x hx
    rw [← hv_fin, List.mem_toFinset] at hx
    rcases List.mem_append.mp hx with hxu | hxc
    · unfold label
      rw [idxOf_append_of_mem hxu]
      have := List.idxOf_lt_length_of_mem hxu
      omega
    · rw [List.mem_singleton.mp hxc, hlabel_c]
  have hcorner : corner S c := by
    refine ⟨hc_mem, fun d hdS h1 h2 => ?_⟩
    have hmid : (c.1, d.2) ∈ S := hS d hdS (c.1, d.2) h1 le_rfl
    have heq2 : c.2 = d.2 := by
      by_contra hne2
      have hlt : c.2 < d.2 := lt_of_le_of_ne h2 hne2
      have := hv_row c.1 c.2 d.2 hc_mem hmid hlt
      have := hlabel_le (c.1, d.2) hmid
      rw [show (c.1, c.2) = c from rfl, hlabel_c] at *
      omega
    have heq1 : c.1 = d.1 := by
      by_contra hne1
      have hlt : c.1 < d.1 := lt_of_le_of_ne h1 hne1
      have hd' : (d.1, c.2) ∈ S := by rwa [heq2]
      have := hv_col c.1 c.2 d.1 hc_mem hd' hlt
      have := hlabel_le (d.1, c.2) hd'
      rw [show (c.1, c.2) = c from rfl, hlabel_c] at *
      omega
    exact Prod.ext heq1.symm heq2.symm
  have hu_fin : u.toFinset = S.erase c := by
    ext x
    rw [Finset.mem_erase, ← hv_fin, List.mem_toFinset, List.mem_toFinset, List.mem_append,
      List.mem_singleton]
    constructor
    · intro hxu
      exact ⟨fun h => hc_not_u (h ▸ hxu), Or.inl hxu⟩
    · rintro ⟨hxc, hxu | rfl⟩
      · exact hxu
      · exact (hxc rfl).elim
  have hlabel_u : ∀ x ∈ S.erase c, label (u ++ [c]) x = label u x := by
    intro x hx
    rw [← hu_fin, List.mem_toFinset] at hx
    unfold label
    rw [idxOf_append_of_mem hx]
  refine ⟨u, c, rfl, hcorner, hu_fin, hu_nodup, ?_, ?_⟩
  · intro i j k hij hik hjk
    rw [← hlabel_u _ hij, ← hlabel_u _ hik]
    exact hv_row i j k (Finset.mem_of_mem_erase hij) (Finset.mem_of_mem_erase hik) hjk
  · intro i j k hij hkj hik
    rw [← hlabel_u _ hij, ← hlabel_u _ hkj]
    exact hv_col i j k (Finset.mem_of_mem_erase hij) (Finset.mem_of_mem_erase hkj) hik

lemma standardTableau_length {S : Shape} {v : List Box} (hv : StandardTableau S v) :
    v.length = S.card := by
  rw [← hv.1, List.toFinset_card_of_nodup hv.2.1]

lemma mapIdx_append_singleton {α β : Type*} (f : ℕ → α → β) (u : List α) (c : α) :
    (u ++ [c]).mapIdx f = u.mapIdx f ++ [f u.length c] := by
  rw [List.mapIdx_append]
  simp

lemma score_append_singleton (w : ℕ → ℤ) (u : List Box) (c : Box) :
    score w (u ++ [c]) = score w u + w (u.length + 1) * content c := by
  unfold score
  rw [mapIdx_append_singleton, List.sum_append, List.sum_singleton]

lemma argmax_spec {α : Type*} (f : α → ℤ) : ∀ (l : List α), l ≠ [] →
    ∃ m ∈ l,
      (@List.argmax α ℤ Int.instLinearOrder.toPreorder Int.decLt f l) = some m ∧
      ∀ x ∈ l, f x ≤ f m := by
  intro l hl
  have hne : (@List.argmax α ℤ Int.instLinearOrder.toPreorder Int.decLt f l).isSome := by
    cases h : @List.argmax α ℤ Int.instLinearOrder.toPreorder Int.decLt f l with
    | none => exact (hl (List.argmax_eq_none.mp h)).elim
    | some m => rfl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hne
  refine ⟨m, List.argmax_mem hm, hm, fun x hx => ?_⟩
  exact List.le_of_mem_argmax hx hm

lemma planAux_spec (w : ℕ → ℤ) : ∀ (h : ℕ) (S : Shape), Diagram S → S.card = h →
    StandardTableau S (planAux w h S) ∧ ∀ v, StandardTableau S v → score w v ≤ score w (planAux w h S)
  | 0, S, _, hcard => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS0
    refine ⟨?_, ?_⟩
    · refine ⟨by simp [planAux], List.nodup_nil, ?_, ?_⟩ <;> simp
    · intro v hv
      have hlen : v.length = 0 := by simpa using standardTableau_length hv
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hlen
      subst hv0
      exact le_rfl
  | h + 1, S, hS, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c₀, hc₀⟩ := exists_corner hne
    let options : List (List Box) := (cornerList S).map fun c => planAux w h (S.erase c) ++ [c]
    have hopt_ne : options ≠ [] := by
      intro hemp
      have hmem : planAux w h (S.erase c₀) ++ [c₀] ∈ options :=
        List.mem_map.mpr ⟨c₀, (mem_cornerList_iff S c₀).mpr hc₀, rfl⟩
      rw [hemp] at hmem
      cases hmem
    obtain ⟨m, hm_mem, hm_arg, hm_max⟩ := argmax_spec (score w) options hopt_ne
    have hplan : planAux w (h + 1) S = m := by
      change bellmanStep w S (planAux w h) = m
      unfold bellmanStep
      change (@List.argmax (List Box) ℤ Int.instLinearOrder.toPreorder Int.decLt (score w) options).getD [] = m
      rw [hm_arg]
      rfl
    rw [hplan]
    obtain ⟨c₁, hc₁_mem, rfl⟩ := List.mem_map.mp hm_mem
    have hc₁ : corner S c₁ := (mem_cornerList_iff S c₁).mp hc₁_mem
    have hcard₁ : (S.erase c₁).card = h := by
      have := Finset.card_erase_add_one hc₁.1
      omega
    have ih₁ := planAux_spec w h (S.erase c₁) (diagram_erase_corner hS hc₁) hcard₁
    refine ⟨standardTableau_append_corner hc₁ ih₁.1, ?_⟩
    intro v hv
    obtain ⟨u, c, rfl, hc, hu⟩ := standardTableau_decompose hS hne hv
    have hcard_c : (S.erase c).card = h := by
      have := Finset.card_erase_add_one hc.1
      omega
    have ih_c := planAux_spec w h (S.erase c) (diagram_erase_corner hS hc) hcard_c
    have hlen_u : u.length = h := (standardTableau_length hu).trans hcard_c
    have hlen_p : (planAux w h (S.erase c)).length = h := (standardTableau_length ih_c.1).trans hcard_c
    have hsc_le : score w (u ++ [c]) ≤ score w (planAux w h (S.erase c) ++ [c]) := by
      rw [score_append_singleton, score_append_singleton, hlen_u, hlen_p]
      linarith [ih_c.2 u hu]
    have hmem_opt : planAux w h (S.erase c) ++ [c] ∈ options :=
      List.mem_map.mpr ⟨c, (mem_cornerList_iff S c).mpr hc, rfl⟩
    exact hsc_le.trans (hm_max _ hmem_opt)

lemma sum_labelContent_eq_score {S : Shape} (A : Finset (Fin S.card))
    {v : List Box} (hv : StandardTableau S v) :
    (∑ j ∈ A, labelContent v j) = score (selectedWeight A) v := by
  have hlen : v.length = S.card := standardTableau_length hv
  unfold score
  have hsum_idx : (v.mapIdx (fun i b => selectedWeight A (i + 1) * content b)).sum =
      ∑ j : Fin S.card, selectedWeight A (j.val + 1) * labelContent v j := by
    rw [List.sum_eq_foldl]
    have hfin : (v.mapIdx (fun i b => selectedWeight A (i + 1) * content b)).sum =
        ∑ j : Fin (v.mapIdx (fun i b => selectedWeight A (i + 1) * content b)).length,
          (v.mapIdx (fun i b => selectedWeight A (i + 1) * content b))[j.val] := by
      exact (Fin.sum_univ_getElem _).symm
    rw [← List.sum_eq_foldl, hfin]
    have hmlen : (v.mapIdx (fun i b => selectedWeight A (i + 1) * content b)).length = S.card := by
      simp [hlen]
    refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _
      simp only [List.getElem_mapIdx, labelContent]
      have hlt : j.val < v.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      rfl
  rw [hsum_idx]
  have hterm : ∀ j : Fin S.card,
      selectedWeight A (j.val + 1) * labelContent v j =
        if j ∈ A then labelContent v j else 0 := by
    intro j
    unfold selectedWeight
    have hiff : j.val + 1 ∈ A.image (fun k : Fin S.card => k.val + 1) ↔ j ∈ A := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨k, hkA, hk⟩
        have hkj : k = j := Fin.ext (by omega)
        rwa [← hkj]
      · intro hjA
        exact ⟨j, hjA, rfl⟩
    by_cases hj : j ∈ A
    · rw [if_pos (hiff.mpr hj), if_pos hj, one_mul]
    · rw [if_neg (mt hiff.mp hj), if_neg hj, zero_mul]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]

lemma selectedAction_apply {S : Shape} (A : Finset (Fin S.card))
    (ρ : Equiv.Perm (Fin S.card) →* Module.End ℂ ({v : List Box // StandardTableau S v} → ℂ))
    (hrule : YoungContentRule ρ (fun t j => labelContent t.val j))
    (f : {v : List Box // StandardTableau S v} → ℂ) (t : {v : List Box // StandardTableau S v}) :
    selectedAction ρ A f t = ((score (selectedWeight A) t.val : ℤ) : ℂ) * f t := by
  unfold selectedAction
  rw [LinearMap.sum_apply, Finset.sum_apply]
  have h1 : (∑ j ∈ A, jucys ρ j f t) = ∑ j ∈ A, (labelContent t.val j : ℂ) * f t :=
    Finset.sum_congr rfl fun j _ => hrule j f t
  rw [h1, ← Finset.sum_mul, ← Int.cast_sum, sum_labelContent_eq_score A t.2]

end OMA.Mo93164

theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by
  intro S hS A
  dsimp only
  let w := OMA.S_mo_93164.selectedWeight A
  let l := OMA.S_mo_93164.plan w S
  have hplan := OMA.Mo93164.planAux_spec w S.card S hS rfl
  refine ⟨hplan.1, hplan.2, ?_⟩
  intro ρ hrule
  let T := {v : List OMA.S_mo_93164.Box // OMA.S_mo_93164.StandardTableau S v}
  constructor
  · rw [Module.End.hasEigenvalue_iff]
    intro hbot
    let t₀ : T := ⟨l, hplan.1⟩
    let e : T → ℂ := fun t => if t = t₀ then 1 else 0
    have he_mem : e ∈ Module.End.eigenspace (OMA.S_mo_93164.selectedAction ρ A)
        ((OMA.S_mo_93164.score w l : ℤ) : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]
      ext t
      rw [OMA.Mo93164.selectedAction_apply A ρ hrule e t, Pi.smul_apply, smul_eq_mul]
      by_cases ht : t = t₀
      · subst ht; simp [e, t₀, w, l]
      · simp [e, ht]
    rw [hbot, Submodule.mem_bot] at he_mem
    have h0 := congrFun he_mem t₀
    simp [e] at h0
  · intro z hz
    obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.hasEigenvalue_iff.mp hz |> fun h =>
      Submodule.exists_mem_ne_zero_of_ne_bot h
    have hv_eq : OMA.S_mo_93164.selectedAction ρ A v = z • v :=
      Module.End.mem_eigenspace_iff.mp hv_mem
    have hex : ∃ t : T, v t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨t, ht⟩ := hex
    have hval := congrFun hv_eq t
    rw [OMA.Mo93164.selectedAction_apply A ρ hrule v t, Pi.smul_apply, smul_eq_mul] at hval
    have hz_eq : z = ((OMA.S_mo_93164.score w t.val : ℤ) : ℂ) :=
      (mul_right_cancel₀ ht hval).symm
    rw [hz_eq]
    refine ⟨by simp, ?_⟩
    have hle : OMA.S_mo_93164.score w t.val ≤ OMA.S_mo_93164.score w l := hplan.2 t.val t.2
    simpa using (Int.cast_le (R := ℝ)).mpr hle
