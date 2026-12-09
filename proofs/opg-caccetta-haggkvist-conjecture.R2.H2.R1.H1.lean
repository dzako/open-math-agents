import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1

/- An outside-successor forest for the outdegree-two case of the
   Caccetta–Häggkvist bound. Each outside root has two distinct exits to
   the shortest cycle; their cyclic predecessor arcs bound its fiber. -/

open Finset Function
namespace CHTwo
variable {V : Type} {A : V → V → Prop}

private def Walk (A : V → V → Prop) (n : ℕ) (u v : V) : Prop :=
  ∃ p : ℕ → V, p 0 = u ∧ p n = v ∧ ∀ i < n, A (p i) (p (i+1))

private theorem Walk.edge {u v : V} (h : A u v) : Walk A 1 u v :=
  ⟨fun i => if i = 0 then u else v, by simp, by simp, fun i hi => by
    have : i = 0 := by omega
    simpa [this] using h⟩

private theorem Walk.append {m n : ℕ} {u v w : V} (h : Walk A m u v) (k : Walk A n v w) :
    Walk A (m+n) u w := by
  obtain ⟨p,hp₀,hpₘ,hp⟩ := h
  obtain ⟨q,hq₀,hqₙ,hq⟩ := k
  let r (i : ℕ) := if i < m then p i else q (i-m)
  have rp (i : ℕ) (hi : i ≤ m) : r i = p i := by
    by_cases hlt : i < m
    · simp [r,hlt]
    · have he : i = m := by omega
      simp [r,he,hpₘ,hq₀]
  refine ⟨r,(rp 0 (Nat.zero_le _)).trans hp₀,by simp [r,hqₙ],?_⟩
  intro i hi
  by_cases hlt : i < m
  · rw [rp i hlt.le, rp (i+1) (by omega)]
    exact hp i hlt
  · have hm : m ≤ i := by omega
    simpa [r,hlt,show ¬ i+1 < m by omega,show i+1-m = i-m+1 by omega] using hq (i-m) (by omega)

private theorem iterateWalk (f : V → V) (hf : ∀ v, A v (f v)) (u : V) (n : ℕ) :
    Walk A n u (f^[n] u) :=
  ⟨fun i => f^[i] u,rfl,rfl,fun i _ => by simpa [iterate_succ_apply'] using hf (f^[i] u)⟩

private def HasClosed (A : V → V → Prop) (n : ℕ) : Prop := 0 < n ∧ ∃ x, Walk A n x x

private theorem closed_of_repeat {f : V → V} (hf : ∀ v, A v (f v))
    {x : V} {i j : ℕ} (hij : i < j) (he : f^[i] x = f^[j] x) : HasClosed A (j-i) := by
  refine ⟨by omega,f^[i] x,?_⟩
  have h := iterateWalk f hf (f^[i] x) (j-i)
  rwa [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← he] at h

private theorem exists_closed [Finite V] [Nonempty V] (f : V → V) (hf : ∀ v, A v (f v)) :
    ∃ n, HasClosed A n := by
  let x : V := Classical.choice inferInstance
  have h := not_injective_infinite_finite (fun i : ℕ => f^[i] x)
  unfold Injective at h
  push Not at h
  obtain ⟨i,j,e,hn⟩ := h
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨_,closed_of_repeat hf h e⟩
  · exact ⟨_,closed_of_repeat hf h e.symm⟩

private theorem minimal_cycle {n : ℕ} (h : HasClosed A n) (minimal : ∀ k < n, ¬ HasClosed A k)
    (hl : ∀ x, ¬ A x x) :
    2 ≤ n ∧ ∃ c : Fin n → V, Injective c ∧ ∀ i, A (c i) (c (finRotate n i)) := by
  obtain ⟨hn,x,p,hp₀,hpₙ,hp⟩ := h
  have he : p n = p 0 := hpₙ.trans hp₀.symm
  refine ⟨?_,fun i => p i.val,?_,?_⟩
  · by_contra! hsmall
    have hn' : n=1 := by omega
    exact hl (p 0) (by simpa [← hn',he] using hp 0 hn)
  · intro i j hij
    by_contra hnij
    have hne : i.val ≠ j.val := fun e => hnij (Fin.ext e)
    have forbidden (l r : Fin n) (hlt : l.val < r.val) (eq : p l.val = p r.val) : False := by
      apply minimal (r.val-l.val) (by omega)
      refine ⟨by omega,p l.val,fun t => p (t+l.val),by simp,?_,?_⟩
      · change p (r.val-l.val+l.val) = p l.val
        rw [Nat.sub_add_cancel hlt.le,← eq]
      · intro t ht
        simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hp (t+l.val) (by omega)
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact forbidden i j hh hij
    · exact forbidden j i hh hij.symm
  · intro i
    let := i.neZero
    have next : (finRotate n i).val = (i.val+1)%n := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    change A (p i.val) (p (finRotate n i).val)
    rw [next]
    by_cases hlt : i.val+1 < n
    · rw [Nat.mod_eq_of_lt hlt]
      exact hp i.val i.isLt
    · have e : i.val+1=n := by omega
      rw [e,Nat.mod_self,← he]
      simpa [e] using hp i.val i.isLt

private def rot {g : ℕ} (i : Fin g) (d : ℕ) : Fin g :=
  ⟨(i.val+d)%g, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private theorem rot_zero {g : ℕ} (i : Fin g) : rot i 0 = i := by
  ext
  simp [rot,Nat.mod_eq_of_lt i.isLt]

private theorem rot_succ {g : ℕ} (i : Fin g) (d : ℕ) : rot i (d+1) = finRotate g (rot i d) := by
  let := i.neZero
  apply Fin.ext
  change (i.val+(d+1))%g = (finRotate g (rot i d)).val
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  change (i.val+(d+1))%g = ((i.val+d)%g+1)%g
  rw [Nat.mod_add_mod]
  simp [Nat.add_assoc]

private def dist {g : ℕ} (i j : Fin g) : ℕ := (j.val+g-i.val)%g

private theorem dist_lt {g : ℕ} (i j : Fin g) : dist i j < g := Nat.mod_lt _ (by have := i.isLt; omega)

private theorem dist_apply {g : ℕ} (i j : Fin g) : rot i (dist i j) = j := by
  apply Fin.ext
  change (i.val+((j.val+g-i.val)%g))%g = j.val
  rw [Nat.add_mod_mod]
  have he : i.val + (j.val+g-i.val) = j.val+g := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

private theorem dist_rot {g : ℕ} (i : Fin g) {d : ℕ} (hd : d < g) : dist i (rot i d) = d := by
  change (((i.val+d)%g)+g-i.val)%g = d
  by_cases he : i.val+d < g
  · rw [Nat.mod_eq_of_lt he,show i.val+d+g-i.val=d+g by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hd]
  · have hab : (i.val+d)%g = i.val+d-g := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [hab,show i.val+d-g+g-i.val = d by omega,Nat.mod_eq_of_lt hd]

private theorem dist_zero {g : ℕ} {i j : Fin g} : dist i j = 0 ↔ i = j := by
  constructor
  · intro h
    have h₂ := dist_apply i j
    rwa [h,rot_zero] at h₂
  · rintro rfl
    simpa [rot_zero] using dist_rot i (d:=0) (by have := i.isLt; omega)

private theorem dist_compl {g : ℕ} {i j : Fin g} (h : i ≠ j) : dist j i = g - dist i j := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  unfold dist
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · have h₁ : i.val+g-j.val < g := by omega
    have h₂ : (j.val+g-i.val)%g = j.val-i.val := by
      rw [show j.val+g-i.val = j.val-i.val+g by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [h₂,Nat.mod_eq_of_lt h₁]
    omega
  · have h₁ : j.val+g-i.val < g := by omega
    have h₂ : (i.val+g-j.val)%g = i.val-j.val := by
      rw [show i.val+g-j.val = i.val-j.val+g by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    rw [h₂,Nat.mod_eq_of_lt h₁]
    omega

private theorem cycleWalk {g : ℕ} {c : Fin g → V} (hc : ∀ i, A (c i) (c (finRotate g i)))
    (i j : Fin g) : Walk A (dist i j) (c i) (c j) := by
  refine ⟨fun d => c (rot i d), by simp [rot_zero], by simp [dist_apply],?_⟩
  intro d _
  change A (c (rot i d)) (c (rot i (d+1)))
  rw [rot_succ]
  exact hc _

private theorem no_shortcut {g l : ℕ} {c : Fin g → V}
    (hc : ∀ i, A (c i) (c (finRotate g i))) (hn : ∀ k < g, ¬ HasClosed A k)
    {i j : Fin g} (hl : 0 < l) (hlt : l < g) (hw : Walk A l (c i) (c j)) :
    0 < dist i j ∧ dist i j ≤ l := by
  have hne : i ≠ j := by
    rintro rfl
    exact hn l hlt ⟨hl,_,hw⟩
  have hpos : 0 < dist i j := Nat.pos_of_ne_zero (fun e => hne (dist_zero.mp e))
  refine ⟨hpos,?_⟩
  by_contra! hh
  have hb : l+dist j i < g := by
    rw [dist_compl hne]
    have := dist_lt i j
    omega
  exact hn _ hb ⟨by omega,_,hw.append (cycleWalk hc j i)⟩

private theorem rot_add {g : ℕ} (i : Fin g) (a b : ℕ) : rot (rot i a) b = rot i (a+b) := by
  apply Fin.ext
  change ((i.val+a)%g+b)%g = (i.val+(a+b))%g
  rw [Nat.mod_add_mod, Nat.add_assoc]

private theorem rot_injective {g : ℕ} {a : ℕ} (ha : a < g) : Injective (fun i : Fin g => rot i a) := by
  intro i j h
  have h' : (i.val+a)%g = (j.val+a)%g := congrArg Fin.val h
  have norm (i : Fin g) : (i.val+a)%g = if i.val+a < g then i.val+a else i.val+a-g := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [norm i,norm j] at h'
  split at h' <;> split at h' <;> exact Fin.ext (by omega)

private theorem dist_injective {g : ℕ} (j : Fin g) : Injective (fun i => dist i j) := by
  intro i k h
  have hi := dist_apply i j
  have hk := dist_apply k j
  change dist i j = dist k j at h
  rw [← h] at hk
  exact rot_injective (dist_lt i j) (hi.trans hk.symm)

private theorem rot_one {g : ℕ} (i : Fin g) : rot i 1 = finRotate g i := by
  simpa only [rot_zero] using rot_succ i 0

private theorem dist_succ {g : ℕ} {i j : Fin g} (h : 0 < dist i j) :
    dist (finRotate g i) j = dist i j-1 := by
  have h' : rot (finRotate g i) (dist i j-1) = j := by
    rw [← rot_one,rot_add,show 1+(dist i j-1)=dist i j by omega,dist_apply]
  conv_lhs => rw [← h']
  exact dist_rot _ (by have := dist_lt i j; omega)

private noncomputable def arc {g : ℕ} (j : Fin g) (l : ℕ) : Finset (Fin g) :=
  univ.filter (fun i => 0 < dist i j ∧ dist i j ≤ l)

private theorem mem_arc {g : ℕ} {i j : Fin g} {l : ℕ} :
    i ∈ arc j l ↔ 0 < dist i j ∧ dist i j ≤ l := by simp [arc]

private theorem arc_bound {g : ℕ} (j : Fin g) (l : ℕ) : (arc j l).card ≤ l := by
  classical
  calc
    (arc j l).card ≤ (Icc 1 l).card := card_le_card_of_injOn (fun i => dist i j)
      (fun i hi => mem_Icc.mpr ⟨(mem_arc.mp hi).1,(mem_arc.mp hi).2⟩)
      (fun i _ k _ h => dist_injective j h)
    _ ≤ l := by simp

private theorem arc_inter_bound {g : ℕ} {j k : Fin g} {l : ℕ} (hjk : j ≠ k)
    (hl : 0 < l) (hlt : l < g) : ((arc j l) ∩ (arc k l)).card < l := by
  classical
  have hg : 1 < g := by omega
  have exit {i t : Fin g} (hi : i ∈ arc t l) (hn : finRotate g i ∉ arc t l) :
      finRotate g i = t := by
    have h := mem_arc.mp hi
    rw [← dist_zero,dist_succ h.1]
    by_contra! hne
    apply hn
    exact mem_arc.mpr (by rw [dist_succ h.1]; omega)
  have pred (t : Fin g) : ∃ i : Fin g, finRotate g i = t ∧ i ∈ arc t l ∧ t ∉ arc t l := by
    let i := (finRotate g).symm t
    have hi : finRotate g i = t := (finRotate g).apply_symm_apply t
    have d : dist i t = 1 := by rw [← hi,← rot_one,dist_rot i hg]
    exact ⟨i,hi,mem_arc.mpr (by omega),fun h => (Nat.ne_of_gt (mem_arc.mp h).1) (dist_zero.mpr rfl)⟩
  have notsub : ¬ arc j l ⊆ arc k l ∨ ¬ arc k l ⊆ arc j l := by
    by_contra! h
    obtain ⟨i,hi,ha,hout⟩ := pred j
    have hb : finRotate g i ∉ arc k l := fun e => hout (h.2 (hi ▸ e))
    exact hjk (hi.symm.trans (exit (h.1 ha) hb))
  rcases notsub with h | h
  · have hs : arc j l ∩ arc k l ⊂ arc j l := Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_left,fun e => h (fun i hi => (mem_inter.mp (e.symm ▸ hi)).2)⟩
    exact (card_lt_card hs).trans_le (arc_bound j l)
  · have hs : arc j l ∩ arc k l ⊂ arc k l := Finset.ssubset_iff_subset_ne.mpr
      ⟨inter_subset_right,fun e => h (fun i hi => (mem_inter.mp (e.symm ▸ hi)).1)⟩
    exact (card_lt_card hs).trans_le (arc_bound k l)

private theorem iterate_hits [Fintype V] {g : ℕ} (hn : ∀ k < g, ¬ HasClosed A k)
    (O : Finset V) (ho : O.card < g) {f : V → V} (hf : ∀ x, A x (f x)) (x : V) :
    ∃ n, f^[n] x ∉ O := by
  classical
  by_contra! Hall
  let e (i : Fin (O.card+1)) : {y // y ∈ O} := ⟨f^[i.val] x,Hall i.val⟩
  have hei : Injective e := by
    intro i j hh
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have he : f^[i.val] x = f^[j.val] x := congrArg Subtype.val hh
    rcases lt_or_gt_of_ne hne with hil | hjl
    · exact hn _ (by omega) (closed_of_repeat hf hil he)
    · exact hn _ (by omega) (closed_of_repeat hf hjl he.symm)
  have hcard := Fintype.card_le_of_injective e hei
  simp at hcard

private theorem first_hit_orbit {O : Finset V} {f : V → V} {x : V} {n i : ℕ}
    (h : f^[n] x ∉ O) (hprior : ∀ k < n, f^[k] x ∈ O) (hi : i ≤ n) :
    f^[n-i] (f^[i] x) ∉ O ∧ ∀ k < n-i, f^[k] (f^[i] x) ∈ O := by
  constructor
  · rwa [← iterate_add_apply,Nat.sub_add_cancel hi]
  · intro k hk
    rw [← iterate_add_apply]
    exact hprior _ (by omega)

private theorem card_fibers {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (T : Finset Y) (f : X → Y) (h : ∀ x ∈ S, f x ∈ T) :
    S.card = ∑ t ∈ T, (S.filter fun x => f x = t).card := by
  exact (card_eq_sum_card_fiberwise h)

/- Pick an outside successor whenever one exists. Its first entry into the
   cycle defines a forest of outside vertices, rooted at vertices with two
   distinct exits into the cycle. -/
private theorem girth_bound [Fintype V] {g : ℕ} (hg : 2 ≤ g) {c : Fin g → V}
    (hc : Injective c) (hcycle : ∀ i, A (c i) (c (finRotate g i)))
    (hmin : ∀ k < g, ¬ HasClosed A k)
    (out : ∀ x : V, ∃ y z, y ≠ z ∧ A x y ∧ A x z) :
    2*g ≤ Fintype.card V+1 := by
  classical
  let C : Finset V := univ.image c
  let O : Finset V := univ \ C
  have C_def (x : V) : x ∈ C ↔ ∃ i, c i = x := by simp [C]
  have O_def (x : V) : x ∈ O ↔ x ∉ C := by simp [O]
  have C_card : C.card = g := by
    simp [C,card_image_of_injective _ hc]
  have sum_card : O.card + g = Fintype.card V := by
    have H := card_sdiff_add_card_eq_card (subset_univ C)
    simpa [O,C_card] using H
  by_contra! hsize
  have small : O.card+1 < g := by omega
  have outside_choice (x : V) : ∃ y, A x y ∧ ((∃ z, z ∈ O ∧ A x z) → y ∈ O) := by
    by_cases h : ∃ z, z ∈ O ∧ A x z
    · obtain ⟨z,hz,he⟩ := h
      exact ⟨z,he,fun _ => hz⟩
    · obtain ⟨y,z,_,hy,_⟩ := out x
      exact ⟨y,hy,fun hh => (h hh).elim⟩
  choose f hf using outside_choice
  have hedge (x : V) := (hf x).1
  have hits (x : V) := iterate_hits hmin O (by omega) hedge x
  let len (x : V) := Nat.find (hits x)
  have hlen (x : V) : f^[len x] x ∉ O := Nat.find_spec (hits x)
  have pre (x : V) {i : ℕ} (hi : i < len x) : f^[i] x ∈ O := by
    by_contra he
    exact (Nat.not_le_of_lt hi) (Nat.find_min' (hits x) he)
  have pos (x : V) (hx : x ∈ O) : 0 < len x := by
    by_contra! hz
    have he : len x = 0 := by omega
    have H := hlen x
    rw [he,iterate_zero_apply] at H
    exact H hx
  let root (x : V) := f^[len x-1] x
  have root_mem (x : V) (hx : x ∈ O) : root x ∈ O := pre x (by have := pos x hx; omega)
  have root_end (x : V) (hx : x ∈ O) : ∀ y, A (root x) y → y ∈ C := by
    intro y hy
    by_contra hy₀
    have he : f (root x) = f^[len x] x := by
      change f (f^[len x-1] x) = f^[len x] x
      rw [← iterate_succ_apply' (f := f) (len x-1) x,
        show (len x-1).succ = len x by have := pos x hx; omega]
    exact hlen x (he ▸ (hf (root x)).2 ⟨y,(O_def y).mpr hy₀,hy⟩)
  have root_same (x : V) {i : ℕ} (hi : i < len x) : root (f^[i] x) = root x := by
    obtain ⟨hb,hpre⟩ := first_hit_orbit (hlen x) (fun k hk => pre x hk) hi.le
    have hl : len (f^[i] x) = len x-i := by
      apply le_antisymm
      · exact Nat.find_min' (hits _) hb
      · by_contra! ht
        exact hlen _ (hpre _ ht)
    change f^[len (f^[i] x)-1] (f^[i] x) = f^[len x-1] x
    rw [hl,← iterate_add_apply,show len x-i-1+i=len x-1 by omega]
  let tree (r : V) := O.filter (fun x => root x = r)
  have len_le (x : V) (hx : x ∈ O) : len x ≤ (tree (root x)).card := by
    have hn (i : ℕ) (hi : i < len x) : f^[i] x ∈ tree (root x) :=
      mem_filter.mpr ⟨pre x hi,root_same x hi⟩
    let e (i : Fin (len x)) : {y // y ∈ tree (root x)} := ⟨f^[i.val] x,hn i.val i.isLt⟩
    have he : Injective e := by
      intro i j hh
      have eq : f^[i.val] x = f^[j.val] x := congrArg Subtype.val hh
      have contradiction_of_lt (i j : Fin (len x)) (hij : i.val < j.val)
          (eij : f^[i.val] x = f^[j.val] x) : False := by
        have hs : f^[len x-j.val] (f^[j.val] x) ∉ O :=
          (first_hit_orbit (hlen x) (fun k hk => pre x hk) j.isLt.le).1
        rw [← eij,← iterate_add_apply] at hs
        exact hs (pre x (by omega))
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (contradiction_of_lt i j h eq).elim
      · exact Fin.ext h
      · exact (contradiction_of_lt j i h eq.symm).elim
    simpa using Fintype.card_le_of_injective e he
  have step_outside (i : Fin g) : ∃ x ∈ O, A (c i) x := by
    obtain ⟨y,z,hyz,hy,hz⟩ := out (c i)
    have unique (w : V) (hw : w ∈ C) (he : A (c i) w) : w = c (finRotate g i) := by
      obtain ⟨j,rfl⟩ := (C_def w).mp hw
      have hd := no_shortcut hcycle hmin (by decide : 0 < 1) (by omega) (Walk.edge he)
      have hr : dist i j = 1 := by omega
      have h := dist_apply i j
      rw [hr,rot_one] at h
      exact congrArg c h.symm
    by_contra! hh
    have yc : y ∈ C := by by_contra h; exact hh y ((O_def y).mpr h) hy
    have zc : z ∈ C := by by_contra h; exact hh z ((O_def z).mpr h) hz
    exact hyz ((unique y yc hy).trans (unique z zc hz).symm)
  choose x hx using step_outside
  let groups (r : V) : Finset (Fin g) := univ.filter (fun i => root (x i) = r)
  have group_bound (r : V) : (groups r).card ≤ (tree r).card := by
    by_cases hn : (groups r).Nonempty
    · obtain ⟨i,hi⟩ := hn
      have e : root (x i) = r := (mem_filter.mp hi).2
      obtain ⟨y,z,hyz,hy,hz⟩ := out r
      have E : ∀ w, A r w → w ∈ C := by
        rw [← e]
        exact root_end (x i) (hx i).1
      obtain ⟨j,hj⟩ := (C_def y).mp (E _ hy)
      obtain ⟨k,hk⟩ := (C_def z).mp (E _ hz)
      have jk : j ≠ k := fun he => hyz (hj.symm.trans ((congrArg c he).trans hk))
      let m := (tree r).card
      have hm : m ≤ O.card := card_le_card (filter_subset _ _)
      have hs : groups r ⊆ arc j (m+1) ∩ arc k (m+1) := by
        intro a ha
        have hroot : root (x a) = r := (mem_filter.mp ha).2
        have hlen_m : len (x a) ≤ m := by simpa [m,hroot] using len_le (x a) (hx a).1
        have p : Walk A (len (x a)-1) (x a) r := by
          simpa only [← hroot,root] using iterateWalk f hedge (x a) (len (x a)-1)
        have pd (t : Fin g) (ht : A r (c t)) : a ∈ arc t (m+1) := by
          have whole := ((Walk.edge (hx a).2).append p).append (Walk.edge ht)
          have L : 0 < 1+(len (x a)-1)+1 := by omega
          have lenpos := pos (x a) (hx a).1
          have length_eq : 1+(len (x a)-1)+1 = len (x a)+1 := by omega
          have hm_small : m+1 < g := (Nat.add_le_add_right hm 1).trans_lt small
          have Lt : 1+(len (x a)-1)+1 < g :=
            length_eq ▸ (Nat.add_le_add_right hlen_m 1).trans_lt hm_small
          have h := no_shortcut hcycle hmin L Lt whole
          exact mem_arc.mpr ⟨h.1,h.2.trans (length_eq ▸ Nat.add_le_add_right hlen_m 1)⟩
        exact mem_inter.mpr ⟨pd j (hj ▸ hy),pd k (hk ▸ hz)⟩
      have hb := arc_inter_bound jk (show 0 < m+1 by omega)
        ((Nat.add_le_add_right hm 1).trans_lt small)
      exact (card_le_card hs).trans (Nat.le_of_lt_succ hb)
    · have hzero := not_nonempty_iff_eq_empty.mp hn
      simp [hzero]
  have hcount : g ≤ O.card := calc
    g = (univ : Finset (Fin g)).card := by simp
    _ = ∑ r ∈ O, (groups r).card := card_fibers univ O (fun i => root (x i))
      (fun i _ => root_mem (x i) (hx i).1)
    _ ≤ ∑ r ∈ O, (tree r).card := sum_le_sum (fun r _ => group_bound r)
    _ = O.card := (card_fibers O O root root_mem).symm
  omega

private theorem short_cycle [Fintype V] [Nonempty V] (hl : ∀ x, ¬ A x x)
    (out : ∀ x : V, ∃ y z, y ≠ z ∧ A x y ∧ A x z) :
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ)/2⌉₊ ∧
      2 ≤ k ∧ ∃ c : Fin k → V, Injective c ∧ ∀ i, A (c i) (c (finRotate k i)) := by
  classical
  have hy (x : V) : ∃ y, A x y := by obtain ⟨y,z,_,hy,_⟩ := out x; exact ⟨y,hy⟩
  choose f hf using hy
  have h : ∃ k, HasClosed A k := exists_closed f hf
  let g := Nat.find h
  have hg : HasClosed A g := Nat.find_spec h
  have hmin (k : ℕ) (hk : k < g) : ¬ HasClosed A k := fun he =>
    (Nat.not_le_of_lt hk) (Nat.find_min' h he)
  obtain ⟨h2,c,hc,hcycle⟩ := minimal_cycle hg hmin hl
  have gg := girth_bound h2 hc hcycle hmin out
  let n := Fintype.card V
  let k := ⌈(n : ℚ)/2⌉₊
  have he : (n : ℚ)/2 ≤ (k : ℚ) := Nat.le_ceil _
  have hh : n ≤ 2*k := by
    have H : (n : ℚ) ≤ 2*(k : ℚ) := by linarith
    exact_mod_cast H
  change 2*g ≤ n+1 at gg
  exact ⟨g,show g ≤ k by omega,h2,c,hc,hcycle⟩

end CHTwo

open OMA.S_opg_caccetta_haggkvist_conjecture in
theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1.H1 := by
  intro V _ _ G _ ho _ hd _
  have noLoop (x : V) : ¬ G.Adj x x := fun h => ho x x h h
  have twoNeighbors (x : V) : ∃ y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
    classical
    let N := Finset.univ.filter (G.Adj x)
    have hcard : N.card = 2 := hd x
    obtain ⟨y,z,hyz,he⟩ := Finset.card_eq_two.mp hcard
    have hy : y ∈ N := by simp [he]
    have hz : z ∈ N := by simp [he]
    exact ⟨y,z,hyz,(Finset.mem_filter.mp hy).2,(Finset.mem_filter.mp hz).2⟩
  exact CHTwo.short_cycle noLoop twoNeighbors
