import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H2_R1
import Mathlib
namespace SendovSmall
open Finset

def Outer {N : ℕ} (D A : ℕ) (d : Fin N → Fin N → ℕ) (x : Fin N) : Prop :=
  ∃ b : ℕ, b < 2*D ∧ ∀ y, x ≠ y → (d x y + 2*D - b) % (2*D) < D - A

def Turns {N : ℕ} (D A : ℕ) (d : Fin N → Fin N → ℕ) : Prop :=
  ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    let a := (d y z + 2*D - d x y) % (2*D)
    let b := (d z x + 2*D - d y z) % (2*D)
    let c := (d x y + 2*D - d z x) % (2*D)
    (A < a ∧ a < D ∧ A < b ∧ b < D ∧ A < c ∧ c < D) ∨
    (D < a ∧ a + A < 2*D ∧ D < b ∧ b + A < 2*D ∧ D < c ∧ c + A < 2*D)

variable {N D A : ℕ} {d : Fin N → Fin N → ℕ}

private def sw (D i j : ℕ) := (j + 2*D - i) % (2*D)

private lemma sw_cases {i j : ℕ} (hi : i < 2*D) (hj : j < 2*D) :
    (i ≤ j ∧ sw D i j = j-i) ∨ (j < i ∧ sw D i j = j+2*D-i) := by
  unfold sw
  rcases le_or_gt i j with h | h
  · left
    rw [show j+2*D-i = j-i+2*D by omega, Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact ⟨h,rfl⟩
  · right
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨h,rfl⟩

private lemma sw_reverse {i j : ℕ} (hi : i < 2*D) (hj : j < 2*D) :
    (sw D i j = 0 ∧ sw D j i = 0) ∨ sw D i j + sw D j i = 2*D := by
  have := sw_cases hi hj
  have := sw_cases hj hi
  omega

private lemma sw_chain {i j k : ℕ} (hi : i < 2*D) (hj : j < 2*D) (hk : k < 2*D)
    (lt : sw D i j + sw D j k < 2*D) :
    sw D i k = sw D i j + sw D j k := by
  have := sw_cases hi hj
  have := sw_cases hj hk
  have := sw_cases hi hk
  omega

private lemma sw_opp {i j k : ℕ} (hi : i < 2*D) (hj : j < 2*D) (hk : k < 2*D)
    (hop : i+D=j ∨ j+D=i) :
    (sw D i k < D → sw D k j + sw D i k = D) ∧
    (D < sw D i k → sw D j k + D = sw D i k) := by
  have := sw_cases hi hk
  have := sw_cases hk hj
  have := sw_cases hj hk
  omega

private lemma sep (hD : A < D) (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) {x y z : Fin N} (xy : x ≠ y) (xz : x ≠ z) :
    sw D (d x y) (d x z) < D-A ∨ D+A < sw D (d x y) (d x z) := by
  by_cases yz : y=z
  · subst z
    have := sw_cases (bd x y) (bd x y)
    omega
  have ht : (A < sw D (d y x) (d x z) ∧ sw D (d y x) (d x z) < D) ∨
      (D < sw D (d y x) (d x z) ∧ sw D (d y x) (d x z) + A < 2*D) := by
    rcases tri y x z xy.symm xz yz with h|h
    · exact .inl ⟨h.1,h.2.1⟩
    · exact .inr ⟨h.1,h.2.1⟩
  have := sw_opp (bd y x) (bd x y) (bd x z) (opp x y xy)
  have := sw_reverse (bd x y) (bd x z)
  omega

/-- At an interior vertex, the farthest backward ray from a given ray
must be more than two steps away, or all rays fit into a short arc. -/
private lemma far_back (hD : A < D) (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) {x y : Fin N} (xy : x ≠ y) (hx : ¬ Outer D A d x) :
    ∃ r, x ≠ r ∧ 2*A < sw D (d x r) (d x y) ∧ sw D (d x r) (d x y) < D-A := by
  let B := univ.filter (fun r => x ≠ r ∧ sw D (d x r) (d x y) < D-A)
  have by' : y ∈ B := mem_filter.mpr ⟨mem_univ _, xy, by
    have := sw_cases (bd x y) (bd x y)
    omega⟩
  obtain ⟨r, hr, hmax⟩ := B.exists_max_image (fun w => sw D (d x w) (d x y)) ⟨y,by'⟩
  obtain ⟨xr,rs⟩ := (mem_filter.mp hr).2
  refine ⟨r,xr,?_,rs⟩
  by_contra! hsmall
  apply hx
  refine ⟨d x r,bd _ _,?_⟩
  intro z xz
  change sw D (d x r) (d x z) < D-A
  rcases sep hD bd opp tri xz xy with back | forward
  · have le := hmax z (mem_filter.mpr ⟨mem_univ _,xz,back⟩)
    have := bd x y
    have := bd x z
    have := bd x r
    have := sw_cases (bd x r) (bd x y)
    have := sw_cases (bd x z) (bd x y)
    have := sw_cases (bd x r) (bd x z)
    omega
  · have := sw_reverse (bd x z) (bd x y)
    have := sw_chain (bd x r) (bd x y) (bd x z) (by omega)
    have := sep hD bd opp tri xr xz
    omega

private lemma gap (hD : A < D) (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) {x y z : Fin N} (xy : x ≠ y) (xz : x ≠ z) (hx : ¬ Outer D A d x)
    (short : sw D (d x y) (d x z) < D) :
    sw D (d x y) (d x z) + 3*A < D ∨ 2*A < sw D (d x y) (d x z) := by
  obtain ⟨r,xr,hlo,hhi⟩ := far_back hD bd opp tri xy hx
  have := sw_chain (bd x r) (bd x y) (bd x z) (by omega)
  have := sep hD bd opp tri xr xz
  omega

theorem interior_three (hD : A < D)
    (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) (small : D ≤ 3*A) (x y : Fin N)
    (xy : x ≠ y) : Outer D A d x := by
  by_contra hx
  obtain ⟨r,xr,lo,hi⟩ := far_back hD bd opp tri xy hx
  omega

private lemma turn_gap (hD : A < D) (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) {x y z : Fin N} (xy : x ≠ y) (yz : y ≠ z) (hy : ¬ Outer D A d y) :
    let a := sw D (d x y) (d y z)
    (a < D → 3*A < a ∨ a + 2*A < D) ∧
    (D < a → 3*A < 2*D-a ∨ 2*D-a + 2*A < D) := by
  dsimp only
  have hh := sw_opp (bd x y) (bd y x) (bd y z) (opp y x xy.symm)
  constructor
  · intro lt
    have := hh.1 lt
    have hpos : 0 < sw D (d x y) (d y z) := by
      by_contra! h
      have := sep hD bd opp tri yz xy.symm
      omega
    have := gap hD bd opp tri yz xy.symm hy (by omega)
    omega
  · intro gt
    have := hh.2 gt
    have lt : sw D (d x y) (d y z) < 2*D :=
      Nat.mod_lt _ (by omega)
    have := gap hD bd opp tri xy.symm yz hy (by omega)
    omega

private lemma sum_turns {i j k : ℕ} (hi : i < 2*D) (hj : j < 2*D) (hk : k < 2*D) :
    let s := sw D i j + sw D j k + sw D k i
    s = 0 ∨ s = 2*D ∨ s = 4*D := by
  have := sw_cases hi hj
  have := sw_cases hj hk
  have := sw_cases hk hi
  dsimp only
  omega

private lemma impossible {a b c : ℕ} (sm : 2*D ≤ 7*A)
    (ha : A < a ∧ a < D) (hb : A < b ∧ b < D) (hc : A < c ∧ c < D)
    (ga : 3*A < a ∨ a + 2*A < D)
    (gb : 3*A < b ∨ b + 2*A < D)
    (gc : 3*A < c ∨ c + 2*A < D) (sum : a+b+c = 2*D) : False := by
  omega

theorem interior (hA : 0 < A) (hD : A < D)
    (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) (small : 2*D ≤ 7*A) (x y z : Fin N)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Outer D A d x ∨ Outer D A d y ∨ Outer D A d z := by
  by_contra! no
  obtain ⟨hx,hy,hz⟩ := no
  have ga := turn_gap hD bd opp tri xy yz hy
  have gb := turn_gap hD bd opp tri yz xz.symm hz
  have gc := turn_gap hD bd opp tri xz.symm xy hx
  have hs := sum_turns (bd x y) (bd y z) (bd z x)
  let a := sw D (d x y) (d y z)
  let b := sw D (d y z) (d z x)
  let c := sw D (d z x) (d x y)
  change a+b+c = 0 ∨ a+b+c = 2*D ∨ a+b+c = 4*D at hs
  have ht := tri x y z xy yz xz
  change (A < a ∧ a < D ∧ A < b ∧ b < D ∧ A < c ∧ c < D) ∨
    (D < a ∧ a + A < 2*D ∧ D < b ∧ b + A < 2*D ∧ D < c ∧ c + A < 2*D) at ht
  rcases ht with ⟨al,au,bl,bu,cl,cu⟩ | ⟨al,au,bl,bu,cl,cu⟩
  · exact impossible (a := a) (b := b) (c := c) small ⟨al,au⟩ ⟨bl,bu⟩ ⟨cl,cu⟩
      (ga.1 au) (gb.1 bu) (gc.1 cu) (by omega)
  · exact impossible (a := 2*D-a) (b := 2*D-b) (c := 2*D-c) small
      (by omega) (by omega) (by omega) (ga.2 al) (gb.2 bl) (gc.2 cl) (by omega)

private theorem exterior_mod {k m : ℕ} (hk : k < m + m) :
    k % m = k ∨ k % m + m = k := by
  by_cases h : k < m
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ k), Nat.mod_eq_of_lt (by omega : k - m < m)]
    omega

theorem exterior (hA : 0 < A) (hD : A < D)
    (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (T : Finset (Fin N)) (ht : ∀ x ∈ T, Outer D A d x) :
    T.card * (A+1) ≤ 2*D := by
  classical
  choose! b hb he using (show ∀ x ∈ T, ∃ a : ℕ, a < 2*D ∧
      ∀ y, x ≠ y → (d x y + 2*D - a) % (2*D) < D - A from ht)
  let f : Fin N × ℕ → ℕ := fun p => (b p.1 + p.2) % (2*D)
  have inj : Set.InjOn f (↑(T ×ˢ range (A+1))) := by
    rintro ⟨x, i⟩ hx ⟨y, j⟩ hy eq
    obtain ⟨hx, hi⟩ := mem_product.mp hx
    obtain ⟨hy, hj⟩ := mem_product.mp hy
    have bx := hb x hx
    have by' := hb y hy
    change i ∈ range (A+1) at hi
    change j ∈ range (A+1) at hj
    rw [mem_range] at hi hj
    change (b x + i) % (2*D) = (b y + j) % (2*D) at eq
    have mi := exterior_mod (show b x + i < 2*D + 2*D by omega)
    have mj := exterior_mod (show b y + j < 2*D + 2*D by omega)
    by_cases h : x = y
    · subst y
      have : i = j := by omega
      rw [this]
    · have hxy := he x hx y h
      have hyx := he y hy x (Ne.symm h)
      have ho := opp x y h
      have db := bd x y
      have db' := bd y x
      have mx := exterior_mod (show d x y + 2*D - b x < 2*D + 2*D by omega)
      have my := exterior_mod (show d y x + 2*D - b y < 2*D + 2*D by omega)
      omega
  have sub : (T ×ˢ range (A+1)).image f ⊆ range (2*D) := by
    intro k hk
    obtain ⟨p, _, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  simpa only [card_image_of_injOn inj, card_product, card_range] using card_le_card sub

theorem bound {n N K M D A : ℕ} (hn : 3 ≤ n) (hs : n ≤ 4)
    (hN : N = 2^(n-1)+1) (hK : K = 2*n-1) (hM : M = N*N+1)
    (hD : D = K*M) (hA : A = 2*M) (d : Fin N → Fin N → ℕ)
    (bd : ∀ x y, d x y < 2*D)
    (opp : ∀ x y, x ≠ y → d y x + D = d x y ∨ d x y + D = d y x)
    (tri : Turns D A d) : False := by
  classical
  rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl <;>
    norm_num at hN hK <;> norm_num [hN] at hM <;> norm_num [hK,hM] at hA hD
  · have allOuter (x : Fin N) (_ : x ∈ (univ : Finset (Fin N))) : Outer D A d x := by
      let a : Fin N := ⟨0, by omega⟩
      let b : Fin N := ⟨1, by omega⟩
      by_cases hx : x = a
      · subst x
        exact interior_three (by omega) bd opp tri (by omega) a b (by simp [a,b])
      · exact interior_three (by omega) bd opp tri (by omega) x a hx
    have h := exterior (by omega) (by omega) bd opp univ allOuter
    rw [card_univ, Fintype.card_fin, hA] at h
    omega
  · let T := univ.filter (Outer D A d)
    let V := univ \ T
    have count : V.card = N - T.card := by
      unfold V
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have et := exterior (A := A) (by omega) (by omega) bd opp T (fun _ h => (mem_filter.mp h).2)
    rw [hA] at et
    have vv : 2 < V.card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
    have cx := card_erase_of_mem hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (V.erase x).card by omega)
    have cy := card_erase_of_mem hy
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((V.erase x).erase y).card by omega)
    obtain ⟨yx,hy'⟩ := mem_erase.mp hy
    obtain ⟨zy,hz'⟩ := mem_erase.mp hz
    obtain ⟨zx,hz''⟩ := mem_erase.mp hz'
    have bad (t : Fin N) (ht : t ∈ V) : ¬ Outer D A d t :=
      fun hp => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ _,hp⟩)
    rcases interior (by omega) (by omega) bd opp tri (by omega) x y z yx.symm zy.symm zx.symm
        with h | h | h
    · exact bad x hx h
    · exact bad y hy' h
    · exact bad z hz'' h

end SendovSmall

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H2_R1.H1 := by
  exact @SendovSmall.bound
