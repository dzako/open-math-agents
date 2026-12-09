import OMAStatements.S_mo_139394

namespace OMA.S_mo_139394

open Filter Set
open scoped ENNReal Topology Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]


structure Cone (K : Set V) : Prop where
  zero_mem : (0 : V) ∈ K
  add_mem {x y : V} : x ∈ K → y ∈ K → x + y ∈ K
  smul_mem {r : ℝ} {x : V} : 0 ≤ r → x ∈ K → r • x ∈ K

theorem cone_of_pointed (K : PointedCone ℝ V) : Cone (K : Set V) where
  zero_mem := K.zero_mem
  add_mem := K.add_mem
  smul_mem := K.smul_mem

theorem box_mink_iff {K L : Set V} (hK : Cone K) (hL : Cone L)
    {x y : V} {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    box (mink K L) x y a b ↔ ∃ x₁ x₂ y₁ y₂ : V,
      x₁+x₂=x ∧ y₁+y₂=y ∧ x₁∈K ∧ x₂∈L ∧ y₁∈K ∧ y₂∈L ∧
      box K x₁ y₁ a b ∧ box L x₂ y₂ a b := by
  constructor
  · rintro ⟨⟨u₁, hu₁, u₂, hu₂, hu⟩, ⟨v₁, hv₁, v₂, hv₂, hv⟩⟩
    let d := b-a
    have hd : 0 < d := sub_pos.mpr hab
    let Y := fun (u v : V) => d⁻¹ • (u+v)
    let X := fun (u v : V) => u + a • Y u v
    have hY (u v : V) : d • Y u v = u+v := by simp [Y, smul_smul, hd.ne']
    have piece {A : Set V} (hA : Cone A) {u v : V} (hu' : u ∈ A) (hv' : v ∈ A) :
        X u v ∈ A ∧ Y u v ∈ A ∧ box A (X u v) (Y u v) a b := by
      have hy : Y u v ∈ A := hA.smul_mem (inv_nonneg.mpr hd.le) (hA.add_mem hu' hv')
      refine ⟨hA.add_mem hu' (hA.smul_mem ha.le hy), hy, ?_, ?_⟩
      · simpa [X] using hu'
      · have e : b • Y u v - X u v = d • Y u v - u := by
          dsimp only [d, X]
          rw [sub_smul]
          abel
        simpa [e,hY] using hv'
    have hy : Y u₁ v₁ + Y u₂ v₂ = y := by
      change d⁻¹ • (u₁+v₁) + d⁻¹ • (u₂+v₂) = y
      rw [← smul_add, show (u₁+v₁)+(u₂+v₂) = (u₁+u₂)+(v₁+v₂) by abel, hu, hv,
        show (x - a • y) + (b • y - x) = d • y by dsimp only [d]; rw [sub_smul]; abel,
        smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    have hx : X u₁ v₁ + X u₂ v₂ = x := by
      calc
        _ = (u₁+u₂) + a • (Y u₁ v₁ + Y u₂ v₂) := by dsimp only [X]; rw [smul_add]; abel
        _ = x := by rw [hy, hu, sub_add_cancel]
    obtain ⟨hx₁,hy₁,hw₁⟩ := piece hK hu₁ hv₁
    obtain ⟨hx₂,hy₂,hw₂⟩ := piece hL hu₂ hv₂
    exact ⟨_,_,_,_,hx,hy,hx₁,hx₂,hy₁,hy₂,hw₁,hw₂⟩
  · rintro ⟨x₁,x₂,y₁,y₂,rfl,rfl,_,_,_,_,⟨hp₁,hq₁⟩,⟨hp₂,hq₂⟩⟩
    constructor
    · refine ⟨_,hp₁,_,hp₂,?_⟩
      rw [smul_add]
      abel
    · refine ⟨_,hq₁,_,hq₂,?_⟩
      rw [smul_add]
      abel

theorem dist_finite_iff {K : Set V} {x y : V} :
    hilbertDist K x y ≠ ⊤ ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ box K x y a b := by
  constructor
  · intro hn
    by_contra h
    apply hn
    apply top_unique
    apply le_sInf
    rintro r ⟨a,b,ha,hab,hw,rfl⟩
    exact (h ⟨a,b,ha,hab,hw⟩).elim
  · rintro ⟨a,b,ha,hab,hw⟩
    apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.log (b/a)))
    exact sInf_le ⟨a,b,ha,hab,hw,rfl⟩

theorem dist_at_extrema {K : Set V} {x y : V} {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hends : ∀ a b : ℝ, box K x y a b ↔ a ≤ m ∧ M ≤ b) :
    hilbertDist K x y = ENNReal.ofReal (Real.log (M/m)) := by
  have hM := hm.trans_le hmM
  apply le_antisymm
  · have hdiv : ContinuousAt (fun t : ℝ => t/m) M := continuousAt_id.div_const m
    have hlog : ContinuousAt (fun t : ℝ => Real.log (t/m)) M := hdiv.log (div_pos hM hm).ne'
    have cont : ContinuousAt (fun t : ℝ => ENNReal.ofReal (Real.log (t/m))) M :=
      ENNReal.continuous_ofReal.continuousAt.comp hlog
    apply ge_of_tendsto (cont.continuousWithinAt (s := Ioi M))
    filter_upwards [self_mem_nhdsWithin (a := M) (s := Ioi M)] with b hb
    exact sInf_le ⟨m,b,hm,hmM.trans_lt hb,(hends m b).2 ⟨le_rfl, le_of_lt hb⟩,rfl⟩
  · apply le_sInf
    rintro _ ⟨a,b,ha,hab,hw,rfl⟩
    obtain ⟨ham,hMb⟩ := (hends a b).1 hw
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos hM hm)
      (div_le_div₀ (ha.trans hab).le hMb ha ham))

theorem exp_dist_at_extrema {K : Set V} {x y : V} {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hends : ∀ a b : ℝ, box K x y a b ↔ a ≤ m ∧ M ≤ b) :
    Real.exp (hilbertDist K x y).toReal = M/m := by
  rw [dist_at_extrema hm hmM hends, ENNReal.toReal_ofReal (Real.log_nonneg ((one_le_div hm).2 hmM)),
    Real.exp_log (div_pos (hm.trans_le hmM) hm)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def lowSet (K : PointedCone ℝ E) (x y : E) : Set ℝ := {s | x - s • y ∈ K}
def highSet (K : PointedCone ℝ E) (x y : E) : Set ℝ := {t | t • y - x ∈ K}
noncomputable def low (K : PointedCone ℝ E) (x y : E) : ℝ := sSup (lowSet K x y)
noncomputable def high (K : PointedCone ℝ E) (x y : E) : ℝ := sInf (highSet K x y)

lemma order_bounds {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient) {x y : E}
    (hy : y ∈ K) (hy0 : y ≠ 0) {s t : ℝ} (hs : s ∈ lowSet K x y) (ht : t ∈ highSet K x y) :
    s ≤ t := by
  by_contra! h
  have hmem := K.add_mem hs ht
  have hab : (s-t) • (-y) ∈ K := by
    convert hmem using 1
    module
  exact hK y hy hy0 ((K.smul_mem_iff (sub_pos.mpr h)).mp hab)

theorem extrema {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {x y : E} (hy : y ∈ K) (hy0 : y ≠ 0)
    {s t : ℝ} (hs : s ∈ lowSet K x y) (ht : t ∈ highSet K x y) :
    IsGreatest (lowSet K x y) (low K x y) ∧ IsLeast (highSet K x y) (high K x y) := by
  have cl : IsClosed (lowSet K x y) := hc.preimage (by fun_prop : Continuous (fun r : ℝ => x - r • y))
  have ch : IsClosed (highSet K x y) := hc.preimage (by fun_prop : Continuous (fun r : ℝ => r • y - x))
  have bl : BddAbove (lowSet K x y) := ⟨t, fun _ h => order_bounds hK hy hy0 h ht⟩
  have bh : BddBelow (highSet K x y) := ⟨s, fun _ h => order_bounds hK hy hy0 hs h⟩
  exact ⟨⟨cl.csSup_mem ⟨s,hs⟩ bl, fun _ h => le_csSup bl h⟩,
    ⟨ch.csInf_mem ⟨t,ht⟩ bh, fun _ h => csInf_le bh h⟩⟩

theorem sharp_box {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {x y : E} (hy : y ∈ K) (hy0 : y ≠ 0)
    {s t : ℝ} (hpos : 0 < s) (hs : s ∈ lowSet K x y) (ht : t ∈ highSet K x y) :
    0 < low K x y ∧ low K x y ≤ high K x y ∧
    ∀ a b : ℝ, (a ∈ lowSet K x y ∧ b ∈ highSet K x y) ↔ a ≤ low K x y ∧ high K x y ≤ b := by
  obtain ⟨hl,hh⟩ := extrema hK hc hy hy0 hs ht
  refine ⟨hpos.trans_le (hl.2 hs), order_bounds hK hy hy0 hl.1 hh.1, fun a b => ?_⟩
  constructor
  · exact fun h => ⟨hl.2 h.1, hh.2 h.2⟩
  · rintro ⟨ha,hb⟩
    constructor
    · have h := K.add_mem hl.1 (K.smul_mem (sub_nonneg.mpr ha) hy)
      change x - a • y ∈ K
      convert h using 1
      module
    · have h := K.add_mem hh.1 (K.smul_mem (sub_nonneg.mpr hb) hy)
      change b • y - x ∈ K
      convert h using 1
      module

theorem ratio_recover {m M : ℝ} (hm : 0 < m) (h : m < M) :
    let R := M/m
    let S := (M+1)/(m+1)
    S < R ∧ (S-1)/(R-S)=m ∧ R*((S-1)/(R-S))=M := by
  dsimp only
  have hm1 : 0 < m+1 := by linarith
  have hs : (M+1)/(m+1) < M/m := (div_lt_div_iff₀ hm1 hm).2 (by nlinarith)
  have hd := sub_ne_zero.mpr hs.ne'
  have he : ((M+1)/(m+1)-1)/(M/m-(M+1)/(m+1)) = m := by
    apply (div_eq_iff hd).2
    field_simp
    ring
  exact ⟨hs, he, by rw [he, div_mul_cancel₀ _ hm.ne']⟩

theorem proportional_of_equal {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient)
    {x y : E} {m : ℝ} (hlo : x - m • y ∈ K) (hhi : m • y - x ∈ K) :
    x = m • y := by
  apply sub_eq_zero.mp
  by_contra hn
  have hneg : -(x - m • y) ∈ K := by rwa [neg_sub]
  exact hK _ hlo hn hneg

theorem box_smul {K : PointedCone ℝ E} {y : E} (hy : y ∈ K) {a b c : ℝ}
    (ha : a ≤ c) (hb : c ≤ b) :
    c • y - a • y ∈ K ∧ b • y - c • y ∈ K := by
  simp only [← sub_smul]
  exact ⟨K.smul_mem (sub_nonneg.mpr ha) hy, K.smul_mem (sub_nonneg.mpr hb) hy⟩

theorem measuredBox_iff {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient)
    (hc : IsClosed (K : Set E)) {x y : E} (hy : y ∈ K) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    box (K : Set E) x y a b ↔ measuredBox (hilbertDist (K : Set E)) x y a b := by
  have hprop : (∃ c : ℝ, x = c • y ∧ a ≤ c ∧ c ≤ b) → box (K : Set E) x y a b := by
    rintro ⟨c,rfl,ha',hb'⟩
    exact box_smul hy ha' hb'
  by_cases hf : hilbertDist (K : Set E) x y ≠ ⊤
  · obtain ⟨s,t,hs,_,hb⟩ := dist_finite_iff.mp hf
    by_cases hy0 : y = 0
    · have hz : x = 0 := by
        apply sub_eq_zero.mp
        have hlo : x - (0:E) ∈ K := by simpa [hy0] using hb.1
        have hhi : (0:E) - x ∈ K := by simpa [hy0] using hb.2
        have : x = (0:ℝ) • y := proportional_of_equal hK (by simpa using hlo) (by simpa using hhi)
        simpa [hy0] using this
      have hp : ∃ c : ℝ, x = c • y ∧ a ≤ c ∧ c ≤ b :=
        ⟨a, by simp [hz,hy0], le_rfl, hab.le⟩
      exact ⟨fun _ => Or.inl hp, fun _ => hprop hp⟩
    obtain ⟨hm,hmM,hcrit⟩ := sharp_box hK hc hy hy0 hs hb.1 hb.2
    let m := low K x y
    let M := high K x y
    have hends (u v : ℝ) : box (K : Set E) x y u v ↔ u ≤ m ∧ M ≤ v := hcrit u v
    have hshift (u v : ℝ) : box (K : Set E) (x+y) y u v ↔ u ≤ m+1 ∧ M+1 ≤ v := by
      have hl : x+y-u • y = x-(u-1) • y := by module
      have hh : v • y-(x+y) = (v-1) • y-x := by module
      change (x+y-u • y ∈ K ∧ v • y-(x+y) ∈ K) ↔ _
      rw [hl,hh]
      change box (K : Set E) x y (u-1) (v-1) ↔ _
      rw [hends]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    have hr := exp_dist_at_extrema hm hmM hends
    have hs' := exp_dist_at_extrema (show 0 < m+1 by dsimp [m]; linarith)
      (show m+1 ≤ M+1 by dsimp [m,M]; linarith) hshift
    change Real.exp (hilbertDist (K : Set E) x y).toReal = M/m at hr
    change Real.exp (hilbertDist (K : Set E) (x+y) y).toReal = (M+1)/(m+1) at hs'
    unfold measuredBox
    dsimp only
    rw [hr,hs']
    rcases (show m ≤ M from hmM).eq_or_lt with he | hlt
    · have bm := (hends m m).2 ⟨le_rfl, he.ge⟩
      have eqP := proportional_of_equal hK bm.1 bm.2
      have hz : M/m = 1 := by rw [← he, div_self hm.ne']
      have hz' : (M+1)/(m+1) = 1 := by
        rw [← he, div_self]
        dsimp [m]
        linarith
      rw [hz,hz']
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := (hends a b).1 h
        exact Or.inl ⟨m,eqP,h₁, he ▸ h₂⟩
      · rintro (hp | ⟨_, hfalse, _⟩)
        · exact hprop hp
        · exact False.elim ((lt_irrefl _ ) hfalse)
    · obtain ⟨hSR,hlo,hhi⟩ := ratio_recover (show 0 < m from hm) hlt
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := (hends a b).1 h
        exact Or.inr ⟨hf,hSR,hlo.symm ▸ h₁,hhi.symm ▸ h₂⟩
      · rintro (hp | ⟨_, _, h₁, h₂⟩)
        · exact hprop hp
        · exact (hends a b).2 ⟨h₁.trans_eq hlo, hhi.symm.trans_le h₂⟩
  · constructor
    · exact fun h => False.elim (hf (dist_finite_iff.mpr ⟨a,b,ha,hab,h⟩))
    · rintro (hp | ⟨hft,_⟩)
      · exact hprop hp
      · exact False.elim (hf hft)

private theorem add_cone_interior {K : Set E} (hK : Cone K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ interior K) : x+y ∈ interior K := by
  have hs : K+K ⊆ K := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact hK.add_mem hu hv
  exact interior_mono hs (subset_interior_add_right (add_mem_add hx hy))

private theorem smul_cone_interior {K : Set E} (hK : Cone K) {a : ℝ} (ha : 0 < a)
    {x : E} (hx : x ∈ interior K) : a • x ∈ interior K := by
  have hs : a • K ⊆ K := by
    rintro _ ⟨u,hu,rfl⟩
    exact hK.smul_mem ha.le hu
  apply interior_mono hs
  rw [interior_smul₀ ha.ne']
  exact smul_mem_smul_set hx

theorem interior_mink_decomp {K L : Set E} (hK : Cone K) (hL : Cone L)
    (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    {y : E} (hy : y ∈ interior (mink K L)) :
    ∃ y₁ ∈ interior K, ∃ y₂ ∈ interior L, y₁+y₂=y := by
  obtain ⟨k,hk⟩ := hKi
  obtain ⟨l,hl⟩ := hLi
  have hc : Continuous (fun t : ℝ => y-t • (k+l)) := by fun_prop
  have hlim : Tendsto (fun t : ℝ => y-t • (k+l)) (𝓝[>] 0) (𝓝 y) := by
    simpa only [zero_smul, sub_zero] using ((hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)).tendsto
  have hev := hlim.eventually (mem_interior_iff_mem_nhds.mp hy)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,htK⟩ := (hpos.and hev).exists
  obtain ⟨u,hu,v,hv,hs⟩ := htK
  refine ⟨u+t•k,add_cone_interior hK hu (smul_cone_interior hK ht hk),
    v+t•l,add_cone_interior hL hv (smul_cone_interior hL ht hl), ?_⟩
  calc
    _ = (u+v)+t•(k+l) := by rw [smul_add]; abel
    _ = y := by rw [hs, sub_add_cancel]

def interiorDecomp (K L : Set E) (x y : E) (a b : ℝ) : Prop :=
  ∃ x₁ x₂ y₁ y₂ : E, x₁+x₂=x ∧ y₁+y₂=y ∧ x₁ ∈ interior K ∧ x₂ ∈ interior L ∧
    y₁ ∈ interior K ∧ y₂ ∈ interior L ∧ box K x₁ y₁ a b ∧ box L x₂ y₂ a b

theorem interiorDecomp_implies_box {K L : Set E} (hK : Cone K) (hL : Cone L)
    {x y : E} {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : interiorDecomp K L x y a b) :
    box (mink K L) x y a b := by
  obtain ⟨u,v,w,z,hx,hy,hu,hv,hw,hz,hw₁,hw₂⟩ := h
  exact (box_mink_iff hK hL ha hab).2 ⟨u,v,w,z,hx,hy,interior_subset hu,interior_subset hv,
    interior_subset hw,interior_subset hz,hw₁,hw₂⟩

theorem interior_split_upper {K L : Set E} (hK : Cone K) (hL : Cone L)
    (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    {x y : E} (hy : y ∈ interior (mink K L)) {a b b' : ℝ}
    (ha : 0 < a) (hab : a < b) (hbb : b < b') (hw : box (mink K L) x y a b) :
    interiorDecomp K L x y a b' := by
  obtain ⟨x₁,x₂,y₁,y₂,hx,hy',_,_,hy₁,hy₂,hw₁,hw₂⟩ := (box_mink_iff hK hL ha hab).1 hw
  obtain ⟨z₁,hz₁,z₂,hz₂,hz⟩ := interior_mink_decomp hK hL hKi hLi hy
  let Y := fun (v z : E) => (b'-a)⁻¹ • ((b-a) • v + (b'-b) • z)
  let X := fun (u v z : E) => (u-a•v) + a • Y v z
  have hd : 0 < b'-a := sub_pos.mpr (hab.trans hbb)
  have hY (v z : E) : (b'-a) • Y v z = (b-a) • v + (b'-b) • z := by simp [Y,smul_smul,hd.ne']
  have piece {A : Set E} (hA : Cone A) {u v z : E} (hv : v ∈ A)
      (hz : z ∈ interior A) (h : box A u v a b) :
      X u v z ∈ interior A ∧ Y v z ∈ interior A ∧ box A (X u v z) (Y v z) a b' := by
    have hI : Y v z ∈ interior A := smul_cone_interior hA (inv_pos.mpr hd)
      (add_cone_interior hA (hA.smul_mem (sub_nonneg.mpr hab.le) hv)
        (smul_cone_interior hA (sub_pos.mpr hbb) hz))
    refine ⟨add_cone_interior hA h.1 (smul_cone_interior hA ha hI), hI, ?_, ?_⟩
    · simpa [X] using h.1
    · have he : b' • Y v z-X u v z = (b'-a) • Y v z-(u-a•v) := by
        dsimp only [X]
        rw [sub_smul]
        abel
      rw [he,hY,show (b-a) • v + (b'-b) • z - (u-a•v) = (b•v-u)+(b'-b)•z by module]
      exact hA.add_mem h.2 (hA.smul_mem (sub_nonneg.mpr hbb.le) (interior_subset hz))
  have hys : Y y₁ z₁ + Y y₂ z₂ = y := by
    dsimp only [Y]
    rw [← smul_add, show (b-a) • y₁ + (b'-b) • z₁ + ((b-a) • y₂ + (b'-b) • z₂) =
      (b-a) • (y₁+y₂) + (b'-b) • (z₁+z₂) by module,hy',hz,← add_smul,
      show b-a+(b'-b)=b'-a by ring, smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  have hxs : X x₁ y₁ z₁ + X x₂ y₂ z₂ = x := by
    dsimp only [X]
    rw [show x₁ - a • y₁ + a • Y y₁ z₁ + (x₂ - a • y₂ + a • Y y₂ z₂) =
      (x₁+x₂) - a • (y₁+y₂) + a • (Y y₁ z₁ + Y y₂ z₂) by module, hx,hy',hys,sub_add_cancel]
  obtain ⟨hx₁',hy₁',hw₁'⟩ := piece hK hy₁ hz₁ hw₁
  obtain ⟨hx₂',hy₂',hw₂'⟩ := piece hL hy₂ hz₂ hw₂
  exact ⟨_,_,_,_,hxs,hys,hx₁',hx₂',hy₁',hy₂',hw₁',hw₂'⟩

noncomputable def interiorHilbert (K L : Set E) (x y : E) : ℝ≥0∞ :=
  sInf {r | ∃ a b : ℝ, 0<a ∧ a<b ∧ interiorDecomp K L x y a b ∧ r=ENNReal.ofReal (Real.log (b/a))}

theorem hilbertDist_eq_interiorHilbert {K L : Set E} (hK : Cone K) (hL : Cone L)
    (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    {x y : E} (hy : y ∈ interior (mink K L)) :
    hilbertDist (mink K L) x y = interiorHilbert K L x y := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨a,b,ha,hab,hw,rfl⟩
    exact sInf_le ⟨a,b,ha,hab,interiorDecomp_implies_box hK hL ha hab hw,rfl⟩
  · apply le_sInf
    rintro _ ⟨a,b,ha,hab,hw,rfl⟩
    have hd : ContinuousAt (fun t : ℝ => t/a) b := continuousAt_id.div_const a
    have hl := hd.log (div_pos (ha.trans hab) ha).ne'
    have hc : ContinuousAt (fun t : ℝ => ENNReal.ofReal (Real.log (t/a))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp hl
    apply ge_of_tendsto (hc.continuousWithinAt (s:=Ioi b))
    filter_upwards [self_mem_nhdsWithin (a:=b) (s:=Ioi b)] with t ht
    exact sInf_le ⟨a,t,ha,hab.trans ht,interior_split_upper hK hL hKi hLi hy ha hab ht hw,rfl⟩

private theorem decomposition_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B K L : Set E} {d₁ d₂ : E → E → ℝ≥0∞} {x y : E} {a b : ℝ}
    (h₁ : ∀ u ∈ A, ∀ v ∈ A, box K u v a b ↔ measuredBox d₁ u v a b)
    (h₂ : ∀ u ∈ B, ∀ v ∈ B, box L u v a b ↔ measuredBox d₂ u v a b) :
    (∃ u v w z : E, u+v=x ∧ w+z=y ∧ u∈A ∧ v∈B ∧ w∈A ∧ z∈B ∧ box K u w a b ∧ box L v z a b)
      ↔ splitTest A B d₁ d₂ x y a b := by
  constructor
  · rintro ⟨u,v,w,z,hx,hy,hu,hv,hw,hz,hp,hq⟩
    exact ⟨u,v,w,z,hx,hy,hu,hv,hw,hz,(h₁ u hu w hw).1 hp,(h₂ v hv z hz).1 hq⟩
  · rintro ⟨u,v,w,z,hx,hy,hu,hv,hw,hz,hp,hq⟩
    exact ⟨u,v,w,z,hx,hy,hu,hv,hw,hz,(h₁ u hu w hw).2 hp,(h₂ v hv z hz).2 hq⟩

private theorem inf_congr_boxes (P Q : ℝ → ℝ → Prop)
    (h : ∀ a b : ℝ, 0 < a → a < b → (P a b ↔ Q a b)) :
    sInf {r : ℝ≥0∞ | ∃ a b : ℝ, 0<a ∧ a<b ∧ P a b ∧ r=ENNReal.ofReal (Real.log (b/a))} =
    sInf {r : ℝ≥0∞ | ∃ a b : ℝ, 0<a ∧ a<b ∧ Q a b ∧ r=ENNReal.ofReal (Real.log (b/a))} := by
  congr 1
  ext r
  constructor
  · rintro ⟨a,b,ha,hab,hw,rfl⟩
    exact ⟨a,b,ha,hab,(h a b ha hab).1 hw,rfl⟩
  · rintro ⟨a,b,ha,hab,hw,rfl⟩
    exact ⟨a,b,ha,hab,(h a b ha hab).2 hw,rfl⟩

private theorem interior_measured {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : PointedCone ℝ E} (hK : K.toConvexCone.Salient) (hc : IsClosed (K : Set E))
    {d : E → E → ℝ≥0∞}
    (hd : ∀ u ∈ interior (K : Set E), ∀ v ∈ interior (K : Set E), d u v = hilbertDist (K : Set E) u v)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ u ∈ interior (K : Set E), ∀ v ∈ interior (K : Set E), box (K : Set E) u v a b ↔ measuredBox d u v a b := by
  intro u hu v hv
  rw [measuredBox_iff hK hc (interior_subset hv) ha hab]
  have huv := add_cone_interior (cone_of_pointed K) (interior_subset hu) hv
  simp only [measuredBox,hd u hu v hv,hd (u+v) huv v hv]

end OMA.S_mo_139394

open OMA.S_mo_139394 Set

theorem OMA.solution : type_of% @OMA.S_mo_139394.main := by
  intro E _ _ _ K L hK hL hKc hLc x y _ _
  have hck := cone_of_pointed K
  have hcl := cone_of_pointed L
  constructor
  · apply inf_congr_boxes
    intro a b ha hab
    apply (box_mink_iff hck hcl ha hab).trans
    exact decomposition_iff (fun _ _ _ hv => measuredBox_iff hK hKc hv ha hab)
      (fun _ _ _ hv => measuredBox_iff hL hLc hv ha hab)
  · intro hKi hLi hy d₁ d₂ hd₁ hd₂
    rw [hilbertDist_eq_interiorHilbert hck hcl hKi hLi hy]
    apply inf_congr_boxes
    intro a b ha hab
    exact decomposition_iff (interior_measured hK hKc hd₁ ha hab) (interior_measured hL hLc hd₂ ha hab)
