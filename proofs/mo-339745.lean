import OMAStatements.S_mo_339745
import Mathlib

namespace OMA.Aux339745

open Filter Set Finset Real
open scoped Topology

noncomputable def wt (n : ℕ) : ℝ := (1/2:ℝ)^n
noncomputable def tooth (n : ℕ) (x : ℝ) : ℝ := wt n * |Real.sin ((8:ℝ)^n*x*Real.pi)|
noncomputable def e (x : ℝ) : ℝ := -(∑' n, tooth n x)

lemma wsum : Summable wt := summable_geometric_of_lt_one (by norm_num) (by norm_num)
lemma tooth_nonneg (n : ℕ) (x : ℝ) : 0≤tooth n x := by unfold tooth wt; positivity
lemma tooth_le (n : ℕ) (x : ℝ) : tooth n x≤wt n := by
  unfold tooth
  apply mul_le_of_le_one_right (by unfold wt; positivity) (Real.abs_sin_le_one _)

lemma esum (x : ℝ) : Summable (fun n => tooth n x) :=
  .of_nonneg_of_le (fun n => tooth_nonneg n x) (fun n => tooth_le n x) wsum

lemma cont_e : Continuous e := by
  apply Continuous.neg
  apply continuous_tsum (u:=wt) _ wsum
  swap
  · intro n
    unfold tooth
    fun_prop
  · intro n x
    simpa [Real.norm_eq_abs,abs_of_nonneg (tooth_nonneg ..)] using tooth_le n x

lemma tooth_lip (n : ℕ) (x y : ℝ) :
    tooth n x-tooth n y ≤ Real.pi*4^n* |x-y| := by
  let a := (8:ℝ)^n*x*Real.pi
  let b := (8:ℝ)^n*y*Real.pi
  have hh : |Real.sin a|-|Real.sin b|≤|a-b| :=
    (abs_sub_abs_le_abs_sub ..).trans (Real.abs_sin_sub_sin_le ..)
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤wt n by unfold wt; positivity)
  have he : a-b=(8:ℝ)^n*(x-y)*Real.pi := by dsimp [a,b]; ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (show 0≤(8:ℝ)^n by positivity),abs_of_pos Real.pi_pos] at hm
  have hp : wt n*(8:ℝ)^n=4^n := by unfold wt; rw [← mul_pow]; norm_num
  change wt n* |Real.sin a|-wt n* |Real.sin b|≤_
  nlinarith only [hm,congrArg (fun q => q* |x-y| *Real.pi) hp]

def grid (n : ℕ) (x : ℝ) : Prop := ∃ k : ℤ, (8:ℝ)^n*x=k

lemma grid_up {n : ℕ} {x : ℝ} (h : grid n x) (k : ℕ) : grid (k+n) x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨8^k*i,?_⟩
  push_cast
  rw [pow_add,mul_assoc,hi]

lemma tooth_grid {n : ℕ} {x : ℝ} (hg : grid n x) : tooth n x = 0 := by
  obtain ⟨i,hi⟩ := hg
  simp [tooth,hi,Real.sin_int_mul_pi]

lemma tooth_near {n : ℕ} {x : ℝ} (hg : grid n x) {y : ℝ}
    (hy : |y-x|<1/(2*(8:ℝ)^n)) :
    2*4^n* |y-x|≤tooth n y := by
  obtain ⟨i,hi⟩ := hg
  let z := (8:ℝ)^n*(y-x)*Real.pi
  have hz : |z| = (8:ℝ)^n* |y-x| *Real.pi := by
    simp [z,abs_mul,abs_of_pos Real.pi_pos]
  have hh := (lt_div_iff₀ (by positivity)).mp hy
  have hs := Real.mul_abs_le_abs_sin (x:=z) (by rw [hz]; nlinarith [mul_le_mul_of_nonneg_right hh.le Real.pi_pos.le])
  have hsy : (8:ℝ)^n*y*Real.pi = z+i*Real.pi := by dsimp [z]; rw [← hi];ring
  have he : |Real.sin ((8:ℝ)^n*y*Real.pi)|=|Real.sin z| := by
    simp [hsy,Real.sin_add_int_mul_pi,abs_mul]
  have hpi : 2/Real.pi* |z|=2*(8:ℝ)^n* |y-x| := by rw [hz]; field_simp
  rw [hpi] at hs
  unfold tooth
  rw [he]
  have hp : wt n*(8:ℝ)^n=4^n := by unfold wt; rw [← mul_pow]; norm_num
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0≤wt n by unfold wt; positivity),
    congrArg (fun q => 2*q* |y-x|) hp]

def peak (x : ℝ) : Prop := ∃ r>0, ∀ y, y≠x → |y-x|<r → e y<e x

lemma grid_peak {n : ℕ} {x : ℝ} (hg : grid n x) : peak x := by
  refine ⟨1/(2*(8:ℝ)^n),by positivity,fun y hy hnear => ?_⟩
  have hd : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hhead : (∑ i ∈ range n, tooth i x) - (∑ i ∈ range n, tooth i y) ≤
      Real.pi*((4:ℝ)^n-1)/3* |y-x| := by
    rw [← sum_sub_distrib]
    apply (sum_le_sum (fun i (_ : i∈range n) => tooth_lip i x y)).trans_eq
    rw [← sum_mul,← mul_sum,geom_sum_eq (by norm_num : (4:ℝ)≠1),abs_sub_comm x y]
    ring
  have hx := (esum x).sum_add_tsum_nat_add n
  have hz : (fun k : ℕ => tooth (k+n) x) = 0 := funext fun k => tooth_grid (grid_up hg k)
  rw [hz,show tsum (0 : ℕ → ℝ)=0 from tsum_zero,add_zero] at hx
  have hy' := (esum y).sum_le_tsum (range (n+1)) (fun i _ => tooth_nonneg i y)
  rw [sum_range_succ] at hy'
  have hsin := tooth_near hg hnear
  unfold e
  rw [← hx]
  have hsmall : Real.pi*((4:ℝ)^n-1)/3 < 2*4^n := by
    nlinarith [Real.pi_lt_four, Real.pi_pos, pow_pos (by norm_num : (0:ℝ)<4) n,
      mul_lt_mul_of_pos_right Real.pi_lt_four (pow_pos (by norm_num : (0:ℝ)<4) n)]
  linarith [mul_lt_mul_of_pos_right hsmall hd]

noncomputable def enum : ℕ → ℚ := Classical.choose (exists_surjective_nat ℚ)
lemma enum_onto : Function.Surjective enum := Classical.choose_spec (exists_surjective_nat ℚ)

noncomputable def gate (i : ℕ) (s H : ℝ) : ℝ :=
  if (enum i:ℝ) ≤ s then min 1 (max 0 (H-e (enum i))) else 0

noncomputable def label (s H : ℝ) : ℝ := ∑' i, wt i * gate i s H

lemma gate_bds (i : ℕ) (s H : ℝ) : 0≤gate i s H ∧ gate i s H≤1 := by
  unfold gate
  split <;> simp

lemma label_sum (s H : ℝ) : Summable (fun i => wt i*gate i s H) :=
  .of_nonneg_of_le (fun i => mul_nonneg (by unfold wt; positivity) (gate_bds ..).1)
    (fun i => mul_le_of_le_one_right (by unfold wt; positivity) (gate_bds ..).2) wsum


lemma label_cont {X : Type*} [TopologicalSpace X] {s H : X → ℝ} (hs : Continuous s)
    (hH : Continuous H) (hbelow : ∀ x, H x ≤ e (s x)) :
    Continuous fun x => label (s x) (H x) := by
  apply continuous_tsum (u:=wt) (fun i => Continuous.const_mul ?_ (wt i)) wsum
  · intro i x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by unfold wt; positivity) (gate_bds ..).1)]
    exact mul_le_of_le_one_right (by unfold wt; positivity) (gate_bds ..).2
  · unfold gate
    apply Continuous.if_le (by fun_prop) continuous_const continuous_const hs
    intro y hy
    have hn : H y-e (enum i)≤0 := by rw [hy]; linarith [hbelow y]
    simp [max_eq_left hn]

lemma gate_mono (i : ℕ) (H : ℝ) : Monotone fun s => gate i s H := by
  intro s t hst
  change gate i s H ≤ gate i t H
  unfold gate
  split_ifs <;> first | positivity | rfl | linarith

lemma label_same {s t H : ℝ} (h : ∀ x ∈ uIcc s t, H ≤ e x) : label s H=label t H := by
  apply tsum_congr
  intro i
  congr 1
  unfold gate
  split_ifs with hs ht ht
  · rfl
  · have hm : (enum i:ℝ) ∈ uIcc s t := by
      rw [Set.uIcc_comm,Set.uIcc_of_le (le_trans (lt_of_not_ge ht).le hs)]
      exact ⟨by linarith,hs⟩
    simp [max_eq_left (sub_nonpos.mpr (h _ hm))]
  · have hm : (enum i:ℝ) ∈ uIcc s t := by
      rw [Set.uIcc_of_le (le_trans (lt_of_not_ge hs).le ht)]
      exact ⟨by linarith,ht⟩
    simp [max_eq_left (sub_nonpos.mpr (h _ hm))]
  · rfl

lemma label_lt {s t H : ℝ} (hlow : ∃ x ∈ Ioo s t, e x < H) : label s H < label t H := by
  obtain ⟨x,hx,he⟩ := hlow
  let O := Ioo s t ∩ e ⁻¹' Iio H
  have hop : IsOpen O := isOpen_Ioo.inter (isOpen_Iio.preimage cont_e)
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hop ⟨x,hx,he⟩
  obtain ⟨j,rfl⟩ := enum_onto q
  have hs := hq.1.1
  have ht := hq.1.2
  have hh : e (enum j)<H := hq.2
  apply (label_sum s H).tsum_lt_tsum
    (fun i => mul_le_mul_of_nonneg_left (gate_mono i H (le_trans hs.le ht.le)) (by unfold wt; positivity))
    (i:=j) _ (label_sum t H)
  apply mul_lt_mul_of_pos_left _ (by unfold wt; positivity)
  simp [gate,not_le.mpr hs,ht.le,hh]

abbrev Iseg := Icc (-1:ℝ) 1

lemma min_exists : ∃ m ∈ Iseg, ∀ x ∈ Iseg, e m≤e x :=
  isCompact_Icc.exists_isMinOn ⟨0,by norm_num [Iseg]⟩ cont_e.continuousOn

noncomputable def base : ℝ := e (Classical.choose min_exists)

lemma base_le {s : ℝ} (hs : s ∈ Iseg) : base≤e s :=
  (Classical.choose_spec min_exists).2 s hs

lemma ancestor {s H : ℝ} (hs : s ∈ Iseg) (hlo : base≤H) (hhi : H≤e s) :
    ∃ r ∈ Iseg, e r=H ∧ label s H=label r H := by
  let A := Iseg ∩ e ⁻¹' {H}
  have hcomp : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage cont_e)
  have hm := (Classical.choose_spec min_exists).1
  let m := Classical.choose min_exists
  have hmid : H∈uIcc (e m) (e s) := by change H ∈ Set.uIcc base (e s); rw [uIcc_of_le (hlo.trans hhi)]; exact ⟨hlo,hhi⟩
  obtain ⟨z,hz,hez⟩ := intermediate_value_uIcc (a:=m) (b:=s) cont_e.continuousOn hmid
  have hI : uIcc m s ⊆ Iseg := ordConnected_Icc.uIcc_subset hm hs
  obtain ⟨r,hr,hmin⟩ := hcomp.exists_isMinOn (show A.Nonempty from ⟨z,hI hz,hez⟩)
    (f:=fun z : ℝ => |s-z|) (by fun_prop)
  have her : e r=H := hr.2
  refine ⟨r,hr.1,her,label_same (fun x hx => ?_)⟩
  by_contra! hlt
  have hxI := ordConnected_Icc.uIcc_subset hs hr.1 hx
  obtain ⟨v,hv,hev⟩ := intermediate_value_uIcc (a:=x) (b:=s) cont_e.continuousOn
    (show H∈uIcc (e x) (e s) by rw [uIcc_of_le (hlt.le.trans hhi)]; exact ⟨hlt.le,hhi⟩)
  have hvI := ordConnected_Icc.uIcc_subset hxI hs hv
  have hle := hmin (show v∈A from ⟨hvI,hev⟩)
  change |s-r| ≤ |s-v| at hle
  have hxr : x≠r := by rintro rfl; linarith
  rcases le_total s r with hsr|hrs
  · rw [uIcc_of_le hsr] at hx
    rw [Set.uIcc_comm,uIcc_of_le hx.1] at hv
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith [hv.1])] at hle
    exact hxr (by linarith [hv.2,hx.2])
  · rw [Set.uIcc_comm,uIcc_of_le hrs] at hx
    rw [uIcc_of_le hx.2] at hv
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [hv.2])] at hle
    exact hxr (by linarith [hv.1,hx.1])

lemma peak_left {s : ℝ} (hp : peak s) {t : ℝ} (ht : s<t) :
    ∃ u ∈ Ioo s t, e u<e s := by
  obtain ⟨r,hr,h⟩ := hp
  obtain ⟨u,hu,hv⟩ := exists_between (show s < min t (s+r) by simp [ht,hr])
  exact ⟨u,⟨hu,(lt_min_iff.mp hv).1⟩,h u hu.ne' (by rw [abs_of_pos (sub_pos.mpr hu)];linarith [(lt_min_iff.mp hv).2])⟩

lemma peak_right {s : ℝ} (hp : peak s) {t : ℝ} (ht : t<s) :
    ∃ u ∈ Ioo t s, e u<e s := by
  obtain ⟨r,hr,h⟩ := hp
  obtain ⟨u,hu,hv⟩ := exists_between (show max t (s-r)<s by exact max_lt ht (by linarith))
  exact ⟨u,⟨(max_lt_iff.mp hu).1,hv⟩,h u hv.ne (by rw [abs_of_neg (sub_neg.mpr hv)];linarith [(max_lt_iff.mp hu).2])⟩

lemma peak_label {s t : ℝ} (hp : peak s) (hl : label s (e s)=label t (e s)) : s=t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((label_lt (peak_left hp h)).ne hl)
  · exact h
  · exact False.elim ((label_lt (peak_right hp h)).ne hl.symm)


abbrev S := OMA.S_mo_339745.Sphere
abbrev Vect := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (p : S) : ℝ := p.val 0
noncomputable def pen (p : S) : ℝ := |p.val 1| + max 0 (-p.val 2)
noncomputable def level (p : S) : ℝ := max base (e (axis p)-pen p)

lemma sumsq (p : S) : (p.val 0)^2+(p.val 1)^2+(p.val 2)^2=1 := by
  have h := EuclideanSpace.real_norm_sq_eq p.val
  have hn : ‖p.val‖=1 := by simpa using p.property
  rw [hn] at h
  norm_num [Fin.sum_univ_succ] at h
  change 1=p.val 0^2+(p.val 1^2+p.val 2^2) at h
  linarith

lemma axis_mem (p : S) : axis p∈Iseg := by
  have h := sumsq p
  change -1≤p.val 0 ∧ p.val 0≤1
  constructor <;> nlinarith [sq_nonneg (p.val 1),sq_nonneg (p.val 2)]

lemma level_le (p : S) : level p≤e (axis p) := by
  apply max_le (base_le (axis_mem p))
  unfold pen
  linarith [abs_nonneg (p.val 1),le_max_left 0 (-p.val 2)]

noncomputable def sec (t : ℝ) (ht : t∈Iseg) : S :=
  ⟨WithLp.toLp 2 ![t,0,Real.sqrt (1-t^2)], by
    change dist _ 0=1
    rw [dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    have hh : 0≤1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
    norm_num [Fin.sum_univ_succ,Real.sq_sqrt hh]⟩

lemma axis_sec (t : ℝ) (ht : t∈Iseg) : axis (sec t ht)=t := rfl
lemma pen_sec (t : ℝ) (ht : t∈Iseg) : pen (sec t ht)=0 := by
  change |(0:ℝ)|+max 0 (-Real.sqrt (1-t^2))=0
  simp [max_eq_left (neg_nonpos.mpr (Real.sqrt_nonneg _))]
lemma level_sec (t : ℝ) (ht : t∈Iseg) : level (sec t ht)=e t := by
  simp [level,axis_sec,pen_sec,max_eq_right (base_le ht)]

lemma sec_unique (p : S) {t : ℝ} (ht : t∈Iseg) (hx : axis p=t) (he : pen p=0) : p=sec t ht := by
  have h₁ : p.val 1=0 := abs_eq_zero.mp (by dsimp [pen] at he; linarith [abs_nonneg (p.val 1),le_max_left 0 (-p.val 2)])
  have h₂ : 0≤p.val 2 := by dsimp [pen] at he; linarith [abs_nonneg (p.val 1),le_max_right 0 (-p.val 2)]
  have h₀ : p.val 0=t := hx
  have hsq : 1-t^2=(p.val 2)^2 := by have h := sumsq p; rw [h₀,h₁] at h; linarith
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  · change p.val 2=Real.sqrt (1-t^2)
    rw [hsq,Real.sqrt_sq h₂]

noncomputable def graph : C(ℝ,ℝ × ℝ) :=
  ⟨fun t => (e t,label t (e t)),cont_e.prodMk (label_cont continuous_id cont_e (fun _ => le_rfl))⟩

noncomputable def f : C(S,ℝ × ℝ) := by
  have ha : Continuous axis := by unfold axis; fun_prop
  have hpen : Continuous pen := by unfold pen; fun_prop
  have hh : Continuous level := continuous_const.max ((cont_e.comp ha).sub hpen)
  exact ⟨fun p => (level p,label (axis p) (level p)),hh.prodMk (label_cont ha hh level_le)⟩

lemma f_sec (t : ℝ) (ht : t∈Iseg) : f (sec t ht)=graph t := by
  change (level (sec t ht),label (axis (sec t ht)) (level (sec t ht)))=_
  rw [level_sec,axis_sec]; rfl

lemma f_ancestor (p : S) : ∃ r∈Iseg, f p=graph r := by
  obtain ⟨r,hr,he,hl⟩ := ancestor (axis_mem p) (le_max_left .. : base≤level p) (level_le p)
  refine ⟨r,hr,?_⟩
  change (level p,label (axis p) (level p)) = (e r,label r (e r))
  rw [he]; exact Prod.ext rfl hl

lemma peak_base {t : ℝ} (ht : t∈Iseg) (hp : peak t) : base<e t := by
  by_cases hh : t<1
  · obtain ⟨x,hx,he⟩ := peak_left hp hh
    exact (base_le ⟨ht.1.trans hx.1.le,hx.2.le⟩).trans_lt he
  · obtain ⟨x,hx,he⟩ := peak_right hp (show -1<t by linarith)
    exact (base_le ⟨hx.1.le,hx.2.le.trans ht.2⟩).trans_lt he

lemma unique_at {t : ℝ} (ht : t∈Iseg) (hp : peak t) (p : S) (he : f p=graph t) : p=sec t ht := by
  have hh : level p=e t := congrArg Prod.fst he
  have hl : label (axis p) (level p)=label t (e t) := congrArg Prod.snd he
  rw [hh] at hl
  have hx := (peak_label hp hl.symm).symm
  apply sec_unique p ht hx
  unfold level at hh
  rw [hx] at hh
  rcases max_cases base (e t-pen p) with ⟨h,_⟩|⟨h,_⟩
  · linarith [peak_base ht hp]
  · linarith

noncomputable def raw (n : ℕ) (x : ℝ) : ℝ := (⌊(8:ℝ)^n*x⌋:ℤ)/(8:ℝ)^n
noncomputable def approx (n : ℕ) (x : ℝ) : ℝ := max (-1) (min 1 (raw n x))

lemma approx_mem (n : ℕ) (x : ℝ) : approx n x∈Iseg := by
  exact ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

lemma approx_grid (n : ℕ) (x : ℝ) : grid n (approx n x) := by
  unfold approx
  rcases max_cases (-1:ℝ) (min 1 (raw n x)) with ⟨hh,_⟩|⟨hh,_⟩ <;> rw [hh]
  · exact ⟨-(8^n:ℤ),by push_cast; ring⟩
  · rcases min_cases (1:ℝ) (raw n x) with ⟨hh,_⟩|⟨hh,_⟩ <;> rw [hh]
    · exact ⟨(8^n:ℤ),by push_cast; ring⟩
    · exact ⟨⌊(8:ℝ)^n*x⌋,by unfold raw;field_simp⟩

lemma approx_lim (x : ℝ) (hx : x∈Iseg) : Tendsto (fun n => approx n x) atTop (𝓝 x) := by
  have hraw : Tendsto (fun n => raw n x) atTop (𝓝 x) := by
    have h8 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/8) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f:=fun n:ℕ => raw n x)
      (g:=fun n => x-(1/8:ℝ)^n) (h:=fun _ => x) (by simpa using tendsto_const_nhds.sub h8)
      tendsto_const_nhds
    · intro n
      unfold raw
      rw [le_div_iff₀ (by positivity)]
      have h := Int.lt_floor_add_one ((8:ℝ)^n*x)
      have hh : (1/8:ℝ)^n * 8^n=1 := by rw [← mul_pow]; norm_num
      linarith only [h,hh,sub_mul x ((1/8:ℝ)^n) (8^n),mul_comm x ((8:ℝ)^n)]
    · intro n
      unfold raw
      rw [div_le_iff₀ (by positivity)]
      linarith [Int.floor_le ((8:ℝ)^n*x)]
  simpa [approx,min_eq_right hx.2,max_eq_right hx.1] using
    (tendsto_const_nhds (x:=(-1:ℝ))).max ((tendsto_const_nhds (x:=(1:ℝ))).min hraw)

end OMA.Aux339745
open OMA.Aux339745 Set
open scoped Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) := by
  intro h
  obtain ⟨V,⟨v,hv⟩,hopen,hdouble⟩ := h f
  obtain ⟨p,hp⟩ := v.property
  obtain ⟨r,hr,hf⟩ := f_ancestor p
  let G : Iseg → Set.range f := fun q => ⟨graph q.val, ⟨sec q.val q.property, f_sec ..⟩⟩
  have GC : Continuous G := (graph.continuous.comp continuous_subtype_val).subtype_mk _
  have hin : G ⟨r,hr⟩∈V := by
    have heq : G ⟨r,hr⟩=v := Subtype.ext (hf.symm.trans hp)
    rwa [heq]
  have ht : Filter.Tendsto (fun n => (⟨approx n r,approx_mem n r⟩:Iseg)) Filter.atTop (𝓝 ⟨r,hr⟩) :=
    tendsto_subtype_rng.mpr (approx_lim r hr)
  have hev := ((GC.tendsto _).comp ht).eventually (hopen.mem_nhds hin)
  obtain ⟨n,hn⟩ := hev.exists
  obtain ⟨a,b,hab,ha,hb⟩ := hdouble _ hn
  have hua := unique_at (approx_mem n r) (grid_peak (approx_grid n r)) a ha
  have hub := unique_at (approx_mem n r) (grid_peak (approx_grid n r)) b hb
  exact hab (hua.trans hub.symm)

