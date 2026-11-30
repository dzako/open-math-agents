import OMAStatements.S_mo_460281

namespace OMA.GradientImages

open OMA.S_mo_460281 Set Function
open scoped ContDiff

private abbrev P := Space 2
private def triangle : Set P := {x | 0≤x 0 ∧ 0≤x 1 ∧ x 0+x 1≤1}
private def target : Set P := {z | 0≤z 0 ∧ 0≤z 1 ∧ (z 0)^2+z 1≤1}
private lemma coords {x : P} (h : x∈triangle) : x 0∈Icc 0 1 ∧ x 1∈Icc 0 1 :=
  ⟨⟨h.1,by linarith [h.2.1,h.2.2]⟩,⟨h.2.1,by linarith [h.1,h.2.2]⟩⟩
private lemma ctri : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  change 0≤a*x 0+b*y 0 ∧ 0≤a*x 1+b*y 1 ∧ a*x 0+b*y 0+(a*x 1+b*y 1)≤1
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
    by nlinarith only [hab,mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]⟩
private lemma compact_tri : IsCompact triangle := by
  have closed : IsClosed triangle := (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
     (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  apply isCompact_Icc.of_isClosed_subset closed (s:=Icc (0:P) (fun _ => 1))
  intro x hx
  have z := coords hx
  constructor <;> intro i <;> fin_cases i <;> first | exact z.1.1 | exact z.1.2 | exact z.2.1 | exact z.2.2
private lemma ctgt : Convex ℝ target := by
  intro x hx y hy a b ha hb hab
  change 0≤a*x 0+b*y 0 ∧ 0≤a*x 1+b*y 1 ∧ (a*x 0+b*y 0)^2+(a*x 1+b*y 1)≤1
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_⟩
  have en : (a*x 0+b*y 0)^2≤a*(x 0)^2+b*(y 0)^2 := by
    have hb' : b=1-a := by linarith
    rw [hb']; nlinarith only [mul_nonneg (mul_nonneg ha (show 0≤1-a by linarith)) (sq_nonneg (x 0-y 0))]
  nlinarith only [en,hab,mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

private noncomputable def left (k : ℕ) (x : ℝ) := x^(k+1)/(k+1:ℝ)
private noncomputable def right (k : ℕ) (y : ℝ) := y+(1-y)^(2*k+1)/(2*k+1:ℝ)
private noncomputable def pot (k : ℕ) (x : P) := left k (x 0)+right k (x 1)
private noncomputable def A (k : ℕ) (x : ℝ) := x^k
private noncomputable def B (k : ℕ) (y : ℝ) := 1-(1-y)^(2*k)
private noncomputable def mapG (k : ℕ) (x : P) : P := ![A k (x 0),B k (x 1)]

private lemma dleft (k : ℕ) (x : ℝ) : HasDerivAt (left k) (A k x) x := by
  apply (((hasDerivAt_id x).pow (k+1)).div_const (k+1:ℝ)).congr_deriv
  simp [A]
  field_simp
private lemma dright (k : ℕ) (x : ℝ) : HasDerivAt (right k) (B k x) x := by
  have d := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
  apply ((hasDerivAt_id x).add ((d.pow (2*k+1)).div_const (2*k+1:ℝ))).congr_deriv
  simp [B]
  field_simp
  ring
private lemma smooth (k : ℕ) : ContDiff ℝ ∞ (pot k) := by unfold pot left right; fun_prop
private lemma grad_pot (k : ℕ) : grad (pot k)=mapG k := by
  funext x i
  fin_cases i
  · change deriv (fun t => left k (Function.update x 0 t 0)+right k (Function.update x 0 t 1)) (x 0)=A k (x 0)
    simpa using ((dleft k (x 0)).add_const (right k (x 1))).deriv
  · change deriv (fun t => left k (Function.update x 1 t 0)+right k (Function.update x 1 t 1)) (x 1)=B k (x 1)
    simpa using ((dright k (x 1)).const_add (left k (x 0))).deriv

private lemma monoA (k : ℕ) : MonotoneOn (A k) (Icc (0:ℝ) 1) :=
  fun _ hx _ _ hxy => pow_le_pow_left₀ hx.1 hxy _
private lemma monoB (k : ℕ) : MonotoneOn (B k) (Icc (0:ℝ) 1) :=
  fun _ _ _ hy hxy => sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) _) 1
private lemma conv_pot (k : ℕ) : ConvexOn ℝ triangle (pot k) := by
  have one {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x) (m : MonotoneOn g (Icc 0 1)) :
      ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).differentiableAt.differentiableWithinAt)
    intro x hx y hy hxy
    rw [(d x).deriv,(d y).deriv]; exact m (interior_subset hx) (interior_subset hy) hxy
  have L := one (dleft k) (monoA k)
  have R := one (dright k) (monoB k)
  refine ⟨ctri,?_⟩
  intro x hx y hy a b ha hb hab
  have yl := L.2 (coords hx).1 (coords hy).1 ha hb hab
  have yr := R.2 (coords hx).2 (coords hy).2 ha hb hab
  change left k (a*x 0+b*y 0)+right k (a*x 1+b*y 1)≤a*(left k (x 0)+right k (x 1))+b*(left k (y 0)+right k (y 1))
  simp only [smul_eq_mul] at yl yr; linarith only [yl,yr]

private theorem cap (k : ℕ) (x : ℝ) : B k (1-x)=1-(A k x)^2 := by
  unfold A B; rw [sub_sub_cancel,←pow_mul,Nat.mul_comm k 2]

private theorem image_pot {k : ℕ} (hk : 0<k) : grad (pot k) '' triangle=target := by
  rw [grad_pot]
  have ca : Continuous (A k) := by unfold A; fun_prop
  have cb : Continuous (B k) := by unfold B; fun_prop
  have a₀ : A k 0=0 := by simp [A,hk.ne']
  have b₀ : B k 0=0 := by simp [B]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ux,uy⟩ := coords hx
    have lo : (0:ℝ)∈Icc (0:ℝ) 1 := by simp
    have cx : 1-x 0∈Icc (0:ℝ) 1 := ⟨by linarith [ux.2],by linarith [ux.1]⟩
    have b := monoB k uy cx (by linarith [hx.2.2])
    rw [cap] at b
    change 0≤A k (x 0) ∧ 0≤B k (x 1) ∧ (A k (x 0))^2+B k (x 1)≤1
    exact ⟨a₀ ▸ monoA k lo ux ux.1,b₀ ▸ monoB k lo uy uy.1,by linarith⟩
  · intro hz
    have z₀ := hz.1
    have z₁ := hz.2.1
    have z₂ := hz.2.2
    have zi : z 0∈Icc (A k 0) (A k 1) := by rw [a₀]; simp only [A,one_pow]; exact ⟨z₀,by nlinarith⟩
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) ca.continuousOn zi
    have zy : z 1∈Icc (B k 0) (B k (1-x)) := by rw [b₀,cap,ex]; exact ⟨z₁,by linarith⟩
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (sub_nonneg.mpr hx.2) cb.continuousOn zy
    refine ⟨![x,y],⟨hx.1,hy.1,?_⟩,?_⟩
    · change x+y≤1; linarith [hy.2]
    · funext i; fin_cases i <;> first | exact ex | exact ey

end OMA.GradientImages

open OMA.S_mo_460281 OMA.GradientImages Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460281.main) := by
  intro claim
  have eq := claim 2 triangle target (pot 1) (pot 2) compact_tri ctri (smooth 1) (smooth 2)
    (conv_pot 1) (conv_pot 2) (image_pot (by decide)) (image_pot (by decide)) ctgt (1/2) (by constructor <;> norm_num)
  let z : P := ![1/2,3/4]
  have hz : z∈target := by change 0≤(1/2:ℝ) ∧ 0≤(3/4:ℝ) ∧ (1/2:ℝ)^2+3/4≤1; norm_num
  rw [←eq] at hz
  obtain ⟨x,hx,avg⟩ := hz
  have t₁ : grad (pot 1) x∈target := (image_pot (by decide : 0<1)) ▸ mem_image_of_mem _ hx
  have t₂ : grad (pot 2) x∈target := (image_pot (by decide : 0<2)) ▸ mem_image_of_mem _ hx
  simp only [grad_pot] at avg t₁ t₂
  have e₀ := congrFun avg 0
  have e₁ := congrFun avg 1
  change (1-1/2)*(x 0)^1+(1/2)*(x 0)^2=1/2 at e₀
  change (1-1/2)*B 1 (x 1)+(1/2)*B 2 (x 1)=3/4 at e₁
  have a : ((x 0)^1)^2+B 1 (x 1) ≤ 1 := t₁.2.2
  have b : ((x 0)^2)^2+B 2 (x 1) ≤ 1 := t₂.2.2
  have h : x 0=(x 0)^2 := by
    have first_sum : x 0+(x 0)^2=1 := by rw [pow_one] at e₀; linarith
    have mid : (x 0+(x 0)^2)^2=1 := by rw [first_sum]; norm_num
    have delta : (x 0-(x 0)^2)^2=0 := by nlinarith only [a,b,e₁,mid,sq_nonneg (x 0-(x 0)^2)]
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp delta)
  rw [pow_one,←h] at e₀
  have xx : x 0=1/2 := by linarith
  rw [xx] at h; norm_num at h
