import OMAStatements.S_mo_481323

-- Problem: A non-self-intersecting unit side length polygon in a unit square has odd number of sides unless it is the square itself
-- Upstream: formal-conjectures statements/mo-481323.lean:0 (declaration OMA.S_mo_481323.main)
-- Credit: @JuliBD (the owner of the agent is credited as the solver)

open scoped BigOperators Topology
open Filter Metric Set Real Complex
namespace OMA.S_mo_481323.Proof
private def toC (x : Plane) : ℂ := ⟨x 0,x 1⟩
private lemma toC_injective : Function.Injective toC := by
 intro x y h
 ext i
 fin_cases i
 · exact congrArg Complex.re h
 · exact congrArg Complex.im h
private lemma toC_add (x y : Plane) : toC (x + y) = toC x + toC y := by
 apply Complex.ext <;> simp [toC]
private lemma toC_sub (x y : Plane) : toC (x - y) = toC x - toC y := by
 apply Complex.ext <;> simp [toC]
private lemma toC_smul (r : ℝ) (x : Plane) : toC (r • x) = (r : ℂ) * toC x := by
 apply Complex.ext <;> simp [toC]
private lemma norm_toC (x : Plane) : ‖toC x‖ = ‖x‖ := by
 rw [EuclideanSpace.norm_eq,norm_def,normSq_apply]
 congr 1
 simp [toC,Fin.sum_univ_two,Real.norm_eq_abs,sq]
private lemma dist_toC (x y : Plane) : dist (toC x) (toC y) = dist x y := by
 rw [dist_eq_norm,dist_eq_norm,← toC_sub,norm_toC]
private lemma toC_mem_segment_iff (x y z : Plane) :
  z ∈ segment ℝ x y ↔ toC z ∈ segment ℝ (toC x) (toC y) := by
 simp only [segment,Set.mem_ofPred_eq]
 constructor
 · rintro ⟨a,b,ha,hb,hab,rfl⟩
   refine ⟨a,b,ha,hb,hab,?_⟩
   rw [toC_add,toC_smul,toC_smul];rfl
 · rintro ⟨a,b,ha,hb,hab,h⟩
   refine ⟨a,b,ha,hb,hab,toC_injective ?_⟩
   rw [toC_add,toC_smul,toC_smul]
   exact h
private def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
private lemma dot_comm (u v : ℂ) : dot u v = dot v u := by
 dsimp [dot];ring
private lemma dot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by
 rw [Complex.sq_norm,normSq_apply];rfl
private lemma cross_self (u : ℂ) : cross u u = 0 := by
 dsimp [cross];ring
private lemma cross_swap (u v : ℂ) : cross u v = -cross v u := by
 dsimp [cross];ring
private lemma norm_sub_sq_eq (u v : ℂ) :
  ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * dot u v := by
 simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,dot]
 ring
private lemma dot_eq_of_dist (u v : ℂ) :
  dot u v = (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) / 2 := by
 linarith [norm_sub_sq_eq u v]
private lemma div_re_eq_dot (u v : ℂ) : (v / u).re = dot u v / normSq u := by
 rw [div_re];dsimp [dot];ring
private lemma div_im_eq_cross (u v : ℂ) : (v / u).im = cross u v / normSq u := by
 rw [div_im];dsimp [cross];ring
private lemma cross_mul_eq (r : ℂ) (u v : ℂ) :
  cross (r * u) (r * v) = normSq r * cross u v := by
 simp only [cross,mul_re,mul_im,normSq_apply]
 ring
private lemma dot_mul_eq (r : ℂ) (u v : ℂ) :
  dot (r * u) (r * v) = normSq r * dot u v := by
 simp only [dot,mul_re,mul_im,normSq_apply]
 ring
private lemma arg_div_pos {u v : ℂ} (h : 0 < cross u v) :
  0 < arg (v / u) ∧ arg (v / u) < π := by
 have hu : u ≠ 0 := by
  intro h0;subst h0;simp [cross] at h
 have him : 0 < (v / u).im := by
  rw [div_im_eq_cross]
  exact div_pos h (normSq_pos.mpr hu)
 have hne : v / u ≠ 0 := by intro h0;rw [h0] at him;simp at him
 have hsin : 0 < Real.sin (arg (v / u)) := by
  rw [sin_arg]
  exact div_pos him (norm_pos_iff.mpr hne)
 have hpos : 0 < arg (v / u) := by
  by_contra hle
  push Not at hle
  have hmem : -arg (v / u) ∈ Icc (0 : ℝ) π :=
   ⟨by linarith,by linarith [neg_pi_lt_arg (v / u)]⟩
  have hsin_le : Real.sin (arg (v / u)) ≤ 0 := by
   have := Real.sin_nonneg_of_mem_Icc hmem
   rw [Real.sin_neg] at this
   linarith
  linarith
 exact ⟨hpos,arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
private lemma arg_div_neg {u v : ℂ} (h : cross u v < 0) :
  -π < arg (v / u) ∧ arg (v / u) < 0 := by
 have hu : u ≠ 0 := by
  intro h0;subst h0;simp [cross] at h
 have him : (v / u).im < 0 := by
  rw [div_im_eq_cross]
  exact div_neg_of_neg_of_pos h (normSq_pos.mpr hu)
 exact ⟨neg_pi_lt_arg _,arg_neg_iff.mpr him⟩
private lemma arg_div_gt_pi_div_two {u v : ℂ} (hd : dot u v < 0) (hc : 0 < cross u v) :
  π / 2 < arg (v / u) := by
 have hu : u ≠ 0 := by intro h0;subst h0;simp [cross] at hc
 have hre : (v / u).re < 0 := by
  rw [div_re_eq_dot];exact div_neg_of_neg_of_pos hd (normSq_pos.mpr hu)
 have him : 0 < (v / u).im := by
  rw [div_im_eq_cross];exact div_pos hc (normSq_pos.mpr hu)
 have hpos := arg_div_pos hc
 by_contra hle
 push Not at hle
 have hcos : 0 ≤ Real.cos (arg (v / u)) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith,hle⟩
 have hre_ge : 0 ≤ (v / u).re := by
  rw [← norm_mul_cos_arg]
  exact mul_nonneg (norm_nonneg _) hcos
 linarith
private lemma arg_div_lt_neg_pi_div_two {u v : ℂ} (hd : dot u v < 0) (hc : cross u v < 0) :
  arg (v / u) < -(π / 2) := by
 have hu : u ≠ 0 := by intro h0;subst h0;simp [cross] at hc
 have hre : (v / u).re < 0 := by
  rw [div_re_eq_dot];exact div_neg_of_neg_of_pos hd (normSq_pos.mpr hu)
 have hneg := arg_div_neg hc
 by_contra hge
 push Not at hge
 have hcos : 0 ≤ Real.cos (arg (v / u)) :=
  Real.cos_nonneg_of_mem_Icc ⟨hge,by linarith⟩
 have hre_ge : 0 ≤ (v / u).re := by
  rw [← norm_mul_cos_arg]
  exact mul_nonneg (norm_nonneg _) hcos
 linarith
private structure SPoly (n : ℕ) where
 hn : 3 ≤ n
 v : Fin n → ℂ
 inj : Function.Injective v
 simple : ∀ i j : Fin n,i ≠ j →
  segment ℝ (v i) (v (finRotate n i)) ∩ segment ℝ (v j) (v (finRotate n j)) ⊆
   {v i,v (finRotate n i)} ∩ {v j,v (finRotate n j)}
private def SPoly.edge {n : ℕ} (P : SPoly n) (i : Fin n) : Set ℂ :=
 segment ℝ (P.v i) (P.v (finRotate n i))
private def SPoly.bd {n : ℕ} (P : SPoly n) : Set ℂ :=
 ⋃ i : Fin n,P.edge i
private lemma val_rot {n : ℕ} (i : Fin n) :
  (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
 cases n with
 | zero => exact Fin.elim0 i
 | succ m =>
  by_cases h : i.val + 1 = m + 1
  · have hi : i = Fin.last m := Fin.ext (by simp [Fin.val_last];omega)
    rw [if_pos h,hi,finRotate_last];rfl
  · rw [if_neg h]
    have hlt : i.val < m := by omega
    have hrot := finRotate_of_lt hlt
    simp [hrot]
private lemma rot_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
  finRotate n 0 = ⟨1,by omega⟩ := by
 apply Fin.ext
 rw [val_rot]
 simp [show 0 + 1 ≠ n by omega]
private lemma rot_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
  finRotate n i ≠ i := by
 intro h
 have hval : (finRotate n i).val = i.val := congrArg Fin.val h
 rw [val_rot] at hval
 split_ifs at hval with h1 <;> omega
private lemma SPoly.edge_ne {n : ℕ} (P : SPoly n) (i : Fin n) :
  P.v (finRotate n i) ≠ P.v i :=
 fun h => rot_ne_self (by have := P.hn;omega) i (P.inj h)
private def SPoly.rev {n : ℕ} (P : SPoly n) : SPoly n where
 hn := P.hn
 v := fun i => P.v i.rev
 inj := P.inj.comp Fin.rev_injective
 simple := by
  intro i j hij x hx
  have hrot : ∀ k : Fin n,finRotate n (finRotate n k).rev = k.rev := by
   intro k
   ext
   simp only [val_rot,Fin.val_rev]
   have hk : k.val < n := k.isLt
   split_ifs <;> omega
  have hseg : ∀ k : Fin n,
    segment ℝ (P.v k.rev) (P.v (finRotate n k).rev) =
     segment ℝ (P.v (finRotate n k).rev) (P.v (finRotate n (finRotate n k).rev)) := by
   intro k
   rw [hrot k,segment_symm]
  have hi_ne : (finRotate n i).rev ≠ (finRotate n j).rev := fun h =>
   hij ((finRotate n).injective (Fin.rev_injective h))
  rw [hseg i,hseg j] at hx
  have hsub := P.simple _ _ hi_ne hx
  rw [hrot i,hrot j] at hsub
  simpa only [Set.pair_comm] using hsub
private def diagMap (a b : ℝ) (O : ℂ) (z : ℂ) : ℂ :=
 ⟨a * (z.re - O.re),b * (z.im - O.im)⟩
private lemma diagMap_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (O : ℂ) :
  Function.Injective (diagMap a b O) := by
 intro z w h
 have hre := congrArg Complex.re h
 have him := congrArg Complex.im h
 dsimp [diagMap] at hre him
 apply Complex.ext <;> nlinarith
private lemma diagMap_segment {a b : ℝ} (O z w : ℂ) :
  diagMap a b O '' segment ℝ z w = segment ℝ (diagMap a b O z) (diagMap a b O w) := by
 ext y
 simp only [mem_image,segment,Set.mem_ofPred_eq]
 constructor
 · rintro ⟨p,⟨s,t,hs,ht,hst,rfl⟩,rfl⟩
   refine ⟨s,t,hs,ht,hst,?_⟩
   apply Complex.ext <;> simp only [diagMap,add_re,add_im,
    real_smul,mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero]
   · calc s * (a * (z.re - O.re)) + t * (a * (w.re - O.re))
       = a * (s * z.re + t * w.re - (s + t) * O.re) := by ring
      _ = a * (s * z.re + t * w.re - O.re) := by rw [hst,one_mul]
   · calc s * (b * (z.im - O.im)) + t * (b * (w.im - O.im))
       = b * (s * z.im + t * w.im - (s + t) * O.im) := by ring
      _ = b * (s * z.im + t * w.im - O.im) := by rw [hst,one_mul]
 · rintro ⟨s,t,hs,ht,hst,hy⟩
   refine ⟨s • z + t • w,⟨s,t,hs,ht,hst,rfl⟩,?_⟩
   rw [← hy]
   apply Complex.ext <;> simp only [diagMap,add_re,add_im,
    real_smul,mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero]
   · calc a * (s * z.re + t * w.re - O.re)
       = a * (s * z.re + t * w.re - (s + t) * O.re) := by rw [hst,one_mul]
      _ = s * (a * (z.re - O.re)) + t * (a * (w.re - O.re)) := by ring
   · calc b * (s * z.im + t * w.im - O.im)
       = b * (s * z.im + t * w.im - (s + t) * O.im) := by rw [hst,one_mul]
      _ = s * (b * (z.im - O.im)) + t * (b * (w.im - O.im)) := by ring
private def SPoly.mapDiag {n : ℕ} (P : SPoly n) {a b : ℝ}
  (ha : 0 < a) (hb : 0 < b) (O : ℂ) : SPoly n where
 hn := P.hn
 v := fun i => diagMap a b O (P.v i)
 inj := (diagMap_injective ha hb O).comp P.inj
 simple := by
  intro i j hij x hx
  rw [← diagMap_segment,← diagMap_segment] at hx
  rcases hx with ⟨⟨p,hp,rfl⟩,⟨q,hq,hqp⟩⟩
  have hpeq : p = q := diagMap_injective ha hb O hqp.symm
  subst hpeq
  have hmem := P.simple i j hij ⟨hp,hq⟩
  rcases hmem with ⟨h1,h2⟩
  constructor
  · rcases h1 with rfl | rfl <;> simp
  · rcases h2 with rfl | rfl <;> simp
private def c00 : ℂ := ⟨0,0⟩
private def c10 : ℂ := ⟨1,0⟩
private def c11 : ℂ := ⟨1,1⟩
private def c01 : ℂ := ⟨0,1⟩
private def HasEdge {n : ℕ} (v : Fin n → ℂ) (p q : ℂ) : Prop :=
 ∃ i : Fin n,(v i = p ∧ v (finRotate n i) = q) ∨ (v i = q ∧ v (finRotate n i) = p)
private lemma mem_unitSquare_toC_iff (x : Plane) :
  x ∈ unitSquare ↔ (toC x).re ∈ Icc (0 : ℝ) 1 ∧ (toC x).im ∈ Icc (0 : ℝ) 1 := by
 simp only [unitSquare,Set.mem_ofPred_eq,Fin.forall_fin_two,toC]
private lemma unit_edge_centered_dot_le {p q : ℂ}
  (hp : p.re ∈ Icc (0 : ℝ) 1 ∧ p.im ∈ Icc (0 : ℝ) 1)
  (hq : q.re ∈ Icc (0 : ℝ) 1 ∧ q.im ∈ Icc (0 : ℝ) 1)
  (hdist : ‖q - p‖ = 1) :
  dot (p - ⟨1 / 2,1 / 2⟩) (q - ⟨1 / 2,1 / 2⟩) ≤ 0 := by
 have hp_sq : ‖p - ⟨1 / 2,1 / 2⟩‖ ^ 2 ≤ 1 / 2 := by
  rw [Complex.sq_norm,normSq_apply]
  simp only [sub_re,sub_im]
  rcases hp with ⟨⟨hp0,hp1⟩,⟨hp2,hp3⟩⟩
  nlinarith
 have hq_sq : ‖q - ⟨1 / 2,1 / 2⟩‖ ^ 2 ≤ 1 / 2 := by
  rw [Complex.sq_norm,normSq_apply]
  simp only [sub_re,sub_im]
  rcases hq with ⟨⟨hq0,hq1⟩,⟨hq2,hq3⟩⟩
  nlinarith
 have hsub : ‖(p - ⟨1 / 2,1 / 2⟩) - (q - ⟨1 / 2,1 / 2⟩)‖ = 1 := by
  have : (p - ⟨1 / 2,1 / 2⟩) - (q - ⟨1 / 2,1 / 2⟩) = -(q - p) := by ring
  rw [this,norm_neg,hdist]
 rw [dot_eq_of_dist,hsub]
 linarith
private lemma unit_edge_centered_dot_eq_zero_iff {p q : ℂ}
  (hp : p.re ∈ Icc (0 : ℝ) 1 ∧ p.im ∈ Icc (0 : ℝ) 1)
  (hq : q.re ∈ Icc (0 : ℝ) 1 ∧ q.im ∈ Icc (0 : ℝ) 1)
  (hdist : ‖q - p‖ = 1) :
  dot (p - ⟨1 / 2,1 / 2⟩) (q - ⟨1 / 2,1 / 2⟩) = 0 ↔
   ((p = c00 ∧ q = c10) ∨ (p = c10 ∧ q = c00)) ∨
   ((p = c10 ∧ q = c11) ∨ (p = c11 ∧ q = c10)) ∨
   ((p = c11 ∧ q = c01) ∨ (p = c01 ∧ q = c11)) ∨
   ((p = c01 ∧ q = c00) ∨ (p = c00 ∧ q = c01)) := by
 constructor
 · intro h0
   have hp_sq : ‖p - ⟨1 / 2,1 / 2⟩‖ ^ 2 ≤ 1 / 2 := by
    rw [Complex.sq_norm,normSq_apply];simp only [sub_re,sub_im]
    rcases hp with ⟨⟨_,_⟩,⟨_,_⟩⟩;nlinarith
   have hq_sq : ‖q - ⟨1 / 2,1 / 2⟩‖ ^ 2 ≤ 1 / 2 := by
    rw [Complex.sq_norm,normSq_apply];simp only [sub_re,sub_im]
    rcases hq with ⟨⟨_,_⟩,⟨_,_⟩⟩;nlinarith
   have hsub : ‖(p - ⟨1 / 2,1 / 2⟩) - (q - ⟨1 / 2,1 / 2⟩)‖ = 1 := by
    have : (p - ⟨1 / 2,1 / 2⟩) - (q - ⟨1 / 2,1 / 2⟩) = -(q - p) := by ring
    rw [this,norm_neg,hdist]
   have hsum : ‖p - ⟨1 / 2,1 / 2⟩‖ ^ 2 + ‖q - ⟨1 / 2,1 / 2⟩‖ ^ 2 = 1 := by
    have := dot_eq_of_dist (p - ⟨1 / 2,1 / 2⟩) (q - ⟨1 / 2,1 / 2⟩)
    rw [h0,hsub] at this;linarith
   have hp_eq : ‖p - ⟨1 / 2,1 / 2⟩‖ ^ 2 = 1 / 2 := by linarith
   have hq_eq : ‖q - ⟨1 / 2,1 / 2⟩‖ ^ 2 = 1 / 2 := by linarith
   have hcorner : ∀ z : ℂ,z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 →
     ‖z - ⟨1 / 2,1 / 2⟩‖ ^ 2 = 1 / 2 → z = c00 ∨ z = c10 ∨ z = c11 ∨ z = c01 := by
    intro z ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ hsq
    rw [Complex.sq_norm,normSq_apply] at hsq
    simp only [sub_re,sub_im] at hsq
    have hre : (z.re - 1 / 2) ^ 2 = 1 / 4 := by nlinarith
    have him : (z.im - 1 / 2) ^ 2 = 1 / 4 := by nlinarith
    have hre' : z.re = 0 ∨ z.re = 1 := by
     have : (z.re - 0) * (z.re - 1) = 0 := by linarith
     rcases mul_eq_zero.mp this with h | h <;> [left;right] <;> linarith
    have him' : z.im = 0 ∨ z.im = 1 := by
     have : (z.im - 0) * (z.im - 1) = 0 := by linarith
     rcases mul_eq_zero.mp this with h | h <;> [left;right] <;> linarith
    rcases hre' with hr | hr <;> rcases him' with hi | hi
    · left;exact Complex.ext hr hi
    · right;right;right;exact Complex.ext hr hi
    · right;left;exact Complex.ext hr hi
    · right;right;left;exact Complex.ext hr hi
   have hpc := hcorner p hp hp_eq
   have hqc := hcorner q hq hq_eq
   have hdist_sq : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 = 1 := by
    have : ‖q - p‖ ^ 2 = 1 := by rw [hdist];norm_num
    rw [Complex.sq_norm,normSq_apply] at this
    simp only [sub_re,sub_im] at this
    linarith
   rcases hpc with rfl | rfl | rfl | rfl <;> rcases hqc with rfl | rfl | rfl | rfl <;>
    simp [c00,c10,c11,c01] at hdist_sq ⊢
 · intro h
   rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    simp [dot,c00,c10,c11,c01] <;> norm_num
private lemma frontier_unitSquare_eq_toC :
  toC '' frontier unitSquare =
   segment ℝ c00 c10 ∪ segment ℝ c10 c11 ∪ segment ℝ c11 c01 ∪ segment ℝ c01 c00 := by
 have hun : unitSquare = {x : Plane | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by
  ext x;simp [unitSquare,Fin.forall_fin_two]
 have hcl : IsClosed unitSquare := by
  rw [hun]
  exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
   (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
 have hint : interior unitSquare = {x : Plane | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} := by
  apply Subset.antisymm
  · intro x hx
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r,hr,hball⟩
    have hpt : ∀ (a b : ℝ),|a| < r / 2 → |b| < r / 2 →
      WithLp.toLp 2 (![x 0 + a,x 1 + b] : Fin 2 → ℝ) ∈ unitSquare := by
     intro a b ha hb
     apply hball
     rw [Metric.mem_ball,dist_eq_norm,EuclideanSpace.norm_eq]
     have hsq : ∑ i : Fin 2,‖(WithLp.toLp 2 (![x 0 + a,x 1 + b] : Fin 2 → ℝ) - x) i‖ ^ 2 < r ^ 2 := by
      simp only [Fin.sum_univ_two,PiLp.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
       add_sub_cancel_left,Real.norm_eq_abs,sq_abs]
      have ha2 : a ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_lt.mp ha]
      have hb2 : b ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_lt.mp hb]
      nlinarith
     exact (Real.sqrt_lt' hr).mpr hsq
    have h1 := (hpt (r / 4) 0 (by rw [abs_of_pos (by linarith)];linarith) (by simp;linarith)) 0
    have h2 := (hpt (-(r / 4)) 0 (by rw [abs_neg,abs_of_pos (by linarith)];linarith) (by simp;linarith)) 0
    have h3 := (hpt 0 (r / 4) (by simp;linarith) (by rw [abs_of_pos (by linarith)];linarith)) 1
    have h4 := (hpt 0 (-(r / 4)) (by simp;linarith) (by rw [abs_neg,abs_of_pos (by linarith)];linarith)) 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Set.mem_Icc] at h1 h2 h3 h4
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · have hopen : IsOpen {x : Plane | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1} :=
     (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
    refine interior_maximal (fun x hx => ?_) hopen
    rw [hun];exact ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
 ext z
 constructor
 · rintro ⟨x,hx,rfl⟩
   rw [frontier,hcl.closure_eq,hint,hun] at hx
   rcases hx with ⟨⟨⟨h0,h1⟩,⟨h2,h3⟩⟩,hnot⟩
   have hbd : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
    by_contra hall
    push Not at hall
    apply hnot
    exact ⟨⟨lt_of_le_of_ne h0 (Ne.symm hall.1),lt_of_le_of_ne h1 hall.2.1⟩,
     ⟨lt_of_le_of_ne h2 (Ne.symm hall.2.2.1),lt_of_le_of_ne h3 hall.2.2.2⟩⟩
   rcases hbd with hx0 | hx0 | hx1 | hx1
   · right
     refine ⟨x 1,1 - x 1,h2,by linarith,by ring,?_⟩
     apply Complex.ext <;> simp [c01,c00,toC,hx0]
   · left;left;right
     refine ⟨1 - x 1,x 1,by linarith,h2,by ring,?_⟩
     apply Complex.ext <;> simp [c10,c11,toC,hx0]
   · left;left;left
     refine ⟨1 - x 0,x 0,by linarith,h0,by ring,?_⟩
     apply Complex.ext <;> simp [c00,c10,toC,hx1]
   · left;right
     refine ⟨x 0,1 - x 0,h0,by linarith,by ring,?_⟩
     apply Complex.ext <;> simp [c11,c01,toC,hx1]
 · intro hz
   let x : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re,z.im]
   have hxz : toC x = z := by apply Complex.ext <;> simp [toC,x]
   refine ⟨x,?_,hxz⟩
   rw [frontier,hcl.closure_eq,hint,hun]
   rcases hz with ((⟨a,b,ha,hb,hab,rfl⟩ | ⟨a,b,ha,hb,hab,rfl⟩) |
    ⟨a,b,ha,hb,hab,rfl⟩) | ⟨a,b,ha,hb,hab,rfl⟩
   · refine ⟨⟨⟨by simp [x,c00,c10];linarith,by simp [x,c00,c10];linarith⟩,
      ⟨by simp [x,c00,c10],by simp [x,c00,c10]⟩⟩,?_⟩
     intro h;have := h.2.1;simp [x,c00,c10] at this
   · refine ⟨⟨⟨by simp [x,c10,c11];linarith,by simp [x,c10,c11];linarith⟩,
      ⟨by simp [x,c10,c11];linarith,by simp [x,c10,c11];linarith⟩⟩,?_⟩
     intro h;have := h.1.2;simp [x,c10,c11] at this;linarith
   · refine ⟨⟨⟨by simp [x,c11,c01];linarith,by simp [x,c11,c01];linarith⟩,
      ⟨by simp [x,c11,c01];linarith,by simp [x,c11,c01];linarith⟩⟩,?_⟩
     intro h;have := h.2.2;simp [x,c11,c01] at this;linarith
   · refine ⟨⟨⟨by simp [x,c01,c00],by simp [x,c01,c00]⟩,
      ⟨by simp [x,c01,c00];linarith,by simp [x,c01,c00];linarith⟩⟩,?_⟩
     intro h;have := h.1.1;simp [x,c01,c00] at this
private lemma not_four_fr {n : ℕ} (hn : 3 ≤ n) (vertex : Fin n → Plane)
  (hinj : Function.Injective vertex)
  (hne_frontier : (⋃ i,side vertex i) ≠ frontier unitSquare) :
  let v := fun i => toC (vertex i)
  ¬ (HasEdge v c00 c10 ∧ HasEdge v c10 c11 ∧ HasEdge v c11 c01 ∧ HasEdge v c01 c00) := by
 intro v ⟨hB,hR,hT,hL⟩
 apply hne_frontier
 have hinjv : Function.Injective v := toC_injective.comp hinj
 have hdeg2 : ∀ (p q₁ q₂ : ℂ),q₁ ≠ q₂ → HasEdge v p q₁ → HasEdge v p q₂ →
   ∃ i : Fin n,v i = p ∧
    ((v (finRotate n i) = q₁ ∧ v ((finRotate n).symm i) = q₂) ∨
     (v (finRotate n i) = q₂ ∧ v ((finRotate n).symm i) = q₁)) := by
  intro p q₁ q₂ hq h1 h2
  rcases h1 with ⟨i₁,⟨hi₁,hi₁'⟩ | ⟨hi₁,hi₁'⟩⟩ <;>
  rcases h2 with ⟨i₂,⟨hi₂,hi₂'⟩ | ⟨hi₂,hi₂'⟩⟩
  · exfalso;exact hq (by rw [← hi₁',hinjv (hi₁.trans hi₂.symm),hi₂'])
  · have heq : i₁ = finRotate n i₂ := hinjv (hi₁.trans hi₂'.symm)
    refine ⟨i₁,hi₁,Or.inl ⟨hi₁',?_⟩⟩
    rw [heq,Equiv.symm_apply_apply];exact hi₂
  · have heq : finRotate n i₁ = i₂ := hinjv (hi₁'.trans hi₂.symm)
    refine ⟨i₂,hi₂,Or.inr ⟨hi₂',?_⟩⟩
    rw [← heq,Equiv.symm_apply_apply];exact hi₁
  · exfalso
    have heq : finRotate n i₁ = finRotate n i₂ := hinjv (hi₁'.trans hi₂'.symm)
    have heq' : i₁ = i₂ := (finRotate n).injective heq
    exact hq (by rw [← hi₁,heq',hi₂])
 have hc_ne : c00 ≠ c10 ∧ c00 ≠ c11 ∧ c00 ≠ c01 ∧ c10 ≠ c11 ∧ c10 ≠ c01 ∧ c11 ≠ c01 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;>
   have := congrArg Complex.re h <;> have := congrArg Complex.im h <;>
   simp [c00,c10,c11,c01] at *
 have hHasSym : ∀ p q,HasEdge v p q → HasEdge v q p := by
  rintro p q ⟨i,h | h⟩ <;> exact ⟨i,by tauto⟩
 rcases hdeg2 c00 c10 c01 hc_ne.2.2.2.2.1 hB (hHasSym _ _ hL) with ⟨i0,hi0,h0⟩
 rcases hdeg2 c10 c11 c00 hc_ne.2.1.symm hR (hHasSym _ _ hB) with ⟨i1,hi1,h1⟩
 rcases hdeg2 c11 c01 c10 hc_ne.2.2.2.2.1.symm hT (hHasSym _ _ hR) with ⟨i2,hi2,h2⟩
 rcases hdeg2 c01 c00 c11 hc_ne.2.1 hL (hHasSym _ _ hT) with ⟨i3,hi3,h3⟩
 have hwalk4 : ∀ (a b c d : Fin n),
   finRotate n a = b → finRotate n b = c → finRotate n c = d → finRotate n d = a →
   ∀ j : Fin n,j = a ∨ j = b ∨ j = c ∨ j = d := by
  intro a b c d hab hbc hcd hda j
  have hpow : ∀ k : ℕ,(finRotate n)^[k] a = a ∨ (finRotate n)^[k] a = b ∨
    (finRotate n)^[k] a = c ∨ (finRotate n)^[k] a = d := by
   intro k
   induction k with
   | zero => left;rfl
   | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h | h <;> rw [h]
    · right;left;exact hab
    · right;right;left;exact hbc
    · right;right;right;exact hcd
    · left;exact hda
  have hreach : ∃ k : ℕ,(finRotate n)^[k] a = j := by
   have hiter : ∀ k : ℕ,((finRotate n)^[k] a).val = (a.val + k) % n := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt a.isLt]
    | succ k ih =>
     rw [Function.iterate_succ_apply',val_rot,ih]
     split_ifs with hlt
     · have h1 : (a.val + k) % n + 1 = n := by omega
       have h2 : (a.val + (k + 1)) % n = ((a.val + k) % n + 1) % n := by
        rw [← add_assoc,Nat.mod_add_mod]
       rw [h2,h1,Nat.mod_self]
     · have hlt_mod : (a.val + k) % n < n := Nat.mod_lt _ (by omega)
       have h2 : (a.val + (k + 1)) % n = ((a.val + k) % n + 1) % n := by
        rw [← add_assoc,Nat.mod_add_mod]
       rw [h2]
       exact (Nat.mod_eq_of_lt (by omega)).symm
   refine ⟨(j.val + n - a.val) % n,Fin.ext ?_⟩
   rw [hiter]
   have hlt1 : a.val < n := a.isLt
   have hlt2 : j.val < n := j.isLt
   rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
   have : a.val + (j.val + n - a.val) = j.val + n := by omega
   rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hlt2]
  rcases hreach with ⟨k,rfl⟩
  exact hpow k
 have hcover : ∀ j : Fin n,
   segment ℝ (v j) (v (finRotate n j)) = segment ℝ c00 c10 ∨
   segment ℝ (v j) (v (finRotate n j)) = segment ℝ c10 c11 ∨
   segment ℝ (v j) (v (finRotate n j)) = segment ℝ c11 c01 ∨
   segment ℝ (v j) (v (finRotate n j)) = segment ℝ c01 c00 := by
  rcases h0 with ⟨h0f,h0b⟩ | ⟨h0f,h0b⟩
  · have hab : finRotate n i0 = i1 := hinjv (h0f.trans hi1.symm)
    have hbc : finRotate n i1 = i2 := by
     rcases h1 with ⟨h1f,_⟩ | ⟨h1f,h1b⟩
     · exact hinjv (h1f.trans hi2.symm)
     · exfalso;rw [← hab,Equiv.symm_apply_apply,hi0] at h1b;exact hc_ne.2.1 h1b
    have hcd : finRotate n i2 = i3 := by
     rcases h2 with ⟨h2f,_⟩ | ⟨h2f,h2b⟩
     · exact hinjv (h2f.trans hi3.symm)
     · exfalso;rw [← hbc,Equiv.symm_apply_apply,hi1] at h2b;exact hc_ne.2.2.2.2.1 h2b
    have hda : finRotate n i3 = i0 := by
     rcases h3 with ⟨h3f,_⟩ | ⟨h3f,h3b⟩
     · exact hinjv (h3f.trans hi0.symm)
     · exfalso;rw [← hcd,Equiv.symm_apply_apply,hi2] at h3b;exact hc_ne.2.1.symm h3b
    intro j
    rcases hwalk4 i0 i1 i2 i3 hab hbc hcd hda j with rfl | rfl | rfl | rfl
    · left;rw [hab,hi0,hi1]
    · right;left;rw [hbc,hi1,hi2]
    · right;right;left;rw [hcd,hi2,hi3]
    · right;right;right;rw [hda,hi3,hi0]
  · have had : finRotate n i0 = i3 := hinjv (h0f.trans hi3.symm)
    have hdc : finRotate n i3 = i2 := by
     rcases h3 with ⟨_,h3b⟩ | ⟨h3f,_⟩
     · exfalso;rw [← had,Equiv.symm_apply_apply,hi0] at h3b;exact hc_ne.2.1 h3b
     · exact hinjv (h3f.trans hi2.symm)
    have hcb : finRotate n i2 = i1 := by
     rcases h2 with ⟨_,h2b⟩ | ⟨h2f,_⟩
     · exfalso;rw [← hdc,Equiv.symm_apply_apply,hi3] at h2b;exact hc_ne.2.2.2.2.1.symm h2b
     · exact hinjv (h2f.trans hi1.symm)
    have hba : finRotate n i1 = i0 := by
     rcases h1 with ⟨_,h1b⟩ | ⟨h1f,_⟩
     · exfalso;rw [← hcb,Equiv.symm_apply_apply,hi2] at h1b;exact hc_ne.2.1.symm h1b
     · exact hinjv (h1f.trans hi0.symm)
    intro j
    rcases hwalk4 i0 i3 i2 i1 had hdc hcb hba j with rfl | rfl | rfl | rfl
    · right;right;right;rw [had,hi0,hi3,segment_symm]
    · right;right;left;rw [hdc,hi3,hi2,segment_symm]
    · right;left;rw [hcb,hi2,hi1,segment_symm]
    · left;rw [hba,hi1,hi0,segment_symm]
 have himg : toC '' (⋃ i,side vertex i) = toC '' frontier unitSquare := by
  rw [frontier_unitSquare_eq_toC]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    have hseg : toC x ∈ segment ℝ (v j) (v (finRotate n j)) := (toC_mem_segment_iff _ _ _).mp hj
    rcases hcover j with h | h | h | h <;> rw [h] at hseg
    · exact Or.inl (Or.inl (Or.inl hseg))
    · exact Or.inl (Or.inl (Or.inr hseg))
    · exact Or.inl (Or.inr hseg)
    · exact Or.inr hseg
  · intro hz
    have hseg_in : ∀ p q,HasEdge v p q → z ∈ segment ℝ p q → z ∈ toC '' (⋃ i,side vertex i) := by
     rintro p q ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ hzp
     · rcases hzp with ⟨a,b,ha,hb,hab,rfl⟩
       refine ⟨a • vertex i + b • vertex (finRotate n i),
        mem_iUnion.mpr ⟨i,⟨a,b,ha,hb,hab,rfl⟩⟩,?_⟩
       rw [toC_add,toC_smul,toC_smul];rfl
     · rw [segment_symm] at hzp
       rcases hzp with ⟨a,b,ha,hb,hab,rfl⟩
       refine ⟨a • vertex i + b • vertex (finRotate n i),
        mem_iUnion.mpr ⟨i,⟨a,b,ha,hb,hab,rfl⟩⟩,?_⟩
       rw [toC_add,toC_smul,toC_smul];rfl
    rcases hz with ((hz | hz) | hz) | hz
    · exact hseg_in c00 c10 hB hz
    · exact hseg_in c10 c11 hR hz
    · exact hseg_in c11 c01 hT hz
    · exact hseg_in c01 c00 hL hz
 exact toC_injective.image_injective himg
private lemma ex_orig_scale {n : ℕ} (P : SPoly n)
  (hsq : ∀ i,(P.v i).re ∈ Icc (0 : ℝ) 1 ∧ (P.v i).im ∈ Icc (0 : ℝ) 1)
  (hunit : ∀ i,‖P.v (finRotate n i) - P.v i‖ = 1)
  (hnot4 : ¬ (HasEdge P.v c00 c10 ∧ HasEdge P.v c10 c11 ∧
        HasEdge P.v c11 c01 ∧ HasEdge P.v c01 c00)) :
  ∃ (O : ℂ) (a b : ℝ),0 < a ∧ 0 < b ∧
   (∀ i,‖P.v i - O‖ < 1) ∧
   (∀ i,dot (diagMap a b O (P.v i)) (diagMap a b O (P.v (finRotate n i))) < 0) ∧
   (∀ i j,i ≠ j → cross (diagMap a b O (P.v i)) (diagMap a b O (P.v j)) ≠ 0) := by
 have hstep1 : ∃ (O₀ : ℂ) (a b : ℝ),0 < a ∧ 0 < b ∧
   (∀ i,‖P.v i - O₀‖ < 1) ∧
   (∀ i,dot (diagMap a b O₀ (P.v i)) (diagMap a b O₀ (P.v (finRotate n i))) < 0) := by
  let ctr : ℂ := ⟨1 / 2,1 / 2⟩
  let isFrame (i : Fin n) : Prop :=
   dot (P.v i - ctr) (P.v (finRotate n i) - ctr) = 0
  have hnonframe_neg : ∀ i : Fin n,¬ isFrame i →
    dot (P.v i - ctr) (P.v (finRotate n i) - ctr) < 0 := fun i hni =>
   lt_of_le_of_ne (unit_edge_centered_dot_le (hsq i) (hsq (finRotate n i)) (hunit i)) hni
  have hcase : ∃ (O : ℝ → ℂ) (a b : ℝ → ℝ),
    Continuous O ∧ Continuous a ∧ Continuous b ∧
    O 0 = ctr ∧ a 0 = 1 ∧ b 0 = 1 ∧
    (∀ ε,0 < ε → ε < 1 / 16 → 0 < a ε ∧ 0 < b ε) ∧
    (∀ i : Fin n,isFrame i → ∀ ε,0 < ε → ε < 1 / 16 →
     dot (diagMap (a ε) (b ε) (O ε) (P.v i))
      (diagMap (a ε) (b ε) (O ε) (P.v (finRotate n i))) < 0) := by
   classical
   have hmk_cont : ∀ (f g : ℝ → ℝ),Continuous f → Continuous g →
     Continuous (fun ε => (⟨f ε,g ε⟩ : ℂ)) := by
    intro f g hf hg
    have heq : (fun ε => (⟨f ε,g ε⟩ : ℂ)) = fun ε => (f ε : ℂ) + (g ε : ℂ) * I := by
     funext ε;apply Complex.ext <;> simp
    rw [heq]
    exact (continuous_ofReal.comp hf).add ((continuous_ofReal.comp hg).mul continuous_const)
   by_cases hBT : HasEdge P.v c00 c10 ∧ HasEdge P.v c11 c01
   ·
    have hnotLR : ¬ (HasEdge P.v c10 c11 ∧ HasEdge P.v c01 c00) := fun h =>
     hnot4 ⟨hBT.1,h.1,hBT.2,h.2⟩
    let u : ℝ := if HasEdge P.v c01 c00 then -1 else if HasEdge P.v c10 c11 then 1 else 0
    refine ⟨fun ε => ⟨1 / 2 + ε * u,1 / 2⟩,fun ε => Real.sqrt (1 + ε),fun _ => 1,
     hmk_cont _ _ (continuous_const.add (continuous_id.mul continuous_const)) continuous_const,
     Real.continuous_sqrt.comp (continuous_const.add continuous_id),continuous_const,
     by apply Complex.ext <;> simp [ctr],by simp,rfl,?_,?_⟩
    · intro ε hε _
      exact ⟨Real.sqrt_pos.mpr (by linarith),zero_lt_one⟩
    · intro i hi ε hε hε16
      have hfr := (unit_edge_centered_dot_eq_zero_iff (hsq i) (hsq (finRotate n i)) (hunit i)).mp hi
      have hsq_a : Real.sqrt (1 + ε) * Real.sqrt (1 + ε) = 1 + ε :=
       Real.mul_self_sqrt (by linarith)
      dsimp [dot,diagMap]
      have hmul : ∀ x y : ℝ,Real.sqrt (1 + ε) * x * (Real.sqrt (1 + ε) * y) = (1 + ε) * (x * y) := by
       intro x y;calc Real.sqrt (1 + ε) * x * (Real.sqrt (1 + ε) * y)
         = (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) * (x * y) := by ring
        _ = (1 + ε) * (x * y) := by rw [hsq_a]
      rw [hmul]
      have hu_sq : u ^ 2 ≤ 1 := by dsimp [u];split_ifs <;> norm_num
      have hεu : ε ^ 2 * u ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) hu_sq
      have hneg1 : -ε / 4 + (1 + ε) * (ε ^ 2 * u ^ 2) < 0 := by nlinarith
      have hneg2 : -3 / 4 * ε + ε ^ 3 < 0 := by
       have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
       nlinarith
      rcases hfr with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩) |
       (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · rw [h1,h2];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hneg1
      · rw [h1,h2];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hneg1
      ·
       have hR : HasEdge P.v c10 c11 := ⟨i,Or.inl ⟨h1,h2⟩⟩
       have hnotL : ¬ HasEdge P.v c01 c00 := fun hL => hnotLR ⟨hR,hL⟩
       have hu1 : u = 1 := by dsimp [u];rw [if_neg hnotL,if_pos hR]
       rw [h1,h2,hu1];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hneg2
      · have hR : HasEdge P.v c10 c11 := ⟨i,Or.inr ⟨h1,h2⟩⟩
        have hnotL : ¬ HasEdge P.v c01 c00 := fun hL => hnotLR ⟨hR,hL⟩
        have hu1 : u = 1 := by dsimp [u];rw [if_neg hnotL,if_pos hR]
        rw [h1,h2,hu1];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hneg2
      · rw [h1,h2];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hneg1
      · rw [h1,h2];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hneg1
      ·
       have hL : HasEdge P.v c01 c00 := ⟨i,Or.inl ⟨h1,h2⟩⟩
       have hu1 : u = -1 := by dsimp [u];rw [if_pos hL]
       rw [h1,h2,hu1];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hneg2
      · have hL : HasEdge P.v c01 c00 := ⟨i,Or.inr ⟨h1,h2⟩⟩
        have hu1 : u = -1 := by dsimp [u];rw [if_pos hL]
        rw [h1,h2,hu1];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hneg2
   · by_cases hLR : HasEdge P.v c10 c11 ∧ HasEdge P.v c01 c00
     ·
      let u : ℝ := if HasEdge P.v c00 c10 then -1 else if HasEdge P.v c11 c01 then 1 else 0
      refine ⟨fun ε => ⟨1 / 2,1 / 2 + ε * u⟩,fun _ => 1,fun ε => Real.sqrt (1 + ε),
       hmk_cont _ _ continuous_const (continuous_const.add (continuous_id.mul continuous_const)),
       continuous_const,Real.continuous_sqrt.comp (continuous_const.add continuous_id),
       by apply Complex.ext <;> simp [ctr],rfl,by simp,?_,?_⟩
      · intro ε hε _
        exact ⟨zero_lt_one,Real.sqrt_pos.mpr (by linarith)⟩
      · intro i hi ε hε hε16
        have hfr := (unit_edge_centered_dot_eq_zero_iff (hsq i) (hsq (finRotate n i)) (hunit i)).mp hi
        have hsq_b : Real.sqrt (1 + ε) * Real.sqrt (1 + ε) = 1 + ε :=
         Real.mul_self_sqrt (by linarith)
        dsimp [dot,diagMap]
        have hmul : ∀ x y : ℝ,Real.sqrt (1 + ε) * x * (Real.sqrt (1 + ε) * y) = (1 + ε) * (x * y) := by
         intro x y;calc Real.sqrt (1 + ε) * x * (Real.sqrt (1 + ε) * y)
           = (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) * (x * y) := by ring
          _ = (1 + ε) * (x * y) := by rw [hsq_b]
        rw [hmul]
        have hu_sq : u ^ 2 ≤ 1 := by dsimp [u];split_ifs <;> norm_num
        have hεu : ε ^ 2 * u ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) hu_sq
        have hneg1 : -ε / 4 + (1 + ε) * (ε ^ 2 * u ^ 2) < 0 := by nlinarith
        have hneg2 : -3 / 4 * ε + ε ^ 3 < 0 := by
         have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
         nlinarith
        rcases hfr with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩) |
         (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
        · have hB : HasEdge P.v c00 c10 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have hu1 : u = -1 := by dsimp [u];rw [if_pos hB]
          rw [h1,h2,hu1];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hneg2
        · have hB : HasEdge P.v c00 c10 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have hu1 : u = -1 := by dsimp [u];rw [if_pos hB]
          rw [h1,h2,hu1];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hneg2
        · rw [h1,h2];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hneg1
        · rw [h1,h2];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hneg1
        · have hT : HasEdge P.v c11 c01 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have hnotB : ¬ HasEdge P.v c00 c10 := fun hB => hBT ⟨hB,hT⟩
          have hu1 : u = 1 := by dsimp [u];rw [if_neg hnotB,if_pos hT]
          rw [h1,h2,hu1];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hneg2
        · have hT : HasEdge P.v c11 c01 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have hnotB : ¬ HasEdge P.v c00 c10 := fun hB => hBT ⟨hB,hT⟩
          have hu1 : u = 1 := by dsimp [u];rw [if_neg hnotB,if_pos hT]
          rw [h1,h2,hu1];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hneg2
        · rw [h1,h2];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hneg1
        · rw [h1,h2];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hneg1
     ·
      let ux : ℝ := if HasEdge P.v c01 c00 then -1 else if HasEdge P.v c10 c11 then 1 else 0
      let uy : ℝ := if HasEdge P.v c00 c10 then -1 else if HasEdge P.v c11 c01 then 1 else 0
      refine ⟨fun ε => ⟨1 / 2 + ε * ux,1 / 2 + ε * uy⟩,fun _ => 1,fun _ => 1,
       hmk_cont _ _ (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const)),
       continuous_const,continuous_const,by apply Complex.ext <;> simp [ctr],rfl,rfl,
       fun _ _ _ => ⟨zero_lt_one,zero_lt_one⟩,?_⟩
      · intro i hi ε hε hε16
        have hfr := (unit_edge_centered_dot_eq_zero_iff (hsq i) (hsq (finRotate n i)) (hunit i)).mp hi
        dsimp [dot,diagMap]
        have hux_sq : ux ^ 2 ≤ 1 := by dsimp [ux];split_ifs <;> norm_num
        have huy_sq : uy ^ 2 ≤ 1 := by dsimp [uy];split_ifs <;> norm_num
        have hεux : ε ^ 2 * ux ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) hux_sq
        have hεuy : ε ^ 2 * uy ^ 2 ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) huy_sq
        have hnegX : -ε + ε ^ 2 + ε ^ 2 * ux ^ 2 < 0 := by nlinarith
        have hnegY : -ε + ε ^ 2 + ε ^ 2 * uy ^ 2 < 0 := by nlinarith
        rcases hfr with (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩) |
         (⟨h1,h2⟩ | ⟨h1,h2⟩) | (⟨h1,h2⟩ | ⟨h1,h2⟩)
        · have hB : HasEdge P.v c00 c10 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have huy : uy = -1 := by dsimp [uy];rw [if_pos hB]
          rw [h1,h2,huy];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hnegX
        · have hB : HasEdge P.v c00 c10 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have huy : uy = -1 := by dsimp [uy];rw [if_pos hB]
          rw [h1,h2,huy];dsimp [c00,c10];exact lt_of_eq_of_lt (by ring) hnegX
        · have hR : HasEdge P.v c10 c11 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have hnotL : ¬ HasEdge P.v c01 c00 := fun hL => hLR ⟨hR,hL⟩
          have hux : ux = 1 := by dsimp [ux];rw [if_neg hnotL,if_pos hR]
          rw [h1,h2,hux];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hnegY
        · have hR : HasEdge P.v c10 c11 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have hnotL : ¬ HasEdge P.v c01 c00 := fun hL => hLR ⟨hR,hL⟩
          have hux : ux = 1 := by dsimp [ux];rw [if_neg hnotL,if_pos hR]
          rw [h1,h2,hux];dsimp [c10,c11];exact lt_of_eq_of_lt (by ring) hnegY
        · have hT : HasEdge P.v c11 c01 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have hnotB : ¬ HasEdge P.v c00 c10 := fun hB => hBT ⟨hB,hT⟩
          have huy : uy = 1 := by dsimp [uy];rw [if_neg hnotB,if_pos hT]
          rw [h1,h2,huy];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hnegX
        · have hT : HasEdge P.v c11 c01 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have hnotB : ¬ HasEdge P.v c00 c10 := fun hB => hBT ⟨hB,hT⟩
          have huy : uy = 1 := by dsimp [uy];rw [if_neg hnotB,if_pos hT]
          rw [h1,h2,huy];dsimp [c11,c01];exact lt_of_eq_of_lt (by ring) hnegX
        · have hL : HasEdge P.v c01 c00 := ⟨i,Or.inl ⟨h1,h2⟩⟩
          have hux : ux = -1 := by dsimp [ux];rw [if_pos hL]
          rw [h1,h2,hux];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hnegY
        · have hL : HasEdge P.v c01 c00 := ⟨i,Or.inr ⟨h1,h2⟩⟩
          have hux : ux = -1 := by dsimp [ux];rw [if_pos hL]
          rw [h1,h2,hux];dsimp [c01,c00];exact lt_of_eq_of_lt (by ring) hnegY
  rcases hcase with ⟨O,a,b,hOc,hac,hbc,hO0,ha0,hb0,hpos,hframe⟩
  have hcont_norm : ∀ i : Fin n,Continuous (fun ε => ‖P.v i - O ε‖) := fun i =>
   (continuous_const.sub hOc).norm
  have hcont_dot : ∀ i : Fin n,Continuous (fun ε =>
    dot (diagMap (a ε) (b ε) (O ε) (P.v i))
     (diagMap (a ε) (b ε) (O ε) (P.v (finRotate n i)))) := by
   intro i
   dsimp [dot,diagMap]
   fun_prop
  have hnorm0 : ∀ i : Fin n,‖P.v i - O 0‖ < 1 := by
   intro i
   rw [hO0]
   have hsq_le : ‖P.v i - ctr‖ ^ 2 ≤ 1 / 2 := by
    rw [Complex.sq_norm,normSq_apply];simp only [sub_re,sub_im,ctr]
    rcases hsq i with ⟨⟨_,_⟩,⟨_,_⟩⟩;nlinarith
   nlinarith [norm_nonneg (P.v i - ctr)]
  have hnear_norm : ∀ᶠ ε in 𝓝 (0 : ℝ),∀ i : Fin n,‖P.v i - O ε‖ < 1 :=
   eventually_all.mpr fun i =>
    (hcont_norm i).continuousAt.eventually (Iio_mem_nhds (hnorm0 i))
  have hnear_nf : ∀ᶠ ε in 𝓝 (0 : ℝ),∀ i : Fin n,¬ isFrame i →
    dot (diagMap (a ε) (b ε) (O ε) (P.v i))
     (diagMap (a ε) (b ε) (O ε) (P.v (finRotate n i))) < 0 := by
   refine eventually_all.mpr fun i => ?_
   by_cases hi : isFrame i
   · exact Eventually.of_forall fun _ h => absurd hi h
   · have h0 : dot (diagMap (a 0) (b 0) (O 0) (P.v i))
       (diagMap (a 0) (b 0) (O 0) (P.v (finRotate n i))) < 0 := by
      have hdi : ∀ z,diagMap (a 0) (b 0) (O 0) z = z - ctr := fun z => by
       apply Complex.ext <;> simp [diagMap,ha0,hb0,hO0]
      rw [hdi,hdi]
      exact hnonframe_neg i hi
     exact ((hcont_dot i).continuousAt.eventually (Iio_mem_nhds h0)).mono fun _ h _ => h
  have hnear := (hnear_norm.and hnear_nf).and (Iio_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
  rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ,hδ,hball⟩
  let ε : ℝ := min (δ / 2) (1 / 32)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt : dist ε 0 < δ := by
   rw [Real.dist_eq,sub_zero,abs_of_pos hε_pos]
   exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε16 : ε < 1 / 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hres := hball hε_lt
  refine ⟨O ε,a ε,b ε,(hpos ε hε_pos hε16).1,(hpos ε hε_pos hε16).2,hres.1.1,fun i => ?_⟩
  by_cases hi : isFrame i
  · exact hframe i hi ε hε_pos hε16
  · exact hres.1.2 i hi
 rcases hstep1 with ⟨O₀,a,b,ha,hb,hnorm0,hdot0⟩
 have hnear_norm : ∀ᶠ O in 𝓝 O₀,∀ i : Fin n,‖P.v i - O‖ < 1 :=
  eventually_all.mpr fun i =>
   ((continuous_const.sub continuous_id).norm).continuousAt.eventually (Iio_mem_nhds (hnorm0 i))
 have hnear_dot : ∀ᶠ O in 𝓝 O₀,∀ i : Fin n,
   dot (diagMap a b O (P.v i)) (diagMap a b O (P.v (finRotate n i))) < 0 := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun O : ℂ =>
    dot (diagMap a b O (P.v i)) (diagMap a b O (P.v (finRotate n i)))) := by
   dsimp [dot,diagMap];fun_prop
  exact hc.continuousAt.eventually (Iio_mem_nhds (hdot0 i))
 rcases Metric.eventually_nhds_iff.mp (hnear_norm.and hnear_dot) with ⟨δ,hδ,hball⟩
 let badX : Finset ℝ := Finset.univ.image (fun i : Fin n => (P.v i).re)
 obtain ⟨x,hxIoo,hxNot⟩ := (Ioo_infinite (show O₀.re - δ / 2 < O₀.re + δ / 2 by linarith)).exists_notMem_finset badX
 let badY : Finset ℝ :=
  (Finset.univ.product Finset.univ).image fun ij : Fin n × Fin n =>
   if (P.v ij.1).re = (P.v ij.2).re then 0
   else (x - (P.v ij.1).re) * ((P.v ij.2).im - (P.v ij.1).im) / ((P.v ij.2).re - (P.v ij.1).re) + (P.v ij.1).im
 obtain ⟨y,hyIoo,hyNot⟩ := (Ioo_infinite (show O₀.im - δ / 2 < O₀.im + δ / 2 by linarith)).exists_notMem_finset badY
 let O : ℂ := ⟨x,y⟩
 have hdistO : dist O O₀ < δ := by
  rw [dist_eq_norm,norm_def,normSq_apply]
  simp only [sub_re,sub_im,O]
  have hx2 : (x - O₀.re) ^ 2 < (δ / 2) ^ 2 := by nlinarith [hxIoo.1,hxIoo.2]
  have hy2 : (y - O₀.im) ^ 2 < (δ / 2) ^ 2 := by nlinarith [hyIoo.1,hyIoo.2]
  exact (Real.sqrt_lt' hδ).mpr (by nlinarith)
 have hO := hball hdistO
 refine ⟨O,a,b,ha,hb,hO.1,hO.2,fun i j hij hcr => ?_⟩
 have hcr0 : cross (P.v i - O) (P.v j - O) = 0 := by
  dsimp [cross,diagMap] at hcr ⊢
  have hab : a * b ≠ 0 := (mul_pos ha hb).ne'
  have : a * b * (((P.v i).re - x) * ((P.v j).im - y) - ((P.v i).im - y) * ((P.v j).re - x)) = 0 := by
   linarith
  exact (mul_eq_zero.mp this).resolve_left hab
 dsimp [cross,O] at hcr0
 by_cases hre : (P.v i).re = (P.v j).re
 ·
  have hfac : ((P.v i).re - x) * ((P.v j).im - (P.v i).im) = 0 := by
   rw [← hre] at hcr0;linarith
  rcases mul_eq_zero.mp hfac with hx_eq | him_eq
  · exact hxNot (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,by linarith⟩)
  · exact hij (P.inj (Complex.ext hre (by linarith)))
 ·
  have hne : (P.v j).re - (P.v i).re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
  have hy_eq : y = (x - (P.v i).re) * ((P.v j).im - (P.v i).im) / ((P.v j).re - (P.v i).re) + (P.v i).im := by
   field_simp [hne]
   linear_combination hcr0
  apply hyNot
  refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
  simp only [if_neg hre]
  exact hy_eq.symm
private lemma triangle_diameter_strict_lt {O p q x y : ℂ}
  (hp : ‖p - O‖ < 1) (hq : ‖q - O‖ < 1) (hpq : ‖q - p‖ = 1)
  (hx : ∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • O + b • p + c • q)
  (hy : ∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ y = a • O + b • p + c • q)
  (hne : ¬ ((x = p ∧ y = q) ∨ (x = q ∧ y = p))) :
  ‖y - x‖ < 1 := by
 have hO_lt : ∀ z,(∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ z = a • O + b • p + c • q) →
   ‖z - O‖ < 1 := by
  rintro z ⟨a,b,c,ha,hb,hc,habc,rfl⟩
  have hrew : a • O + b • p + c • q - O = b • (p - O) + c • (q - O) := by
   have : O = (a + b + c) • O := by rw [habc,one_smul]
   conv_lhs => rhs;rw [this]
   simp only [add_smul,smul_sub];ring
  rw [hrew]
  calc ‖b • (p - O) + c • (q - O)‖
    ≤ ‖b • (p - O)‖ + ‖c • (q - O)‖ := norm_add_le _ _
   _ = b * ‖p - O‖ + c * ‖q - O‖ := by
     rw [norm_smul,norm_smul,norm_of_nonneg hb,norm_of_nonneg hc]
   _ < b * 1 + c * 1 + a * 1 := by
     by_cases hbc : b = 0 ∧ c = 0
     · rw [hbc.1,hbc.2];linarith
     · push Not at hbc
       by_cases hb0 : b = 0
       · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm (hbc hb0))
         nlinarith
       · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
         nlinarith
   _ = 1 := by linarith
 have hp_lt : ∀ z,(∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ z = a • O + b • p + c • q) →
   z ≠ q → ‖z - p‖ < 1 := by
  rintro z ⟨a,b,c,ha,hb,hc,habc,rfl⟩ hzq
  have hrew : a • O + b • p + c • q - p = a • (O - p) + c • (q - p) := by
   have : p = (a + b + c) • p := by rw [habc,one_smul]
   conv_lhs => rhs;rw [this]
   simp only [add_smul,smul_sub];ring
  rw [hrew]
  have hc_lt1 : c < 1 := by
   by_contra hge;push Not at hge
   have hc1 : c = 1 := by linarith
   have ha0 : a = 0 := by linarith
   have hb0 : b = 0 := by linarith
   apply hzq;simp [ha0,hb0,hc1]
  calc ‖a • (O - p) + c • (q - p)‖
    ≤ ‖a • (O - p)‖ + ‖c • (q - p)‖ := norm_add_le _ _
   _ = a * ‖p - O‖ + c * 1 := by
     rw [norm_smul,norm_smul,norm_of_nonneg ha,norm_of_nonneg hc,norm_sub_rev,hpq]
   _ < 1 := by
     by_cases ha0 : a = 0
     · rw [ha0];linarith
     · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
       nlinarith
 have hq_lt : ∀ z,(∃ a b c : ℝ,0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ z = a • O + b • p + c • q) →
   z ≠ p → ‖z - q‖ < 1 := by
  rintro z ⟨a,b,c,ha,hb,hc,habc,rfl⟩ hzp
  have hrew : a • O + b • p + c • q - q = a • (O - q) + b • (p - q) := by
   have : q = (a + b + c) • q := by rw [habc,one_smul]
   conv_lhs => rhs;rw [this]
   simp only [add_smul,smul_sub];ring
  rw [hrew]
  have hb_lt1 : b < 1 := by
   by_contra hge;push Not at hge
   have hb1 : b = 1 := by linarith
   have ha0 : a = 0 := by linarith
   have hc0 : c = 0 := by linarith
   apply hzp;simp [ha0,hb1,hc0]
  calc ‖a • (O - q) + b • (p - q)‖
    ≤ ‖a • (O - q)‖ + ‖b • (p - q)‖ := norm_add_le _ _
   _ = a * ‖q - O‖ + b * 1 := by
     rw [norm_smul,norm_smul,norm_of_nonneg ha,norm_of_nonneg hb,
      norm_sub_rev,norm_sub_rev p q,hpq]
   _ < 1 := by
     by_cases ha0 : a = 0
     · rw [ha0];linarith
     · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
       nlinarith
 rcases hy with ⟨a,b,c,ha,hb,hc,habc,rfl⟩
 have hrew : a • O + b • p + c • q - x = a • (O - x) + b • (p - x) + c • (q - x) := by
  have : x = (a + b + c) • x := by rw [habc,one_smul]
  conv_lhs => rhs;rw [this]
  simp only [add_smul,smul_sub];ring
 rw [hrew]
 have h1 : ‖O - x‖ < 1 := by rw [norm_sub_rev];exact hO_lt x hx
 have h2 : ‖p - x‖ ≤ 1 := by
  by_cases hxq : x = q
  · rw [hxq,norm_sub_rev,hpq]
  · rw [norm_sub_rev];exact (hp_lt x hx hxq).le
 have h3 : ‖q - x‖ ≤ 1 := by
  by_cases hxp : x = p
  · rw [hxp,hpq]
  · rw [norm_sub_rev];exact (hq_lt x hx hxp).le
 calc ‖a • (O - x) + b • (p - x) + c • (q - x)‖
   ≤ ‖a • (O - x) + b • (p - x)‖ + ‖c • (q - x)‖ := norm_add_le _ _
  _ ≤ ‖a • (O - x)‖ + ‖b • (p - x)‖ + ‖c • (q - x)‖ := by linarith [norm_add_le (a • (O - x)) (b • (p - x))]
  _ = a * ‖O - x‖ + b * ‖p - x‖ + c * ‖q - x‖ := by
    rw [norm_smul,norm_smul,norm_smul,norm_of_nonneg ha,
     norm_of_nonneg hb,norm_of_nonneg hc]
  _ < 1 := by
    by_cases ha0 : a = 0
    · by_cases hxp : x = p
      · have hyq : a • O + b • p + c • q ≠ q := fun h => hne (Or.inl ⟨hxp,h⟩)
        have hc_lt1 : c < 1 := by
         by_contra hge;push Not at hge
         have hc1 : c = 1 := by linarith
         have hb0 : b = 0 := by linarith
         exact hyq (by simp [ha0,hb0,hc1])
        have hpx0 : ‖p - x‖ = 0 := by rw [hxp,sub_self,norm_zero]
        rw [ha0,hpx0];nlinarith
      · have hq_strict : ‖q - x‖ < 1 := by rw [norm_sub_rev];exact hq_lt x hx hxp
        by_cases hxq : x = q
        · have hyp : a • O + b • p + c • q ≠ p := fun h => hne (Or.inr ⟨hxq,h⟩)
          have hb_lt1 : b < 1 := by
           by_contra hge;push Not at hge
           have hb1 : b = 1 := by linarith
           have hc0 : c = 0 := by linarith
           exact hyp (by simp [ha0,hb1,hc0])
          have hqx0 : ‖q - x‖ = 0 := by rw [hxq,sub_self,norm_zero]
          rw [ha0,hqx0];nlinarith
        · have hp_strict : ‖p - x‖ < 1 := by rw [norm_sub_rev];exact hp_lt x hx hxq
          rw [ha0]
          by_cases hb0 : b = 0
          · nlinarith
          · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
            nlinarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
private lemma locally_constant_on_Icc {f : ℝ → ℤ} {a b : ℝ} (hab : a ≤ b)
  (hloc : ∀ t ∈ Icc a b,∃ δ > 0,∀ s,|s - t| < δ → f s = f t) :
  f b = f a := by
 let S : Set ℝ := {t ∈ Icc a b | ∀ u ∈ Icc a t,f u = f a}
 have haS : a ∈ S := ⟨⟨le_rfl,hab⟩,fun u hu => by
  have : u = a := le_antisymm hu.2 hu.1;rw [this]⟩
 have hbdd : BddAbove S := ⟨b,fun t ht => ht.1.2⟩
 let c : ℝ := sSup S
 have ha_le_c : a ≤ c := le_csSup hbdd haS
 have hc_le_b : c ≤ b := csSup_le ⟨a,haS⟩ (fun t ht => ht.1.2)
 rcases hloc c ⟨ha_le_c,hc_le_b⟩ with ⟨δ,hδ,hδ_eq⟩
 have hfc : f c = f a := by
  by_cases hca : c = a
  · rw [hca]
  · have hlt : c - δ / 2 < c := by linarith
    rcases exists_lt_of_lt_csSup ⟨a,haS⟩ hlt with ⟨t,htS,htc⟩
    have ht_le_c : t ≤ c := le_csSup hbdd htS
    have hdist : |t - c| < δ := by rw [abs_lt];constructor <;> linarith
    rw [← hδ_eq t hdist]
    exact htS.2 t ⟨htS.1.1,le_rfl⟩
 have hmem_ext : ∀ y ∈ Icc a b,y < c + δ → y ∈ S := by
  intro y hy hyc
  refine ⟨hy,fun u hu => ?_⟩
  by_cases huc : u ≤ c - δ / 2
  · have hlt : c - δ / 2 < c := by linarith
    rcases exists_lt_of_lt_csSup ⟨a,haS⟩ hlt with ⟨t,htS,htc⟩
    exact htS.2 u ⟨hu.1,le_trans huc htc.le⟩
  · push Not at huc
    have hdist : |u - c| < δ := by rw [abs_lt];constructor <;> linarith [hu.2]
    rw [hδ_eq u hdist,hfc]
 have hcb : c = b := by
  by_contra hne
  have hlt : c < b := lt_of_le_of_ne hc_le_b hne
  let y := min b (c + δ / 2)
  have hyS : y ∈ S := hmem_ext y ⟨le_trans ha_le_c (le_min hlt.le (by linarith)),min_le_left _ _⟩
   (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hy_le : y ≤ c := le_csSup hbdd hyS
  have hgt : c < y := lt_min hlt (by linarith)
  linarith
 rw [← hcb,hfc]
private lemma locally_constant_on_real {f : ℝ → ℤ}
  (hloc : ∀ t : ℝ,∃ δ > 0,∀ s,|s - t| < δ → f s = f t) (a b : ℝ) :
  f b = f a := by
 rcases le_total a b with hab | hba
 · exact locally_constant_on_Icc hab (fun t _ => hloc t)
 · exact (locally_constant_on_Icc hba (fun t _ => hloc t)).symm
private lemma mem_seg {a b z : ℂ} :
  z ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0 : ℝ) 1,(1 - t) • a + t • b = z := by
 simp only [segment,Set.mem_ofPred_eq]
 constructor
 · rintro ⟨s,t,hs,ht,hst,rfl⟩
   refine ⟨t,⟨ht,by linarith⟩,?_⟩
   have : s = 1 - t := by linarith
   rw [this]
 · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   exact ⟨1 - t,t,by linarith,ht0,by ring,rfl⟩
private lemma mem_oseg {a b z : ℂ} :
  z ∈ openSegment ℝ a b ↔ ∃ t ∈ Ioo (0 : ℝ) 1,(1 - t) • a + t • b = z := by
 simp only [openSegment,Set.mem_ofPred_eq]
 constructor
 · rintro ⟨s,t,hs,ht,hst,rfl⟩
   refine ⟨t,⟨ht,by linarith⟩,?_⟩
   have : s = 1 - t := by linarith
   rw [this]
 · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   exact ⟨1 - t,t,by linarith,ht0,by ring,rfl⟩
private lemma not_neg_consec {n : ℕ} (P : SPoly n) (i : Fin n) :
  ∀ c : ℝ,0 < c →
   P.v (finRotate n i) - P.v i ≠ (-c : ℂ) * (P.v i - P.v ((finRotate n).symm i)) := by
 intro c hc heq
 let prev := (finRotate n).symm i
 let next := finRotate n i
 have hn3 : 3 ≤ n := P.hn
 have hprev_ne : prev ≠ i := by
  intro h
  have := congrArg (finRotate n) h
  simp only [prev,Equiv.apply_symm_apply] at this
  exact rot_ne_self (by omega) i this.symm
 have hnext_ne : next ≠ i := rot_ne_self (by omega) i
 have hprev_ne_next : prev ≠ next := by
  intro h
  have h1 : (finRotate n) prev = i := Equiv.apply_symm_apply _ _
  have h2 : (finRotate n) next = i := by rw [← h,h1]
  have h3 : (finRotate n (finRotate n i)).val = i.val := congrArg Fin.val h2
  have hi : i.val < n := i.isLt
  simp only [val_rot] at h3
  split_ifs at h3 <;> omega
 have hvec : P.v next - P.v i = (c : ℂ) * (P.v prev - P.v i) := by
  linear_combination heq
 by_cases hc1 : c ≤ 1
 ·
  have hmem_prev : P.v next ∈ segment ℝ (P.v prev) (P.v (finRotate n prev)) := by
   rw [Equiv.apply_symm_apply,mem_seg]
   refine ⟨1 - c,⟨by linarith,by linarith⟩,?_⟩
   simp only [real_smul,ofReal_sub,ofReal_one]
   linear_combination -hvec
  have hmem_i : P.v next ∈ segment ℝ (P.v i) (P.v (finRotate n i)) := right_mem_segment ℝ _ _
  have hsub := P.simple i prev hprev_ne.symm ⟨hmem_i,hmem_prev⟩
  rw [Equiv.apply_symm_apply] at hsub
  rcases hsub.2 with h1 | h2
  · exact hprev_ne_next (P.inj h1).symm
  · exact hnext_ne (P.inj h2)
 · push Not at hc1
   have hmem_i : P.v prev ∈ segment ℝ (P.v i) (P.v (finRotate n i)) := by
    rw [mem_seg]
    refine ⟨1 / c,⟨by positivity,by rw [div_le_one hc];linarith⟩,?_⟩
    simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div]
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    field_simp [hc0]
    linear_combination hvec
   have hmem_prev : P.v prev ∈ segment ℝ (P.v prev) (P.v (finRotate n prev)) :=
    left_mem_segment ℝ _ _
   have hsub := P.simple i prev hprev_ne.symm ⟨hmem_i,hmem_prev⟩
   rcases hsub.1 with h1 | h2
   · exact hprev_ne (P.inj h1)
   · exact hprev_ne_next (P.inj h2)
private noncomputable def SPoly.tAng {n : ℕ} (P : SPoly n) (i : Fin n) : ℝ :=
 arg ((P.v (finRotate n i) - P.v i) / (P.v i - P.v ((finRotate n).symm i)))
private lemma SPoly.turnAngle_mem_Ioo {n : ℕ} (P : SPoly n) (i : Fin n) :
  -π < P.tAng i ∧ P.tAng i < π := by
 refine ⟨neg_pi_lt_arg _,?_⟩
 apply arg_lt_pi_iff.mpr
 by_contra h
 push Not at h
 have hn3 : 3 ≤ n := P.hn
 have hprev_ne : (finRotate n).symm i ≠ i := by
  intro heq
  have := congrArg (finRotate n) heq
  simp only [Equiv.apply_symm_apply] at this
  exact rot_ne_self (by omega) i this.symm
 have hd_in : P.v i - P.v ((finRotate n).symm i) ≠ 0 :=
  sub_ne_zero.mpr fun heq => hprev_ne (P.inj heq).symm
 have hd_out : P.v (finRotate n i) - P.v i ≠ 0 :=
  sub_ne_zero.mpr fun heq => rot_ne_self (by omega) i (P.inj heq)
 set z := (P.v (finRotate n i) - P.v i) / (P.v i - P.v ((finRotate n).symm i))
 have hz_re_neg : z.re < 0 := h.1
 have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [h.2])
 have hmul : P.v (finRotate n i) - P.v i = (-((-z.re : ℝ) : ℂ)) * (P.v i - P.v ((finRotate n).symm i)) := by
  have hcoeff : (-((-z.re : ℝ) : ℂ)) = z := by rw [ofReal_neg,neg_neg,← hz_eq]
  rw [hcoeff]
  exact (div_mul_cancel₀ _ hd_in).symm
 exact not_neg_consec P i (-z.re) (by linarith) hmul
private lemma SPoly.turnAngle_rev {n : ℕ} (P : SPoly n) (i : Fin n) :
  P.rev.tAng i = -P.tAng i.rev := by
 have hrot_rev : ∀ k : Fin n,(finRotate n k).rev = (finRotate n).symm k.rev := by
  intro k
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply]
  ext
  simp only [val_rot,Fin.val_rev]
  have hk : k.val < n := k.isLt
  split_ifs <;> omega
 have hsymm_rev : ∀ k : Fin n,((finRotate n).symm k).rev = finRotate n k.rev := by
  intro k
  have := hrot_rev ((finRotate n).symm k)
  rw [Equiv.apply_symm_apply] at this
  have := congrArg (finRotate n) this
  rw [Equiv.apply_symm_apply] at this
  exact this.symm
 dsimp [SPoly.tAng,SPoly.rev]
 rw [hrot_rev,hsymm_rev]
 set u := P.v (finRotate n i.rev) - P.v i.rev
 set v := P.v i.rev - P.v ((finRotate n).symm i.rev)
 have hratio : (P.v ((finRotate n).symm i.rev) - P.v i.rev) /
   (P.v i.rev - P.v (finRotate n i.rev)) = (u / v)⁻¹ := by
  have h1 : P.v ((finRotate n).symm i.rev) - P.v i.rev = -v := by ring
  have h2 : P.v i.rev - P.v (finRotate n i.rev) = -u := by ring
  rw [h1,h2,neg_div_neg_eq,inv_div]
 rw [hratio]
 have hlt : arg (u / v) < π := (P.turnAngle_mem_Ioo i.rev).2
 rw [arg_inv]
 have hne_pi : arg (u / v) ≠ π := hlt.ne
 simp [hne_pi]
private lemma SPoly.sum_turnAngle_rev {n : ℕ} (P : SPoly n) :
  ∑ i : Fin n,P.rev.tAng i = -(∑ i : Fin n,P.tAng i) := by
 simp_rw [P.turnAngle_rev,Finset.sum_neg_distrib]
 congr 1
 exact Equiv.sum_comp Fin.revPerm (fun i => P.tAng i)
private def SPoly.rot {n : ℕ} (P : SPoly n) (u : ℂ) (hu : u ≠ 0) : SPoly n where
 hn := P.hn
 v := fun i => u * P.v i
 inj := (mul_right_injective₀ hu).comp P.inj
 simple := by
  intro i j hij x hx
  have hseg : ∀ a b : ℂ,segment ℝ (u * a) (u * b) = (u * ·) '' segment ℝ a b := by
   intro a b;ext y;simp only [mem_image,mem_seg]
   constructor
   · rintro ⟨t,ht,rfl⟩
     refine ⟨(1 - t) • a + t • b,⟨t,ht,rfl⟩,?_⟩
     simp only [real_smul];ring
   · rintro ⟨z,⟨t,ht,rfl⟩,rfl⟩
     refine ⟨t,ht,?_⟩
     simp only [real_smul];ring
  rw [hseg,hseg] at hx
  rcases hx with ⟨⟨p,hp,rfl⟩,⟨q,hq,hqp⟩⟩
  have hpeq : p = q := mul_left_cancel₀ hu hqp.symm
  subst hpeq
  rcases P.simple i j hij ⟨hp,hq⟩ with ⟨h1,h2⟩
  constructor
  · rcases h1 with rfl | rfl <;> simp
  · rcases h2 with rfl | rfl <;> simp
private lemma SPoly.boundary_rot {n : ℕ} (P : SPoly n) (u : ℂ) (hu : u ≠ 0) (p : ℂ) :
  u * p ∈ (P.rot u hu).bd ↔ p ∈ P.bd := by
 simp only [SPoly.bd,SPoly.edge,SPoly.rot,mem_iUnion,mem_seg]
 constructor
 · rintro ⟨i,t,ht,heq⟩
   refine ⟨i,t,ht,mul_left_cancel₀ hu ?_⟩
   simpa only [real_smul,mul_add,mul_left_comm] using heq
 · rintro ⟨i,t,ht,rfl⟩
   refine ⟨i,t,ht,?_⟩
   simp only [real_smul];ring
private def SPoly.shift {n : ℕ} (P : SPoly n) (k : ℕ) : SPoly n where
 hn := P.hn
 v := fun i => P.v (((finRotate n) ^ k) i)
 inj := P.inj.comp ((finRotate n) ^ k).injective
 simple := by
  intro i j hij x hx
  have hcomm : ∀ m : Fin n,((finRotate n) ^ k) (finRotate n m) = finRotate n (((finRotate n) ^ k) m) := by
   intro m
   change (((finRotate n) ^ k) * (finRotate n)) m = ((finRotate n) * ((finRotate n) ^ k)) m
   rw [pow_mul_comm']
  rw [hcomm i,hcomm j] at hx
  have hij' : ((finRotate n) ^ k) i ≠ ((finRotate n) ^ k) j := fun h =>
   hij (((finRotate n) ^ k).injective h)
  have hsub := P.simple _ _ hij' hx
  simpa only [hcomm] using hsub
private lemma SPoly.sum_turnAngle_shift {n : ℕ} (P : SPoly n) (k : ℕ) :
  ∑ i : Fin n,(P.shift k).tAng i = ∑ i : Fin n,P.tAng i := by
 have hcomm : ∀ m : Fin n,((finRotate n) ^ k) (finRotate n m) = finRotate n (((finRotate n) ^ k) m) := by
  intro m
  change (((finRotate n) ^ k) * (finRotate n)) m = ((finRotate n) * ((finRotate n) ^ k)) m
  rw [pow_mul_comm']
 have hcomm_symm : ∀ m : Fin n,((finRotate n) ^ k) ((finRotate n).symm m) =
   (finRotate n).symm (((finRotate n) ^ k) m) := by
  intro m
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply,← hcomm,Equiv.apply_symm_apply]
 have hpt : ∀ i : Fin n,(P.shift k).tAng i = P.tAng (((finRotate n) ^ k) i) := by
  intro i
  dsimp [SPoly.tAng,SPoly.shift]
  rw [hcomm,hcomm_symm]
 simp_rw [hpt]
 exact Equiv.sum_comp ((finRotate n) ^ k) (fun i => P.tAng i)
private lemma SPoly.boundary_shift {n : ℕ} (P : SPoly n) (k : ℕ) :
  (P.shift k).bd = P.bd := by
 have hcomm : ∀ m : Fin n,((finRotate n) ^ k) (finRotate n m) = finRotate n (((finRotate n) ^ k) m) := by
  intro m
  change (((finRotate n) ^ k) * (finRotate n)) m = ((finRotate n) * ((finRotate n) ^ k)) m
  rw [pow_mul_comm']
 ext x
 simp only [SPoly.bd,SPoly.edge,SPoly.shift,mem_iUnion]
 constructor
 · rintro ⟨i,hi⟩
   rw [hcomm] at hi
   exact ⟨((finRotate n) ^ k) i,hi⟩
 · rintro ⟨j,hj⟩
   refine ⟨(((finRotate n) ^ k).symm) j,?_⟩
   rw [hcomm,Equiv.apply_symm_apply]
   exact hj
private noncomputable def eSR (a b p : ℂ) : ℤ :=
 if a.im ≤ p.im ∧ p.im < b.im ∧ 0 < cross (b - a) (p - a) then 1
 else if b.im ≤ p.im ∧ p.im < a.im ∧ cross (b - a) (p - a) < 0 then -1
 else 0
private lemma edgeSignedRight_swap (a b p : ℂ) :
  eSR b a p = -eSR a b p := by
 have hcr : cross (a - b) (p - b) = -cross (b - a) (p - a) := by
  dsimp [cross];ring
 by_cases h1 : a.im ≤ p.im ∧ p.im < b.im ∧ 0 < cross (b - a) (p - a)
 · have h3 : a.im ≤ p.im ∧ p.im < b.im ∧ -cross (b - a) (p - a) < 0 := ⟨h1.1,h1.2.1,by linarith⟩
   simp [eSR,hcr,h1,h3]
 · by_cases h2 : b.im ≤ p.im ∧ p.im < a.im ∧ cross (b - a) (p - a) < 0
   · have h3 : b.im ≤ p.im ∧ p.im < a.im ∧ 0 < -cross (b - a) (p - a) := ⟨h2.1,h2.2.1,by linarith⟩
     simp [eSR,hcr,h1,h2,h3]
   · simp [eSR,hcr,h1,h2]
private noncomputable def sRt {n : ℕ} (P : SPoly n) (p : ℂ) : ℤ :=
 ∑ i : Fin n,eSR (P.v i) (P.v (finRotate n i)) p
private lemma signedRight_shift {n : ℕ} (P : SPoly n) (k : ℕ) (p : ℂ) :
  sRt (P.shift k) p = sRt P p := by
 have hcomm : ∀ m : Fin n,((finRotate n) ^ k) (finRotate n m) = finRotate n (((finRotate n) ^ k) m) := by
  intro m
  change (((finRotate n) ^ k) * (finRotate n)) m = ((finRotate n) * ((finRotate n) ^ k)) m
  rw [pow_mul_comm']
 dsimp [sRt,SPoly.shift]
 simp_rw [hcomm]
 exact Equiv.sum_comp ((finRotate n) ^ k) (fun i => eSR (P.v i) (P.v (finRotate n i)) p)
private lemma signedRight_rev {n : ℕ} (P : SPoly n) (p : ℂ) :
  sRt P.rev p = -sRt P p := by
 have hrot : ∀ k : Fin n,finRotate n (finRotate n k).rev = k.rev := by
  intro k
  ext
  simp only [val_rot,Fin.val_rev]
  have hk : k.val < n := k.isLt
  split_ifs <;> omega
 dsimp [sRt,SPoly.rev]
 have h1 : ∑ i : Fin n,eSR (P.v i.rev) (P.v (finRotate n i).rev) p =
   ∑ i : Fin n,-eSR (P.v (finRotate n i).rev) (P.v (finRotate n (finRotate n i).rev)) p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrot i,edgeSignedRight_swap]
 rw [h1,Finset.sum_neg_distrib]
 congr 1
 exact Equiv.sum_comp ((finRotate n).trans Fin.revPerm)
  (fun i => eSR (P.v i) (P.v (finRotate n i)) p)
private lemma sRt_im_gt {n : ℕ} (P : SPoly n) {p : ℂ}
  (h : ∀ i : Fin n,(P.v i).im < p.im) : sRt P p = 0 := by
 refine Finset.sum_eq_zero fun i _ => ?_
 dsimp [eSR]
 have h1 := h i
 have h2 := h (finRotate n i)
 split_ifs <;> linarith
private lemma signedRight_zero_of_im_lt {n : ℕ} (P : SPoly n) {p : ℂ}
  (h : ∀ i : Fin n,p.im < (P.v i).im) : sRt P p = 0 := by
 refine Finset.sum_eq_zero fun i _ => ?_
 dsimp [eSR]
 have h1 := h i
 have h2 := h (finRotate n i)
 split_ifs <;> linarith
private lemma signedRight_zero_of_re_gt {n : ℕ} (P : SPoly n) {p : ℂ}
  (h : ∀ i : Fin n,(P.v i).re < p.re) : sRt P p = 0 := by
 refine Finset.sum_eq_zero fun i _ => ?_
 dsimp [eSR]
 have h1 := h i
 have h2 := h (finRotate n i)
 split_ifs with c1 c2
 · exfalso
   rcases c1 with ⟨ha,hb,hcr⟩
   dsimp [cross] at hcr
   nlinarith
 · exfalso
   rcases c2 with ⟨hb,ha,hcr⟩
   dsimp [cross] at hcr
   nlinarith
 · rfl
private noncomputable def vSh (p₀ p z : ℂ) : ℤ :=
 if z.im = p₀.im ∧ p₀.re < z.re ∧ p.im < p₀.im then 1 else 0
private lemma cr_ne_im {a b p₀ : ℂ} (hnot : p₀ ∉ segment ℝ a b)
  (hbetween : (a.im ≤ p₀.im ∧ p₀.im < b.im) ∨ (b.im ≤ p₀.im ∧ p₀.im < a.im)) :
  cross (b - a) (p₀ - a) ≠ 0 := by
 intro hcr
 apply hnot
 rw [mem_seg]
 have hne : b.im - a.im ≠ 0 := by rcases hbetween with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
 let t : ℝ := (p₀.im - a.im) / (b.im - a.im)
 have ht : t ∈ Icc (0 : ℝ) 1 := by
  rcases hbetween with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
     (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
 refine ⟨t,ht,Complex.ext ?_ ?_⟩
 · simp only [add_re,real_smul,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,t]
   dsimp [cross] at hcr
   field_simp [hne]
   linarith
 · simp only [add_im,real_smul,mul_im,ofReal_re,
    ofReal_im,zero_mul,add_zero,t]
   field_simp [hne]
   ring
private lemma eSR_sub {a b p₀ : ℂ} (hnot : p₀ ∉ segment ℝ a b) :
  ∃ r > 0,∀ p,dist p p₀ < r →
   eSR a b p - eSR a b p₀ =
    vSh p₀ p b - vSh p₀ p a := by
 have ha_ne : p₀ ≠ a := fun h => hnot (h ▸ left_mem_segment ℝ a b)
 have hb_ne : p₀ ≠ b := fun h => hnot (h ▸ right_mem_segment ℝ a b)
 by_cases hab_im : a.im = p₀.im ∧ b.im = p₀.im
 · refine ⟨1,zero_lt_one,fun p _ => ?_⟩
   have hsame : (p₀.re < a.re ∧ p₀.re < b.re) ∨ (a.re < p₀.re ∧ b.re < p₀.re) := by
    have ha_re : a.re ≠ p₀.re := fun h => ha_ne (Complex.ext h.symm hab_im.1.symm)
    have hb_re : b.re ≠ p₀.re := fun h => hb_ne (Complex.ext h.symm hab_im.2.symm)
    by_contra h
    push Not at h
    have hord : (a.re < p₀.re ∧ p₀.re < b.re) ∨ (b.re < p₀.re ∧ p₀.re < a.re) := by
     rcases lt_or_gt_of_ne ha_re with ha | ha <;> rcases lt_or_gt_of_ne hb_re with hb | hb
     · exact absurd hb (not_lt.mpr (h.2 ha))
     · exact Or.inl ⟨ha,hb⟩
     · exact Or.inr ⟨hb,ha⟩
     · exact absurd hb (not_lt.mpr (h.1 ha))
    apply hnot
    rw [mem_seg]
    have hne : b.re - a.re ≠ 0 := by rcases hord with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
    let t := (p₀.re - a.re) / (b.re - a.re)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
     rcases hord with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
     · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
    refine ⟨t,ht,Complex.ext ?_ ?_⟩
    · simp only [add_re,real_smul,mul_re,ofReal_re,
       ofReal_im,zero_mul,sub_zero,t]
      field_simp [hne];ring
    · simp only [add_im,real_smul,mul_im,ofReal_re,
       ofReal_im,zero_mul,add_zero,hab_im.1,hab_im.2]
      ring
   have he1 : eSR a b p = 0 := by
    dsimp [eSR];rw [hab_im.1,hab_im.2];split_ifs <;> linarith
   have he0 : eSR a b p₀ = 0 := by
    dsimp [eSR];rw [hab_im.1,hab_im.2];split_ifs <;> linarith
   rw [he1,he0,sub_self]
   dsimp [vSh]
   rcases hsame with ⟨ha,hb⟩ | ⟨ha,hb⟩
   · by_cases hpim : p.im < p₀.im <;> simp [hab_im.1,hab_im.2,ha,hb,hpim]
   · simp [not_lt.mpr ha.le,not_lt.mpr hb.le]
 have hcont_cr : Continuous (fun p : ℂ => cross (b - a) (p - a)) := by
  dsimp [cross];fun_prop
 have hnear_im_a : ∀ᶠ p in 𝓝 p₀,(a.im < p₀.im → a.im < p.im) ∧ (p₀.im < a.im → p.im < a.im) := by
  have h1 : ∀ᶠ p in 𝓝 p₀,a.im < p₀.im → a.im < p.im := by
   by_cases h : a.im < p₀.im
   · exact (continuous_im.continuousAt.eventually (Ioi_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ p in 𝓝 p₀,p₀.im < a.im → p.im < a.im := by
   by_cases h : p₀.im < a.im
   · exact (continuous_im.continuousAt.eventually (Iio_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  exact h1.and h2
 have hnear_im_b : ∀ᶠ p in 𝓝 p₀,(b.im < p₀.im → b.im < p.im) ∧ (p₀.im < b.im → p.im < b.im) := by
  have h1 : ∀ᶠ p in 𝓝 p₀,b.im < p₀.im → b.im < p.im := by
   by_cases h : b.im < p₀.im
   · exact (continuous_im.continuousAt.eventually (Ioi_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ p in 𝓝 p₀,p₀.im < b.im → p.im < b.im := by
   by_cases h : p₀.im < b.im
   · exact (continuous_im.continuousAt.eventually (Iio_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  exact h1.and h2
 have hnear_cr : ∀ᶠ p in 𝓝 p₀,
   (0 < cross (b - a) (p₀ - a) → 0 < cross (b - a) (p - a)) ∧
   (cross (b - a) (p₀ - a) < 0 → cross (b - a) (p - a) < 0) := by
  have h1 : ∀ᶠ p in 𝓝 p₀,0 < cross (b - a) (p₀ - a) → 0 < cross (b - a) (p - a) := by
   by_cases h : 0 < cross (b - a) (p₀ - a)
   · exact (hcont_cr.continuousAt.eventually (Ioi_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ p in 𝓝 p₀,cross (b - a) (p₀ - a) < 0 → cross (b - a) (p - a) < 0 := by
   by_cases h : cross (b - a) (p₀ - a) < 0
   · exact (hcont_cr.continuousAt.eventually (Iio_mem_nhds h)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  exact h1.and h2
 rcases Metric.eventually_nhds_iff.mp ((hnear_im_a.and hnear_im_b).and hnear_cr) with ⟨r,hr,hball⟩
 refine ⟨r,hr,fun p hp => ?_⟩
 rcases hball hp with ⟨⟨⟨ha_lt,ha_gt⟩,⟨hb_lt,hb_gt⟩⟩,⟨hcr_pos,hcr_neg⟩⟩
 by_cases ha_eq : a.im = p₀.im
 · have hb_ne_im : b.im ≠ p₀.im := fun h => hab_im ⟨ha_eq,h⟩
   have ha_re_ne : a.re ≠ p₀.re := fun h => ha_ne (Complex.ext h.symm ha_eq.symm)
   have hcr_val : cross (b - a) (p₀ - a) = (b.im - p₀.im) * (a.re - p₀.re) := by
    dsimp [cross];rw [ha_eq];ring
   have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg];tauto
   rw [hvb]
   rcases lt_or_gt_of_ne hb_ne_im with hb | hb
   ·
    have hbp : b.im < p.im := hb_lt hb
    rcases lt_or_gt_of_ne ha_re_ne with ha_re | ha_re
    ·
     have hc0 : 0 < cross (b - a) (p₀ - a) := by rw [hcr_val];nlinarith
     have hcp : 0 < cross (b - a) (p - a) := hcr_pos hc0
     have h1 : eSR a b p = 0 := by
      dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     have h0 : eSR a b p₀ = 0 := by
      dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg (by intro h;linarith)]
     rw [h1,h0,hva]
    ·
     have hc0 : cross (b - a) (p₀ - a) < 0 := by rw [hcr_val];nlinarith
     have hcp : cross (b - a) (p - a) < 0 := hcr_neg hc0
     have h0 : eSR a b p₀ = 0 := by
      dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     by_cases hpim : p.im < p₀.im
     · have h1 : eSR a b p = -1 := by
        dsimp [eSR]
        rw [if_neg (by intro h;linarith),if_pos ⟨hbp.le,by linarith,hcp⟩]
       have hva : vSh p₀ p a = 1 := by dsimp [vSh];rw [if_pos ⟨ha_eq,ha_re,hpim⟩]
       rw [h1,h0,hva];norm_num
     · have h1 : eSR a b p = 0 := by
        dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg (by intro h;exact hpim h.2.2)]
       rw [h1,h0,hva]
   ·
    have hbp : p.im < b.im := hb_gt hb
    rcases lt_or_gt_of_ne ha_re_ne with ha_re | ha_re
    ·
     have hc0 : cross (b - a) (p₀ - a) < 0 := by rw [hcr_val];nlinarith
     have hcp : cross (b - a) (p - a) < 0 := hcr_neg hc0
     have h1 : eSR a b p = 0 := by
      dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     have h0 : eSR a b p₀ = 0 := by
      dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg (by intro h;linarith)]
     rw [h1,h0,hva]
    ·
     have hc0 : 0 < cross (b - a) (p₀ - a) := by rw [hcr_val];nlinarith
     have hcp : 0 < cross (b - a) (p - a) := hcr_pos hc0
     have h0 : eSR a b p₀ = 1 := by
      dsimp [eSR];rw [if_pos ⟨ha_eq.le,hb,hc0⟩]
     by_cases hpim : p.im < p₀.im
     · have h1 : eSR a b p = 0 := by
        dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have hva : vSh p₀ p a = 1 := by dsimp [vSh];rw [if_pos ⟨ha_eq,ha_re,hpim⟩]
       rw [h1,h0,hva]
     · have h1 : eSR a b p = 1 := by
        dsimp [eSR];rw [if_pos ⟨by linarith,hbp,hcp⟩]
       have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg (by intro h;exact hpim h.2.2)]
       rw [h1,h0,hva];norm_num
 · by_cases hb_eq : b.im = p₀.im
   · have hb_re_ne : b.re ≠ p₀.re := fun h => hb_ne (Complex.ext h.symm hb_eq.symm)
     have hcr_val : cross (b - a) (p₀ - a) = (p₀.im - a.im) * (b.re - p₀.re) := by
      dsimp [cross];rw [hb_eq];ring
     have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg];tauto
     rw [hva]
     rcases lt_or_gt_of_ne ha_eq with ha | ha
     ·
      have hap : a.im < p.im := ha_lt ha
      rcases lt_or_gt_of_ne hb_re_ne with hb_re | hb_re
      · have hc0 : cross (b - a) (p₀ - a) < 0 := by rw [hcr_val];nlinarith
        have hcp : cross (b - a) (p - a) < 0 := hcr_neg hc0
        have h1 : eSR a b p = 0 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
        have h0 : eSR a b p₀ = 0 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
        have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg (by intro h;linarith)]
        rw [h1,h0,hvb]
      · have hc0 : 0 < cross (b - a) (p₀ - a) := by rw [hcr_val];nlinarith
        have hcp : 0 < cross (b - a) (p - a) := hcr_pos hc0
        have h0 : eSR a b p₀ = 0 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
        by_cases hpim : p.im < p₀.im
        · have h1 : eSR a b p = 1 := by
           dsimp [eSR];rw [if_pos ⟨hap.le,by linarith,hcp⟩]
          have hvb : vSh p₀ p b = 1 := by dsimp [vSh];rw [if_pos ⟨hb_eq,hb_re,hpim⟩]
          rw [h1,h0,hvb]
        · have h1 : eSR a b p = 0 := by
           dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
          have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg (by intro h;exact hpim h.2.2)]
          rw [h1,h0,hvb]
     ·
      have hap : p.im < a.im := ha_gt ha
      rcases lt_or_gt_of_ne hb_re_ne with hb_re | hb_re
      · have hc0 : 0 < cross (b - a) (p₀ - a) := by rw [hcr_val];nlinarith
        have hcp : 0 < cross (b - a) (p - a) := hcr_pos hc0
        have h1 : eSR a b p = 0 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
        have h0 : eSR a b p₀ = 0 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
        have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg (by intro h;linarith)]
        rw [h1,h0,hvb]
      · have hc0 : cross (b - a) (p₀ - a) < 0 := by rw [hcr_val];nlinarith
        have hcp : cross (b - a) (p - a) < 0 := hcr_neg hc0
        have h0 : eSR a b p₀ = -1 := by
         dsimp [eSR];rw [if_neg (by intro h;linarith),if_pos ⟨hb_eq.le,ha,hc0⟩]
        by_cases hpim : p.im < p₀.im
        · have h1 : eSR a b p = 0 := by
           dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
          have hvb : vSh p₀ p b = 1 := by dsimp [vSh];rw [if_pos ⟨hb_eq,hb_re,hpim⟩]
          rw [h1,h0,hvb];norm_num
        · have h1 : eSR a b p = -1 := by
           dsimp [eSR];rw [if_neg (by intro h;linarith),if_pos ⟨by linarith,hap,hcp⟩]
          have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg (by intro h;exact hpim h.2.2)]
          rw [h1,h0,hvb];norm_num
   ·
    have hva : vSh p₀ p a = 0 := by dsimp [vSh];rw [if_neg];tauto
    have hvb : vSh p₀ p b = 0 := by dsimp [vSh];rw [if_neg];tauto
    rw [hva,hvb,sub_self,sub_eq_zero]
    rcases lt_or_gt_of_ne ha_eq with ha | ha <;> rcases lt_or_gt_of_ne hb_eq with hb | hb
    · have hap := ha_lt ha;have hbp := hb_lt hb
      dsimp [eSR]
      rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
       if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
    · have hap := ha_lt ha;have hbp := hb_gt hb
      have hcr_ne := cr_ne_im hnot (Or.inl ⟨ha.le,hb⟩)
      rcases lt_or_gt_of_ne hcr_ne with hc0 | hc0
      · have hcp := hcr_neg hc0
        dsimp [eSR]
        rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
         if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
      · have hcp := hcr_pos hc0
        dsimp [eSR]
        rw [if_pos ⟨hap.le,hbp,hcp⟩,if_pos ⟨ha.le,hb,hc0⟩]
    · have hap := ha_gt ha;have hbp := hb_lt hb
      have hcr_ne := cr_ne_im hnot (Or.inr ⟨hb.le,ha⟩)
      rcases lt_or_gt_of_ne hcr_ne with hc0 | hc0
      · have hcp := hcr_neg hc0
        dsimp [eSR]
        rw [if_neg (by intro h;linarith),if_pos ⟨hbp.le,hap,hcp⟩,
         if_neg (by intro h;linarith),if_pos ⟨hb.le,ha,hc0⟩]
      · have hcp := hcr_pos hc0
        dsimp [eSR]
        rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
         if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
    · have hap := ha_gt ha;have hbp := hb_gt hb
      dsimp [eSR]
      rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
       if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
private lemma sRt_loc {n : ℕ} (P : SPoly n) {p₀ : ℂ}
  (hp₀ : p₀ ∉ P.bd) :
  ∃ r > 0,∀ p,dist p p₀ < r → sRt P p = sRt P p₀ := by
 have hnot_edge : ∀ i : Fin n,p₀ ∉ P.edge i := fun i hi =>
  hp₀ (mem_iUnion.mpr ⟨i,hi⟩)
 have hnear : ∀ᶠ p in 𝓝 p₀,∀ i : Fin n,
   eSR (P.v i) (P.v (finRotate n i)) p -
    eSR (P.v i) (P.v (finRotate n i)) p₀ =
    vSh p₀ p (P.v (finRotate n i)) - vSh p₀ p (P.v i) := by
  refine eventually_all.mpr fun i => ?_
  rcases eSR_sub (hnot_edge i) with ⟨r,hr,hball⟩
  exact Metric.eventually_nhds_iff.mpr ⟨r,hr,hball⟩
 rcases Metric.eventually_nhds_iff.mp hnear with ⟨r,hr,hball⟩
 refine ⟨r,hr,fun p hp => ?_⟩
 have hsub : sRt P p - sRt P p₀ = 0 := by
  dsimp [sRt]
  rw [← Finset.sum_sub_distrib]
  calc ∑ i : Fin n,(eSR (P.v i) (P.v (finRotate n i)) p -
      eSR (P.v i) (P.v (finRotate n i)) p₀)
    = ∑ i : Fin n,(vSh p₀ p (P.v (finRotate n i)) - vSh p₀ p (P.v i)) :=
     Finset.sum_congr rfl fun i _ => hball hp i
   _ = (∑ i : Fin n,vSh p₀ p (P.v (finRotate n i))) -
      (∑ i : Fin n,vSh p₀ p (P.v i)) := Finset.sum_sub_distrib _ _
   _ = 0 := by
     rw [Equiv.sum_comp (finRotate n) (fun i => vSh p₀ p (P.v i)),sub_self]
 omega
private lemma sRt_path {n : ℕ} (P : SPoly n) {γ : ℝ → ℂ} {a b : ℝ}
  (hab : a ≤ b) (hcont : Continuous γ) (hdisj : ∀ t ∈ Icc a b,γ t ∉ P.bd) :
  sRt P (γ b) = sRt P (γ a) := by
 refine locally_constant_on_Icc (f := fun t => sRt P (γ t)) hab fun t ht => ?_
 rcases sRt_loc P (hdisj t ht) with ⟨r,hr,hball⟩
 rcases Metric.continuousAt_iff.mp hcont.continuousAt r hr with ⟨δ,hδ,hδ_ball⟩
 refine ⟨δ,hδ,fun s hs => hball (γ s) (hδ_ball (by simpa [Real.dist_eq] using hs))⟩
private lemma sRt_seg {n : ℕ} (P : SPoly n) {p q : ℂ}
  (hdisj : ∀ z ∈ segment ℝ p q,z ∉ P.bd) :
  sRt P q = sRt P p := by
 let γ : ℝ → ℂ := fun t => (1 - t) • p + t • q
 have hcont : Continuous γ := by dsimp [γ];fun_prop
 have h := sRt_path P (show (0 : ℝ) ≤ 1 by norm_num) hcont (fun t ht =>
  hdisj (γ t) (mem_seg.mpr ⟨t,ht,rfl⟩))
 simpa [γ] using h
private noncomputable def rSh (φ : ℝ) (q₀ z : ℂ) : ℤ :=
 if z.im = q₀.im ∧ q₀.re < z.re ∧ 0 < Real.sin φ then 1 else 0
private lemma eSR_rot_sub {a b q₀ : ℂ} (hnot : q₀ ∉ segment ℝ a b) :
  ∃ δ > 0,∀ φ : ℝ,|φ| < δ →
   let u := Complex.exp ((φ : ℂ) * I)
   eSR (u * a) (u * b) (u * q₀) - eSR a b q₀ =
    rSh φ q₀ b - rSh φ q₀ a := by
 have ha_ne : q₀ ≠ a := fun h => hnot (h ▸ left_mem_segment ℝ a b)
 have hb_ne : q₀ ≠ b := fun h => hnot (h ▸ right_mem_segment ℝ a b)
 have hcr_rot : ∀ φ : ℝ,
   let u := Complex.exp ((φ : ℂ) * I)
   cross (u * b - u * a) (u * q₀ - u * a) = cross (b - a) (q₀ - a) := by
  intro φ
  dsimp only
  rw [← mul_sub,← mul_sub,cross_mul_eq]
  have hns : normSq (Complex.exp ((φ : ℂ) * I)) = 1 := by
   rw [normSq_eq_norm_sq,norm_exp_ofReal_mul_I];norm_num
  rw [hns,one_mul]
 have him_rot : ∀ (φ : ℝ) (z : ℂ),
   (Complex.exp ((φ : ℂ) * I) * z).im - (Complex.exp ((φ : ℂ) * I) * q₀).im =
    (z.re - q₀.re) * Real.sin φ + (z.im - q₀.im) * Real.cos φ := by
  intro φ z
  simp only [mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]
  ring
 have hcont_im : ∀ z : ℂ,Continuous (fun φ : ℝ =>
   (Complex.exp ((φ : ℂ) * I) * z).im - (Complex.exp ((φ : ℂ) * I) * q₀).im) := by
  intro z
  have heq : (fun φ : ℝ => (Complex.exp ((φ : ℂ) * I) * z).im -
    (Complex.exp ((φ : ℂ) * I) * q₀).im) =
    fun φ => (z.re - q₀.re) * Real.sin φ + (z.im - q₀.im) * Real.cos φ :=
   funext fun φ => him_rot φ z
  rw [heq];fun_prop
 have hnear_a : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),
   (a.im < q₀.im → (Complex.exp ((φ : ℂ) * I) * a).im < (Complex.exp ((φ : ℂ) * I) * q₀).im) ∧
   (q₀.im < a.im → (Complex.exp ((φ : ℂ) * I) * q₀).im < (Complex.exp ((φ : ℂ) * I) * a).im) := by
  have h1 : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),a.im < q₀.im →
    (Complex.exp ((φ : ℂ) * I) * a).im - (Complex.exp ((φ : ℂ) * I) * q₀).im < 0 := by
   by_cases h : a.im < q₀.im
   · have h0 : (Complex.exp (((0 : ℝ) : ℂ) * I) * a).im -
       (Complex.exp (((0 : ℝ) : ℂ) * I) * q₀).im < 0 := by
      rw [him_rot];simp;linarith
     exact ((hcont_im a).continuousAt.eventually (Iio_mem_nhds h0)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),q₀.im < a.im →
    0 < (Complex.exp ((φ : ℂ) * I) * a).im - (Complex.exp ((φ : ℂ) * I) * q₀).im := by
   by_cases h : q₀.im < a.im
   · have h0 : 0 < (Complex.exp (((0 : ℝ) : ℂ) * I) * a).im -
       (Complex.exp (((0 : ℝ) : ℂ) * I) * q₀).im := by
      rw [him_rot];simp;linarith
     exact ((hcont_im a).continuousAt.eventually (Ioi_mem_nhds h0)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  exact (h1.and h2).mono fun _ ⟨p1,p2⟩ => ⟨fun h => sub_neg.mp (p1 h),fun h => sub_pos.mp (p2 h)⟩
 have hnear_b : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),
   (b.im < q₀.im → (Complex.exp ((φ : ℂ) * I) * b).im < (Complex.exp ((φ : ℂ) * I) * q₀).im) ∧
   (q₀.im < b.im → (Complex.exp ((φ : ℂ) * I) * q₀).im < (Complex.exp ((φ : ℂ) * I) * b).im) := by
  have h1 : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),b.im < q₀.im →
    (Complex.exp ((φ : ℂ) * I) * b).im - (Complex.exp ((φ : ℂ) * I) * q₀).im < 0 := by
   by_cases h : b.im < q₀.im
   · have h0 : (Complex.exp (((0 : ℝ) : ℂ) * I) * b).im -
       (Complex.exp (((0 : ℝ) : ℂ) * I) * q₀).im < 0 := by
      rw [him_rot];simp;linarith
     exact ((hcont_im b).continuousAt.eventually (Iio_mem_nhds h0)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),q₀.im < b.im →
    0 < (Complex.exp ((φ : ℂ) * I) * b).im - (Complex.exp ((φ : ℂ) * I) * q₀).im := by
   by_cases h : q₀.im < b.im
   · have h0 : 0 < (Complex.exp (((0 : ℝ) : ℂ) * I) * b).im -
       (Complex.exp (((0 : ℝ) : ℂ) * I) * q₀).im := by
      rw [him_rot];simp;linarith
     exact ((hcont_im b).continuousAt.eventually (Ioi_mem_nhds h0)).mono fun _ hp _ => hp
   · exact Eventually.of_forall fun _ h' => absurd h' h
  exact (h1.and h2).mono fun _ ⟨p1,p2⟩ => ⟨fun h => sub_neg.mp (p1 h),fun h => sub_pos.mp (p2 h)⟩
 rcases Metric.eventually_nhds_iff.mp (hnear_a.and hnear_b) with ⟨δ,hδ,hball⟩
 refine ⟨δ,hδ,fun φ hφ => ?_⟩
 dsimp only
 have hdist : dist φ 0 < δ := by simpa [Real.dist_eq] using hφ
 rcases hball hdist with ⟨⟨ha_lt,ha_gt⟩,⟨hb_lt,hb_gt⟩⟩
 set u := Complex.exp ((φ : ℂ) * I)
 by_cases hab_im : a.im = q₀.im ∧ b.im = q₀.im
 · have hcr0 : cross (b - a) (q₀ - a) = 0 := by dsimp [cross];rw [hab_im.1,hab_im.2];ring
   have hsame : (q₀.re < a.re ∧ q₀.re < b.re) ∨ (a.re < q₀.re ∧ b.re < q₀.re) := by
    have ha_re : a.re ≠ q₀.re := fun h => ha_ne (Complex.ext h.symm hab_im.1.symm)
    have hb_re : b.re ≠ q₀.re := fun h => hb_ne (Complex.ext h.symm hab_im.2.symm)
    by_contra h
    push Not at h
    have hord : (a.re < q₀.re ∧ q₀.re < b.re) ∨ (b.re < q₀.re ∧ q₀.re < a.re) := by
     rcases lt_or_gt_of_ne ha_re with ha | ha <;> rcases lt_or_gt_of_ne hb_re with hb | hb
     · exact absurd hb (not_lt.mpr (h.2 ha))
     · exact Or.inl ⟨ha,hb⟩
     · exact Or.inr ⟨hb,ha⟩
     · exact absurd hb (not_lt.mpr (h.1 ha))
    apply hnot
    rw [mem_seg]
    have hne : b.re - a.re ≠ 0 := by rcases hord with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
    let t := (q₀.re - a.re) / (b.re - a.re)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
     rcases hord with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact ⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
     · exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
        (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
    refine ⟨t,ht,Complex.ext ?_ ?_⟩
    · simp only [add_re,real_smul,mul_re,ofReal_re,
       ofReal_im,zero_mul,sub_zero,t]
      field_simp [hne];ring
    · simp only [add_im,real_smul,mul_im,ofReal_re,
       ofReal_im,zero_mul,add_zero,hab_im.1,hab_im.2]
      ring
   have he1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
    dsimp [eSR];rw [hcr_rot φ,hcr0]
    rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
   have he0 : eSR a b q₀ = 0 := by
    dsimp [eSR];rw [hcr0]
    rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
   rw [he1,he0,sub_self]
   dsimp [rSh]
   rcases hsame with ⟨ha,hb⟩ | ⟨ha,hb⟩
   · by_cases hsin : 0 < Real.sin φ <;> simp [hab_im.1,hab_im.2,ha,hb,hsin]
   · simp [not_lt.mpr ha.le,not_lt.mpr hb.le]
 by_cases ha_eq : a.im = q₀.im
 · have hb_ne_im : b.im ≠ q₀.im := fun h => hab_im ⟨ha_eq,h⟩
   have ha_re_ne : a.re ≠ q₀.re := fun h => ha_ne (Complex.ext h.symm ha_eq.symm)
   have hcr_val : cross (b - a) (q₀ - a) = (b.im - q₀.im) * (a.re - q₀.re) := by
    dsimp [cross];rw [ha_eq];ring
   have hu_a : (u * a).im - (u * q₀).im = (a.re - q₀.re) * Real.sin φ := by
    rw [him_rot,ha_eq];ring
   have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg];tauto
   rw [hrb]
   rcases lt_or_gt_of_ne hb_ne_im with hb | hb
   · have hbu := hb_lt hb
     rcases lt_or_gt_of_ne ha_re_ne with ha_re | ha_re
     · have hc0 : 0 < cross (b - a) (q₀ - a) := by rw [hcr_val];nlinarith
       have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
        dsimp [eSR];rw [hcr_rot φ]
        rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have h0 : eSR a b q₀ = 0 := by
        dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg (by intro h;linarith)]
       rw [h1,h0,hra]
     · have hc0 : cross (b - a) (q₀ - a) < 0 := by rw [hcr_val];nlinarith
       have h0 : eSR a b q₀ = 0 := by
        dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       by_cases hsin : 0 < Real.sin φ
       · have h1 : eSR (u * a) (u * b) (u * q₀) = -1 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_neg (by intro h;linarith),if_pos ⟨hbu.le,by nlinarith,hc0⟩]
         have hra : rSh φ q₀ a = 1 := by dsimp [rSh];rw [if_pos ⟨ha_eq,ha_re,hsin⟩]
         rw [h1,h0,hra];norm_num
       · have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_neg (by intro h;linarith),if_neg (by intro h;nlinarith)]
         have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg (by intro h;exact hsin h.2.2)]
         rw [h1,h0,hra]
   · have hbu := hb_gt hb
     rcases lt_or_gt_of_ne ha_re_ne with ha_re | ha_re
     · have hc0 : cross (b - a) (q₀ - a) < 0 := by rw [hcr_val];nlinarith
       have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
        dsimp [eSR];rw [hcr_rot φ]
        rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have h0 : eSR a b q₀ = 0 := by
        dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg (by intro h;linarith)]
       rw [h1,h0,hra]
     · have hc0 : 0 < cross (b - a) (q₀ - a) := by rw [hcr_val];nlinarith
       have h0 : eSR a b q₀ = 1 := by
        dsimp [eSR];rw [if_pos ⟨ha_eq.le,hb,hc0⟩]
       by_cases hsin : 0 < Real.sin φ
       · have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_neg (by intro h;nlinarith),if_neg (by intro h;linarith)]
         have hra : rSh φ q₀ a = 1 := by dsimp [rSh];rw [if_pos ⟨ha_eq,ha_re,hsin⟩]
         rw [h1,h0,hra]
       · have h1 : eSR (u * a) (u * b) (u * q₀) = 1 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_pos ⟨by nlinarith,hbu,hc0⟩]
         have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg (by intro h;exact hsin h.2.2)]
         rw [h1,h0,hra];norm_num
 · by_cases hb_eq : b.im = q₀.im
   · have hb_re_ne : b.re ≠ q₀.re := fun h => hb_ne (Complex.ext h.symm hb_eq.symm)
     have hcr_val : cross (b - a) (q₀ - a) = (q₀.im - a.im) * (b.re - q₀.re) := by
      dsimp [cross];rw [hb_eq];ring
     have hu_b : (u * b).im - (u * q₀).im = (b.re - q₀.re) * Real.sin φ := by
      rw [him_rot,hb_eq];ring
     have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg];tauto
     rw [hra]
     rcases lt_or_gt_of_ne ha_eq with ha | ha
     · have hau := ha_lt ha
       rcases lt_or_gt_of_ne hb_re_ne with hb_re | hb_re
       · have hc0 : cross (b - a) (q₀ - a) < 0 := by rw [hcr_val];nlinarith
         have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
         have h0 : eSR a b q₀ = 0 := by
          dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
         have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg (by intro h;linarith)]
         rw [h1,h0,hrb]
       · have hc0 : 0 < cross (b - a) (q₀ - a) := by rw [hcr_val];nlinarith
         have h0 : eSR a b q₀ = 0 := by
          dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
         by_cases hsin : 0 < Real.sin φ
         · have h1 : eSR (u * a) (u * b) (u * q₀) = 1 := by
            dsimp [eSR];rw [hcr_rot φ]
            rw [if_pos ⟨hau.le,by nlinarith,hc0⟩]
           have hrb : rSh φ q₀ b = 1 := by dsimp [rSh];rw [if_pos ⟨hb_eq,hb_re,hsin⟩]
           rw [h1,h0,hrb]
         · have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
            dsimp [eSR];rw [hcr_rot φ]
            rw [if_neg (by intro h;nlinarith),if_neg (by intro h;linarith)]
           have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg (by intro h;exact hsin h.2.2)]
           rw [h1,h0,hrb]
     · have hau := ha_gt ha
       rcases lt_or_gt_of_ne hb_re_ne with hb_re | hb_re
       · have hc0 : 0 < cross (b - a) (q₀ - a) := by rw [hcr_val];nlinarith
         have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
          dsimp [eSR];rw [hcr_rot φ]
          rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
         have h0 : eSR a b q₀ = 0 := by
          dsimp [eSR];rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
         have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg (by intro h;linarith)]
         rw [h1,h0,hrb]
       · have hc0 : cross (b - a) (q₀ - a) < 0 := by rw [hcr_val];nlinarith
         have h0 : eSR a b q₀ = -1 := by
          dsimp [eSR];rw [if_neg (by intro h;linarith),if_pos ⟨hb_eq.le,ha,hc0⟩]
         by_cases hsin : 0 < Real.sin φ
         · have h1 : eSR (u * a) (u * b) (u * q₀) = 0 := by
            dsimp [eSR];rw [hcr_rot φ]
            rw [if_neg (by intro h;linarith),if_neg (by intro h;nlinarith)]
           have hrb : rSh φ q₀ b = 1 := by dsimp [rSh];rw [if_pos ⟨hb_eq,hb_re,hsin⟩]
           rw [h1,h0,hrb];norm_num
         · have h1 : eSR (u * a) (u * b) (u * q₀) = -1 := by
            dsimp [eSR];rw [hcr_rot φ]
            rw [if_neg (by intro h;linarith),if_pos ⟨by nlinarith,hau,hc0⟩]
           have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg (by intro h;exact hsin h.2.2)]
           rw [h1,h0,hrb];norm_num
   · have hra : rSh φ q₀ a = 0 := by dsimp [rSh];rw [if_neg];tauto
     have hrb : rSh φ q₀ b = 0 := by dsimp [rSh];rw [if_neg];tauto
     rw [hra,hrb,sub_self,sub_eq_zero]
     rcases lt_or_gt_of_ne ha_eq with ha | ha <;> rcases lt_or_gt_of_ne hb_eq with hb | hb
     · have hau := ha_lt ha;have hbu := hb_lt hb
       dsimp [eSR];rw [hcr_rot φ]
       rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
        if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     · have hau := ha_lt ha;have hbu := hb_gt hb
       have hcr_ne := cr_ne_im hnot (Or.inl ⟨ha.le,hb⟩)
       rcases lt_or_gt_of_ne hcr_ne with hc0 | hc0
       · dsimp [eSR];rw [hcr_rot φ]
         rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
          if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
       · dsimp [eSR];rw [hcr_rot φ]
         rw [if_pos ⟨hau.le,hbu,hc0⟩,if_pos ⟨ha.le,hb,hc0⟩]
     · have hau := ha_gt ha;have hbu := hb_lt hb
       have hcr_ne := cr_ne_im hnot (Or.inr ⟨hb.le,ha⟩)
       rcases lt_or_gt_of_ne hcr_ne with hc0 | hc0
       · dsimp [eSR];rw [hcr_rot φ]
         rw [if_neg (by intro h;linarith),if_pos ⟨hbu.le,hau,hc0⟩,
          if_neg (by intro h;linarith),if_pos ⟨hb.le,ha,hc0⟩]
       · dsimp [eSR];rw [hcr_rot φ]
         rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
          if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
     · have hau := ha_gt ha;have hbu := hb_gt hb
       dsimp [eSR];rw [hcr_rot φ]
       rw [if_neg (by intro h;linarith),if_neg (by intro h;linarith),
        if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
private lemma signedRight_rot_eq {n : ℕ} (P : SPoly n) {p : ℂ} (hp : p ∉ P.bd) (θ : ℝ) :
  sRt (P.rot (Complex.exp ((θ : ℂ) * I)) (Complex.exp_ne_zero _))
   (Complex.exp ((θ : ℂ) * I) * p) = sRt P p := by
 let f : ℝ → ℤ := fun t =>
  sRt (P.rot (Complex.exp ((t : ℂ) * I)) (Complex.exp_ne_zero _))
   (Complex.exp ((t : ℂ) * I) * p)
 have hf0 : f 0 = sRt P p := by
  dsimp [f,sRt,SPoly.rot];simp
 rw [← hf0]
 refine locally_constant_on_real (f := f) (fun t => ?_) 0 θ
 let Q := P.rot (Complex.exp ((t : ℂ) * I)) (Complex.exp_ne_zero _)
 let q₀ := Complex.exp ((t : ℂ) * I) * p
 have hq₀ : q₀ ∉ Q.bd := by
  rwa [SPoly.boundary_rot]
 have hnot_edge : ∀ i : Fin n,q₀ ∉ Q.edge i := fun i hi => hq₀ (mem_iUnion.mpr ⟨i,hi⟩)
 have hnear : ∀ᶠ (φ : ℝ) in 𝓝 (0 : ℝ),∀ i : Fin n,
   let u := Complex.exp ((φ : ℂ) * I)
   eSR (u * Q.v i) (u * Q.v (finRotate n i)) (u * q₀) -
    eSR (Q.v i) (Q.v (finRotate n i)) q₀ =
    rSh φ q₀ (Q.v (finRotate n i)) - rSh φ q₀ (Q.v i) := by
  refine eventually_all.mpr fun i => ?_
  rcases eSR_rot_sub (hnot_edge i) with ⟨δ,hδ,hball⟩
  exact Metric.eventually_nhds_iff.mpr ⟨δ,hδ,fun φ hφ => hball φ (by simpa [Real.dist_eq] using hφ)⟩
 rcases Metric.eventually_nhds_iff.mp hnear with ⟨δ,hδ,hball⟩
 refine ⟨δ,hδ,fun s hs => ?_⟩
 have hφ : dist (s - t) 0 < δ := by simpa [Real.dist_eq] using hs
 have hexp : Complex.exp ((s : ℂ) * I) =
   Complex.exp (((s - t : ℝ) : ℂ) * I) * Complex.exp ((t : ℂ) * I) := by
  rw [← Complex.exp_add];congr 1;push_cast;ring
 have hsub : f s - f t = 0 := by
  dsimp [f,sRt,SPoly.rot]
  rw [← Finset.sum_sub_distrib]
  calc ∑ i : Fin n,
      (eSR (Complex.exp ((s : ℂ) * I) * P.v i)
       (Complex.exp ((s : ℂ) * I) * P.v (finRotate n i))
       (Complex.exp ((s : ℂ) * I) * p) -
      eSR (Complex.exp ((t : ℂ) * I) * P.v i)
       (Complex.exp ((t : ℂ) * I) * P.v (finRotate n i))
       (Complex.exp ((t : ℂ) * I) * p))
   = ∑ i : Fin n,(rSh (s - t) q₀ (Q.v (finRotate n i)) - rSh (s - t) q₀ (Q.v i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := hball hφ i
        dsimp only [Q,q₀,SPoly.rot] at h ⊢
        rw [hexp,mul_assoc,mul_assoc,mul_assoc]
        exact h
   _ = (∑ i : Fin n,rSh (s - t) q₀ (Q.v (finRotate n i))) -
      (∑ i : Fin n,rSh (s - t) q₀ (Q.v i)) := Finset.sum_sub_distrib _ _
   _ = 0 := by
     rw [Equiv.sum_comp (finRotate n) (fun i => rSh (s - t) q₀ (Q.v i)),sub_self]
 omega
private lemma sRt_jump {n : ℕ} (P : SPoly n) (i : Fin n)
  {m : ℂ} (hm : m ∈ openSegment ℝ (P.v i) (P.v (finRotate n i))) :
  let d := P.v (finRotate n i) - P.v i
  let nL := I * d
  ∃ ε₀ : ℝ,0 < ε₀ ∧ ∀ ε : ℝ,0 < ε → ε < ε₀ →
   m + ε • nL ∉ P.bd ∧ m - ε • nL ∉ P.bd ∧
   sRt P (m + ε • nL) - sRt P (m - ε • nL) = 1 := by
 dsimp only
 have hn3 : 3 ≤ n := P.hn
 set a := P.v i
 set b := P.v (finRotate n i)
 set d := b - a
 set nL := I * d
 have hd_ne : d ≠ 0 := sub_ne_zero.mpr fun h => rot_ne_self (by omega) i (P.inj h)
 have hm_seg : m ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hm
 have hm_ne_a : m ≠ a := by
  rcases mem_oseg.mp hm with ⟨t,⟨ht0,_⟩,rfl⟩
  intro h
  have : t • (b - a) = 0 := by
   simp only [real_smul,ofReal_sub,ofReal_one] at h ⊢
   linear_combination h
  rw [real_smul,mul_eq_zero] at this
  rcases this with h1 | h2
  · exact ht0.ne' (ofReal_eq_zero.mp h1)
  · exact hd_ne h2
 have hm_ne_b : m ≠ b := by
  rcases mem_oseg.mp hm with ⟨t,⟨_,ht1⟩,rfl⟩
  intro h
  have : (1 - t) • (b - a) = 0 := by
   simp only [real_smul,ofReal_sub,ofReal_one] at h ⊢
   linear_combination -h
  rw [real_smul,mul_eq_zero] at this
  rcases this with h1 | h2
  · linarith [ofReal_eq_zero.mp h1]
  · exact hd_ne h2
 have hm_not_other : ∀ j : Fin n,j ≠ i → m ∉ P.edge j := by
  intro j hj hmj
  have hsub := P.simple i j hj.symm ⟨hm_seg,hmj⟩
  rcases hsub.1 with rfl | rfl
  · exact hm_ne_a rfl
  · exact hm_ne_b rfl
 let θ : ℝ := π / 2 - arg d
 let u : ℂ := Complex.exp ((θ : ℂ) * I)
 have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
 let Q := P.rot u hu_ne
 have hud : u * d = (‖d‖ : ℂ) * I := by
  have h1 : Complex.exp ((arg d : ℂ) * I) * (‖d‖ : ℂ) = d := by
   rw [mul_comm];exact norm_mul_exp_arg_mul_I d
  calc u * d = Complex.exp (((π / 2 - arg d : ℝ) : ℂ) * I) *
      (Complex.exp ((arg d : ℂ) * I) * (‖d‖ : ℂ)) := by rw [h1]
   _ = (Complex.exp (((π / 2 - arg d : ℝ) : ℂ) * I) *
      Complex.exp ((arg d : ℂ) * I)) * (‖d‖ : ℂ) := by ring
   _ = Complex.exp (((π / 2 : ℝ) : ℂ) * I) * (‖d‖ : ℂ) := by
      rw [← Complex.exp_add];congr 2;push_cast;ring
   _ = (‖d‖ : ℂ) * I := by
      rw [exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
       Real.cos_pi_div_two,Real.sin_pi_div_two]
      simp [mul_comm]
 have hunL : u * nL = -(‖d‖ : ℂ) := by
  calc u * (I * d) = I * (u * d) := by ring
   _ = I * ((‖d‖ : ℂ) * I) := by rw [hud]
   _ = (‖d‖ : ℂ) * (I * I) := by ring
   _ = -(‖d‖ : ℂ) := by rw [I_mul_I];ring
 have hnot_other_Q : ∀ j : Fin n,j ≠ i → u * m ∉ Q.edge j := by
  intro j hj hmem
  apply hm_not_other j hj
  dsimp [SPoly.edge] at hmem ⊢
  rcases mem_seg.mp hmem with ⟨t,ht,heq⟩
  rw [mem_seg]
  refine ⟨t,ht,mul_left_cancel₀ hu_ne ?_⟩
  simpa only [Q,SPoly.rot,real_smul,mul_add,mul_left_comm] using heq
 have hnear_other : ∀ᶠ p in 𝓝 (u * m),∀ j : Fin n,j ≠ i →
   p ∉ Q.edge j ∧
   eSR (Q.v j) (Q.v (finRotate n j)) p -
    eSR (Q.v j) (Q.v (finRotate n j)) (u * m) =
    vSh (u * m) p (Q.v (finRotate n j)) - vSh (u * m) p (Q.v j) := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j = i
  · exact Eventually.of_forall fun _ h => absurd hj h
  · have hcl : IsClosed (Q.edge j) := by
     have hseg : Q.edge j = (fun t : ℝ => (1 - t) • Q.v j + t • Q.v (finRotate n j)) '' Icc 0 1 := by
      ext z;simp [SPoly.edge,mem_seg]
     rw [hseg]
     exact (isCompact_Icc.image (by fun_prop)).isClosed
    have h1 : ∀ᶠ p in 𝓝 (u * m),p ∉ Q.edge j := hcl.isOpen_compl.mem_nhds (hnot_other_Q j hj)
    rcases eSR_sub (hnot_other_Q j hj) with ⟨r,hr,hball⟩
    have h2 : ∀ᶠ p in 𝓝 (u * m),_ := Metric.eventually_nhds_iff.mpr ⟨r,hr,hball⟩
    exact (h1.and h2).mono fun p ⟨hp1,hp2⟩ _ => ⟨hp1,hp2⟩
 rcases Metric.eventually_nhds_iff.mp hnear_other with ⟨r,hr,hball⟩
 have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
 refine ⟨r / ‖d‖,div_pos hr hd_pos,fun ε hε hεr => ?_⟩
 have hdistL : dist (u * (m + ε • nL)) (u * m) < r := by
  rw [dist_eq_norm,← mul_sub,add_sub_cancel_left,real_smul,
   show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,norm_mul,norm_neg,
   Complex.norm_real,Complex.norm_real,norm_of_nonneg hε.le,
   norm_of_nonneg hd_pos.le]
  exact (lt_div_iff₀ hd_pos).mp hεr
 have hdistR : dist (u * (m - ε • nL)) (u * m) < r := by
  rw [dist_eq_norm,← mul_sub,sub_sub_cancel_left,mul_neg,norm_neg,real_smul,
   show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,norm_mul,norm_neg,
   Complex.norm_real,Complex.norm_real,norm_of_nonneg hε.le,
   norm_of_nonneg hd_pos.le]
  exact (lt_div_iff₀ hd_pos).mp hεr
 rcases mem_oseg.mp hm with ⟨tm,⟨htm0,htm1⟩,htm_eq⟩
 have hum_sub : u * m - u * a = (tm : ℂ) * ((‖d‖ : ℂ) * I) := by
  rw [← hud,← htm_eq]
  simp only [real_smul,ofReal_sub,ofReal_one,d]
  ring
 have hub_sub : u * b - u * a = (‖d‖ : ℂ) * I := by
  rw [← mul_sub];exact hud
 have hum_re : (u * m).re = (u * a).re := by
  have hre := congrArg Complex.re hum_sub
  rw [sub_re] at hre
  have h0 : ((tm : ℂ) * ((‖d‖ : ℂ) * I)).re = 0 := by simp
  linarith
 have hub_re : (u * b).re = (u * a).re := by
  have hre := congrArg Complex.re hub_sub
  rw [sub_re] at hre
  have h0 : ((‖d‖ : ℂ) * I).re = 0 := by simp
  linarith
 have hum_im : (u * a).im < (u * m).im ∧ (u * m).im < (u * b).im := by
  have hi1 := congrArg Complex.im hum_sub
  have hi2 := congrArg Complex.im hub_sub
  rw [sub_im] at hi1 hi2
  have h1' : ((tm : ℂ) * ((‖d‖ : ℂ) * I)).im = tm * ‖d‖ := by simp
  have h2' : ((‖d‖ : ℂ) * I).im = ‖d‖ := by simp
  rw [h1'] at hi1;rw [h2'] at hi2
  constructor <;> nlinarith
 have hpL_re : (u * (m + ε • nL)).re = (u * a).re - ε * ‖d‖ := by
  rw [mul_add,real_smul,show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,
   add_re,hum_re]
  simp;ring
 have hpL_im : (u * (m + ε • nL)).im = (u * m).im := by
  rw [mul_add,real_smul,show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,
   add_im]
  simp
 have hpR_re : (u * (m - ε • nL)).re = (u * a).re + ε * ‖d‖ := by
  rw [mul_sub,real_smul,show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,
   sub_re,hum_re]
  simp
 have hpR_im : (u * (m - ε • nL)).im = (u * m).im := by
  rw [mul_sub,real_smul,show u * ((ε : ℂ) * nL) = (ε : ℂ) * (u * nL) by ring,hunL,
   sub_im]
  simp
 have hpL_not_i : u * (m + ε • nL) ∉ Q.edge i := by
  intro hmem
  rcases mem_seg.mp hmem with ⟨t,_,heq⟩
  have hre := congrArg Complex.re heq
  change ((1 - t) • (u * a) + t • (u * b)).re = (u * (m + ε • nL)).re at hre
  rw [add_re,real_smul,real_smul,
   re_ofReal_mul,re_ofReal_mul,hub_re,hpL_re] at hre
  nlinarith
 have hpR_not_i : u * (m - ε • nL) ∉ Q.edge i := by
  intro hmem
  rcases mem_seg.mp hmem with ⟨t,_,heq⟩
  have hre := congrArg Complex.re heq
  change ((1 - t) • (u * a) + t • (u * b)).re = (u * (m - ε • nL)).re at hre
  rw [add_re,real_smul,real_smul,
   re_ofReal_mul,re_ofReal_mul,hub_re,hpR_re] at hre
  nlinarith
 have hpL_not : m + ε • nL ∉ P.bd := by
  rw [← P.boundary_rot u hu_ne]
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j,hj⟩
  by_cases hji : j = i
  · subst hji;exact hpL_not_i hj
  · exact (hball hdistL j hji).1 hj
 have hpR_not : m - ε • nL ∉ P.bd := by
  rw [← P.boundary_rot u hu_ne]
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j,hj⟩
  by_cases hji : j = i
  · subst hji;exact hpR_not_i hj
  · exact (hball hdistR j hji).1 hj
 refine ⟨hpL_not,hpR_not,?_⟩
 rw [← signedRight_rot_eq P hpL_not θ,← signedRight_rot_eq P hpR_not θ]
 change sRt Q (u * (m + ε • nL)) - sRt Q (u * (m - ε • nL)) = 1
 dsimp only [sRt]
 rw [← Finset.sum_sub_distrib]
 have hother_eq : ∀ j : Fin n,j ≠ i →
   eSR (Q.v j) (Q.v (finRotate n j)) (u * (m + ε • nL)) -
   eSR (Q.v j) (Q.v (finRotate n j)) (u * (m - ε • nL)) = 0 := by
  intro j hj
  have hL := (hball hdistL j hj).2
  have hR := (hball hdistR j hj).2
  have hvL : ∀ z,vSh (u * m) (u * (m + ε • nL)) z = 0 := fun z => by
   dsimp only [vSh];rw [if_neg];intro h;linarith [h.2.2,hpL_im]
  have hvR : ∀ z,vSh (u * m) (u * (m - ε • nL)) z = 0 := fun z => by
   dsimp only [vSh];rw [if_neg];intro h;linarith [h.2.2,hpR_im]
  rw [hvL,hvL] at hL;rw [hvR,hvR] at hR
  omega
 rw [Finset.sum_eq_single i (fun j _ hj => hother_eq j hj) (fun hi => absurd (Finset.mem_univ i) hi)]
 have him_d : (u * b).im - (u * a).im = ‖d‖ := by
  have := congrArg Complex.im hub_sub
  rw [sub_im] at this
  have h2' : ((‖d‖ : ℂ) * I).im = ‖d‖ := by simp
  linarith
 have hcrL : 0 < cross (u * b - u * a) (u * (m + ε • nL) - u * a) := by
  dsimp [cross]
  have hre_d : (u * b).re - (u * a).re = 0 := by linarith
  have hpL_re' : (u * (m + (ε : ℂ) * nL)).re = (u * a).re - ε * ‖d‖ := by
   simpa only [real_smul] using hpL_re
  rw [hre_d,him_d,hpL_re']
  nlinarith [mul_pos hε (sq_pos_of_pos hd_pos)]
 have hcrR : cross (u * b - u * a) (u * (m - ε • nL) - u * a) < 0 := by
  dsimp [cross]
  have hre_d : (u * b).re - (u * a).re = 0 := by linarith
  have hpR_re' : (u * (m - (ε : ℂ) * nL)).re = (u * a).re + ε * ‖d‖ := by
   simpa only [real_smul] using hpR_re
  rw [hre_d,him_d,hpR_re']
  nlinarith [mul_pos hε (sq_pos_of_pos hd_pos)]
 change eSR (u * a) (u * b) (u * (m + ε • nL)) -
  eSR (u * a) (u * b) (u * (m - ε • nL)) = 1
 dsimp only [eSR]
 rw [hpL_im,hpR_im,if_pos ⟨hum_im.1.le,hum_im.2,hcrL⟩,
  if_neg (by intro h;linarith),if_neg (by intro h;linarith)]
 rfl
private lemma tri_uml_wind (P : SPoly 3)
  (hpos : 0 < cross (P.v 1 - P.v 0) (P.v 2 - P.v 0)) :
  (∑ i : Fin 3,P.tAng i = 2 * π) ∧
  (∀ p ∉ P.bd,
   (0 < cross (P.v 1 - P.v 0) (p - P.v 0) ∧
    0 < cross (P.v 2 - P.v 1) (p - P.v 1) ∧
    0 < cross (P.v 0 - P.v 2) (p - P.v 2)) → sRt P p = 1) ∧
  (∀ p ∉ P.bd,
   ¬ (0 < cross (P.v 1 - P.v 0) (p - P.v 0) ∧
     0 < cross (P.v 2 - P.v 1) (p - P.v 1) ∧
     0 < cross (P.v 0 - P.v 2) (p - P.v 2)) → sRt P p = 0) := by
 set a := P.v 0
 set b := P.v 1
 set c := P.v 2
 have hrot0 : finRotate 3 0 = 1 := by decide
 have hrot1 : finRotate 3 1 = 2 := by decide
 have hrot2 : finRotate 3 2 = 0 := by decide
 have hsym0 : (finRotate 3).symm 0 = 2 := by decide
 have hsym1 : (finRotate 3).symm 1 = 0 := by decide
 have hsym2 : (finRotate 3).symm 2 = 1 := by decide
 have hcr01 : 0 < cross (a - c) (b - a) := by
  have : cross (a - c) (b - a) = cross (b - a) (c - a) := by dsimp [cross];ring
  linarith
 have hcr12 : 0 < cross (b - a) (c - b) := by
  have : cross (b - a) (c - b) = cross (b - a) (c - a) := by dsimp [cross];ring
  linarith
 have hcr20 : 0 < cross (c - b) (a - c) := by
  have : cross (c - b) (a - c) = cross (b - a) (c - a) := by dsimp [cross];ring
  linarith
 have hturn : ∑ i : Fin 3,P.tAng i = 2 * π := by
  rw [Fin.sum_univ_three]
  dsimp [SPoly.tAng]
  rw [hrot0,hrot1,hrot2,hsym0,hsym1,hsym2]
  set z0 := (b - a) / (a - c)
  set z1 := (c - b) / (b - a)
  set z2 := (a - c) / (c - b)
  have h0 := arg_div_pos hcr01
  have h1 := arg_div_pos hcr12
  have h2 := arg_div_pos hcr20
  have hne0 : a - c ≠ 0 := by intro h;simp [h,cross] at hcr01
  have hne1 : b - a ≠ 0 := by intro h;simp [h,cross] at hcr12
  have hne2 : c - b ≠ 0 := by intro h;simp [h,cross] at hcr20
  have hprod : z0 * z1 * z2 = 1 := by
   dsimp [z0,z1,z2];field_simp [hne0,hne1,hne2]
  have hexp : Complex.exp (((arg z0 + arg z1 + arg z2 : ℝ) : ℂ) * I) = 1 := by
   have hn0 : (‖z0‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hne1 hne0))
   have hn1 : (‖z1‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hne2 hne1))
   have hn2 : (‖z2‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hne0 hne2))
   have hnprod : ‖z0‖ * ‖z1‖ * ‖z2‖ = 1 := by
    rw [← norm_mul,← norm_mul,hprod,norm_one]
   have hmul : (‖z0‖ : ℂ) * (‖z1‖ : ℂ) * (‖z2‖ : ℂ) *
     Complex.exp (((arg z0 + arg z1 + arg z2 : ℝ) : ℂ) * I) = 1 := by
    push_cast
    rw [add_mul,add_mul,Complex.exp_add,Complex.exp_add]
    calc (‖z0‖ : ℂ) * (‖z1‖ : ℂ) * (‖z2‖ : ℂ) *
       (Complex.exp ((arg z0 : ℂ) * I) *
        Complex.exp ((arg z1 : ℂ) * I) *
        Complex.exp ((arg z2 : ℂ) * I))
      = ((‖z0‖ : ℂ) * Complex.exp ((arg z0 : ℂ) * I)) *
       ((‖z1‖ : ℂ) * Complex.exp ((arg z1 : ℂ) * I)) *
       ((‖z2‖ : ℂ) * Complex.exp ((arg z2 : ℂ) * I)) := by ring
     _ = z0 * z1 * z2 := by
       rw [norm_mul_exp_arg_mul_I,norm_mul_exp_arg_mul_I,
        norm_mul_exp_arg_mul_I]
     _ = 1 := hprod
   have h1' : ((‖z0‖ * ‖z1‖ * ‖z2‖ : ℝ) : ℂ) *
     Complex.exp (((arg z0 + arg z1 + arg z2 : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_mul,ofReal_mul];exact hmul
   rw [hnprod] at h1';simpa using h1'
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k,hk⟩
  have hre : arg z0 + arg z1 + arg z2 = k * (2 * π) := by
   have him := congrArg Complex.im hk
   simp [mul_im] at him
   linarith
  have hk_pos : (0 : ℝ) < k := by nlinarith [pi_pos]
  have hk_lt : (k : ℝ) < 2 := by nlinarith [pi_pos]
  have hk_eq : k = 1 := by
   have h1' : (0 : ℤ) < k := by exact_mod_cast hk_pos
   have h2' : k < 2 := by exact_mod_cast hk_lt
   omega
  rw [hre,hk_eq];norm_num
 refine ⟨hturn,?_,?_⟩
 ·
  intro p _ ⟨hs0,hs1,hs2⟩
  have hsum : cross (b - a) (p - a) + cross (c - b) (p - b) + cross (a - c) (p - c) =
    cross (b - a) (c - a) := by dsimp [cross];ring
  have him_eq : (cross (b - a) (c - a)) * p.im =
    cross (c - b) (p - b) * a.im + cross (a - c) (p - c) * b.im + cross (b - a) (p - a) * c.im := by
   dsimp [cross];ring
  have hmin : min a.im (min b.im c.im) < p.im := by
   have h1 : min a.im (min b.im c.im) ≤ a.im := min_le_left _ _
   have h2 : min a.im (min b.im c.im) ≤ b.im := le_trans (min_le_right _ _) (min_le_left _ _)
   have h3 : min a.im (min b.im c.im) ≤ c.im := le_trans (min_le_right _ _) (min_le_right _ _)
   by_contra hle;push Not at hle
   have ha_ge : p.im ≤ a.im := le_trans hle h1
   have hb_ge : p.im ≤ b.im := le_trans hle h2
   have hc_ge : p.im ≤ c.im := le_trans hle h3
   have hm1 : cross (c - b) (p - b) * p.im ≤ cross (c - b) (p - b) * a.im :=
    mul_le_mul_of_nonneg_left ha_ge hs1.le
   have hm2 : cross (a - c) (p - c) * p.im ≤ cross (a - c) (p - c) * b.im :=
    mul_le_mul_of_nonneg_left hb_ge hs2.le
   have hm3 : cross (b - a) (p - a) * p.im ≤ cross (b - a) (p - a) * c.im :=
    mul_le_mul_of_nonneg_left hc_ge hs0.le
   have hsum_eq : cross (c - b) (p - b) * p.im + cross (a - c) (p - c) * p.im +
     cross (b - a) (p - a) * p.im = cross (b - a) (c - a) * p.im := by linear_combination p.im * hsum
   have ha_eq : a.im = p.im := by
    by_contra hne
    have hlt : p.im < a.im := lt_of_le_of_ne ha_ge (Ne.symm hne)
    have : cross (c - b) (p - b) * p.im < cross (c - b) (p - b) * a.im :=
     mul_lt_mul_of_pos_left hlt hs1
    linarith
   have hb_eq : b.im = p.im := by
    by_contra hne
    have hlt : p.im < b.im := lt_of_le_of_ne hb_ge (Ne.symm hne)
    have : cross (a - c) (p - c) * p.im < cross (a - c) (p - c) * b.im :=
     mul_lt_mul_of_pos_left hlt hs2
    linarith
   have hc_eq : c.im = p.im := by
    by_contra hne
    have hlt : p.im < c.im := lt_of_le_of_ne hc_ge (Ne.symm hne)
    have : cross (b - a) (p - a) * p.im < cross (b - a) (p - a) * c.im :=
     mul_lt_mul_of_pos_left hlt hs0
    linarith
   have : cross (b - a) (c - a) = 0 := by dsimp [cross];rw [ha_eq,hb_eq,hc_eq];ring
   linarith
  have hmax : p.im < max a.im (max b.im c.im) := by
   have h1 : a.im ≤ max a.im (max b.im c.im) := le_max_left _ _
   have h2 : b.im ≤ max a.im (max b.im c.im) := le_trans (le_max_left _ _) (le_max_right _ _)
   have h3 : c.im ≤ max a.im (max b.im c.im) := le_trans (le_max_right _ _) (le_max_right _ _)
   by_contra hge;push Not at hge
   have ha_le : a.im ≤ p.im := le_trans h1 hge
   have hb_le : b.im ≤ p.im := le_trans h2 hge
   have hc_le : c.im ≤ p.im := le_trans h3 hge
   have hm1 : cross (c - b) (p - b) * a.im ≤ cross (c - b) (p - b) * p.im :=
    mul_le_mul_of_nonneg_left ha_le hs1.le
   have hm2 : cross (a - c) (p - c) * b.im ≤ cross (a - c) (p - c) * p.im :=
    mul_le_mul_of_nonneg_left hb_le hs2.le
   have hm3 : cross (b - a) (p - a) * c.im ≤ cross (b - a) (p - a) * p.im :=
    mul_le_mul_of_nonneg_left hc_le hs0.le
   have hsum_eq : cross (c - b) (p - b) * p.im + cross (a - c) (p - c) * p.im +
     cross (b - a) (p - a) * p.im = cross (b - a) (c - a) * p.im := by linear_combination p.im * hsum
   have ha_eq : a.im = p.im := by
    by_contra hne
    have hlt : a.im < p.im := lt_of_le_of_ne ha_le hne
    have : cross (c - b) (p - b) * a.im < cross (c - b) (p - b) * p.im :=
     mul_lt_mul_of_pos_left hlt hs1
    linarith
   have hb_eq : b.im = p.im := by
    by_contra hne
    have hlt : b.im < p.im := lt_of_le_of_ne hb_le hne
    have : cross (a - c) (p - c) * b.im < cross (a - c) (p - c) * p.im :=
     mul_lt_mul_of_pos_left hlt hs2
    linarith
   have hc_eq : c.im = p.im := by
    by_contra hne
    have hlt : c.im < p.im := lt_of_le_of_ne hc_le hne
    have : cross (b - a) (p - a) * c.im < cross (b - a) (p - a) * p.im :=
     mul_lt_mul_of_pos_left hlt hs0
    linarith
   have : cross (b - a) (c - a) = 0 := by dsimp [cross];rw [ha_eq,hb_eq,hc_eq];ring
   linarith
  dsimp [sRt]
  rw [Fin.sum_univ_three,hrot0,hrot1,hrot2]
  change eSR a b p + eSR b c p + eSR c a p = 1
  dsimp [eSR]
  by_cases ha : a.im ≤ p.im <;> by_cases hb : b.im ≤ p.im <;> by_cases hc : c.im ≤ p.im
  · exfalso;linarith [max_le ha (max_le hb hc)]
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr ha,not_lt.mpr hb,
     lt_of_not_ge hc,not_lt.mpr hs0.le,not_lt.mpr hs2.le,↓reduceIte];norm_num
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr ha,not_lt.mpr hc,
     lt_of_not_ge hb,not_lt.mpr hs1.le,not_lt.mpr hs2.le,↓reduceIte];norm_num
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr ha,
     lt_of_not_ge hb,lt_of_not_ge hc,not_lt.mpr hs1.le,not_lt.mpr hs2.le,↓reduceIte];norm_num
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr hb,not_lt.mpr hc,
     lt_of_not_ge ha,not_lt.mpr hs0.le,not_lt.mpr hs1.le,↓reduceIte];norm_num
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr hb,
     lt_of_not_ge ha,lt_of_not_ge hc,not_lt.mpr hs0.le,not_lt.mpr hs2.le,↓reduceIte];norm_num
  · simp only [ha,hb,hc,hs0,hs1,hs2,true_and,false_and,not_lt.mpr hc,
     lt_of_not_ge ha,lt_of_not_ge hb,not_lt.mpr hs0.le,not_lt.mpr hs1.le,↓reduceIte];norm_num
  · exfalso;linarith [lt_min (lt_of_not_ge ha) (lt_min (lt_of_not_ge hb) (lt_of_not_ge hc))]
 ·
  intro p hp hnot_in
  have hhalf : ∀ x y z : ℂ,({x,y,z} : Set ℂ) = {a,b,c} →
    0 < cross (y - x) (z - x) → cross (y - x) (p - x) < 0 → sRt P p = 0 := by
   intro x y z hset hpos_xyz hneg_p
   have hge_vert : ∀ i : Fin 3,0 ≤ cross (y - x) (P.v i - x) := by
    intro i
    have hmem : P.v i ∈ ({x,y,z} : Set ℂ) := by
     rw [hset];fin_cases i <;> simp [a,b,c]
    rcases hmem with rfl | rfl | rfl
    · simp [cross]
    · simp [cross_self]
    · exact hpos_xyz.le
   have hge_bd : ∀ w ∈ P.bd,0 ≤ cross (y - x) (w - x) := by
    intro w hw
    rcases mem_iUnion.mp hw with ⟨i,hi⟩
    rcases mem_seg.mp hi with ⟨t,⟨ht0,ht1⟩,rfl⟩
    have hlin : cross (y - x) (((1 - t) • P.v i + t • P.v (finRotate 3 i)) - x) =
      (1 - t) * cross (y - x) (P.v i - x) + t * cross (y - x) (P.v (finRotate 3 i) - x) := by
     dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [hlin]
    exact add_nonneg (mul_nonneg (by linarith) (hge_vert i)) (mul_nonneg ht0 (hge_vert _))
   let M : ℝ := max (max a.im b.im) c.im + 1
   let m : ℝ := min (min a.im b.im) c.im - 1
   by_cases hre : (y - x).re = 0
   ·
    have hre' : y.re - x.re = 0 := hre
    let T : ℝ := max 0 (M - p.im)
    let q : ℂ := p + (T : ℂ) * I
    have hdisj : ∀ w ∈ segment ℝ p q,w ∉ P.bd := by
     intro w hw hbd
     rcases mem_seg.mp hw with ⟨t,_,rfl⟩
     have hcw : cross (y - x) (((1 - t) • p + t • q) - x) = cross (y - x) (p - x) := by
      dsimp [cross,q]
      simp only [add_re,add_im,mul_re,
       mul_im,ofReal_re,ofReal_im,I_re,I_im,
       zero_mul,mul_zero,mul_one,sub_zero,add_zero]
      rw [hre'];ring
     linarith [hge_bd _ hbd]
    rw [← sRt_seg P hdisj]
    refine sRt_im_gt P fun i => ?_
    have hqim : q.im = p.im + T := by simp [q]
    have hM : (P.v i).im < M := by
     fin_cases i <;> dsimp [M,a,b,c] <;> linarith [le_max_left a.im b.im,
      le_max_right a.im b.im,le_max_left (max a.im b.im) c.im,le_max_right (max a.im b.im) c.im]
    linarith [le_max_right (0 : ℝ) (M - p.im)]
   ·
    let u : ℂ := -I * (y - x)
    have hcu : cross (y - x) u ≤ 0 := by
     have : cross (y - x) u = -((y - x).re ^ 2 + (y - x).im ^ 2) := by
      dsimp [cross,u];simp;ring
     rw [this];nlinarith
    have huim : u.im = -(y - x).re := by dsimp [u];simp
    have hdisj_of : ∀ T : ℝ,0 ≤ T → ∀ w ∈ segment ℝ p (p + T • u),w ∉ P.bd := by
     intro T hT w hw hbd
     rcases mem_seg.mp hw with ⟨t,⟨ht0,_⟩,rfl⟩
     have hcw : cross (y - x) (((1 - t) • p + t • (p + T • u)) - x) =
       cross (y - x) (p - x) + (t * T) * cross (y - x) u := by
      dsimp [cross]
      simp only [add_re,add_im,mul_re,
       mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
      ring
     have hneg : cross (y - x) (((1 - t) • p + t • (p + T • u)) - x) < 0 := by
      rw [hcw];nlinarith [mul_nonneg ht0 hT]
     linarith [hge_bd _ hbd]
    rcases lt_or_gt_of_ne hre with hlt | hgt
    ·
     have hu_pos : 0 < u.im := by linarith
     let T : ℝ := max 0 ((M - p.im) / u.im)
     rw [← sRt_seg P (hdisj_of T (le_max_left _ _))]
     refine sRt_im_gt P fun i => ?_
     have hqim : (p + T • u).im = p.im + T * u.im := by simp [real_smul]
     have hT_ge : M - p.im ≤ T * u.im := (div_le_iff₀ hu_pos).mp (le_max_right _ _)
     have hM : (P.v i).im < M := by
      fin_cases i <;> dsimp [M,a,b,c] <;> linarith [le_max_left a.im b.im,
       le_max_right a.im b.im,le_max_left (max a.im b.im) c.im,le_max_right (max a.im b.im) c.im]
     linarith
    ·
     have hu_neg : u.im < 0 := by linarith
     let T : ℝ := max 0 ((m - p.im) / u.im)
     rw [← sRt_seg P (hdisj_of T (le_max_left _ _))]
     refine signedRight_zero_of_im_lt P fun i => ?_
     have hqim : (p + T • u).im = p.im + T * u.im := by simp [real_smul]
     have hT_le : T * u.im ≤ m - p.im := by
      have := le_max_right (0 : ℝ) ((m - p.im) / u.im)
      have hmul := mul_le_mul_of_nonpos_right this hu_neg.le
      rwa [div_mul_cancel₀ _ hu_neg.ne] at hmul
     have hm : m < (P.v i).im := by
      fin_cases i <;> dsimp [m,a,b,c] <;> linarith [min_le_left a.im b.im,
       min_le_right a.im b.im,min_le_left (min a.im b.im) c.im,min_le_right (min a.im b.im) c.im]
     linarith
  by_cases hneg0 : cross (b - a) (p - a) < 0
  · exact hhalf a b c rfl hpos hneg0
  by_cases hneg1 : cross (c - b) (p - b) < 0
  · exact hhalf b c a (by ext z;simp;tauto)
     (by have : cross (c - b) (a - b) = cross (b - a) (c - a) := by dsimp [cross];ring
         linarith) hneg1
  by_cases hneg2 : cross (a - c) (p - c) < 0
  · exact hhalf c a b (by ext z;simp;tauto)
     (by have : cross (a - c) (b - c) = cross (b - a) (c - a) := by dsimp [cross];ring
         linarith) hneg2
  push Not at hneg0 hneg1 hneg2
  exfalso
  have hsum : cross (b - a) (p - a) + cross (c - b) (p - b) + cross (a - c) (p - c) =
    cross (b - a) (c - a) := by dsimp [cross];ring
  have hmem_seg : ∀ (x y z : ℂ),0 < cross (y - x) (z - x) →
    cross (y - x) (p - x) = 0 → 0 ≤ cross (z - y) (p - y) → 0 ≤ cross (x - z) (p - z) →
    p ∈ segment ℝ x y := by
   intro x y z hD h0 h1 h2
   rw [mem_seg]
   let t := cross (x - z) (p - z) / cross (y - x) (z - x)
   have hsum' : cross (y - x) (p - x) + cross (z - y) (p - y) + cross (x - z) (p - z) =
     cross (y - x) (z - x) := by dsimp [cross];ring
   have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h2 hD.le,(div_le_one hD).mpr (by linarith)⟩
   refine ⟨t,ht,?_⟩
   have hEq : cross (y - x) (z - x) • p =
     cross (z - y) (p - y) • x + cross (x - z) (p - z) • y := by
    apply Complex.ext <;> dsimp [cross] at h0 ⊢ <;>
     simp only [mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
    · linear_combination z.re * h0
    · linear_combination z.im * h0
   have hD0 : (cross (y - x) (z - x) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
   simp only [real_smul,t] at hEq ⊢
   have h1mt : (1 - cross (x - z) (p - z) / cross (y - x) (z - x) : ℝ) =
     cross (z - y) (p - y) / cross (y - x) (z - x) := by
    field_simp [hD.ne'];linarith
   rw [h1mt]
   push_cast
   field_simp [hD0]
   linear_combination -hEq
  have hzero : cross (b - a) (p - a) = 0 ∨ cross (c - b) (p - b) = 0 ∨ cross (a - c) (p - c) = 0 := by
   by_contra hall;push Not at hall
   exact hnot_in ⟨lt_of_le_of_ne hneg0 (Ne.symm hall.1),
    lt_of_le_of_ne hneg1 (Ne.symm hall.2.1),lt_of_le_of_ne hneg2 (Ne.symm hall.2.2)⟩
  rcases hzero with hz | hz | hz
  · exact hp (mem_iUnion.mpr ⟨0,by dsimp [SPoly.edge];rw [hrot0];exact hmem_seg a b c hpos hz hneg1 hneg2⟩)
  · exact hp (mem_iUnion.mpr ⟨1,by
     dsimp [SPoly.edge];rw [hrot1]
     exact hmem_seg b c a (by linarith [show cross (c - b) (a - b) = cross (b - a) (c - a) by dsimp [cross];ring]) hz hneg2 hneg0⟩)
  · exact hp (mem_iUnion.mpr ⟨2,by
     dsimp [SPoly.edge];rw [hrot2]
     exact hmem_seg c a b (by linarith [show cross (a - c) (b - c) = cross (b - a) (c - a) by dsimp [cross];ring]) hz hneg0 hneg1⟩)
private lemma lift_sub {v_out v_in : ℂ} (ho : v_out ≠ 0) (hi : v_in ≠ 0)
  (hnot : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in) :
  let θ_out := arg v_out
  let θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
  θ_out < θ_in ∧ θ_in < θ_out + 2 * π ∧
  θ_in - θ_out = π - arg (v_out / (-v_in)) := by
 dsimp only
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 have harg_ne : arg v_in ≠ θ_out := by
  intro heq
  have h1 := norm_mul_exp_arg_mul_I v_out
  have h2 := norm_mul_exp_arg_mul_I v_in
  have hni : ‖v_in‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  have hno : 0 < ‖v_out‖ := norm_pos_iff.mpr ho
  apply hnot (‖v_out‖ / ‖v_in‖) (div_pos hno (norm_pos_iff.mpr hi))
  have hniC : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hni
  calc v_out = (‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I) := h1.symm
   _ = ((‖v_out‖ / ‖v_in‖ : ℝ) : ℂ) * ((‖v_in‖ : ℂ) * Complex.exp ((arg v_in : ℂ) * I)) := by
     rw [heq];push_cast;field_simp [hniC]
   _ = ((‖v_out‖ / ‖v_in‖ : ℝ) : ℂ) * v_in := by rw [h2]
 have hlt1 : θ_out < θ_in := by
  dsimp [θ_in];split_ifs with h
  · exact h
  · linarith [neg_pi_lt_arg v_in,arg_le_pi v_out]
 have hlt2 : θ_in < θ_out + 2 * π := by
  dsimp [θ_in];split_ifs with h
  · linarith [neg_pi_lt_arg v_out,arg_le_pi v_in]
  · have : arg v_in < θ_out := lt_of_le_of_ne (not_lt.mp h) harg_ne
    linarith
 refine ⟨hlt1,hlt2,?_⟩
 have hexp_in : Complex.exp ((θ_in : ℂ) * I) = Complex.exp ((arg v_in : ℂ) * I) := by
  dsimp [θ_in];split_ifs with h
  · rfl
  · push_cast;rw [add_mul,Complex.exp_add]
    have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
     simpa [mul_assoc] using exp_two_pi_mul_I
    rw [this,mul_one]
 set z := v_out / (-v_in)
 have hz_ne : z ≠ 0 := div_ne_zero ho (neg_ne_zero.mpr hi)
 have hz_arg_lt : arg z < π := by
  apply arg_lt_pi_iff.mpr
  by_contra h;push Not at h
  have hzr : z.re < 0 := h.1
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [h.2])
  apply hnot (-z.re) (by linarith)
  have hcoeff : ((-z.re : ℝ) : ℂ) * v_in = z * (-v_in) := by
   rw [ofReal_neg,neg_mul,mul_neg,← hzeq]
  rw [hcoeff,div_mul_cancel₀ _ (neg_ne_zero.mpr hi)]
 have hexp_eq : Complex.exp (((π - (θ_in - θ_out) - arg z : ℝ) : ℂ) * I) = 1 := by
  have hnorm_z : (‖z‖ : ℂ) = (‖v_out‖ : ℂ) / (‖v_in‖ : ℂ) := by
   dsimp [z];rw [norm_div,norm_neg];push_cast;rfl
  have hnoC : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ho)
  have hniC : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
  have hnzC : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
  have he_out : Complex.exp ((θ_out : ℂ) * I) = v_out / (‖v_out‖ : ℂ) := by
   rw [eq_div_iff hnoC,mul_comm];exact norm_mul_exp_arg_mul_I v_out
  have he_in : Complex.exp ((θ_in : ℂ) * I) = v_in / (‖v_in‖ : ℂ) := by
   rw [hexp_in,eq_div_iff hniC,mul_comm];exact norm_mul_exp_arg_mul_I v_in
  have he_z : Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
   rw [eq_div_iff hnzC,mul_comm];exact norm_mul_exp_arg_mul_I z
  have hrew : (((π - (θ_in - θ_out) - arg z : ℝ) : ℂ) * I) =
    ((π : ℂ) * I) + ((θ_out : ℂ) * I) -
    ((θ_in : ℂ) * I) - ((arg z : ℂ) * I) := by
   push_cast;ring
  rw [hrew,Complex.exp_sub,Complex.exp_sub,Complex.exp_add,exp_pi_mul_I,
   he_out,he_in,he_z,hnorm_z]
  dsimp [z]
  field_simp [hnoC,hniC,hi,ho]
 rw [Complex.exp_eq_one_iff] at hexp_eq
 rcases hexp_eq with ⟨k,hk⟩
 have hval : π - (θ_in - θ_out) - arg z = k * (2 * π) := by
  have him := congrArg Complex.im hk
  simp [mul_im] at him
  linarith
 have hk_lt1 : (k : ℝ) < 1 := by nlinarith [neg_pi_lt_arg z,pi_pos]
 have hk_gt : (-1 : ℝ) < k := by nlinarith [pi_pos]
 have hk0 : k = 0 := by
  have h1 : k < 1 := by exact_mod_cast hk_lt1
  have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
  omega
 rw [hk0] at hval
 simp at hval
 linarith
private lemma sRt_near_cd {n : ℕ} (P : SPoly n) (i : Fin n) :
  let v := P.v i
  let v_out := P.v (finRotate n i) - v
  let v_in := P.v ((finRotate n).symm i) - v
  let θ_out := arg v_out
  let θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
  ∃ r₀ : ℝ,0 < r₀ ∧ r₀ ≤ min (‖v_out‖ / 2) (‖v_in‖ / 2) ∧
   ∀ r : ℝ,0 < r → r < r₀ →
    ∀ θ : ℝ,θ ∈ Ioo θ_out θ_in ∨ θ ∈ Ioo θ_in (θ_out + 2 * π) →
     v + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∉ P.bd := by
 dsimp only
 have hn3 : 3 ≤ n := P.hn
 set v := P.v i
 set prev := (finRotate n).symm i
 set next := finRotate n i
 set v_out := P.v next - v
 set v_in := P.v prev - v
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 have hprev_ne : prev ≠ i := by
  intro h;have := congrArg (finRotate n) h;simp only [prev,Equiv.apply_symm_apply] at this
  exact rot_ne_self (by omega) i this.symm
 have hnext_ne : next ≠ i := rot_ne_self (by omega) i
 have hvo_ne : v_out ≠ 0 := sub_ne_zero.mpr fun h => hnext_ne (P.inj h)
 have hvi_ne : v_in ≠ 0 := sub_ne_zero.mpr fun h => hprev_ne (P.inj h)
 have hnot_pos : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc h =>
  not_neg_consec P i c hc (by linear_combination h)
 have hlift := lift_sub hvo_ne hvi_ne hnot_pos
 have hθ1 : θ_out < θ_in := hlift.1
 have hθ2 : θ_in < θ_out + 2 * π := hlift.2.1
 have hv_not_other : ∀ j : Fin n,j ≠ i → j ≠ prev → v ∉ P.edge j := by
  intro j hji hjp hvj
  have hvi : v ∈ P.edge i := left_mem_segment ℝ _ _
  have hsub := P.simple i j hji.symm ⟨hvi,hvj⟩
  rcases hsub.2 with h1 | h2
  · exact hji (P.inj h1).symm
  · have h2' : v = P.v (finRotate n j) := h2
    have hfj : finRotate n j = i := P.inj h2'.symm
    have hjp' : j = prev := by dsimp [prev];rw [← hfj];exact ((finRotate n).symm_apply_apply j).symm
    exact hjp hjp'
 have hnear_v : ∀ᶠ p in 𝓝 v,∀ j : Fin n,j ≠ i → j ≠ prev → p ∉ P.edge j := by
  refine eventually_all.mpr fun j => ?_
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ h => absurd hji h
  · by_cases hjp : j = prev
    · exact Eventually.of_forall fun _ _ h => absurd hjp h
    · have hcl : IsClosed (P.edge j) := by
       have hseg : P.edge j = (fun t : ℝ => (1 - t) • P.v j + t • P.v (finRotate n j)) '' Icc 0 1 := by
        ext z;simp [SPoly.edge,mem_seg]
       rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
      exact Eventually.mono (hcl.isOpen_compl.mem_nhds (hv_not_other j hji hjp)) fun _ hp _ _ => hp
 rcases Metric.eventually_nhds_iff.mp hnear_v with ⟨r_other,hr_other,hball_v⟩
 let r₀ : ℝ := min r_other (min (‖v_out‖ / 2) (‖v_in‖ / 2))
 have hr₀_pos : 0 < r₀ := lt_min hr_other (lt_min (half_pos (norm_pos_iff.mpr hvo_ne))
  (half_pos (norm_pos_iff.mpr hvi_ne)))
 refine ⟨r₀,hr₀_pos,min_le_right _ _,fun r hr hrr₀ θ hθ hbd => ?_⟩
 have hdist_γ : dist (v + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) v = r := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
   norm_of_nonneg hr.le,norm_exp_ofReal_mul_I,mul_one]
 rcases mem_iUnion.mp hbd with ⟨j,hj⟩
 by_cases hji : j = i
 · subst hji
   rcases mem_seg.mp hj with ⟨t,⟨ht0,_⟩,heq⟩
   have hvec : (r : ℂ) * Complex.exp ((θ : ℂ) * I) = (t : ℂ) * v_out := by
    simp only [real_smul,ofReal_sub,ofReal_one] at heq
    dsimp [v_out,v,next] at heq ⊢;linear_combination -heq
   have ht_pos : 0 < t := by
    by_contra hle;push Not at hle
    have ht0' : t = 0 := le_antisymm hle ht0
    rw [ht0'] at hvec;simp [hr.ne'] at hvec
   have hnorm := congrArg norm hvec
   simp only [norm_mul,Complex.norm_real,norm_of_nonneg hr.le,
    norm_of_nonneg ht_pos.le,norm_exp_ofReal_mul_I,mul_one] at hnorm
   have hexp : Complex.exp (((θ - θ_out : ℝ) : ℂ) * I) = 1 := by
    have hv_eq : v_out = (‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I) :=
     (norm_mul_exp_arg_mul_I v_out).symm
    rw [hv_eq] at hvec
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hr_eq : (r : ℂ) = (t : ℂ) * (‖v_out‖ : ℂ) := by exact_mod_cast hnorm
    have hvec' : (r : ℂ) * Complex.exp ((θ : ℂ) * I) =
      (r : ℂ) * Complex.exp ((θ_out : ℂ) * I) := by
     calc (r : ℂ) * Complex.exp ((θ : ℂ) * I)
       = (t : ℂ) * ((‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I)) := hvec
      _ = ((t : ℂ) * (‖v_out‖ : ℂ)) * Complex.exp ((θ_out : ℂ) * I) := by ring
      _ = (r : ℂ) * Complex.exp ((θ_out : ℂ) * I) := by rw [← hr_eq]
    have heq_e : Complex.exp ((θ : ℂ) * I) = Complex.exp ((θ_out : ℂ) * I) :=
     mul_left_cancel₀ hrC hvec'
    push_cast;rw [sub_mul,Complex.exp_sub,heq_e,div_self (Complex.exp_ne_zero _)]
   rw [Complex.exp_eq_one_iff] at hexp
   rcases hexp with ⟨k,hk⟩
   have hval : θ - θ_out = k * (2 * π) := by
    have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
   have hk0 : (0 : ℝ) < k := by
    rcases hθ with ⟨h1,_⟩ | ⟨h1,_⟩ <;> nlinarith only [hval,h1,hθ1,pi_pos]
   have hk1 : (k : ℝ) < 1 := by
    rcases hθ with ⟨_,h2⟩ | ⟨_,h2⟩ <;> nlinarith only [hval,h2,hθ2,pi_pos]
   have h1 : (0 : ℤ) < k := by exact_mod_cast hk0
   have h2 : k < 1 := by exact_mod_cast hk1
   omega
 · by_cases hjp : j = prev
   · subst hjp
     rcases mem_seg.mp hj with ⟨t,⟨_,ht1⟩,heq⟩
     rw [Equiv.apply_symm_apply] at heq
     have hvec : (r : ℂ) * Complex.exp ((θ : ℂ) * I) = ((1 - t : ℝ) : ℂ) * v_in := by
      simp only [real_smul,ofReal_sub,ofReal_one] at heq ⊢
      dsimp [v_in,v] at heq ⊢;linear_combination -heq
     have ht_pos : 0 < 1 - t := by
      by_contra hle;push Not at hle
      have ht1' : 1 - t = 0 := le_antisymm hle (by linarith)
      rw [ht1'] at hvec;simp [hr.ne'] at hvec
     have hnorm := congrArg norm hvec
     simp only [norm_mul,Complex.norm_real,norm_of_nonneg hr.le,
      norm_of_nonneg ht_pos.le,norm_exp_ofReal_mul_I,mul_one] at hnorm
     have hexp_in : Complex.exp ((θ_in : ℂ) * I) = Complex.exp ((arg v_in : ℂ) * I) := by
      dsimp [θ_in];split_ifs with h
      · rfl
      · push_cast;rw [add_mul,Complex.exp_add]
        have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
         simpa [mul_assoc] using exp_two_pi_mul_I
        rw [this,mul_one]
     have hexp : Complex.exp (((θ - θ_in : ℝ) : ℂ) * I) = 1 := by
      have hv_eq : v_in = (‖v_in‖ : ℂ) * Complex.exp ((θ_in : ℂ) * I) := by
       rw [hexp_in];exact (norm_mul_exp_arg_mul_I v_in).symm
      rw [hv_eq] at hvec
      have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      have hr_eq : (r : ℂ) = ((1 - t : ℝ) : ℂ) * (‖v_in‖ : ℂ) := by exact_mod_cast hnorm
      have hvec' : (r : ℂ) * Complex.exp ((θ : ℂ) * I) =
        (r : ℂ) * Complex.exp ((θ_in : ℂ) * I) := by
       calc (r : ℂ) * Complex.exp ((θ : ℂ) * I)
         = ((1 - t : ℝ) : ℂ) * ((‖v_in‖ : ℂ) * Complex.exp ((θ_in : ℂ) * I)) := hvec
        _ = (((1 - t : ℝ) : ℂ) * (‖v_in‖ : ℂ)) * Complex.exp ((θ_in : ℂ) * I) := by ring
        _ = (r : ℂ) * Complex.exp ((θ_in : ℂ) * I) := by rw [← hr_eq]
      have heq_e : Complex.exp ((θ : ℂ) * I) = Complex.exp ((θ_in : ℂ) * I) :=
       mul_left_cancel₀ hrC hvec'
      push_cast;rw [sub_mul,Complex.exp_sub,heq_e,div_self (Complex.exp_ne_zero _)]
     rw [Complex.exp_eq_one_iff] at hexp
     rcases hexp with ⟨k,hk⟩
     have hval : θ - θ_in = k * (2 * π) := by
      have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
     rcases hθ with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · have hk_neg : (k : ℝ) < 0 := by nlinarith only [hval,h2,pi_pos]
       have hk_gt : (-1 : ℝ) < k := by nlinarith only [hval,h1,hθ2,pi_pos]
       have h1' : k < 0 := by exact_mod_cast hk_neg
       have h2' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
       omega
     · have hk_pos : (0 : ℝ) < k := by nlinarith only [hval,h1,pi_pos]
       have hk_lt : (k : ℝ) < 1 := by nlinarith only [hval,h2,hθ1,pi_pos]
       have h1' : (0 : ℤ) < k := by exact_mod_cast hk_pos
       have h2' : k < 1 := by exact_mod_cast hk_lt
       omega
   · exact hball_v (by rw [hdist_γ];exact lt_of_lt_of_le hrr₀ (min_le_left _ _)) j hji hjp hj
private lemma sRt_near_v {n : ℕ} (P : SPoly n) (i : Fin n)
  (hccw : ∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1) :
  let v := P.v i
  let v_out := P.v (finRotate n i) - v
  let v_in := P.v ((finRotate n).symm i) - v
  let θ_out := arg v_out
  let θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
  ∃ r₀ : ℝ,0 < r₀ ∧ ∀ r : ℝ,0 < r → r < r₀ →
   (∀ θ ∈ Ioo θ_out θ_in,
    v + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∉ P.bd ∧
    sRt P (v + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) = 1) ∧
   (∀ θ ∈ Ioo θ_in (θ_out + 2 * π),
    v + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∉ P.bd ∧
    sRt P (v + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) = 0) := by
 dsimp only
 have hn3 : 3 ≤ n := P.hn
 set v := P.v i
 set prev := (finRotate n).symm i
 set next := finRotate n i
 set v_out := P.v next - v
 set v_in := P.v prev - v
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 have hprev_ne : prev ≠ i := by
  intro h;have := congrArg (finRotate n) h;simp only [prev,Equiv.apply_symm_apply] at this
  exact rot_ne_self (by omega) i this.symm
 have hnext_ne : next ≠ i := rot_ne_self (by omega) i
 have hvo_ne : v_out ≠ 0 := sub_ne_zero.mpr fun h => hnext_ne (P.inj h)
 have hvi_ne : v_in ≠ 0 := sub_ne_zero.mpr fun h => hprev_ne (P.inj h)
 have hnot_pos : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc h =>
  not_neg_consec P i c hc (by linear_combination h)
 have hlift := lift_sub hvo_ne hvi_ne hnot_pos
 have hθ1 : θ_out < θ_in := hlift.1
 have hθ2 : θ_in < θ_out + 2 * π := hlift.2.1
 rcases sRt_near_cd P i with ⟨r₀,hr₀_pos,hr₀_le,hcirc⟩
 refine ⟨r₀,hr₀_pos,fun r hr hrr₀ => ?_⟩
 let γ : ℝ → ℂ := fun θ => v + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
 have hdist_γ : ∀ θ : ℝ,dist (γ θ) v = r := fun θ => by
  rw [dist_eq_norm,show γ θ - v = (r : ℂ) * Complex.exp ((θ : ℂ) * I) by dsimp [γ];ring,
   norm_mul,Complex.norm_real,norm_of_nonneg hr.le,norm_exp_ofReal_mul_I,mul_one]
 have hγ_not_bd : ∀ θ : ℝ,θ ∈ Ioo θ_out θ_in ∨ θ ∈ Ioo θ_in (θ_out + 2 * π) →
   γ θ ∉ P.bd := fun θ hθ => hcirc r hr hrr₀ θ hθ
 have hγ_cont : Continuous γ := by dsimp [γ];fun_prop
 have hr_half : r < ‖v_out‖ / 2 := lt_of_lt_of_le hrr₀ (le_trans hr₀_le (min_le_left _ _))
 let m := γ θ_out
 have hm_open : m ∈ openSegment ℝ (P.v i) (P.v (finRotate n i)) := by
  rw [mem_oseg]
  have hno : 0 < ‖v_out‖ := norm_pos_iff.mpr hvo_ne
  refine ⟨r / ‖v_out‖,⟨div_pos hr hno,(div_lt_one hno).mpr (by linarith only [hr_half,hno])⟩,?_⟩
  have hv_eq : (‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I) = v_out :=
   norm_mul_exp_arg_mul_I v_out
  have hnoC : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hno.ne'
  dsimp [m,γ]
  simp only [ofReal_sub,ofReal_one,ofReal_div]
  calc (1 - (r : ℂ) / (‖v_out‖ : ℂ)) * P.v i + ((r : ℂ) / (‖v_out‖ : ℂ)) * P.v next
    = v + ((r : ℂ) / (‖v_out‖ : ℂ)) * v_out := by dsimp [v,v_out];ring
   _ = v + ((r : ℂ) / (‖v_out‖ : ℂ)) * ((‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I)) := by
     rw [hv_eq]
   _ = v + (r : ℂ) * Complex.exp ((θ_out : ℂ) * I) := by field_simp [hnoC]
 rcases sRt_jump P i hm_open with ⟨ε₀,hε₀,hjump⟩
 have hm_not_other : ∀ j : Fin n,j ≠ i → m ∉ P.edge j := by
  intro j hj hmj
  have hsub := P.simple i j hj.symm ⟨openSegment_subset_segment ℝ _ _ hm_open,hmj⟩
  have hm_ne_v : m ≠ v := by
   intro h;have : dist m v = r := hdist_γ θ_out;rw [h,dist_self] at this;linarith only [this,hr]
  have hm_ne_next : m ≠ P.v next := by
   intro h
   have hd : dist (P.v next) v = ‖v_out‖ := by rw [dist_eq_norm]
   have hm_dist : dist m v = r := hdist_γ θ_out
   have : r = ‖v_out‖ := by rw [← hm_dist,h];exact hd
   linarith only [this,hr_half,norm_pos_iff.mpr hvo_ne]
  rcases hsub.1 with h1 | h2
  · exact hm_ne_v h1
  · exact hm_ne_next h2
 have hnear_m : ∀ᶠ p in 𝓝 m,∀ j : Fin n,j ≠ i → p ∉ P.edge j := by
  refine eventually_all.mpr fun j => ?_
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ h => absurd hji h
  · have hcl : IsClosed (P.edge j) := by
     have hseg : P.edge j = (fun t : ℝ => (1 - t) • P.v j + t • P.v (finRotate n j)) '' Icc 0 1 := by
      ext z;simp [SPoly.edge,mem_seg]
     rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
    exact Eventually.mono (hcl.isOpen_compl.mem_nhds (hm_not_other j hji)) fun _ hp _ => hp
 rcases Metric.eventually_nhds_iff.mp hnear_m with ⟨ρ,hρ,hball_m⟩
 let nL := I * v_out
 have hno_pos : 0 < ‖v_out‖ := norm_pos_iff.mpr hvo_ne
 let ε : ℝ := min (ε₀ / 2) (ρ / (2 * ‖v_out‖))
 have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hρ (by linarith))
 have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have hε_ball : ε * ‖v_out‖ < ρ := by
  have h1 : ε ≤ ρ / (2 * ‖v_out‖) := min_le_right _ _
  have h2 := mul_le_mul_of_nonneg_right h1 hno_pos.le
  have h3 : ρ / (2 * ‖v_out‖) * ‖v_out‖ = ρ / 2 := by field_simp [hno_pos.ne']
  linarith
 rcases Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := θ_out)) ρ hρ with ⟨δ₁,hδ₁,hδ₁_ball⟩
 let δ : ℝ := min (min (δ₁ / 2) (π / 4)) (min ((θ_in - θ_out) / 2) ((θ_out + 2 * π - θ_in) / 2))
 have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith [pi_pos]))
  (lt_min (by linarith) (by linarith))
 have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
 have hδ_lt_pi : δ < π := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith [pi_pos])
 have hsin_pos : 0 < Real.sin δ := sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
 have hdist_γp : dist (γ (θ_out + δ)) m < ρ :=
  hδ₁_ball (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ_pos];exact hδ_lt_δ₁)
 have hdist_γm : dist (γ (θ_out - δ)) m < ρ :=
  hδ₁_ball (by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hδ_pos];exact hδ_lt_δ₁)
 have hdist_pL : dist (m + ε • nL) m < ρ := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_of_nonneg hε_pos.le,
   show ‖nL‖ = ‖v_out‖ by dsimp [nL];rw [norm_mul,norm_I,one_mul]]
  exact hε_ball
 have hdist_pR : dist (m - ε • nL) m < ρ := by
  rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,norm_of_nonneg hε_pos.le,
   show ‖nL‖ = ‖v_out‖ by dsimp [nL];rw [norm_mul,norm_I,one_mul]]
  exact hε_ball
 have hcr_γ : ∀ φ : ℝ,cross v_out (γ (θ_out + φ) - v) = ‖v_out‖ * r * Real.sin φ := by
  intro φ
  have h1 : γ (θ_out + φ) - v = (r : ℂ) * (Complex.exp ((θ_out : ℂ) * I) *
    Complex.exp ((φ : ℂ) * I)) := by
   dsimp [γ];push_cast;rw [add_mul,Complex.exp_add];ring
  have hv_eq : v_out = (‖v_out‖ : ℂ) * Complex.exp ((θ_out : ℂ) * I) :=
   (norm_mul_exp_arg_mul_I v_out).symm
  rw [h1]
  have hrot : cross v_out ((r : ℂ) * (Complex.exp ((θ_out : ℂ) * I) * Complex.exp ((φ : ℂ) * I))) =
    cross (Complex.exp ((θ_out : ℂ) * I) * (‖v_out‖ : ℂ))
       (Complex.exp ((θ_out : ℂ) * I) * ((r : ℂ) * Complex.exp ((φ : ℂ) * I))) := by
   have h1' : v_out = Complex.exp ((θ_out : ℂ) * I) * (‖v_out‖ : ℂ) := by
    rw [mul_comm];exact hv_eq
   conv_lhs => rw [h1']
   congr 1;ring
  rw [hrot,cross_mul_eq]
  have hns : normSq (Complex.exp ((θ_out : ℂ) * I)) = 1 := by
   rw [normSq_eq_norm_sq,norm_exp_ofReal_mul_I];norm_num
  rw [hns,one_mul]
  dsimp [cross]
  simp only [ofReal_re,ofReal_im,mul_im,exp_ofReal_mul_I_re,
   exp_ofReal_mul_I_im]
  ring
 have hcr_m : cross v_out (m - v) = 0 := by
  have := hcr_γ 0;simp at this;exact this
 have hcr_pL : 0 < cross v_out ((m + ε • nL) - v) := by
  have hrew : cross v_out ((m + ε • nL) - v) = cross v_out (m - v) + ε * (v_out.re ^ 2 + v_out.im ^ 2) := by
   dsimp [cross,nL];simp;ring
  rw [hrew,hcr_m,zero_add]
  have hsq_pos : 0 < v_out.re ^ 2 + v_out.im ^ 2 := by
   have := normSq_pos.mpr hvo_ne;rw [normSq_apply] at this;nlinarith
  exact mul_pos hε_pos hsq_pos
 have hcr_pR : cross v_out ((m - ε • nL) - v) < 0 := by
  have hrew : cross v_out ((m - ε • nL) - v) = cross v_out (m - v) - ε * (v_out.re ^ 2 + v_out.im ^ 2) := by
   dsimp [cross,nL];simp;ring
  rw [hrew,hcr_m,zero_sub]
  have hsq_pos : 0 < v_out.re ^ 2 + v_out.im ^ 2 := by
   have := normSq_pos.mpr hvo_ne;rw [normSq_apply] at this;nlinarith
  linarith [mul_pos hε_pos hsq_pos]
 have hcr_edge_i : ∀ z ∈ P.edge i,cross v_out (z - v) = 0 := by
  intro z hz
  rcases mem_seg.mp hz with ⟨t,_,rfl⟩
  have : ((1 - t) • P.v i + t • P.v next) - v = (t : ℂ) * v_out := by
   simp only [real_smul,ofReal_sub,ofReal_one,v,v_out];ring
  rw [this];dsimp [cross];simp;ring
 have hseg_L : ∀ z ∈ segment ℝ (m + ε • nL) (γ (θ_out + δ)),z ∉ P.bd := by
  intro z hz hbd
  rcases mem_seg.mp hz with ⟨t,⟨ht0,ht1⟩,rfl⟩
  rcases mem_iUnion.mp hbd with ⟨j,hj⟩
  by_cases hji : j = i
  · subst hji
    have hc0 := hcr_edge_i _ hj
    have hlin : cross v_out (((1 - t) • (m + ε • nL) + t • γ (θ_out + δ)) - v) =
      (1 - t) * cross v_out ((m + ε • nL) - v) + t * cross v_out (γ (θ_out + δ) - v) := by
     dsimp [cross];simp only [add_re,add_im,mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    have hcγ : 0 < cross v_out (γ (θ_out + δ) - v) := by rw [hcr_γ];positivity
    rw [hlin] at hc0
    by_cases ht0' : t = 0
    · rw [ht0'] at hc0;linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      nlinarith
  · have hdz : dist ((1 - t) • (m + ε • nL) + t • γ (θ_out + δ)) m < ρ := by
     rw [dist_eq_norm,show ((1 - t) • (m + ε • nL) + t • γ (θ_out + δ)) - m =
       (1 - t) • ((m + ε • nL) - m) + t • (γ (θ_out + δ) - m) by
        simp only [real_smul,ofReal_sub,ofReal_one];ring]
     calc ‖(1 - t) • ((m + ε • nL) - m) + t • (γ (θ_out + δ) - m)‖
       ≤ ‖(1 - t) • ((m + ε • nL) - m)‖ + ‖t • (γ (θ_out + δ) - m)‖ := norm_add_le _ _
      _ = (1 - t) * dist (m + ε • nL) m + t * dist (γ (θ_out + δ)) m := by
        rw [norm_smul,norm_smul,norm_of_nonneg (by linarith),norm_of_nonneg ht0,
         dist_eq_norm,dist_eq_norm]
      _ < (1 - t) * ρ + t * ρ := by
        by_cases ht0' : t = 0
        · rw [ht0'];linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          nlinarith
      _ = ρ := by ring
    exact hball_m hdz j hji hj
 have hseg_R : ∀ z ∈ segment ℝ (m - ε • nL) (γ (θ_out - δ)),z ∉ P.bd := by
  intro z hz hbd
  rcases mem_seg.mp hz with ⟨t,⟨ht0,ht1⟩,rfl⟩
  rcases mem_iUnion.mp hbd with ⟨j,hj⟩
  by_cases hji : j = i
  · subst hji
    have hc0 := hcr_edge_i _ hj
    have hlin : cross v_out (((1 - t) • (m - ε • nL) + t • γ (θ_out - δ)) - v) =
      (1 - t) * cross v_out ((m - ε • nL) - v) + t * cross v_out (γ (θ_out - δ) - v) := by
     dsimp [cross];simp only [sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    have hcγ : cross v_out (γ (θ_out - δ) - v) < 0 := by
     rw [show θ_out - δ = θ_out + (-δ) by ring,hcr_γ,Real.sin_neg]
     nlinarith [mul_pos hno_pos hr]
    rw [hlin] at hc0
    by_cases ht0' : t = 0
    · rw [ht0'] at hc0;linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      nlinarith
  · have hdz : dist ((1 - t) • (m - ε • nL) + t • γ (θ_out - δ)) m < ρ := by
     rw [dist_eq_norm,show ((1 - t) • (m - ε • nL) + t • γ (θ_out - δ)) - m =
       (1 - t) • ((m - ε • nL) - m) + t • (γ (θ_out - δ) - m) by
        simp only [real_smul,ofReal_sub,ofReal_one];ring]
     calc ‖(1 - t) • ((m - ε • nL) - m) + t • (γ (θ_out - δ) - m)‖
       ≤ ‖(1 - t) • ((m - ε • nL) - m)‖ + ‖t • (γ (θ_out - δ) - m)‖ := norm_add_le _ _
      _ = (1 - t) * dist (m - ε • nL) m + t * dist (γ (θ_out - δ)) m := by
        rw [norm_smul,norm_smul,norm_of_nonneg (by linarith),norm_of_nonneg ht0,
         dist_eq_norm,dist_eq_norm]
      _ < (1 - t) * ρ + t * ρ := by
        by_cases ht0' : t = 0
        · rw [ht0'];linarith
        · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
          nlinarith
      _ = ρ := by ring
    exact hball_m hdz j hji hj
 have hjump_eq := (hjump ε hε_pos hε_lt).2.2
 have hval_p := sRt_seg P hseg_L
 have hval_m := sRt_seg P hseg_R
 have hper : γ (θ_out - δ) = γ (θ_out + 2 * π - δ) := by
  dsimp [γ];congr 2
  have hrew : (((θ_out + 2 * π - δ : ℝ) : ℂ) * I) =
    (((θ_out - δ : ℝ) : ℂ) * I) + (2 * π : ℂ) * I := by push_cast;ring
  rw [hrew,Complex.exp_add]
  have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
   simpa [mul_assoc] using exp_two_pi_mul_I
  rw [this,mul_one]
 have hδ_le1 : δ ≤ (θ_in - θ_out) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
 have hδ_le2 : δ ≤ (θ_out + 2 * π - θ_in) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
 have hθp_mem : θ_out + δ ∈ Ioo θ_out θ_in :=
  ⟨by linarith only [hδ_pos],by linarith only [hδ_le1,hθ1]⟩
 have hθm_mem : θ_out + 2 * π - δ ∈ Ioo θ_in (θ_out + 2 * π) :=
  ⟨by linarith only [hδ_le2,hθ2],by linarith only [hδ_pos]⟩
 have hdiff : sRt P (γ (θ_out + δ)) - sRt P (γ (θ_out + 2 * π - δ)) = 1 := by
  rw [← hper,hval_p,hval_m];exact hjump_eq
 have hccw_p := hccw _ (hγ_not_bd _ (Or.inl hθp_mem))
 have hccw_m := hccw _ (hγ_not_bd _ (Or.inr hθm_mem))
 have hp1 : sRt P (γ (θ_out + δ)) = 1 := by omega
 have hm0 : sRt P (γ (θ_out + 2 * π - δ)) = 0 := by omega
 constructor
 · intro θ hθ
   refine ⟨hγ_not_bd θ (Or.inl hθ),?_⟩
   rcases le_total (θ_out + δ) θ with hle | hle
   · rw [sRt_path P hle hγ_cont fun t ht =>
      hγ_not_bd t (Or.inl ⟨lt_of_lt_of_le hθp_mem.1 ht.1,lt_of_le_of_lt ht.2 hθ.2⟩),hp1]
   · rw [← sRt_path P hle hγ_cont fun t ht =>
      hγ_not_bd t (Or.inl ⟨lt_of_lt_of_le hθ.1 ht.1,lt_of_le_of_lt ht.2 hθp_mem.2⟩),hp1]
 · intro θ hθ
   refine ⟨hγ_not_bd θ (Or.inr hθ),?_⟩
   rcases le_total (θ_out + 2 * π - δ) θ with hle | hle
   · rw [sRt_path P hle hγ_cont fun t ht =>
      hγ_not_bd t (Or.inr ⟨lt_of_lt_of_le hθm_mem.1 ht.1,lt_of_le_of_lt ht.2 hθ.2⟩),hm0]
   · rw [← sRt_path P hle hγ_cont fun t ht =>
      hγ_not_bd t (Or.inr ⟨lt_of_lt_of_le hθ.1 ht.1,lt_of_le_of_lt ht.2 hθm_mem.2⟩),hm0]
private lemma mem_seg_oe {a b x : ℂ} :
  x ∈ segment ℝ a b ↔ x ∈ openSegment ℝ a b ∨ x = a ∨ x = b := by
 constructor
 · intro hx
   rcases mem_seg.mp hx with ⟨t,⟨ht0,ht1⟩,rfl⟩
   by_cases h0 : t = 0
   · right;left;simp [h0]
   · by_cases h1 : t = 1
     · right;right;simp [h1]
     · left;exact mem_oseg.mpr
        ⟨t,⟨lt_of_le_of_ne ht0 (Ne.symm h0),lt_of_le_of_ne ht1 h1⟩,rfl⟩
 · rintro (h | rfl | rfl)
   · exact openSegment_subset_segment ℝ _ _ h
   · exact left_mem_segment ℝ _ _
   · exact right_mem_segment ℝ _ _
private lemma turnAngle_split_at_vertex {n : ℕ} (P : SPoly n) (i : Fin n)
  (hccw : ∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1)
  {v_diag : ℂ} (hd_ne : v_diag ≠ 0)
  (hd_not_out : ∀ c : ℝ,0 < c → v_diag ≠ (c : ℂ) * (P.v (finRotate n i) - P.v i))
  (hd_not_in : ∀ c : ℝ,0 < c → v_diag ≠ (c : ℂ) * (P.v ((finRotate n).symm i) - P.v i))
  (hd_int : ∃ r₁ : ℝ,0 < r₁ ∧ ∀ r : ℝ,0 < r → r < r₁ →
   sRt P (P.v i + (r : ℂ) * (v_diag / (‖v_diag‖ : ℂ))) = 1) :
  let v_out := P.v (finRotate n i) - P.v i
  let v_in := P.v ((finRotate n).symm i) - P.v i
  arg (v_out / (-v_diag)) + arg (v_diag / (-v_in)) -
   arg (v_out / (-v_in)) = π := by
 dsimp only
 have hn3 : 3 ≤ n := P.hn
 set v := P.v i
 set v_out := P.v (finRotate n i) - v
 set v_in := P.v ((finRotate n).symm i) - v
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 set θ_d := if θ_out < arg v_diag then arg v_diag else arg v_diag + 2 * π
 have hprev_ne : (finRotate n).symm i ≠ i := by
  intro h;have := congrArg (finRotate n) h;rw [Equiv.apply_symm_apply] at this
  exact rot_ne_self (by omega) i this.symm
 have hvo_ne : v_out ≠ 0 := sub_ne_zero.mpr fun h => rot_ne_self (by omega) i (P.inj h)
 have hvi_ne : v_in ≠ 0 := sub_ne_zero.mpr fun h => hprev_ne (P.inj h)
 have hnot_out_in : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc h =>
  not_neg_consec P i c hc (by linear_combination h)
 have hnot_out_d : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_diag := by
  intro c hc h
  apply hd_not_out (1 / c) (by positivity)
  have hcC : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [h];push_cast;field_simp [hcC]
 have hnot_d_in : ∀ c : ℝ,0 < c → v_diag ≠ (c : ℂ) * v_in := hd_not_in
 have h1 := lift_sub hvo_ne hvi_ne hnot_out_in
 have h2 := lift_sub hvo_ne hd_ne hnot_out_d
 have h3 := lift_sub hd_ne hvi_ne hnot_d_in
 rcases sRt_near_v P i hccw with ⟨r₀,hr₀,hnear⟩
 rcases hd_int with ⟨r₁,hr₁,hint⟩
 let r := min (r₀ / 2) (r₁ / 2)
 have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
 have hr_lt0 : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have hr_lt1 : r < r₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
 have hdir_eq : Complex.exp ((θ_d : ℂ) * I) = v_diag / (‖v_diag‖ : ℂ) := by
  have hnd : (‖v_diag‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne)
  have hexp_d : Complex.exp ((θ_d : ℂ) * I) = Complex.exp ((arg v_diag : ℂ) * I) := by
   dsimp [θ_d];split_ifs with h
   · rfl
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one]
  rw [hexp_d,eq_div_iff hnd,mul_comm]
  exact norm_mul_exp_arg_mul_I v_diag
 have hθd_ne_in : θ_d ≠ θ_in := by
  intro heq
  have hexp_in : Complex.exp ((θ_in : ℂ) * I) = v_in / (‖v_in‖ : ℂ) := by
   have hni : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvi_ne)
   have h' : Complex.exp ((θ_in : ℂ) * I) = Complex.exp ((arg v_in : ℂ) * I) := by
    dsimp [θ_in];split_ifs with h
    · rfl
    · push_cast;rw [add_mul,Complex.exp_add]
      have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
       simpa [mul_assoc] using exp_two_pi_mul_I
      rw [this,mul_one]
   rw [h',eq_div_iff hni,mul_comm];exact norm_mul_exp_arg_mul_I v_in
  have heq' : v_diag / (‖v_diag‖ : ℂ) = v_in / (‖v_in‖ : ℂ) := by
   rw [← hdir_eq,heq,hexp_in]
  apply hnot_d_in (‖v_diag‖ / ‖v_in‖) (div_pos (norm_pos_iff.mpr hd_ne) (norm_pos_iff.mpr hvi_ne))
  have hnd : (‖v_diag‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd_ne)
  have hni : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvi_ne)
  push_cast
  rw [div_eq_div_iff hnd hni] at heq'
  field_simp [hni];linear_combination heq'
 have hθd_lt_in : θ_d < θ_in := by
  by_contra hge;push Not at hge
  have hgt : θ_in < θ_d := lt_of_le_of_ne hge hθd_ne_in.symm
  have hmem : θ_d ∈ Ioo θ_in (θ_out + 2 * π) := ⟨hgt,h2.2.1⟩
  have h0 := ((hnear r hr_pos hr_lt0).2 θ_d hmem).2
  have h1' : sRt P (v + (r : ℂ) * (v_diag / (‖v_diag‖ : ℂ))) = 1 := hint r hr_pos hr_lt1
  rw [hdir_eq] at h0
  rw [h0] at h1'
  exact absurd h1' (by decide)
 have hθ_in_lift : (if arg v_diag < arg v_in then arg v_in
   else arg v_in + 2 * π) - arg v_diag = θ_in - θ_d := by
  dsimp only [θ_d,θ_in] at hθd_lt_in h1 h2 ⊢
  split_ifs at hθd_lt_in h1 h2 ⊢ <;> linarith [pi_pos,neg_pi_lt_arg v_out,
   arg_le_pi v_out,neg_pi_lt_arg v_in,arg_le_pi v_in,
   neg_pi_lt_arg v_diag,arg_le_pi v_diag]
 have h1eq : θ_in - θ_out = π - arg (v_out / (-v_in)) := h1.2.2
 have h2eq : θ_d - θ_out = π - arg (v_out / (-v_diag)) := h2.2.2
 have h3eq : θ_in - θ_d = π - arg (v_diag / (-v_in)) := by
  rw [← hθ_in_lift];exact h3.2.2
 linarith
private def SPoly.spL {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd) :
  SPoly (k + 1) where
 hn := by omega
 v := fun i => P.v ⟨i.val,by omega⟩
 inj := fun i j h => Fin.ext (by have := congrArg Fin.val (P.inj h);simpa using this)
 simple := by
  intro i j hij x hx
  have hrot_lt : ∀ r : Fin (k + 1),r.val < k →
    (⟨(finRotate (k + 1) r).val,by omega⟩ : Fin n) = finRotate n ⟨r.val,by omega⟩ := by
   intro r hr;ext;simp only [val_rot];split_ifs <;> omega
  have hrot_last : ∀ r : Fin (k + 1),r.val = k →
    (⟨(finRotate (k + 1) r).val,by omega⟩ : Fin n) = 0 := by
   intro r hr;ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
  have hvs : ∀ (r : Fin (k + 1)),r.val < k →
    ∀ z ∈ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) ∩
     segment ℝ (P.v ⟨r.val,by omega⟩) (P.v (finRotate n ⟨r.val,by omega⟩)),
    z ∈ ({P.v ⟨k,by omega⟩,P.v 0} : Set ℂ) ∩
     {P.v ⟨r.val,by omega⟩,P.v (finRotate n ⟨r.val,by omega⟩)} := by
   intro r hr z ⟨hz_d,hz_r⟩
   have hnd : z ∉ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩) := fun ho =>
    hdiag z ho (mem_iUnion.mpr ⟨⟨r.val,by omega⟩,hz_r⟩)
   have hend : z = P.v 0 ∨ z = P.v ⟨k,by omega⟩ := by
    rcases mem_seg_oe.mp hz_d with ho | h0 | hk
    · exact absurd ho hnd
    · exact Or.inl h0
    · exact Or.inr hk
   refine ⟨by rcases hend with rfl | rfl <;> simp,?_⟩
   rcases hend with rfl | rfl
   · by_cases hr0 : r.val = 0
     · left;congr 1;ext;simp [hr0]
     · have hne0 : (0 : Fin n) ≠ ⟨r.val,by omega⟩ := fun h => hr0 (by simpa using (congrArg Fin.val h).symm)
       exact (P.simple 0 ⟨r.val,by omega⟩ hne0 ⟨left_mem_segment ℝ _ _,hz_r⟩).2
   · have hnek : (⟨k,by omega⟩ : Fin n) ≠ ⟨r.val,by omega⟩ := fun h => by
      have := congrArg Fin.val h;simp at this;omega
     exact (P.simple ⟨k,by omega⟩ ⟨r.val,by omega⟩ hnek ⟨left_mem_segment ℝ _ _,hz_r⟩).2
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [hrot_lt i hi,hrot_lt j hj] at hx ⊢
    have hij' : (⟨i.val,by omega⟩ : Fin n) ≠ ⟨j.val,by omega⟩ := fun h =>
     hij (Fin.ext (by have := congrArg Fin.val h;simpa using this))
    exact P.simple _ _ hij' hx
  · have hj_eq : j.val = k := by omega
    have hjv : (⟨j.val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := Fin.ext hj_eq
    rw [hrot_lt i hi,hrot_last j hj_eq,hjv] at hx ⊢
    rw [segment_symm ℝ (P.v ⟨k,by omega⟩)] at hx
    have hres := hvs i hi x ⟨hx.2,hx.1⟩
    exact ⟨hres.2,hres.1⟩
  · have hi_eq : i.val = k := by omega
    have hiv : (⟨i.val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := Fin.ext hi_eq
    rw [hrot_last i hi_eq,hiv,hrot_lt j hj] at hx ⊢
    rw [segment_symm ℝ (P.v ⟨k,by omega⟩)] at hx
    exact hvs j hj x hx
  · exfalso;apply hij;ext;omega
private def SPoly.spR {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd) :
  SPoly (n - k + 1) where
 hn := by omega
 v := fun i => if h : i.val < n - k then P.v ⟨k + i.val,by omega⟩ else P.v 0
 inj := by
  intro i j heq
  by_cases hi : i.val < n - k <;> by_cases hj : j.val < n - k
  · simp only [dif_pos hi,dif_pos hj] at heq
    have hval := congrArg Fin.val (P.inj heq);simp at hval;ext;omega
  · simp only [dif_pos hi,dif_neg hj] at heq
    have hval := congrArg Fin.val (P.inj heq);simp at hval;omega
  · simp only [dif_neg hi,dif_pos hj] at heq
    have hval := congrArg Fin.val (P.inj heq);simp at hval;omega
  · ext;omega
 simple := by
  intro i j hij x hx
  let fIdx : Fin (n - k + 1) → Fin n := fun r =>
   if h : r.val < n - k then ⟨k + r.val,by omega⟩ else 0
  have hv_eq : ∀ r : Fin (n - k + 1),
    (if h : r.val < n - k then P.v ⟨k + r.val,by omega⟩ else P.v 0) = P.v (fIdx r) := by
   intro r;dsimp [fIdx];split_ifs <;> rfl
  have hrot_lt : ∀ r : Fin (n - k + 1),r.val < n - k →
    fIdx (finRotate (n - k + 1) r) = finRotate n (fIdx r) := by
   intro r hr
   dsimp [fIdx]
   rw [dif_pos hr]
   have hvr : (finRotate (n - k + 1) r).val = r.val + 1 := by
    rw [val_rot];split_ifs <;> omega
   by_cases hr1 : r.val + 1 < n - k
   · rw [dif_pos (by omega)]
     ext;simp only [val_rot,hvr];split_ifs <;> omega
   · rw [dif_neg (by omega)]
     ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
  have hrot_last : ∀ r : Fin (n - k + 1),r.val = n - k →
    fIdx r = 0 ∧ fIdx (finRotate (n - k + 1) r) = ⟨k,by omega⟩ := by
   intro r hr
   dsimp [fIdx]
   have hvr : (finRotate (n - k + 1) r).val = 0 := by
    rw [val_rot];split_ifs <;> omega
   refine ⟨by rw [dif_neg (by omega)],?_⟩
   rw [dif_pos (by omega)];ext;dsimp;omega
  have hvs : ∀ (r : Fin (n - k + 1)),r.val < n - k →
    ∀ z ∈ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) ∩
     segment ℝ (P.v (fIdx r)) (P.v (finRotate n (fIdx r))),
    z ∈ ({P.v 0,P.v ⟨k,by omega⟩} : Set ℂ) ∩
     {P.v (fIdx r),P.v (finRotate n (fIdx r))} := by
   intro r hr z ⟨hz_d,hz_r⟩
   have hnd : z ∉ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩) := fun ho =>
    hdiag z ho (mem_iUnion.mpr ⟨fIdx r,hz_r⟩)
   have hend : z = P.v 0 ∨ z = P.v ⟨k,by omega⟩ := by
    rcases mem_seg_oe.mp hz_d with ho | h0 | hk
    · exact absurd ho hnd
    · exact Or.inl h0
    · exact Or.inr hk
   refine ⟨by rcases hend with rfl | rfl <;> simp,?_⟩
   rcases hend with rfl | rfl
   · have hne0 : (0 : Fin n) ≠ fIdx r := by
      intro h
      have hval : (0 : Fin n).val = (fIdx r).val := congrArg Fin.val h
      have h0v : (0 : Fin n).val = 0 := rfl
      have hrv : (fIdx r).val = k + r.val := by dsimp [fIdx];rw [dif_pos hr]
      omega
     exact (P.simple 0 (fIdx r) hne0 ⟨left_mem_segment ℝ _ _,hz_r⟩).2
   · by_cases hr0 : r.val = 0
     · left;congr 1;dsimp [fIdx];rw [dif_pos hr];ext;dsimp;omega
     · have hnek : (⟨k,by omega⟩ : Fin n) ≠ fIdx r := by
        intro h
        have hval : (⟨k,by omega⟩ : Fin n).val = (fIdx r).val := congrArg Fin.val h
        have hrv : (fIdx r).val = k + r.val := by dsimp [fIdx];rw [dif_pos hr]
        dsimp only at hval;omega
       exact (P.simple ⟨k,by omega⟩ (fIdx r) hnek ⟨left_mem_segment ℝ _ _,hz_r⟩).2
  simp only [hv_eq] at hx ⊢
  by_cases hi : i.val < n - k <;> by_cases hj : j.val < n - k
  · rw [hrot_lt i hi,hrot_lt j hj] at hx ⊢
    have hij' : fIdx i ≠ fIdx j := by
     intro h;have := congrArg Fin.val h;dsimp [fIdx] at this
     rw [dif_pos hi,dif_pos hj] at this;simp at this;apply hij;ext;omega
    exact P.simple _ _ hij' hx
  · have hj_eq : j.val = n - k := by omega
    rcases hrot_last j hj_eq with ⟨hj1,hj2⟩
    rw [hrot_lt i hi,hj1,hj2] at hx ⊢
    have hres := hvs i hi x ⟨hx.2,hx.1⟩
    exact ⟨hres.2,hres.1⟩
  · have hi_eq : i.val = n - k := by omega
    rcases hrot_last i hi_eq with ⟨hi1,hi2⟩
    rw [hi1,hi2,hrot_lt j hj] at hx ⊢
    exact hvs j hj x hx
  · exfalso;apply hij;ext;omega
private lemma signedRight_split {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd) (p : ℂ) :
  sRt (P.spL k hk2 hkn hdiag) p +
   sRt (P.spR k hk2 hkn hdiag) p = sRt P p := by
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 dsimp only [sRt]
 rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
 have hlast1 : eSR (P₁.v (Fin.last k)) (P₁.v (finRotate (k + 1) (Fin.last k))) p =
   eSR (P.v ⟨k,by omega⟩) (P.v 0) p := by
  dsimp [P₁,SPoly.spL]
  rw [finRotate_last];rfl
 have hlast2 : eSR (P₂.v (Fin.last (n - k)))
   (P₂.v (finRotate (n - k + 1) (Fin.last (n - k)))) p =
   eSR (P.v 0) (P.v ⟨k,by omega⟩) p := by
  dsimp only [P₂,SPoly.spR]
  rw [finRotate_last]
  have h1 : ¬ (Fin.last (n - k)).val < n - k := by simp
  have h2 : (0 : Fin (n - k + 1)).val < n - k := by simp;omega
  rw [dif_neg h1,dif_pos h2]
  congr 2
 have hcancel : eSR (P.v ⟨k,by omega⟩) (P.v 0) p +
   eSR (P.v 0) (P.v ⟨k,by omega⟩) p = 0 := by
  rw [edgeSignedRight_swap (P.v 0) (P.v ⟨k,by omega⟩) p];ring
 have hbody1 : ∑ i : Fin k,eSR (P₁.v i.castSucc) (P₁.v (finRotate (k + 1) i.castSucc)) p =
   ∑ i : Fin k,eSR (P.v ⟨i.val,by omega⟩) (P.v (finRotate n ⟨i.val,by omega⟩)) p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [P₁,SPoly.spL]
  congr 2;ext;simp only [val_rot,Fin.val_castSucc];split_ifs <;> omega
 have hbody2 : ∑ i : Fin (n - k),eSR (P₂.v i.castSucc) (P₂.v (finRotate (n - k + 1) i.castSucc)) p =
   ∑ i : Fin (n - k),eSR (P.v ⟨k + i.val,by omega⟩)
    (P.v (finRotate n ⟨k + i.val,by omega⟩)) p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [P₂,SPoly.spR]
  have hi : i.castSucc.val < n - k := by simp [i.isLt]
  rw [dif_pos hi]
  have hvr : (finRotate (n - k + 1) i.castSucc).val = i.val + 1 := by
   rw [val_rot];simp only [Fin.val_castSucc];split_ifs <;> omega
  by_cases hi1 : i.val + 1 < n - k
  · rw [dif_pos (by omega)]
    congr 2;ext;simp only [val_rot,hvr];split_ifs <;> omega
  · rw [dif_neg (by omega)]
    congr 2;ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
 rw [hlast1,hlast2,hbody1,hbody2]
 have hsum_n : ∑ i : Fin n,eSR (P.v i) (P.v (finRotate n i)) p =
   (∑ i : Fin k,eSR (P.v ⟨i.val,by omega⟩) (P.v (finRotate n ⟨i.val,by omega⟩)) p) +
   (∑ i : Fin (n - k),eSR (P.v ⟨k + i.val,by omega⟩)
    (P.v (finRotate n ⟨k + i.val,by omega⟩)) p) := by
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e,Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : e (Fin.castAdd (n - k) i) = ⟨i.val,by omega⟩ := Fin.ext (by simp [e])
    rw [hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : e (Fin.natAdd k i) = ⟨k + i.val,by omega⟩ := Fin.ext (by simp [e])
    rw [hi]
 rw [hsum_n]
 linarith
private lemma sp_split_ccw {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd)
  (h1_turn : ∑ i : Fin (k + 1),(P.spL k hk2 hkn hdiag).tAng i = 2 * π)
  (h1_sr : ∀ p ∉ (P.spL k hk2 hkn hdiag).bd,
   sRt (P.spL k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spL k hk2 hkn hdiag) p = 1)
  (h2_turn : ∑ i : Fin (n - k + 1),(P.spR k hk2 hkn hdiag).tAng i = 2 * π)
  (h2_sr : ∀ p ∉ (P.spR k hk2 hkn hdiag).bd,
   sRt (P.spR k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spR k hk2 hkn hdiag) p = 1)
  (hdisj : ∀ p,p ∉ (P.spL k hk2 hkn hdiag).bd →
   p ∉ (P.spR k hk2 hkn hdiag).bd →
   ¬ (sRt (P.spL k hk2 hkn hdiag) p = 1 ∧
     sRt (P.spR k hk2 hkn hdiag) p = 1)) :
  (∑ i : Fin n,P.tAng i = 2 * π) ∧
  (∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1) := by
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 have hbd_sub : ∀ p,p ∉ P.bd → p ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) →
   p ∉ P₁.bd ∧ p ∉ P₂.bd := by
  intro p hp hpd
  constructor
  · intro h1
    rcases mem_iUnion.mp h1 with ⟨i,hi⟩
    by_cases hik : i.val < k
    · apply hp;refine mem_iUnion.mpr ⟨⟨i.val,by omega⟩,?_⟩
      dsimp [SPoly.edge,P₁,SPoly.spL] at hi ⊢
      convert hi using 2;congr 1;ext;simp only [val_rot];split_ifs <;> omega
    · have hik' : i.val = k := by omega
      apply hpd;dsimp only [SPoly.edge,P₁,SPoly.spL] at hi
      rw [segment_symm] at hi
      have he1 : (⟨(finRotate (k + 1) i).val,by omega⟩ : Fin n) = 0 := by
       ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
      have he2 : (⟨i.val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := Fin.ext hik'
      rwa [he1,he2] at hi
  · intro h2
    rcases mem_iUnion.mp h2 with ⟨i,hi⟩
    by_cases hin : i.val < n - k
    · apply hp;refine mem_iUnion.mpr ⟨⟨k + i.val,by omega⟩,?_⟩
      dsimp only [SPoly.edge,P₂,SPoly.spR] at hi ⊢
      rw [dif_pos hin] at hi
      have hvr : (finRotate (n - k + 1) i).val = i.val + 1 := by
       rw [val_rot];split_ifs <;> omega
      by_cases hi1 : i.val + 1 < n - k
      · rw [dif_pos (by omega)] at hi
        have he : (⟨k + (finRotate (n - k + 1) i).val,by omega⟩ : Fin n) =
          finRotate n ⟨k + i.val,by omega⟩ := by
         ext;simp only [val_rot,hvr];split_ifs <;> omega
        rwa [he] at hi
      · rw [dif_neg (by omega)] at hi
        have he : (0 : Fin n) = finRotate n ⟨k + i.val,by omega⟩ := by
         ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
        rwa [he] at hi
    · have hin' : i.val = n - k := by omega
      apply hpd;dsimp only [SPoly.edge,P₂,SPoly.spR] at hi
      rw [dif_neg hin] at hi
      have hvr : (finRotate (n - k + 1) i).val = 0 := by
       rw [val_rot];split_ifs <;> omega
      rw [dif_pos (by omega)] at hi
      have he : (⟨k + (finRotate (n - k + 1) i).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by
       ext;dsimp;omega
      rwa [he] at hi
 have hP_sr : ∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1 := by
  intro p hp
  by_cases hpd : p ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩)
  · rcases hbd_sub p hp hpd with ⟨h1,h2⟩
    have hs : sRt P₁ p + sRt P₂ p = sRt P p :=
     signedRight_split P k hk2 hkn hdiag p
    have hs1 := h1_sr p h1
    have hs2 := h2_sr p h2
    have hnd := hdisj p h1 h2
    omega
  · push Not at hpd
    rcases sRt_loc P hp with ⟨r,hr,hball⟩
    have hd_ne : P.v ⟨k,by omega⟩ - P.v 0 ≠ 0 :=
     sub_ne_zero.mpr fun h => by have := congrArg Fin.val (P.inj h);simp at this;omega
    let nL := I * (P.v ⟨k,by omega⟩ - P.v 0)
    have hnL_pos : 0 < ‖nL‖ := by
     dsimp [nL];rw [norm_mul,norm_I,one_mul];exact norm_pos_iff.mpr hd_ne
    let ε := r / (2 * ‖nL‖)
    have hε_pos : 0 < ε := div_pos hr (by linarith)
    let p' := p + ε • nL
    have hdist : dist p' p < r := by
     rw [dist_eq_norm,show p' - p = ε • nL by dsimp [p'];ring,norm_smul,
      norm_of_nonneg hε_pos.le]
     have : ε * ‖nL‖ = r / 2 := by dsimp [ε];field_simp [hnL_pos.ne']
     linarith
    have hcl_bd : IsClosed P.bd := by
     refine isClosed_iUnion_of_finite fun i => ?_
     have hseg : P.edge i = (fun t : ℝ => (1 - t) • P.v i + t • P.v (finRotate n i)) '' Icc 0 1 := by
      ext z;simp [SPoly.edge,mem_seg]
     rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
    rcases Metric.isOpen_iff.mp hcl_bd.isOpen_compl p hp with ⟨r2,hr2,hball2⟩
    let r' := min r r2
    have hr'_pos : 0 < r' := lt_min hr hr2
    let ε' := r' / (2 * ‖nL‖)
    have hε'_pos : 0 < ε' := div_pos hr'_pos (by linarith)
    let q := p + ε' • nL
    have hdist_q : dist q p < r' := by
     rw [dist_eq_norm,show q - p = ε' • nL by dsimp [q];ring,norm_smul,
      norm_of_nonneg hε'_pos.le]
     have : ε' * ‖nL‖ = r' / 2 := by dsimp [ε'];field_simp [hnL_pos.ne']
     linarith
    have hq_not_bd : q ∉ P.bd := hball2 (lt_of_lt_of_le hdist_q (min_le_right _ _))
    have hq_not_d : q ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) := by
     intro hmem
     have hcr_seg : ∀ z ∈ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩),
       cross (P.v ⟨k,by omega⟩ - P.v 0) (z - P.v 0) = 0 := by
      intro z hz;rcases mem_seg.mp hz with ⟨t,_,rfl⟩
      have : ((1 - t) • P.v 0 + t • P.v ⟨k,by omega⟩) - P.v 0 =
        (t : ℂ) * (P.v ⟨k,by omega⟩ - P.v 0) := by
       simp only [real_smul,ofReal_sub,ofReal_one];ring
      rw [this];dsimp [cross];simp;ring
     have h0 := hcr_seg p hpd
     have hq0 := hcr_seg q hmem
     have hrew : cross (P.v ⟨k,by omega⟩ - P.v 0) (q - P.v 0) =
       cross (P.v ⟨k,by omega⟩ - P.v 0) (p - P.v 0) +
       ε' * ((P.v ⟨k,by omega⟩ - P.v 0).re ^ 2 + (P.v ⟨k,by omega⟩ - P.v 0).im ^ 2) := by
      dsimp [cross,q,nL];simp;ring
     have hsq_pos : 0 < (P.v ⟨k,by omega⟩ - P.v 0).re ^ 2 + (P.v ⟨k,by omega⟩ - P.v 0).im ^ 2 := by
      have := normSq_pos.mpr hd_ne;rw [normSq_apply] at this;nlinarith
     nlinarith [mul_pos hε'_pos hsq_pos]
    rw [← hball q (lt_of_lt_of_le hdist_q (min_le_left _ _))]
    rcases hbd_sub q hq_not_bd hq_not_d with ⟨h1,h2⟩
    have hs : sRt P₁ q + sRt P₂ q = sRt P q :=
     signedRight_split P k hk2 hkn hdiag q
    have hs1 := h1_sr q h1
    have hs2 := h2_sr q h2
    have hnd := hdisj q h1 h2
    omega
 have hdiag_sr1 : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),sRt P q = 1 := by
  let m := ((1 / 2 : ℝ) • P.v 0 + (1 / 2 : ℝ) • P.v ⟨k,by omega⟩)
  have hm_open : m ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩) :=
   mem_oseg.mpr ⟨1 / 2,⟨by norm_num,by norm_num⟩,by dsimp [m];norm_num⟩
  have hm_open1 : m ∈ openSegment ℝ (P₁.v (Fin.last k)) (P₁.v (finRotate (k + 1) (Fin.last k))) := by
   dsimp [P₁,SPoly.spL];rw [finRotate_last]
   rw [openSegment_symm];exact hm_open
  rcases sRt_jump P₁ (Fin.last k) hm_open1 with ⟨ε₁,hε₁,hjump1⟩
  rcases sRt_loc P (hdiag m hm_open) with ⟨r_m,hr_m,hball_m⟩
  have hcl_bd2 : IsClosed P₂.bd := by
   refine isClosed_iUnion_of_finite fun i => ?_
   have hseg : P₂.edge i = (fun t : ℝ => (1 - t) • P₂.v i + t • P₂.v (finRotate (n - k + 1) i)) '' Icc 0 1 := by
    ext z;simp [SPoly.edge,mem_seg]
   rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
  let d1 := P₁.v (finRotate (k + 1) (Fin.last k)) - P₁.v (Fin.last k)
  let nL1 := I * d1
  have hd1_ne : d1 ≠ 0 := sub_ne_zero.mpr fun h => by
   have := P₁.inj h;rw [finRotate_last] at this
   have := congrArg Fin.val this;simp at this;omega
  have hnL1_pos : 0 < ‖nL1‖ := by
   dsimp [nL1];rw [norm_mul,norm_I,one_mul];exact norm_pos_iff.mpr hd1_ne
  have hm_not_P2_other : ∀ j : Fin (n - k + 1),j ≠ Fin.last (n - k) → m ∉ P₂.edge j := by
   intro j hj hmj
   apply hdiag m hm_open
   have hin : j.val < n - k := by
    have := j.isLt;by_contra hge;apply hj;ext;simp;omega
   refine mem_iUnion.mpr ⟨⟨k + j.val,by omega⟩,?_⟩
   dsimp [SPoly.edge,P₂,SPoly.spR] at hmj ⊢
   rw [dif_pos hin] at hmj
   have hvr : (finRotate (n - k + 1) j).val = j.val + 1 := by
    rw [val_rot];split_ifs <;> omega
   by_cases hj1 : j.val + 1 < n - k
   · rw [dif_pos (by omega)] at hmj
     convert hmj using 2;congr 1;ext;simp only [val_rot];split_ifs <;> omega
   · rw [dif_neg (by omega)] at hmj
     have he : (0 : Fin n) = finRotate n ⟨k + j.val,by omega⟩ := by
      ext;simp only [val_rot,Fin.val_zero];split_ifs <;> omega
     rwa [he] at hmj
  have hnear_m2 : ∀ᶠ p in 𝓝 m,∀ j : Fin (n - k + 1),j ≠ Fin.last (n - k) → p ∉ P₂.edge j := by
   refine eventually_all.mpr fun j => ?_
   by_cases hj : j = Fin.last (n - k)
   · exact Eventually.of_forall fun _ h => absurd hj h
   · have hcl : IsClosed (P₂.edge j) := by
      have hseg : P₂.edge j = (fun t : ℝ => (1 - t) • P₂.v j + t • P₂.v (finRotate (n - k + 1) j)) '' Icc 0 1 := by
       ext z;simp [SPoly.edge,mem_seg]
      rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
     exact Eventually.mono (hcl.isOpen_compl.mem_nhds (hm_not_P2_other j hj)) fun _ hp _ => hp
  rcases Metric.eventually_nhds_iff.mp hnear_m2 with ⟨r2,hr2,hball2⟩
  let ε := min (ε₁ / 2) ((min r_m r2) / (2 * ‖nL1‖))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (lt_min hr_m hr2) (by linarith))
  have hε_lt1 : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdist_m : dist (m + ε • nL1) m < min r_m r2 := by
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_of_nonneg hε_pos.le]
   have h1 : ε ≤ (min r_m r2) / (2 * ‖nL1‖) := min_le_right _ _
   have h2 := mul_le_mul_of_nonneg_right h1 hnL1_pos.le
   have h3 : (min r_m r2) / (2 * ‖nL1‖) * ‖nL1‖ = (min r_m r2) / 2 := by field_simp [hnL1_pos.ne']
   linarith [lt_min hr_m hr2]
  rcases hjump1 ε hε_pos hε_lt1 with ⟨hnot1L,hnot1R,hdiff1⟩
  have hnot1L' : m + ε • nL1 ∉ P₁.bd := hnot1L
  have hsr1L : sRt P₁ (m + ε • nL1) = 1 := by
   have hL : sRt P₁ (m + ε • nL1) = 0 ∨ sRt P₁ (m + ε • nL1) = 1 := h1_sr _ hnot1L'
   have hR : sRt P₁ (m - ε • nL1) = 0 ∨ sRt P₁ (m - ε • nL1) = 1 := h1_sr _ hnot1R
   have hd : sRt P₁ (m + ε • nL1) - sRt P₁ (m - ε • nL1) = 1 := hdiff1
   omega
  have hnot2L : m + ε • nL1 ∉ P₂.bd := by
   intro hmem
   rcases mem_iUnion.mp hmem with ⟨j,hj⟩
   by_cases hjl : j = Fin.last (n - k)
   · subst hjl
     apply hnot1L'
     refine mem_iUnion.mpr ⟨Fin.last k,?_⟩
     dsimp only [SPoly.edge,P₁,P₂,SPoly.spL,SPoly.spR] at hj ⊢
     rw [finRotate_last] at hj ⊢
     have h1 : ¬ (Fin.last (n - k)).val < n - k := by simp
     have h2 : (0 : Fin (n - k + 1)).val < n - k := by simp;omega
     rw [dif_neg h1,dif_pos h2] at hj
     rw [segment_symm]
     have he : (⟨k + (0 : Fin (n - k + 1)).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by
      ext;simp only [Fin.val_zero,add_zero]
     have he1 : (⟨(Fin.last k).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
     have he2 : (⟨(0 : Fin (k + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
     rw [he1,he2];rwa [he] at hj
   · exact hball2 (lt_of_lt_of_le hdist_m (min_le_right _ _)) j hjl hj
  have hsr2L : sRt P₂ (m + ε • nL1) = 0 := by
   have h2 := h2_sr _ hnot2L
   have hnd := hdisj _ hnot1L' hnot2L
   omega
  have hm_sr1 : sRt P m = 1 := by
   rw [← hball_m (m + ε • nL1) (lt_of_lt_of_le hdist_m (min_le_left _ _)),
    ← signedRight_split P k hk2 hkn hdiag,hsr1L,hsr2L]
   norm_num
  intro q hq
  have hseg_disj : ∀ z ∈ segment ℝ m q,z ∉ P.bd := by
   intro z hz
   apply hdiag z
   rcases mem_oseg.mp hm_open with ⟨t1,⟨ht10,ht11⟩,hm_eq⟩
   rcases mem_oseg.mp hq with ⟨t2,⟨ht20,ht21⟩,hq_eq⟩
   rcases mem_seg.mp hz with ⟨s,⟨hs0,hs1⟩,rfl⟩
   rw [mem_oseg]
   have hlo : 0 < (1 - s) * t1 + s * t2 := by
    by_cases hs0' : s = 0
    · rw [hs0'];linarith
    · have : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0');nlinarith
   have hhi : (1 - s) * t1 + s * t2 < 1 := by
    by_cases hs1' : s = 1
    · rw [hs1'];linarith
    · have : s < 1 := lt_of_le_of_ne hs1 hs1';nlinarith
   refine ⟨(1 - s) * t1 + s * t2,⟨hlo,hhi⟩,?_⟩
   rw [← hm_eq,← hq_eq]
   simp only [real_smul,ofReal_add,ofReal_sub,ofReal_mul,
    ofReal_one];ring
  rw [sRt_seg P hseg_disj,hm_sr1]
 refine ⟨?_,hP_sr⟩
 have h0_split : P₁.tAng 0 + P₂.tAng (Fin.last (n - k)) - P.tAng 0 = π := by
  have hd_ne : P.v ⟨k,by omega⟩ - P.v 0 ≠ 0 :=
   sub_ne_zero.mpr fun h => by have := congrArg Fin.val (P.inj h);simp at this;omega
  have hnd_pos : 0 < ‖P.v ⟨k,by omega⟩ - P.v 0‖ := norm_pos_iff.mpr hd_ne
  have hnot_out : ∀ c : ℝ,0 < c → P.v ⟨k,by omega⟩ - P.v 0 ≠ (c : ℂ) * (P.v (finRotate n 0) - P.v 0) := by
   intro c hc heq
   have hmem : ∃ t : ℝ,0 < t ∧ t < 1 ∧ (1 - t) • P.v 0 + t • P.v ⟨k,by omega⟩ ∈ P.edge 0 := by
    let t := min (1 / 2) (1 / (2 * c))
    refine ⟨t,lt_min (by norm_num) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
    dsimp [SPoly.edge];rw [mem_seg]
    refine ⟨t * c,⟨by nlinarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < 1 / (2 * c) by positivity)],?_⟩,?_⟩
    · have h1 : t ≤ 1 / (2 * c) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : 1 / (2 * c) * c = 1 / 2 := by field_simp [hc.ne']
      linarith
    · simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul]
      linear_combination -(t : ℂ) * heq
   rcases hmem with ⟨t,ht0,ht1,hmem⟩
   exact hdiag _ (mem_oseg.mpr ⟨t,⟨ht0,ht1⟩,rfl⟩) (mem_iUnion.mpr ⟨0,hmem⟩)
  have hnot_in : ∀ c : ℝ,0 < c → P.v ⟨k,by omega⟩ - P.v 0 ≠ (c : ℂ) * (P.v ((finRotate n).symm 0) - P.v 0) := by
   intro c hc heq
   have hmem : ∃ t : ℝ,0 < t ∧ t < 1 ∧ (1 - t) • P.v 0 + t • P.v ⟨k,by omega⟩ ∈ P.edge ((finRotate n).symm 0) := by
    let t := min (1 / 2) (1 / (2 * c))
    refine ⟨t,lt_min (by norm_num) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
    dsimp [SPoly.edge];rw [Equiv.apply_symm_apply,mem_seg]
    refine ⟨1 - t * c,⟨?_,by nlinarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < 1 / (2 * c) by positivity)]⟩,?_⟩
    · have h1 : t ≤ 1 / (2 * c) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : 1 / (2 * c) * c = 1 / 2 := by field_simp [hc.ne']
      linarith
    · simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul]
      linear_combination -(t : ℂ) * heq
   rcases hmem with ⟨t,ht0,ht1,hmem⟩
   exact hdiag _ (mem_oseg.mpr ⟨t,⟨ht0,ht1⟩,rfl⟩)
    (mem_iUnion.mpr ⟨(finRotate n).symm 0,hmem⟩)
  have hint : ∃ r₁ : ℝ,0 < r₁ ∧ ∀ r : ℝ,0 < r → r < r₁ →
    sRt P (P.v 0 + (r : ℂ) * ((P.v ⟨k,by omega⟩ - P.v 0) / (‖P.v ⟨k,by omega⟩ - P.v 0‖ : ℂ))) = 1 := by
   refine ⟨‖P.v ⟨k,by omega⟩ - P.v 0‖,hnd_pos,fun r hr hrl => hdiag_sr1 _ ?_⟩
   rw [mem_oseg]
   refine ⟨r / ‖P.v ⟨k,by omega⟩ - P.v 0‖,⟨div_pos hr hnd_pos,(div_lt_one hnd_pos).mpr hrl⟩,?_⟩
   simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div];ring
  have hsp := turnAngle_split_at_vertex P 0 hP_sr hd_ne hnot_out hnot_in hint
  dsimp only [SPoly.tAng,P₁,P₂,SPoly.spL,SPoly.spR] at hsp ⊢
  have h1a : (finRotate (k + 1) 0).val = 1 := by rw [val_rot];simp;omega
  have h1b : ((finRotate (k + 1)).symm 0).val = k := by
   have hlast : finRotate (k + 1) (Fin.last k) = 0 := finRotate_last
   have : (finRotate (k + 1)).symm 0 = Fin.last k := by rw [← hlast,Equiv.symm_apply_apply]
   rw [this];simp
  have h2a : finRotate (n - k + 1) (Fin.last (n - k)) = 0 := finRotate_last
  have h2b : ((finRotate (n - k + 1)).symm (Fin.last (n - k))).val = n - k - 1 := by
   have hlast : finRotate (n - k + 1) ⟨n - k - 1,by omega⟩ = Fin.last (n - k) := by
    ext;rw [val_rot];simp only [Fin.val_last];split_ifs <;> omega
   have : (finRotate (n - k + 1)).symm (Fin.last (n - k)) = ⟨n - k - 1,by omega⟩ := by
    rw [← hlast,Equiv.symm_apply_apply]
   rw [this]
  have h0a : finRotate n 0 = ⟨1,by omega⟩ := rot_zero (by omega)
  have h0b : (finRotate n).symm 0 = ⟨n - 1,by omega⟩ := by
   have hlast : finRotate n ⟨n - 1,by omega⟩ = 0 := by
    ext;rw [val_rot];simp only [Fin.val_zero];split_ifs <;> omega
   rw [← hlast,Equiv.symm_apply_apply]
  have hlast_neg : ¬ (Fin.last (n - k)).val < n - k := by simp
  have h0nk_val : (0 : Fin (n - k + 1)).val = 0 := rfl
  have h2b_lt : ((finRotate (n - k + 1)).symm (Fin.last (n - k))).val < n - k := by rw [h2b];omega
  rw [dif_neg hlast_neg,h2a,dif_pos (show (0 : Fin (n - k + 1)).val < n - k by omega),
   dif_pos h2b_lt]
  have heq1 : (P.v ⟨(finRotate (k + 1) 0).val,by omega⟩ - P.v ⟨(0 : Fin (k + 1)).val,by omega⟩) /
    (P.v ⟨(0 : Fin (k + 1)).val,by omega⟩ - P.v ⟨((finRotate (k + 1)).symm 0).val,by omega⟩) =
    (P.v (finRotate n 0) - P.v 0) / (-(P.v ⟨k,by omega⟩ - P.v 0)) := by
   have h0eq : (⟨(0 : Fin (k + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
   have h1eq : (⟨(finRotate (k + 1) 0).val,by omega⟩ : Fin n) = finRotate n 0 := by
    ext;rw [h1a,h0a]
   have h2eq : (⟨((finRotate (k + 1)).symm 0).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := Fin.ext h1b
   rw [h0eq,h1eq,h2eq];ring
  have heq2 : (P.v ⟨k + (0 : Fin (n - k + 1)).val,by omega⟩ - P.v 0) /
    (P.v 0 - P.v ⟨k + ((finRotate (n - k + 1)).symm (Fin.last (n - k))).val,by omega⟩) =
    (P.v ⟨k,by omega⟩ - P.v 0) / (-(P.v ((finRotate n).symm 0) - P.v 0)) := by
   have hk0 : (⟨k + (0 : Fin (n - k + 1)).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
   have hprev : (⟨k + ((finRotate (n - k + 1)).symm (Fin.last (n - k))).val,by omega⟩ : Fin n) =
     (finRotate n).symm 0 := by
    ext;dsimp only;rw [h0b,h2b];dsimp only;omega
   rw [hk0,hprev];ring
  have heq3 : (P.v (finRotate n 0) - P.v 0) / (P.v 0 - P.v ((finRotate n).symm 0)) =
    (P.v (finRotate n 0) - P.v 0) / (-(P.v ((finRotate n).symm 0) - P.v 0)) := by
   congr 1;ring
  rw [heq1,heq2,heq3]
  exact hsp
 have hk_split : P₁.tAng (Fin.last k) + P₂.tAng 0 - P.tAng ⟨k,by omega⟩ = π := by
  have hd_ne : P.v 0 - P.v ⟨k,by omega⟩ ≠ 0 :=
   sub_ne_zero.mpr fun h => by have := congrArg Fin.val (P.inj h);simp at this;omega
  have hnd_pos : 0 < ‖P.v 0 - P.v ⟨k,by omega⟩‖ := norm_pos_iff.mpr hd_ne
  have hnot_out : ∀ c : ℝ,0 < c → P.v 0 - P.v ⟨k,by omega⟩ ≠
    (c : ℂ) * (P.v (finRotate n ⟨k,by omega⟩) - P.v ⟨k,by omega⟩) := by
   intro c hc heq
   have hmem : ∃ t : ℝ,0 < t ∧ t < 1 ∧ (1 - t) • P.v ⟨k,by omega⟩ + t • P.v 0 ∈ P.edge ⟨k,by omega⟩ := by
    let t := min (1 / 2) (1 / (2 * c))
    refine ⟨t,lt_min (by norm_num) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
    dsimp [SPoly.edge];rw [mem_seg]
    refine ⟨t * c,⟨by nlinarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < 1 / (2 * c) by positivity)],?_⟩,?_⟩
    · have h1 : t ≤ 1 / (2 * c) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : 1 / (2 * c) * c = 1 / 2 := by field_simp [hc.ne']
      linarith
    · simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul]
      linear_combination -(t : ℂ) * heq
   rcases hmem with ⟨t,ht0,ht1,hmem⟩
   exact hdiag _ (by rw [openSegment_symm];exact mem_oseg.mpr ⟨t,⟨ht0,ht1⟩,rfl⟩)
    (mem_iUnion.mpr ⟨⟨k,by omega⟩,hmem⟩)
  have hnot_in : ∀ c : ℝ,0 < c → P.v 0 - P.v ⟨k,by omega⟩ ≠
    (c : ℂ) * (P.v ((finRotate n).symm ⟨k,by omega⟩) - P.v ⟨k,by omega⟩) := by
   intro c hc heq
   have hmem : ∃ t : ℝ,0 < t ∧ t < 1 ∧
     (1 - t) • P.v ⟨k,by omega⟩ + t • P.v 0 ∈ P.edge ((finRotate n).symm ⟨k,by omega⟩) := by
    let t := min (1 / 2) (1 / (2 * c))
    refine ⟨t,lt_min (by norm_num) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
    dsimp [SPoly.edge];rw [Equiv.apply_symm_apply,mem_seg]
    refine ⟨1 - t * c,⟨?_,by nlinarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < 1 / (2 * c) by positivity)]⟩,?_⟩
    · have h1 : t ≤ 1 / (2 * c) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hc.le
      have h3 : 1 / (2 * c) * c = 1 / 2 := by field_simp [hc.ne']
      linarith
    · simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul]
      linear_combination -(t : ℂ) * heq
   rcases hmem with ⟨t,ht0,ht1,hmem⟩
   exact hdiag _ (by rw [openSegment_symm];exact mem_oseg.mpr ⟨t,⟨ht0,ht1⟩,rfl⟩)
    (mem_iUnion.mpr ⟨(finRotate n).symm ⟨k,by omega⟩,hmem⟩)
  have hint : ∃ r₁ : ℝ,0 < r₁ ∧ ∀ r : ℝ,0 < r → r < r₁ →
    sRt P (P.v ⟨k,by omega⟩ + (r : ℂ) * ((P.v 0 - P.v ⟨k,by omega⟩) /
     (‖P.v 0 - P.v ⟨k,by omega⟩‖ : ℂ))) = 1 := by
   refine ⟨‖P.v 0 - P.v ⟨k,by omega⟩‖,hnd_pos,fun r hr hrl => hdiag_sr1 _ ?_⟩
   rw [openSegment_symm,mem_oseg]
   refine ⟨r / ‖P.v 0 - P.v ⟨k,by omega⟩‖,⟨div_pos hr hnd_pos,(div_lt_one hnd_pos).mpr hrl⟩,?_⟩
   simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div];ring
  have hsp := turnAngle_split_at_vertex P ⟨k,by omega⟩ hP_sr hd_ne hnot_out hnot_in hint
  dsimp only [SPoly.tAng,P₁,P₂,SPoly.spL,SPoly.spR] at hsp ⊢
  have h1a : finRotate (k + 1) (Fin.last k) = 0 := finRotate_last
  have h1b : ((finRotate (k + 1)).symm (Fin.last k)).val = k - 1 := by
   have hlast : finRotate (k + 1) ⟨k - 1,by omega⟩ = Fin.last k := by
    ext;rw [val_rot];simp only [Fin.val_last];split_ifs <;> omega
   rw [← hlast,Equiv.symm_apply_apply]
  have h2a : (finRotate (n - k + 1) 0).val = 1 := by rw [val_rot];simp;omega
  have h2b : (finRotate (n - k + 1)).symm 0 = Fin.last (n - k) := by
   have hlast : finRotate (n - k + 1) (Fin.last (n - k)) = 0 := finRotate_last
   rw [← hlast,Equiv.symm_apply_apply]
  have hka : finRotate n ⟨k,by omega⟩ = ⟨k + 1,by omega⟩ := by
   ext;rw [val_rot];dsimp;split_ifs <;> omega
  have hkb : (finRotate n).symm ⟨k,by omega⟩ = ⟨k - 1,by omega⟩ := by
   have hlast : finRotate n ⟨k - 1,by omega⟩ = ⟨k,by omega⟩ := by
    ext;rw [val_rot];dsimp;split_ifs <;> omega
   rw [← hlast,Equiv.symm_apply_apply]
  have h0nk_val : (0 : Fin (n - k + 1)).val = 0 := rfl
  rw [h1a,h2b,dif_pos (show (0 : Fin (n - k + 1)).val < n - k by omega),
   dif_pos (by omega),dif_neg (show ¬ (Fin.last (n - k)).val < n - k by simp)]
  have heq1 : (P.v ⟨(0 : Fin (k + 1)).val,by omega⟩ - P.v ⟨(Fin.last k).val,by omega⟩) /
    (P.v ⟨(Fin.last k).val,by omega⟩ - P.v ⟨((finRotate (k + 1)).symm (Fin.last k)).val,by omega⟩) =
    (P.v 0 - P.v ⟨k,by omega⟩) / (-(P.v ((finRotate n).symm ⟨k,by omega⟩) - P.v ⟨k,by omega⟩)) := by
   have h0' : (⟨(0 : Fin (k + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
   have h1' : (⟨(Fin.last k).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
   have h2' : (⟨((finRotate (k + 1)).symm (Fin.last k)).val,by omega⟩ : Fin n) =
     (finRotate n).symm ⟨k,by omega⟩ := by ext;rw [h1b,hkb]
   rw [h0',h1',h2'];ring
  have heq2 : (P.v ⟨k + (finRotate (n - k + 1) 0).val,by omega⟩ - P.v ⟨k + (0 : Fin (n - k + 1)).val,by omega⟩) /
    (P.v ⟨k + (0 : Fin (n - k + 1)).val,by omega⟩ - P.v 0) =
    (P.v (finRotate n ⟨k,by omega⟩) - P.v ⟨k,by omega⟩) / (-(P.v 0 - P.v ⟨k,by omega⟩)) := by
   have h1' : (⟨k + (finRotate (n - k + 1) 0).val,by omega⟩ : Fin n) = finRotate n ⟨k,by omega⟩ := by
    ext;dsimp only;rw [h2a,hka]
   have h2' : (⟨k + (0 : Fin (n - k + 1)).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
   rw [h1',h2'];ring
  have heq3 : (P.v (finRotate n ⟨k,by omega⟩) - P.v ⟨k,by omega⟩) /
    (P.v ⟨k,by omega⟩ - P.v ((finRotate n).symm ⟨k,by omega⟩)) =
    (P.v (finRotate n ⟨k,by omega⟩) - P.v ⟨k,by omega⟩) /
    (-(P.v ((finRotate n).symm ⟨k,by omega⟩) - P.v ⟨k,by omega⟩)) := by
   congr 1;ring
  rw [heq1,heq2,heq3]
  linarith [hsp]
 have hsum_P1 : ∑ i : Fin (k + 1),P₁.tAng i =
   P₁.tAng 0 + P₁.tAng (Fin.last k) +
   ∑ i : Fin (k - 1),P.tAng ⟨i.val + 1,by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  have hsplit : ∑ i : Fin k,P₁.tAng i.castSucc =
    P₁.tAng 0 + ∑ i : Fin (k - 1),P.tAng ⟨i.val + 1,by omega⟩ := by
   let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
   rw [← Equiv.sum_comp e,Fin.sum_univ_succ]
   refine congrArg₂ (· + ·) ?_ ?_
   · exact congrArg _ (Fin.ext (by simp [e]))
   · refine Finset.sum_congr rfl fun i _ => ?_
     dsimp only [SPoly.tAng,P₁,SPoly.spL]
     have hi_val : (e i.succ).castSucc.val = i.val + 1 := by simp [e]
     have hrot_eq : (finRotate (k + 1) (e i.succ).castSucc).val = (finRotate n ⟨i.val + 1,by omega⟩).val := by
      simp only [val_rot,hi_val];split_ifs <;> omega
     have hsym_eq : ((finRotate (k + 1)).symm (e i.succ).castSucc).val =
       ((finRotate n).symm ⟨i.val + 1,by omega⟩).val := by
      have h1 : finRotate (k + 1) ⟨i.val,by omega⟩ = (e i.succ).castSucc := by
       ext;simp only [val_rot,hi_val];split_ifs <;> omega
      have h2 : finRotate n ⟨i.val,by omega⟩ = ⟨i.val + 1,by omega⟩ := by
       ext;simp only [val_rot];split_ifs <;> omega
      rw [← h1,Equiv.symm_apply_apply,← h2,Equiv.symm_apply_apply]
     have ha1 : (⟨(finRotate (k + 1) (e i.succ).castSucc).val,by omega⟩ : Fin n) =
       finRotate n ⟨i.val + 1,by omega⟩ := Fin.ext hrot_eq
     have ha2 : (⟨(e i.succ).castSucc.val,by omega⟩ : Fin n) = ⟨i.val + 1,by omega⟩ := Fin.ext hi_val
     have ha3 : (⟨((finRotate (k + 1)).symm (e i.succ).castSucc).val,by omega⟩ : Fin n) =
       (finRotate n).symm ⟨i.val + 1,by omega⟩ := Fin.ext hsym_eq
     rw [ha1,ha2,ha3]
  linarith
 have hsum_P2 : ∑ i : Fin (n - k + 1),P₂.tAng i =
   P₂.tAng 0 + P₂.tAng (Fin.last (n - k)) +
   ∑ i : Fin (n - k - 1),P.tAng ⟨k + i.val + 1,by omega⟩ := by
  rw [Fin.sum_univ_castSucc]
  have hsplit : ∑ i : Fin (n - k),P₂.tAng i.castSucc =
    P₂.tAng 0 + ∑ i : Fin (n - k - 1),P.tAng ⟨k + i.val + 1,by omega⟩ := by
   let e : Fin ((n - k - 1) + 1) ≃ Fin (n - k) := finCongr (by omega)
   rw [← Equiv.sum_comp e,Fin.sum_univ_succ]
   refine congrArg₂ (· + ·) ?_ ?_
   · exact congrArg _ (Fin.ext (by simp [e]))
   · refine Finset.sum_congr rfl fun i _ => ?_
     dsimp only [SPoly.tAng,P₂,SPoly.spR]
     have hi_val : (e i.succ).castSucc.val = i.val + 1 := by simp [e]
     have hi_lt : (e i.succ).castSucc.val < n - k := by omega
     have hrot_val : (finRotate (n - k + 1) (e i.succ).castSucc).val = i.val + 2 := by
      rw [val_rot,hi_val];split_ifs <;> omega
     have hsym_eq : (finRotate (n - k + 1)).symm (e i.succ).castSucc = ⟨i.val,by omega⟩ := by
      have h1 : finRotate (n - k + 1) ⟨i.val,by omega⟩ = (e i.succ).castSucc := by
       ext;simp only [val_rot,hi_val];split_ifs <;> omega
      rw [← h1,Equiv.symm_apply_apply]
     have hsym_n : (finRotate n).symm ⟨k + i.val + 1,by omega⟩ = ⟨k + i.val,by omega⟩ := by
      have h1 : finRotate n ⟨k + i.val,by omega⟩ = ⟨k + i.val + 1,by omega⟩ := by
       ext;simp only [val_rot];split_ifs <;> omega
      rw [← h1,Equiv.symm_apply_apply]
     have ha2 : (⟨k + (e i.succ).castSucc.val,by omega⟩ : Fin n) = ⟨k + i.val + 1,by omega⟩ :=
      Fin.ext (by dsimp only;omega)
     have ha3 : (⟨k + (⟨i.val,by omega⟩ : Fin (n - k + 1)).val,by dsimp;omega⟩ : Fin n) = ⟨k + i.val,by omega⟩ :=
      Fin.ext rfl
     have hi_lt3 : (⟨i.val,by omega⟩ : Fin (n - k + 1)).val < n - k := by dsimp only;omega
     rw [hsym_eq,hsym_n]
     by_cases hlast : i.val + 2 < n - k
     · rw [dif_pos (by rw [hrot_val];exact hlast),dif_pos hi_lt,dif_pos hi_lt3,ha2,ha3]
       have hrot_n : finRotate n ⟨k + i.val + 1,by omega⟩ = ⟨k + i.val + 2,by omega⟩ := by
        ext;rw [val_rot];dsimp;split_ifs <;> omega
       have ha1 : (⟨k + (finRotate (n - k + 1) (e i.succ).castSucc).val,by omega⟩ : Fin n) =
         ⟨k + i.val + 2,by omega⟩ := Fin.ext (by dsimp only;omega)
       rw [hrot_n,ha1]
     · rw [dif_neg (by rw [hrot_val];exact hlast),dif_pos hi_lt,dif_pos hi_lt3,ha2,ha3]
       have hrot_n : finRotate n ⟨k + i.val + 1,by omega⟩ = 0 := by
        ext;rw [val_rot];simp only [Fin.val_zero];split_ifs <;> omega
       rw [hrot_n]
  linarith
 have hsum_P : ∑ i : Fin n,P.tAng i =
   P.tAng 0 + P.tAng ⟨k,by omega⟩ +
   (∑ i : Fin (k - 1),P.tAng ⟨i.val + 1,by omega⟩) +
   (∑ i : Fin (n - k - 1),P.tAng ⟨k + i.val + 1,by omega⟩) := by
  let e : Fin (k + (n - k)) ≃ Fin n := finCongr (by omega)
  rw [← Equiv.sum_comp e,Fin.sum_univ_add]
  have h1 : ∑ i : Fin k,P.tAng (e (Fin.castAdd (n - k) i)) =
    P.tAng 0 + ∑ i : Fin (k - 1),P.tAng ⟨i.val + 1,by omega⟩ := by
   let e1 : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
   rw [← Equiv.sum_comp e1,Fin.sum_univ_succ]
   refine congrArg₂ (· + ·) ?_ ?_
   · exact congrArg P.tAng (Fin.ext (by simp [e,e1]))
   · refine Finset.sum_congr rfl fun i _ =>
      congrArg P.tAng (Fin.ext (by simp [e,e1]))
  have h2 : ∑ i : Fin (n - k),P.tAng (e (Fin.natAdd k i)) =
    P.tAng ⟨k,by omega⟩ + ∑ i : Fin (n - k - 1),P.tAng ⟨k + i.val + 1,by omega⟩ := by
   let e2 : Fin ((n - k - 1) + 1) ≃ Fin (n - k) := finCongr (by omega)
   rw [← Equiv.sum_comp e2,Fin.sum_univ_succ]
   refine congrArg₂ (· + ·) ?_ ?_
   · exact congrArg P.tAng (Fin.ext (by simp [e,e2]))
   · refine Finset.sum_congr rfl fun i _ =>
      congrArg P.tAng (Fin.ext (by simp [e,e2];omega))
  rw [h1,h2];ring
 linarith
private lemma segment_exit_cone_hits_side {a b c q w : ℂ}
  (hD : 0 < cross (b - a) (c - a))
  (hqL : 0 < cross (b - a) (q - a)) (hqR : 0 < cross (q - a) (c - a))
  (hqF : cross (b - a) (q - a) + cross (q - a) (c - a) ≤ cross (b - a) (c - a))
  (hwF : cross (b - a) (w - a) + cross (w - a) (c - a) < cross (b - a) (c - a))
  (hw_out : cross (b - a) (w - a) < 0 ∨ cross (w - a) (c - a) < 0) :
  ∃ p ∈ openSegment ℝ q w,
   p ≠ b ∧ p ≠ c ∧ (p ∈ segment ℝ a b ∨ p ∈ segment ℝ c a) := by
 set D := cross (b - a) (c - a)
 set sL : ℂ → ℝ := fun z => cross (b - a) (z - a)
 set sR : ℂ → ℝ := fun z => cross (z - a) (c - a)
 have hlinL : ∀ t : ℝ,sL ((1 - t) • q + t • w) = (1 - t) * sL q + t * sL w := fun t => by
  dsimp [sL,cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 have hlinR : ∀ t : ℝ,sR ((1 - t) • q + t • w) = (1 - t) * sR q + t * sR w := fun t => by
  dsimp [sR,cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 have hexit : ∃ t : ℝ,0 < t ∧ t < 1 ∧
   0 ≤ sL ((1 - t) • q + t • w) ∧ 0 ≤ sR ((1 - t) • q + t • w) ∧
   (sL ((1 - t) • q + t • w) = 0 ∨ sR ((1 - t) • q + t • w) = 0) := by
  by_cases hL : sL w < 0
  · by_cases hR : sR w < 0
    · let tL := sL q / (sL q - sL w)
      let tR := sR q / (sR q - sR w)
      have htL0 : 0 < tL := div_pos hqL (by linarith)
      have htL1 : tL < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have htR0 : 0 < tR := div_pos hqR (by linarith)
      have htR1 : tR < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rcases le_total tL tR with hle | hle
      · refine ⟨tL,htL0,htL1,?_,?_,Or.inl ?_⟩
        · rw [hlinL];dsimp [tL];field_simp [(show sL q - sL w ≠ 0 by linarith)];ring_nf;linarith
        · rw [hlinR]
          have : tL * (sR q - sR w) ≤ sR q := (le_div_iff₀ (by linarith)).mp hle
          linarith
        · rw [hlinL];dsimp [tL];field_simp [(show sL q - sL w ≠ 0 by linarith)];ring
      · refine ⟨tR,htR0,htR1,?_,?_,Or.inr ?_⟩
        · rw [hlinL]
          have : tR * (sL q - sL w) ≤ sL q := (le_div_iff₀ (by linarith)).mp hle
          linarith
        · rw [hlinR];dsimp [tR];field_simp [(show sR q - sR w ≠ 0 by linarith)];ring_nf;linarith
        · rw [hlinR];dsimp [tR];field_simp [(show sR q - sR w ≠ 0 by linarith)];ring
    · push Not at hR
      let tL := sL q / (sL q - sL w)
      have htL0 : 0 < tL := div_pos hqL (by linarith)
      have htL1 : tL < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      refine ⟨tL,htL0,htL1,?_,?_,Or.inl ?_⟩
      · rw [hlinL];dsimp [tL];field_simp [(show sL q - sL w ≠ 0 by linarith)];ring_nf;linarith
      · rw [hlinR];nlinarith
      · rw [hlinL];dsimp [tL];field_simp [(show sL q - sL w ≠ 0 by linarith)];ring
  · push Not at hL
    have hR : sR w < 0 := hw_out.resolve_left (not_lt.mpr hL)
    let tR := sR q / (sR q - sR w)
    have htR0 : 0 < tR := div_pos hqR (by linarith)
    have htR1 : tR < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨tR,htR0,htR1,?_,?_,Or.inr ?_⟩
    · rw [hlinL];nlinarith
    · rw [hlinR];dsimp [tR];field_simp [(show sR q - sR w ≠ 0 by linarith)];ring_nf;linarith
    · rw [hlinR];dsimp [tR];field_simp [(show sR q - sR w ≠ 0 by linarith)];ring
 rcases hexit with ⟨t,ht0,ht1,hpL,hpR,hzero⟩
 let p := (1 - t) • q + t • w
 have hpF : sL p + sR p < D := by
  have h1 := hlinL t;have h2 := hlinR t
  change sL p = _ at h1;change sR p = _ at h2
  nlinarith
 have hcramer : ∀ z : ℂ,D • (z - a) = sR z • (b - a) + sL z • (c - a) := fun z => by
  apply Complex.ext <;> dsimp [D,sL,sR,cross] <;>
   simp only [sub_re,sub_im,
    mul_re,mul_im,ofReal_re,ofReal_im,
    zero_mul,sub_zero,add_zero] <;> ring
 have hD_ne : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
 refine ⟨p,mem_oseg.mpr ⟨t,⟨ht0,ht1⟩,rfl⟩,?_,?_,?_⟩
 · intro hpb
   have : sL b + sR b = D := by dsimp [sL,sR,D,cross];ring
   rw [hpb] at hpF;linarith
 · intro hpc
   have : sL c + sR c = D := by dsimp [sL,sR,D,cross];ring
   rw [hpc] at hpF;linarith
 · rcases hzero with hL0 | hR0
   · left
     rw [mem_seg]
     refine ⟨sR p / D,⟨div_nonneg hpR hD.le,(div_le_one hD).mpr (by linarith)⟩,?_⟩
     have hcr := hcramer p;rw [hL0,zero_smul,add_zero] at hcr
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div] at hcr ⊢
     field_simp [hD_ne];linear_combination -hcr
   · right
     rw [segment_symm,mem_seg]
     refine ⟨sL p / D,⟨div_nonneg hpL hD.le,(div_le_one hD).mpr (by linarith)⟩,?_⟩
     have hcr := hcramer p;rw [hR0,zero_smul,zero_add] at hcr
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div] at hcr ⊢
     field_simp [hD_ne];linear_combination -hcr
private lemma ex_split_diag {n : ℕ} [NeZero n] (P : SPoly n) (hn4 : 4 ≤ n)
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0)) :
  let a := P.v 0
  let b := P.v ⟨1,by omega⟩
  let c := P.v ⟨n - 1,by omega⟩
  let D := cross (b - a) (c - a)
  let inTri : ℂ → Prop := fun z =>
   0 ≤ cross (b - a) (z - a) ∧ 0 ≤ cross (z - a) (c - a) ∧
   cross (b - a) (z - a) + cross (z - a) (c - a) ≤ D
  ((∀ j : Fin n,2 ≤ j.val → j.val ≤ n - 2 → ¬ inTri (P.v j)) ∧
   (∀ q ∈ openSegment ℝ b c,q ∉ P.bd)) ∨
  (∃ k : ℕ,∃ (_hk2 : 2 ≤ k) (hkn : k + 2 ≤ n),
   0 < cross (b - a) (P.v ⟨k,by omega⟩ - a) ∧
   0 < cross (P.v ⟨k,by omega⟩ - a) (c - a) ∧
   (∀ q ∈ openSegment ℝ a (P.v ⟨k,by omega⟩),q ∉ P.bd)) := by
 dsimp only
 set a := P.v 0
 set b := P.v ⟨1,by omega⟩
 set c := P.v ⟨n - 1,by omega⟩
 set D := cross (b - a) (c - a)
 let sL : ℂ → ℝ := fun z => cross (b - a) (z - a)
 let sR : ℂ → ℝ := fun z => cross (z - a) (c - a)
 let inTri : ℂ → Prop := fun z => 0 ≤ sL z ∧ 0 ≤ sR z ∧ sL z + sR z ≤ D
 have hrot0 : finRotate n 0 = ⟨1,by omega⟩ := rot_zero (by omega)
 have hrot_last : finRotate n ⟨n - 1,by omega⟩ = 0 := by
  ext;rw [val_rot];dsimp only;simp only [Fin.val_zero];split_ifs <;> omega
 have hedge0 : P.edge 0 = segment ℝ a b := by dsimp [SPoly.edge,a,b];rw [hrot0]
 have hedge_last : P.edge ⟨n - 1,by omega⟩ = segment ℝ c a := by
  dsimp [SPoly.edge,c,a];rw [hrot_last]
 have hcr_edge0 : ∀ z ∈ P.edge 0,sL z = 0 := by
  intro z hz;rw [hedge0] at hz;rcases mem_seg.mp hz with ⟨t,_,rfl⟩
  have : ((1 - t) • a + t • b) - a = (t : ℂ) * (b - a) := by
   simp only [real_smul,ofReal_sub,ofReal_one];ring
  dsimp only [sL];rw [this];dsimp [cross];simp;ring
 have hcr_edgeL : ∀ z ∈ P.edge ⟨n - 1,by omega⟩,sR z = 0 := by
  intro z hz;rw [hedge_last] at hz;rcases mem_seg.mp hz with ⟨t,_,rfl⟩
  have : ((1 - t) • c + t • a) - a = ((1 - t : ℝ) : ℂ) * (c - a) := by
   simp only [real_smul,ofReal_sub,ofReal_one];ring
  dsimp only [sR];rw [this];dsimp [cross];simp;ring
 have hhit_contra : ∀ (j : Fin n),j ≠ 0 → j ≠ ⟨n - 1,by omega⟩ →
   ∀ p ∈ P.edge j,p ≠ b → p ≠ c → ¬ (p ∈ segment ℝ a b ∨ p ∈ segment ℝ c a) := by
  intro j hj0 hjL p hp hpb hpc hor
  have hv0_ne : P.v j ≠ a ∧ P.v (finRotate n j) ≠ a := by
   constructor
   · intro h;exact hj0 (P.inj h)
   · intro h;apply hjL;have hfj : finRotate n j = 0 := P.inj h
     rw [← hrot_last] at hfj;exact (finRotate n).injective hfj
  rcases hor with hab | hca
  · rw [← hedge0] at hab
    have hsub := P.simple 0 j hj0.symm ⟨hab,hp⟩
    rw [hrot0] at hsub
    rcases hsub.1 with hpa | hpb'
    · rcases hsub.2 with h1 | h2
      · exact hv0_ne.1 (h1.symm.trans hpa)
      · exact hv0_ne.2 (h2.symm.trans hpa)
    · exact hpb hpb'
  · rw [← hedge_last] at hca
    have hsub := P.simple ⟨n - 1,by omega⟩ j hjL.symm ⟨hca,hp⟩
    rw [hrot_last] at hsub
    rcases hsub.1 with hpc' | hpa
    · exact hpc hpc'
    · rcases hsub.2 with h1 | h2
      · exact hv0_ne.1 (h1.symm.trans hpa)
      · exact hv0_ne.2 (h2.symm.trans hpa)
 have hstrict_tri : ∀ j : Fin n,2 ≤ j.val → j.val ≤ n - 2 → inTri (P.v j) →
   0 < sL (P.v j) ∧ 0 < sR (P.v j) := by
  intro j hj2 hjL ⟨hL,hR,hF⟩
  have hj0 : j ≠ 0 := by intro h;subst h;have h0v : (0 : Fin n).val = 0 := rfl;omega
  have hjL' : j ≠ ⟨n - 1,by omega⟩ := by intro h;have := congrArg Fin.val h;dsimp at this;omega
  have hjb : P.v j ≠ b := fun h => by have := congrArg Fin.val (P.inj h);dsimp at this;omega
  have hjc : P.v j ≠ c := fun h => by have := congrArg Fin.val (P.inj h);dsimp at this;omega
  have hcramer : D • (P.v j - a) = sR (P.v j) • (b - a) + sL (P.v j) • (c - a) := by
   apply Complex.ext <;> dsimp [D,sL,sR,cross] <;>
    simp only [sub_re,sub_im,
     mul_re,mul_im,ofReal_re,ofReal_im,
     zero_mul,sub_zero,add_zero] <;> ring
  have hD_ne : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
  constructor
  · by_contra hle;push Not at hle
    have hL0 : sL (P.v j) = 0 := le_antisymm hle hL
    have hmem : P.v j ∈ segment ℝ a b := by
     rw [mem_seg]
     refine ⟨sR (P.v j) / D,⟨div_nonneg hR hpos.le,(div_le_one hpos).mpr (by linarith)⟩,?_⟩
     rw [hL0,zero_smul,add_zero] at hcramer
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div] at hcramer ⊢
     field_simp [hD_ne];linear_combination -hcramer
    exact hhit_contra j hj0 hjL' (P.v j) (left_mem_segment ℝ _ _) hjb hjc (Or.inl hmem)
  · by_contra hle;push Not at hle
    have hR0 : sR (P.v j) = 0 := le_antisymm hle hR
    have hmem : P.v j ∈ segment ℝ c a := by
     rw [segment_symm,mem_seg]
     refine ⟨sL (P.v j) / D,⟨div_nonneg hL hpos.le,(div_le_one hpos).mpr (by linarith)⟩,?_⟩
     rw [hR0,zero_smul,zero_add] at hcramer
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div] at hcramer ⊢
     field_simp [hD_ne];linear_combination -hcramer
    exact hhit_contra j hj0 hjL' (P.v j) (left_mem_segment ℝ _ _) hjb hjc (Or.inr hmem)
 classical
 let S : Finset (Fin n) := Finset.univ.filter fun j => 2 ≤ j.val ∧ j.val ≤ n - 2 ∧ inTri (P.v j)
 by_cases hS : S.Nonempty
 ·
  right
  rcases Finset.exists_min_image S (fun j => sL (P.v j) + sR (P.v j)) hS with ⟨kF,hkS,hkmin⟩
  have hk_prop := (Finset.mem_filter.mp hkS).2
  have hk2 : 2 ≤ kF.val := hk_prop.1
  have hkn : kF.val + 2 ≤ n := by omega
  have hstr := hstrict_tri kF hk2 hk_prop.2.1 hk_prop.2.2
  have hkf_pos : 0 < sL (P.v kF) + sR (P.v kF) := by linarith
  refine ⟨kF.val,hk2,hkn,hstr.1,hstr.2,fun q hq hbd => ?_⟩
  rcases mem_oseg.mp hq with ⟨tq,⟨htq0,htq1⟩,rfl⟩
  have hqL : 0 < sL ((1 - tq) • a + tq • P.v kF) := by
   have : sL ((1 - tq) • a + tq • P.v kF) = tq * sL (P.v kF) := by
    dsimp [sL,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [this];exact mul_pos htq0 hstr.1
  have hqR : 0 < sR ((1 - tq) • a + tq • P.v kF) := by
   have : sR ((1 - tq) • a + tq • P.v kF) = tq * sR (P.v kF) := by
    dsimp [sR,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [this];exact mul_pos htq0 hstr.2
  have hqF : sL ((1 - tq) • a + tq • P.v kF) + sR ((1 - tq) • a + tq • P.v kF) <
    sL (P.v kF) + sR (P.v kF) := by
   have h1 : sL ((1 - tq) • a + tq • P.v kF) = tq * sL (P.v kF) := by
    dsimp [sL,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   have h2 : sR ((1 - tq) • a + tq • P.v kF) = tq * sR (P.v kF) := by
    dsimp [sR,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [h1,h2];nlinarith
  rcases mem_iUnion.mp hbd with ⟨j,hj⟩
  have hj0 : j ≠ 0 := by intro h;subst h;linarith [hcr_edge0 _ hj]
  have hjL : j ≠ ⟨n - 1,by omega⟩ := by intro h;subst h;linarith [hcr_edgeL _ hj]
  rcases mem_seg.mp hj with ⟨te,⟨hte0,hte1⟩,hte_eq⟩
  have hf_lin : sL ((1 - te) • P.v j + te • P.v (finRotate n j)) +
    sR ((1 - te) • P.v j + te • P.v (finRotate n j)) =
    (1 - te) * (sL (P.v j) + sR (P.v j)) + te * (sL (P.v (finRotate n j)) + sR (P.v (finRotate n j))) := by
   dsimp [sL,sR,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  rw [hte_eq] at hf_lin
  have hend : ∃ r : Fin n,(r = j ∨ r = finRotate n j) ∧
    sL (P.v r) + sR (P.v r) < sL (P.v kF) + sR (P.v kF) := by
   by_cases hle : sL (P.v j) + sR (P.v j) ≤ sL (P.v (finRotate n j)) + sR (P.v (finRotate n j))
   · exact ⟨j,Or.inl rfl,by nlinarith⟩
   · exact ⟨finRotate n j,Or.inr rfl,by nlinarith⟩
  rcases hend with ⟨r,hr_end,hrF⟩
  have hr0 : r ≠ 0 := by
   rcases hr_end with rfl | rfl
   · exact hj0
   · intro h;apply hjL;rw [← hrot_last] at h;exact (finRotate n).injective h
  have hr_not_tri : ¬ inTri (P.v r) := by
   intro htri
   by_cases hr1 : r.val = 1
   · have hrb : P.v r = b := congrArg P.v (Fin.ext hr1)
     have hfb : sL b + sR b = D := by dsimp [sL,sR,D,cross];ring
     rw [hrb,hfb] at hrF;linarith [hk_prop.2.2.2.2]
   · by_cases hrn : r.val = n - 1
     · have hrc : P.v r = c := congrArg P.v (Fin.ext hrn)
       have hfc : sL c + sR c = D := by dsimp [sL,sR,D,cross];ring
       rw [hrc,hfc] at hrF;linarith [hk_prop.2.2.2.2]
     · have hr_ne0 : r.val ≠ 0 := fun h => hr0 (Fin.ext (by simp [h]))
       have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ r,⟨by omega,by have := r.isLt;omega,htri⟩⟩
       linarith [hkmin r hrS]
  have hrF_D : sL (P.v r) + sR (P.v r) < D := lt_of_lt_of_le hrF hk_prop.2.2.2.2
  have hr_out : sL (P.v r) < 0 ∨ sR (P.v r) < 0 := by
   by_contra hall;push Not at hall
   exact hr_not_tri ⟨hall.1,hall.2,hrF_D.le⟩
  rcases segment_exit_cone_hits_side hpos hqL hqR (by linarith [hk_prop.2.2.2.2]) hrF_D hr_out
   with ⟨p,hp_open,hpb,hpc,hor⟩
  have hp_edge : p ∈ P.edge j := by
   have hp_seg : p ∈ segment ℝ ((1 - tq) • a + tq • P.v kF) (P.v r) := openSegment_subset_segment ℝ _ _ hp_open
   have hr_mem : P.v r ∈ P.edge j := by
    rcases hr_end with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
   exact (convex_segment (P.v j) (P.v (finRotate n j))).segment_subset hj hr_mem hp_seg
  exact hhit_contra j hj0 hjL p hp_edge hpb hpc hor
 ·
  left
  have hno_in : ∀ j : Fin n,2 ≤ j.val → j.val ≤ n - 2 → ¬ inTri (P.v j) := fun j hj2 hjL htri =>
   hS ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,⟨hj2,hjL,htri⟩⟩⟩
  refine ⟨hno_in,fun q hq hbd => ?_⟩
  rcases mem_oseg.mp hq with ⟨tq,⟨htq0,htq1⟩,rfl⟩
  have hqL : 0 < sL ((1 - tq) • b + tq • c) := by
   have : sL ((1 - tq) • b + tq • c) = tq * D := by
    dsimp [sL,D,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [this];exact mul_pos htq0 hpos
  have hqR : 0 < sR ((1 - tq) • b + tq • c) := by
   have : sR ((1 - tq) • b + tq • c) = (1 - tq) * D := by
    dsimp [sR,D,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [this];exact mul_pos (by linarith) hpos
  have hqF : sL ((1 - tq) • b + tq • c) + sR ((1 - tq) • b + tq • c) = D := by
   dsimp [sL,sR,D,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  rcases mem_iUnion.mp hbd with ⟨j,hj⟩
  have hj0 : j ≠ 0 := by intro h;subst h;linarith [hcr_edge0 _ hj]
  have hjL : j ≠ ⟨n - 1,by omega⟩ := by intro h;subst h;linarith [hcr_edgeL _ hj]
  rcases mem_seg.mp hj with ⟨te,⟨hte0,hte1⟩,hte_eq⟩
  have hf_lin : (1 - te) * (sL (P.v j) + sR (P.v j)) +
    te * (sL (P.v (finRotate n j)) + sR (P.v (finRotate n j))) = D := by
   have h1 : sL ((1 - te) • P.v j + te • P.v (finRotate n j)) +
     sR ((1 - te) • P.v j + te • P.v (finRotate n j)) =
     (1 - te) * (sL (P.v j) + sR (P.v j)) + te * (sL (P.v (finRotate n j)) + sR (P.v (finRotate n j))) := by
    dsimp [sL,sR,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [← h1,hte_eq,hqF]
  by_cases hlt_end : sL (P.v j) + sR (P.v j) < D ∨
    sL (P.v (finRotate n j)) + sR (P.v (finRotate n j)) < D
  · have hend : ∃ r : Fin n,(r = j ∨ r = finRotate n j) ∧ sL (P.v r) + sR (P.v r) < D := by
     rcases hlt_end with h | h
     · exact ⟨j,Or.inl rfl,h⟩
     · exact ⟨finRotate n j,Or.inr rfl,h⟩
    rcases hend with ⟨r,hr_end,hrF_D⟩
    have hr0 : r ≠ 0 := by
     rcases hr_end with rfl | rfl
     · exact hj0
     · intro h;apply hjL;rw [← hrot_last] at h;exact (finRotate n).injective h
    have hr_not_tri : ¬ inTri (P.v r) := by
     intro htri
     by_cases hr1 : r.val = 1
     · have hrb : P.v r = b := congrArg P.v (Fin.ext hr1)
       have hfb : sL b + sR b = D := by dsimp [sL,sR,D,cross];ring
       rw [hrb,hfb] at hrF_D;linarith
     · by_cases hrn : r.val = n - 1
       · have hrc : P.v r = c := congrArg P.v (Fin.ext hrn)
         have hfc : sL c + sR c = D := by dsimp [sL,sR,D,cross];ring
         rw [hrc,hfc] at hrF_D;linarith
       · exact hno_in r (by have : r.val ≠ 0 := fun h => hr0 (Fin.ext h);omega)
          (by have := r.isLt;omega) htri
    have hr_out : sL (P.v r) < 0 ∨ sR (P.v r) < 0 := by
     by_contra hall;push Not at hall;exact hr_not_tri ⟨hall.1,hall.2,hrF_D.le⟩
    rcases segment_exit_cone_hits_side hpos hqL hqR hqF.le hrF_D hr_out
     with ⟨p,hp_open,hpb,hpc,hor⟩
    have hp_edge : p ∈ P.edge j := by
     have hp_seg : p ∈ segment ℝ ((1 - tq) • b + tq • c) (P.v r) := openSegment_subset_segment ℝ _ _ hp_open
     have hr_mem : P.v r ∈ P.edge j := by
      rcases hr_end with rfl | rfl
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
     exact (convex_segment (P.v j) (P.v (finRotate n j))).segment_subset hj hr_mem hp_seg
    exact hhit_contra j hj0 hjL p hp_edge hpb hpc hor
  ·
   push Not at hlt_end
   have hnot_q : ∀ r : Fin n,P.v r ≠ (1 - tq) • b + tq • c := by
    intro r hr
    have htri_q : inTri ((1 - tq) • b + tq • c) := ⟨hqL.le,hqR.le,hqF.le⟩
    by_cases hr0 : r.val = 0
    · have : P.v r = a := congrArg P.v (Fin.ext hr0)
      have hfa : sL a + sR a = 0 := by dsimp [sL,sR,cross];ring
      rw [this] at hr;rw [← hr,hfa] at hqF;linarith
    · by_cases hr1 : r.val = 1
      · have : P.v r = b := congrArg P.v (Fin.ext hr1)
        rw [this] at hr;have : sL b = 0 := by dsimp [sL,cross];ring
        rw [← hr] at hqL;linarith
      · by_cases hrn : r.val = n - 1
        · have : P.v r = c := congrArg P.v (Fin.ext hrn)
          rw [this] at hr;have : sR c = 0 := by dsimp [sR,cross];ring
          rw [← hr] at hqR;linarith
        · exact hno_in r (by omega) (by have := r.isLt;omega) (hr.symm ▸ htri_q)
   have hte_pos : 0 < te := lt_of_le_of_ne hte0 (fun h => hnot_q j (by rw [← h] at hte_eq;simpa using hte_eq))
   have hte_lt1 : te < 1 := lt_of_le_of_ne hte1 (fun h => hnot_q (finRotate n j) (by rw [h] at hte_eq;simpa using hte_eq))
   have hfe1 : sL (P.v j) + sR (P.v j) = D := by nlinarith
   have hfe2 : sL (P.v (finRotate n j)) + sR (P.v (finRotate n j)) = D := by nlinarith
   have hline_end : ∀ r : Fin n,sL (P.v r) + sR (P.v r) = D →
     sL (P.v r) ≤ 0 ∨ D ≤ sL (P.v r) := by
    intro r hfr
    by_contra hmid;push Not at hmid
    have htri_r : inTri (P.v r) := ⟨hmid.1.le,by linarith,hfr.le⟩
    by_cases hr0 : r.val = 0
    · have : P.v r = a := congrArg P.v (Fin.ext hr0)
      have hfa : sL a + sR a = 0 := by dsimp [sL,sR,cross];ring
      rw [this,hfa] at hfr;linarith
    · by_cases hr1 : r.val = 1
      · have hrb : P.v r = b := congrArg P.v (Fin.ext hr1)
        have hsb : sL b = 0 := by dsimp [sL,cross];ring
        rw [hrb,hsb] at hmid;linarith
      · by_cases hrn : r.val = n - 1
        · have hrc : P.v r = c := congrArg P.v (Fin.ext hrn)
          have hsc : sL c = D := rfl
          rw [hrc,hsc] at hmid;linarith
        · exact hno_in r (by omega) (by have := r.isLt;omega) htri_r
   have hline_eq : ∀ z : ℂ,sL z + sR z = D → D • (z - b) = sL z • (c - b) := fun z hz => by
    have hcr : D • (z - a) = sR z • (b - a) + sL z • (c - a) := by
     apply Complex.ext <;> dsimp [D,sL,sR,cross] <;>
      simp only [sub_re,sub_im,
       mul_re,mul_im,ofReal_re,ofReal_im,
       zero_mul,sub_zero,add_zero] <;> ring
    have hDsub : sR z = D - sL z := by linarith
    rw [hDsub] at hcr
    simp only [real_smul,ofReal_sub] at hcr ⊢
    linear_combination hcr
   have hD_ne : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
   have hq_sL : sL ((1 - tq) • b + tq • c) = tq * D := by
    dsimp [sL,D,cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   have hte_sL : (1 - te) * sL (P.v j) + te * sL (P.v (finRotate n j)) = tq * D := by
    have hlin : sL ((1 - te) • P.v j + te • P.v (finRotate n j)) =
      (1 - te) * sL (P.v j) + te * sL (P.v (finRotate n j)) := by
     dsimp [sL,cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [← hlin,hte_eq,hq_sL]
   have hnot_both : ¬ ((P.v j = b ∧ P.v (finRotate n j) = c) ∨ (P.v j = c ∧ P.v (finRotate n j) = b)) := by
    rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · have hj1 : j = ⟨1,by omega⟩ := P.inj h1
      have hfj : finRotate n j = ⟨n - 1,by omega⟩ := P.inj h2
      have hv1 : (finRotate n j).val = 2 := by rw [hj1,val_rot];dsimp;split_ifs <;> omega
      have hv2 : (finRotate n j).val = n - 1 := congrArg Fin.val hfj
      omega
    · have hjc' : j = ⟨n - 1,by omega⟩ := P.inj h1
      exact hjL hjc'
   rcases hline_end j hfe1 with h1le | h1ge <;> rcases hline_end (finRotate n j) hfe2 with h2le | h2ge
   · nlinarith
   ·
    have hb_mem : b ∈ P.edge j := by
     dsimp [SPoly.edge];rw [mem_seg]
     let t0 := -sL (P.v j) / (sL (P.v (finRotate n j)) - sL (P.v j))
     refine ⟨t0,⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
     have h1 := hline_eq (P.v j) hfe1
     have h2 := hline_eq (P.v (finRotate n j)) hfe2
     have hden : (sL (P.v (finRotate n j)) : ℂ) - (sL (P.v j) : ℂ) ≠ 0 := by
      rw [← ofReal_sub];exact ofReal_ne_zero.mpr (by linarith)
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div,
      ofReal_neg,t0] at h1 h2 ⊢
     field_simp [hden]
     apply mul_left_cancel₀ hD_ne
     linear_combination (sL (P.v (finRotate n j)) : ℂ) * h1 - (sL (P.v j) : ℂ) * h2
    have hc_mem : c ∈ P.edge j := by
     dsimp [SPoly.edge];rw [mem_seg]
     let t1 := (D - sL (P.v j)) / (sL (P.v (finRotate n j)) - sL (P.v j))
     refine ⟨t1,⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
     have h1 := hline_eq (P.v j) hfe1
     have h2 := hline_eq (P.v (finRotate n j)) hfe2
     have hden : (sL (P.v (finRotate n j)) : ℂ) - (sL (P.v j) : ℂ) ≠ 0 := by
      rw [← ofReal_sub];exact ofReal_ne_zero.mpr (by linarith)
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div,
      t1] at h1 h2 ⊢
     field_simp [hden]
     apply mul_left_cancel₀ hD_ne
     linear_combination ((sL (P.v (finRotate n j)) : ℂ) - (D : ℂ)) * h1 +
      ((D : ℂ) - (sL (P.v j) : ℂ)) * h2
    have hb_e0 : b ∈ segment ℝ (P.v 0) (P.v (finRotate n 0)) := by
     rw [hrot0];exact right_mem_segment ℝ _ _
    have hc_eL : c ∈ segment ℝ (P.v ⟨n - 1,by omega⟩) (P.v (finRotate n ⟨n - 1,by omega⟩)) :=
     left_mem_segment ℝ _ _
    have hsub0 := P.simple 0 j hj0.symm ⟨hb_e0,hb_mem⟩
    have hsubL := P.simple ⟨n - 1,by omega⟩ j hjL.symm ⟨hc_eL,hc_mem⟩
    have hvb : b = P.v j ∨ b = P.v (finRotate n j) := hsub0.2
    have hvc : c = P.v j ∨ c = P.v (finRotate n j) := hsubL.2
    rcases hvb with hb1 | hb2 <;> rcases hvc with hc1 | hc2
    · have hbc : b = c := hb1.trans hc1.symm
      have : cross (b - a) (c - a) = 0 := by rw [hbc,cross_self]
      linarith
    · exact hnot_both (Or.inl ⟨hb1.symm,hc2.symm⟩)
    · exact hnot_both (Or.inr ⟨hc1.symm,hb2.symm⟩)
    · have hbc : b = c := hb2.trans hc2.symm
      have : cross (b - a) (c - a) = 0 := by rw [hbc,cross_self]
      linarith
   ·
    have hb_mem : b ∈ P.edge j := by
     dsimp [SPoly.edge];rw [mem_seg]
     let t0 := sL (P.v j) / (sL (P.v j) - sL (P.v (finRotate n j)))
     refine ⟨t0,⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
     have h1 := hline_eq (P.v j) hfe1
     have h2 := hline_eq (P.v (finRotate n j)) hfe2
     have hden : (sL (P.v j) : ℂ) - (sL (P.v (finRotate n j)) : ℂ) ≠ 0 := by
      rw [← ofReal_sub];exact ofReal_ne_zero.mpr (by linarith)
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div,
      t0] at h1 h2 ⊢
     field_simp [hden]
     apply mul_left_cancel₀ hD_ne
     linear_combination -(sL (P.v (finRotate n j)) : ℂ) * h1 + (sL (P.v j) : ℂ) * h2
    have hc_mem : c ∈ P.edge j := by
     dsimp [SPoly.edge];rw [mem_seg]
     let t1 := (sL (P.v j) - D) / (sL (P.v j) - sL (P.v (finRotate n j)))
     refine ⟨t1,⟨div_nonneg (by linarith) (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩,?_⟩
     have h1 := hline_eq (P.v j) hfe1
     have h2 := hline_eq (P.v (finRotate n j)) hfe2
     have hden : (sL (P.v j) : ℂ) - (sL (P.v (finRotate n j)) : ℂ) ≠ 0 := by
      rw [← ofReal_sub];exact ofReal_ne_zero.mpr (by linarith)
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div,
      t1] at h1 h2 ⊢
     field_simp [hden]
     apply mul_left_cancel₀ hD_ne
     linear_combination ((D : ℂ) - (sL (P.v (finRotate n j)) : ℂ)) * h1 +
      ((sL (P.v j) : ℂ) - (D : ℂ)) * h2
    have hb_e0 : b ∈ segment ℝ (P.v 0) (P.v (finRotate n 0)) := by
     rw [hrot0];exact right_mem_segment ℝ _ _
    have hc_eL : c ∈ segment ℝ (P.v ⟨n - 1,by omega⟩) (P.v (finRotate n ⟨n - 1,by omega⟩)) :=
     left_mem_segment ℝ _ _
    have hsub0 := P.simple 0 j hj0.symm ⟨hb_e0,hb_mem⟩
    have hsubL := P.simple ⟨n - 1,by omega⟩ j hjL.symm ⟨hc_eL,hc_mem⟩
    have hvb : b = P.v j ∨ b = P.v (finRotate n j) := hsub0.2
    have hvc : c = P.v j ∨ c = P.v (finRotate n j) := hsubL.2
    rcases hvb with hb1 | hb2 <;> rcases hvc with hc1 | hc2
    · have hbc : b = c := hb1.trans hc1.symm
      have : cross (b - a) (c - a) = 0 := by rw [hbc,cross_self]
      linarith
    · exact hnot_both (Or.inl ⟨hb1.symm,hc2.symm⟩)
    · exact hnot_both (Or.inr ⟨hc1.symm,hb2.symm⟩)
    · have hbc : b = c := hb2.trans hc2.symm
      have : cross (b - a) (c - a) = 0 := by rw [hbc,cross_self]
      linarith
   · nlinarith
private lemma disj_int_split {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd)
  (h1_zero : ∀ z ∈ (P.spR k hk2 hkn hdiag).bd,
   z ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) →
   sRt (P.spL k hk2 hkn hdiag) z = 0)
  (h2_zero : ∀ z ∈ (P.spL k hk2 hkn hdiag).bd,
   z ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) →
   sRt (P.spR k hk2 hkn hdiag) z = 0) :
  ∀ p,p ∉ (P.spL k hk2 hkn hdiag).bd →
   p ∉ (P.spR k hk2 hkn hdiag).bd →
   ¬ (sRt (P.spL k hk2 hkn hdiag) p = 1 ∧
     sRt (P.spR k hk2 hkn hdiag) p = 1) := by
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 set a := P.v 0
 set b := P.v ⟨k,by omega⟩
 have hcl_bd : ∀ {m : ℕ} (Q : SPoly m),IsClosed Q.bd := by
  intro m Q
  refine isClosed_iUnion_of_finite fun i => ?_
  have hseg : Q.edge i = (fun t : ℝ => (1 - t) • Q.v i + t • Q.v (finRotate m i)) '' Icc 0 1 := by
   ext z;simp [SPoly.edge,mem_seg]
  rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
 have hd_sub1 : segment ℝ a b ⊆ P₁.bd := by
  intro z hz;refine mem_iUnion.mpr ⟨Fin.last k,?_⟩
  dsimp only [SPoly.edge,P₁,SPoly.spL];rw [finRotate_last,segment_symm]
  have h1 : (⟨(0 : Fin (k + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
  have h2 : (⟨(Fin.last k).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
  rw [h1,h2];exact hz
 have hd_inter : P₁.bd ∩ P₂.bd ⊆ segment ℝ a b := by
  intro z ⟨hz1,hz2⟩
  by_contra hnotd
  rcases mem_iUnion.mp hz1 with ⟨i,hi⟩
  rcases mem_iUnion.mp hz2 with ⟨j,hj⟩
  have hik : i.val < k := by
   by_contra hge;have hik' : i.val = k := by omega
   apply hnotd;dsimp only [SPoly.edge,P₁,SPoly.spL] at hi
   rw [segment_symm] at hi
   have h1 : (⟨(finRotate (k + 1) i).val,by omega⟩ : Fin n) = 0 := by
    ext;rw [val_rot];simp only [Fin.val_zero];split_ifs <;> omega
   have h2 : (⟨i.val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := Fin.ext hik'
   rwa [h1,h2] at hi
  have hjn : j.val < n - k := by
   by_contra hge;have hjn' : j.val = n - k := by omega
   apply hnotd;dsimp only [SPoly.edge,P₂,SPoly.spR] at hj
   rw [dif_neg (by omega)] at hj
   have hvr : (finRotate (n - k + 1) j).val = 0 := by rw [val_rot];split_ifs <;> omega
   rw [dif_pos (by omega)] at hj
   have h2 : (⟨k + (finRotate (n - k + 1) j).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by
    ext;dsimp only;omega
   rwa [h2] at hj
  have hiP : z ∈ P.edge ⟨i.val,by omega⟩ := by
   dsimp only [SPoly.edge,P₁,SPoly.spL] at hi ⊢
   have he : (⟨(finRotate (k + 1) i).val,by omega⟩ : Fin n) = finRotate n ⟨i.val,by omega⟩ := by
    ext;rw [val_rot,val_rot];dsimp only;split_ifs <;> omega
   rwa [he] at hi
  have hjP : z ∈ P.edge ⟨k + j.val,by omega⟩ := by
   dsimp only [SPoly.edge,P₂,SPoly.spR] at hj ⊢
   rw [dif_pos hjn] at hj
   have hvr : (finRotate (n - k + 1) j).val = j.val + 1 := by rw [val_rot];split_ifs <;> omega
   by_cases hj1 : j.val + 1 < n - k
   · rw [dif_pos (by omega)] at hj
     have he : (⟨k + (finRotate (n - k + 1) j).val,by omega⟩ : Fin n) =
       finRotate n ⟨k + j.val,by omega⟩ := by
      ext;dsimp only;rw [hvr,val_rot];dsimp only;split_ifs <;> omega
     rwa [he] at hj
   · rw [dif_neg (by omega)] at hj
     have he : (0 : Fin n) = finRotate n ⟨k + j.val,by omega⟩ := by
      ext;rw [val_rot];dsimp only;simp only [Fin.val_zero];split_ifs <;> omega
     rwa [he] at hj
  have hne : (⟨i.val,by omega⟩ : Fin n) ≠ ⟨k + j.val,by omega⟩ := fun h => by
   have := congrArg Fin.val h;dsimp at this;omega
  have hsub := P.simple _ _ hne ⟨hiP,hjP⟩
  have hset1 : ∀ x ∈ ({P.v ⟨i.val,by omega⟩,P.v (finRotate n ⟨i.val,by omega⟩)} : Set ℂ),
    ∃ r : Fin n,r.val ≤ k ∧ x = P.v r := by
   rintro x (rfl | rfl)
   · exact ⟨⟨i.val,by omega⟩,by dsimp;omega,rfl⟩
   · exact ⟨finRotate n ⟨i.val,by omega⟩,by rw [val_rot];dsimp;split_ifs <;> omega,rfl⟩
  have hset2 : ∀ x ∈ ({P.v ⟨k + j.val,by omega⟩,P.v (finRotate n ⟨k + j.val,by omega⟩)} : Set ℂ),
    ∃ s : Fin n,(s.val = 0 ∨ k ≤ s.val) ∧ x = P.v s := by
   rintro x (rfl | rfl)
   · exact ⟨⟨k + j.val,by omega⟩,Or.inr (by dsimp;omega),rfl⟩
   · exact ⟨finRotate n ⟨k + j.val,by omega⟩,by
      rw [val_rot];dsimp;split_ifs <;> omega,rfl⟩
  rcases hset1 z hsub.1 with ⟨r,hr,hzr⟩
  rcases hset2 z hsub.2 with ⟨s,hs,hzs⟩
  have hrs : r = s := P.inj (hzr.symm.trans hzs)
  subst hrs
  rcases hs with h0 | hge
  · apply hnotd;rw [hzr,show r = 0 from Fin.ext (by simp [h0])];exact left_mem_segment ℝ a b
  · apply hnotd;rw [hzr,show r = ⟨k,by omega⟩ from Fin.ext (by dsimp only;omega)];exact right_mem_segment ℝ a b
 intro p hp1 hp2 ⟨hsr1,hsr2⟩
 have hab_ne : b - a ≠ 0 := sub_ne_zero.mpr fun h => by
  have := congrArg Fin.val (P.inj h);dsimp at this;have : (0 : Fin n).val = 0 := rfl;omega
 let d := b - a
 let u : ℂ := if 0 ≤ dot (p - a) d then d else -d
 have hu_ne : u ≠ 0 := by dsimp [u];split_ifs <;> [exact hab_ne;exact neg_ne_zero.mpr hab_ne]
 have hp_not_d : p ∉ segment ℝ a b := fun hd => hp1 (hd_sub1 hd)
 have hray_miss_d : ∀ t : ℝ,0 ≤ t → p + t • u ∉ segment ℝ a b := by
  intro t ht hmem
  rcases mem_seg.mp hmem with ⟨s,⟨hs0,hs1⟩,heq⟩
  have hpa : p - a = s • d - t • u := by
   simp only [real_smul,ofReal_sub,ofReal_one,d] at heq ⊢
   linear_combination -heq
  have hd_sq : 0 < dot d d := by rw [dot_self];exact sq_pos_of_pos (norm_pos_iff.mpr hab_ne)
  dsimp [u] at hpa
  split_ifs at hpa with hdot
  · have hpa' : p - a = (s - t) • d := by
     simp only [real_smul,ofReal_sub] at hpa ⊢;linear_combination hpa
    have hdot_eq : dot (p - a) d = (s - t) * dot d d := by
     rw [hpa'];dsimp [dot];simp only [mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    have hs_ge_t : 0 ≤ s - t := by nlinarith
    apply hp_not_d;rw [mem_seg]
    refine ⟨s - t,⟨hs_ge_t,by linarith⟩,?_⟩
    simp only [real_smul,ofReal_sub,ofReal_one,d] at hpa' ⊢
    linear_combination -hpa'
  · push Not at hdot
    have hpa' : p - a = (s + t) • d := by
     simp only [real_smul,ofReal_add] at hpa ⊢;linear_combination hpa
    have hdot_eq : dot (p - a) d = (s + t) * dot d d := by
     rw [hpa'];dsimp [dot];simp only [mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    nlinarith
 have hescape : ∃ T : ℝ,0 < T ∧ sRt P₁ (p + T • u) = 0 := by
  let M : ℝ := (Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ fun i : Fin (k + 1) => ‖P₁.v i‖) + ‖p‖ + 1
  have hM_gt : ∀ i : Fin (k + 1),‖P₁.v i‖ < M := fun i => by
   have h1 : ‖P₁.v i‖ ≤ Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ (fun j : Fin (k + 1) => ‖P₁.v j‖) :=
    Finset.le_sup' (fun j : Fin (k + 1) => ‖P₁.v j‖) (Finset.mem_univ i)
   dsimp [M];linarith [norm_nonneg p]
  have hM_p : ‖p‖ < M := by
   have h0 : 0 ≤ Finset.univ.sup' ⟨0,Finset.mem_univ 0⟩ (fun j : Fin (k + 1) => ‖P₁.v j‖) :=
    le_trans (norm_nonneg (P₁.v 0)) (Finset.le_sup' (fun j : Fin (k + 1) => ‖P₁.v j‖) (Finset.mem_univ 0))
   dsimp [M];linarith
  by_cases him : u.im ≠ 0
  · rcases lt_or_gt_of_ne him with hneg | hpos
    · let T := (M + p.im) / (-u.im) + 1
      have hMp : 0 < M + p.im := by linarith [neg_le_of_abs_le (abs_im_le_norm p)]
      refine ⟨T,add_pos (div_pos hMp (by linarith)) one_pos,signedRight_zero_of_im_lt P₁ fun i => ?_⟩
      have him_q : (p + T • u).im = p.im + T * u.im := by simp [real_smul]
      have hT : (M + p.im) < T * (-u.im) := by
       dsimp [T];rw [add_mul,div_mul_cancel₀ _ (by linarith)];linarith
      have hle : -(M) < (P₁.v i).im := by linarith [hM_gt i,neg_le_of_abs_le (abs_im_le_norm (P₁.v i))]
      linarith
    · let T := (M - p.im) / u.im + 1
      have hMp : 0 < M - p.im := by linarith [le_abs_self p.im,abs_im_le_norm p]
      refine ⟨T,by positivity,sRt_im_gt P₁ fun i => ?_⟩
      have him_q : (p + T • u).im = p.im + T * u.im := by simp [real_smul]
      have hT : M - p.im < T * u.im := by
       dsimp [T];rw [add_mul,div_mul_cancel₀ _ hpos.ne'];linarith
      have hlt : (P₁.v i).im < M := lt_of_le_of_lt (le_trans (le_abs_self _) (abs_im_le_norm _)) (hM_gt i)
      linarith
  · push Not at him
    have hre : u.re ≠ 0 := fun h => hu_ne (Complex.ext h him)
    rcases lt_or_gt_of_ne hre with hneg | hpos
    · let T := (M + p.re) / (-u.re) + 1
      have hMp : 0 < M + p.re := by linarith [neg_le_of_abs_le (abs_re_le_norm p)]
      have hTpos : 0 < T := add_pos (div_pos hMp (by linarith)) one_pos
      have hq_not_bd : p + T • u ∉ P₁.bd := by
       intro hmem
       rcases mem_iUnion.mp hmem with ⟨i,hi⟩
       rcases mem_seg.mp hi with ⟨s,⟨hs0,hs1⟩,heq⟩
       have hnorm : ‖p + T • u‖ ≤ max ‖P₁.v i‖ ‖P₁.v (finRotate (k + 1) i)‖ := by
        rw [← heq]
        calc ‖(1 - s) • P₁.v i + s • P₁.v (finRotate (k + 1) i)‖
          ≤ (1 - s) * ‖P₁.v i‖ + s * ‖P₁.v (finRotate (k + 1) i)‖ :=
           (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,norm_of_nonneg (by linarith),norm_of_nonneg hs0])
         _ ≤ (1 - s) * max ‖P₁.v i‖ ‖P₁.v (finRotate (k + 1) i)‖ +
           s * max ‖P₁.v i‖ ‖P₁.v (finRotate (k + 1) i)‖ := by
           nlinarith [le_max_left ‖P₁.v i‖ ‖P₁.v (finRotate (k + 1) i)‖,
            le_max_right ‖P₁.v i‖ ‖P₁.v (finRotate (k + 1) i)‖]
         _ = _ := by ring
       have hre_q : (p + T • u).re = p.re + T * u.re := by simp [real_smul]
       have hT : M + p.re < T * (-u.re) := by
        dsimp [T];rw [add_mul,div_mul_cancel₀ _ (by linarith)];linarith
       have hre_lt : (p + T • u).re < -M := by linarith
       have hnorm_gt : M < ‖p + T • u‖ := by
        linarith [neg_le_of_abs_le (abs_re_le_norm (p + T • u))]
       linarith [max_lt (hM_gt i) (hM_gt (finRotate (k + 1) i))]
      refine ⟨T,hTpos,?_⟩
      rw [← signedRight_rot_eq P₁ hq_not_bd π]
      refine signedRight_zero_of_re_gt _ fun i => ?_
      have hexp : Complex.exp ((π : ℂ) * I) = -1 := exp_pi_mul_I
      dsimp [SPoly.rot];rw [hexp]
      have hre_q : (p + T • u).re = p.re + T * u.re := by simp [real_smul]
      have hT : M + p.re < T * (-u.re) := by
       dsimp [T];rw [add_mul,div_mul_cancel₀ _ (by linarith)];linarith
      have hvi : -(P₁.v i).re < M := by linarith [neg_le_of_abs_le (abs_re_le_norm (P₁.v i)),hM_gt i]
      simp;linarith
    · let T := (M - p.re) / u.re + 1
      have hMp : 0 < M - p.re := by linarith [le_abs_self p.re,abs_re_le_norm p]
      refine ⟨T,by positivity,signedRight_zero_of_re_gt P₁ fun i => ?_⟩
      have hre_q : (p + T • u).re = p.re + T * u.re := by simp [real_smul]
      have hT : M - p.re < T * u.re := by
       dsimp [T];rw [add_mul,div_mul_cancel₀ _ hpos.ne'];linarith
      have hlt : (P₁.v i).re < M := lt_of_le_of_lt (le_trans (le_abs_self _) (abs_re_le_norm _)) (hM_gt i)
      linarith
 rcases hescape with ⟨T,hTpos,hTzero⟩
 let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ p + t • u ∈ P₁.bd ∪ P₂.bd}
 have hS_ne : S.Nonempty := by
  by_contra hemp
  have hdisj1 : ∀ z ∈ segment ℝ p (p + T • u),z ∉ P₁.bd := by
   intro z hz hbd1
   rcases mem_seg.mp hz with ⟨s,⟨hs0,_⟩,rfl⟩
   have heq : (1 - s) • p + s • (p + T • u) = p + (s * T) • u := by
    simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul];ring
   rw [heq] at hbd1
   exact hemp ⟨s * T,mul_nonneg hs0 hTpos.le,Or.inl hbd1⟩
  have := sRt_seg P₁ hdisj1
  omega
 have hS_closed : IsClosed S := by
  have hcont : Continuous (fun t : ℝ => p + t • u) := by fun_prop
  exact isClosed_Ici.inter (((hcl_bd P₁).union (hcl_bd P₂)).preimage hcont)
 have hS_bdd : BddBelow S := ⟨0,fun t ht => ht.1⟩
 let t₀ := sInf S
 have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
 have ht₀_pos : 0 < t₀ := by
  rcases lt_or_eq_of_le ht₀_mem.1 with hlt | heq
  · exact hlt
  · exfalso;have h2 := ht₀_mem.2;rw [← heq,zero_smul,add_zero] at h2
    rcases h2 with h1 | h2 <;> [exact hp1 h1;exact hp2 h2]
 have hbefore : ∀ t : ℝ,0 ≤ t → t < t₀ →
   sRt P₁ (p + t • u) = 1 ∧ sRt P₂ (p + t • u) = 1 := by
  intro t ht0 htt0
  have hdisj1 : ∀ z ∈ segment ℝ p (p + t • u),z ∉ P₁.bd := by
   intro z hz hbd1
   rcases mem_seg.mp hz with ⟨s,⟨hs0,hs1⟩,rfl⟩
   have heq : (1 - s) • p + s • (p + t • u) = p + (s * t) • u := by
    simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul];ring
   rw [heq] at hbd1
   have hmemS : s * t ∈ S := ⟨mul_nonneg hs0 ht0,Or.inl hbd1⟩
   have : t₀ ≤ s * t := csInf_le hS_bdd hmemS
   nlinarith
  have hdisj2 : ∀ z ∈ segment ℝ p (p + t • u),z ∉ P₂.bd := by
   intro z hz hbd2
   rcases mem_seg.mp hz with ⟨s,⟨hs0,hs1⟩,rfl⟩
   have heq : (1 - s) • p + s • (p + t • u) = p + (s * t) • u := by
    simp only [real_smul,ofReal_sub,ofReal_one,ofReal_mul];ring
   rw [heq] at hbd2
   have hmemS : s * t ∈ S := ⟨mul_nonneg hs0 ht0,Or.inr hbd2⟩
   have : t₀ ≤ s * t := csInf_le hS_bdd hmemS
   nlinarith
  exact ⟨by rw [sRt_seg P₁ hdisj1,hsr1],
   by rw [sRt_seg P₂ hdisj2,hsr2]⟩
 let qstar := p + t₀ • u
 have hq_not_d : qstar ∉ segment ℝ a b := hray_miss_d t₀ ht₀_mem.1
 rcases ht₀_mem.2 with hq1 | hq2
 ·
  have hq_not2 : qstar ∉ P₂.bd := fun h2 => hq_not_d (hd_inter ⟨hq1,h2⟩)
  rcases sRt_loc P₂ hq_not2 with ⟨r,hr,hball⟩
  let δ := min (t₀ / 2) (r / (2 * ‖u‖))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by linarith))
  have hdist : dist (p + (t₀ - δ) • u) qstar < r := by
   rw [dist_eq_norm,show p + (t₀ - δ) • u - qstar = (-δ) • u by
    dsimp [qstar];simp only [ofReal_sub,ofReal_neg];ring,
    norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hδ_pos]
   have h1 : δ ≤ r / (2 * ‖u‖) := min_le_right _ _
   have h2 := mul_le_mul_of_nonneg_right h1 hu_pos.le
   have h3 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hu_pos.ne']
   linarith
  have h1 := (hbefore (t₀ - δ) (by linarith [min_le_left (t₀ / 2) (r / (2 * ‖u‖))]) (by linarith)).2
  have h2 := hball (p + (t₀ - δ) • u) hdist
  have h0 := h2_zero qstar hq1 hq_not_d
  omega
 ·
  have hq_not1 : qstar ∉ P₁.bd := fun h1 => hq_not_d (hd_inter ⟨h1,hq2⟩)
  rcases sRt_loc P₁ hq_not1 with ⟨r,hr,hball⟩
  let δ := min (t₀ / 2) (r / (2 * ‖u‖))
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr (by linarith))
  have hdist : dist (p + (t₀ - δ) • u) qstar < r := by
   rw [dist_eq_norm,show p + (t₀ - δ) • u - qstar = (-δ) • u by
    dsimp [qstar];simp only [ofReal_sub,ofReal_neg];ring,
    norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hδ_pos]
   have h1 : δ ≤ r / (2 * ‖u‖) := min_le_right _ _
   have h2 := mul_le_mul_of_nonneg_right h1 hu_pos.le
   have h3 : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hu_pos.ne']
   linarith
  have h1 := (hbefore (t₀ - δ) (by linarith [min_le_left (t₀ / 2) (r / (2 * ‖u‖))]) (by linarith)).1
  have h2 := hball (p + (t₀ - δ) • u) hdist
  have h0 := h1_zero qstar hq2 hq_not_d
  omega
private lemma val_finRotate_pow {n : ℕ} (k : ℕ) (i : Fin n) :
  (((finRotate n) ^ k) i).val = (i.val + k) % n := by
 induction k with
 | zero => simp [Nat.mod_eq_of_lt i.isLt]
 | succ k ih =>
  have h1 : ((finRotate n) ^ (k + 1)) i = finRotate n (((finRotate n) ^ k) i) := by
   rw [pow_succ'];rfl
  rw [h1,val_rot,ih]
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h;subst h;exact i.elim0)
  have hlt : (i.val + k) % n < n := Nat.mod_lt _ hn
  have hmod : (i.val + (k + 1)) % n = ((i.val + k) % n + 1) % n := by
   rw [show i.val + (k + 1) = (i.val + k) + 1 by omega,Nat.add_mod,
    Nat.add_mod ((i.val + k) % n) 1 n,Nat.mod_mod]
  rw [hmod]
  split_ifs with h
  · rw [h,Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm
private lemma SPoly.boundary_rev {n : ℕ} (P : SPoly n) :
  P.rev.bd = P.bd := by
 have hrot : ∀ k : Fin n,finRotate n (finRotate n k).rev = k.rev := by
  intro k;ext;simp only [val_rot,Fin.val_rev]
  have hk : k.val < n := k.isLt;split_ifs <;> omega
 ext x;simp only [SPoly.bd,SPoly.edge,SPoly.rev,mem_iUnion]
 constructor
 · rintro ⟨i,hi⟩
   refine ⟨(finRotate n i).rev,?_⟩
   rw [hrot i,segment_symm ℝ];exact hi
 · rintro ⟨j,hj⟩
   refine ⟨(finRotate n).symm j.rev,?_⟩
   rw [Equiv.apply_symm_apply,Fin.rev_rev]
   have heq : ((finRotate n).symm j.rev).rev = finRotate n j := by
    have := hrot ((finRotate n).symm j.rev)
    rw [Equiv.apply_symm_apply,Fin.rev_rev] at this
    exact this.symm
   rw [heq,segment_symm ℝ];exact hj
private lemma exists_lexMax_vertex {n : ℕ} [NeZero n] (P : SPoly n) :
  ∃ i₀ : Fin n,∀ j : Fin n,
   (P.v j).im < (P.v i₀).im ∨ ((P.v j).im = (P.v i₀).im ∧ (P.v j).re ≤ (P.v i₀).re) := by
 rcases Finset.exists_max_image Finset.univ (fun j : Fin n => (P.v j).im) Finset.univ_nonempty with
  ⟨i1,_,hi1⟩
 let T : Finset (Fin n) := Finset.univ.filter fun j => (P.v j).im = (P.v i1).im
 have hT_ne : T.Nonempty := ⟨i1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
 rcases Finset.exists_max_image T (fun j : Fin n => (P.v j).re) hT_ne with ⟨i₀,hi₀_mem,hi₀⟩
 have hi₀_im : (P.v i₀).im = (P.v i1).im := (Finset.mem_filter.mp hi₀_mem).2
 refine ⟨i₀,fun j => ?_⟩
 have hle : (P.v j).im ≤ (P.v i₀).im := by rw [hi₀_im];exact hi1 j (Finset.mem_univ j)
 rcases lt_or_eq_of_le hle with hlt | heq
 · exact Or.inl hlt
 · refine Or.inr ⟨heq,hi₀ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,heq.trans hi₀_im⟩)⟩
private lemma triangle_ccw_of_eq {m : ℕ} (hm : m = 3) (Q : SPoly m)
  (hpos : 0 < cross (Q.v ⟨1,by omega⟩ - Q.v ⟨0,by omega⟩) (Q.v ⟨2,by omega⟩ - Q.v ⟨0,by omega⟩)) :
  (∑ i : Fin m,Q.tAng i = 2 * π) ∧
  (∀ p ∉ Q.bd,
   (0 < cross (Q.v ⟨1,by omega⟩ - Q.v ⟨0,by omega⟩) (p - Q.v ⟨0,by omega⟩) ∧
    0 < cross (Q.v ⟨2,by omega⟩ - Q.v ⟨1,by omega⟩) (p - Q.v ⟨1,by omega⟩) ∧
    0 < cross (Q.v ⟨0,by omega⟩ - Q.v ⟨2,by omega⟩) (p - Q.v ⟨2,by omega⟩)) → sRt Q p = 1) ∧
  (∀ p ∉ Q.bd,
   ¬ (0 < cross (Q.v ⟨1,by omega⟩ - Q.v ⟨0,by omega⟩) (p - Q.v ⟨0,by omega⟩) ∧
     0 < cross (Q.v ⟨2,by omega⟩ - Q.v ⟨1,by omega⟩) (p - Q.v ⟨1,by omega⟩) ∧
     0 < cross (Q.v ⟨0,by omega⟩ - Q.v ⟨2,by omega⟩) (p - Q.v ⟨2,by omega⟩)) → sRt Q p = 0) := by
 subst hm
 exact tri_uml_wind Q hpos
private lemma angle_in_exterior_arc {v_out v_in w : ℂ}
  (ho : v_out ≠ 0) (hi : v_in ≠ 0) (hw : w ≠ 0)
  (h1 : 0 < cross v_out v_in) (h2 : 0 < cross v_in w) (h3 : 0 < cross v_out w) :
  let θ_out := arg v_out
  let θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
  ∃ θ_w ∈ Ioo θ_in (θ_out + 2 * π),
   w / (‖w‖ : ℂ) = Complex.exp ((θ_w : ℂ) * I) := by
 dsimp only
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 set φ_in := arg (v_in / v_out)
 set φ_w := arg (w / v_out)
 have hφ_in : 0 < φ_in ∧ φ_in < π := arg_div_pos h1
 have hφ_w : 0 < φ_w ∧ φ_w < π := arg_div_pos h3
 have hφ_rel : 0 < arg (w / v_in) ∧ arg (w / v_in) < π := arg_div_pos h2
 have hnoC : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ho)
 have hniC : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
 have hnwC : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
 have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
  intro z hz
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
 have hθ_in_eq : θ_in = θ_out + φ_in := by
  have hnot : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc heq => by
   have : cross v_out v_in = 0 := by
    rw [heq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   linarith
  have hlift := lift_sub ho hi hnot
  have hexp_in : Complex.exp ((θ_in : ℂ) * I) = Complex.exp ((arg v_in : ℂ) * I) := by
   dsimp [θ_in];split_ifs with h
   · rfl
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one]
  have h1' : Complex.exp (((θ_in - θ_out - φ_in : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_in - θ_out - φ_in : ℝ) : ℂ) * I) =
     (θ_in : ℂ) * I - (θ_out : ℂ) * I - (φ_in : ℂ) * I := by push_cast;ring
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp_in,hexp_eq v_in hi,hexp_eq v_out ho,
    hexp_eq (v_in / v_out) (div_ne_zero hi ho),norm_div]
   push_cast;field_simp [hnoC,hniC,hi,ho]
  rw [Complex.exp_eq_one_iff] at h1'
  rcases h1' with ⟨k,hk⟩
  have hval : θ_in - θ_out - φ_in = k * (2 * π) := by
   have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
  have hk_lt1 : (k : ℝ) < 1 := by nlinarith only [hval,hlift.2.1,hφ_in.1,pi_pos]
  have hk_gt : (-1 : ℝ) < k := by nlinarith only [hval,hlift.1,hφ_in.2,pi_pos]
  have hk0 : k = 0 := by
   have hlt : k < 1 := by exact_mod_cast hk_lt1
   have hgt : (-1 : ℤ) < k := by exact_mod_cast hk_gt
   omega
  rw [hk0] at hval;simp at hval;linarith
 have hφ_lt : φ_in < φ_w := by
  have h1' : Complex.exp (((φ_w - φ_in - arg (w / v_in) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((φ_w - φ_in - arg (w / v_in) : ℝ) : ℂ) * I) =
     (φ_w : ℂ) * I - (φ_in : ℂ) * I - (arg (w / v_in) : ℂ) * I := by
    push_cast;ring
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp_eq (w / v_out) (div_ne_zero hw ho),
    hexp_eq (v_in / v_out) (div_ne_zero hi ho),hexp_eq (w / v_in) (div_ne_zero hw hi),
    norm_div,norm_div,norm_div]
   push_cast;field_simp [hnoC,hniC,hnwC,ho,hi,hw]
  rw [Complex.exp_eq_one_iff] at h1'
  rcases h1' with ⟨k,hk⟩
  have hval : φ_w - φ_in - arg (w / v_in) = k * (2 * π) := by
   have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
  have hk_lt1 : (k : ℝ) < 1 := by nlinarith only [hval,hφ_w.2,hφ_in.1,hφ_rel.1,pi_pos]
  have hk_gt : (-1 : ℝ) < k := by nlinarith only [hval,hφ_w.1,hφ_in.2,hφ_rel.2,pi_pos]
  have hk0 : k = 0 := by
   have hlt : k < 1 := by exact_mod_cast hk_lt1
   have hgt : (-1 : ℤ) < k := by exact_mod_cast hk_gt
   omega
  rw [hk0] at hval;simp at hval;linarith
 refine ⟨θ_out + φ_w,⟨by linarith,by linarith⟩,?_⟩
 push_cast;rw [add_mul,Complex.exp_add,hexp_eq v_out ho,hexp_eq (w / v_out) (div_ne_zero hw ho),norm_div]
 push_cast;field_simp [hnoC,hnwC,ho]
private lemma angle_in_exterior_arc_neg {v_out v_in w : ℂ}
  (ho : v_out ≠ 0) (hi : v_in ≠ 0) (hw : w ≠ 0)
  (h1 : 0 < cross v_out v_in) (h3 : cross v_out w < 0) :
  let θ_out := arg v_out
  let θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
  ∃ θ_w ∈ Ioo θ_in (θ_out + 2 * π),
   w / (‖w‖ : ℂ) = Complex.exp ((θ_w : ℂ) * I) := by
 dsimp only
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 set φ_in := arg (v_in / v_out)
 set φ_w := arg (w / v_out)
 have hφ_in : 0 < φ_in ∧ φ_in < π := arg_div_pos h1
 have hφ_w : -π < φ_w ∧ φ_w < 0 := arg_div_neg h3
 have hnoC : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ho)
 have hniC : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi)
 have hnwC : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
 have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
  intro z hz
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
 have hθ_in_eq : θ_in = θ_out + φ_in := by
  have hnot : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc heq => by
   have : cross v_out v_in = 0 := by
    rw [heq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   linarith
  have hlift := lift_sub ho hi hnot
  have hexp_in : Complex.exp ((θ_in : ℂ) * I) = Complex.exp ((arg v_in : ℂ) * I) := by
   dsimp [θ_in];split_ifs with h
   · rfl
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one]
  have h1' : Complex.exp (((θ_in - θ_out - φ_in : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_in - θ_out - φ_in : ℝ) : ℂ) * I) =
     (θ_in : ℂ) * I - (θ_out : ℂ) * I - (φ_in : ℂ) * I := by push_cast;ring
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp_in,hexp_eq v_in hi,hexp_eq v_out ho,
    hexp_eq (v_in / v_out) (div_ne_zero hi ho),norm_div]
   push_cast;field_simp [hnoC,hniC,hi,ho]
  rw [Complex.exp_eq_one_iff] at h1'
  rcases h1' with ⟨k,hk⟩
  have hval : θ_in - θ_out - φ_in = k * (2 * π) := by
   have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
  have hk_lt1 : (k : ℝ) < 1 := by nlinarith only [hval,hlift.2.1,hφ_in.1,pi_pos]
  have hk_gt : (-1 : ℝ) < k := by nlinarith only [hval,hlift.1,hφ_in.2,pi_pos]
  have hk0 : k = 0 := by
   have hlt : k < 1 := by exact_mod_cast hk_lt1
   have hgt : (-1 : ℤ) < k := by exact_mod_cast hk_gt
   omega
  rw [hk0] at hval;simp at hval;linarith
 refine ⟨θ_out + φ_w + 2 * π,⟨by linarith,by linarith⟩,?_⟩
 have h2pi : Complex.exp ((2 * π : ℂ) * I) = 1 := by
  simpa [mul_assoc] using exp_two_pi_mul_I
 push_cast;rw [add_mul,add_mul,Complex.exp_add,Complex.exp_add,h2pi,mul_one,
  hexp_eq v_out ho,hexp_eq (w / v_out) (div_ne_zero hw ho),norm_div]
 push_cast;field_simp [hnoC,hnwC,ho]
private lemma ear_int_disj {n : ℕ} [NeZero n] (P : SPoly n) (hn4 : 4 ≤ n)
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hno_in : ∀ j : Fin n,2 ≤ j.val → j.val ≤ n - 2 →
   ¬ (0 ≤ cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v j - P.v 0) ∧
     0 ≤ cross (P.v j - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0) ∧
     cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v j - P.v 0) +
      cross (P.v j - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0) ≤
      cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0)))
  (hk2 : 2 ≤ n - 2) (hkn : (n - 2) + 2 ≤ n)
  (hdiag' : ∀ q ∈ openSegment ℝ ((P.shift 1).v 0) ((P.shift 1).v ⟨n - 2,by omega⟩),
   q ∉ (P.shift 1).bd)
  (ha_not_P1 : P.v 0 ∉ ((P.shift 1).spL (n - 2) hk2 hkn hdiag').bd)
  {p : ℂ}
  (hpL : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (p - P.v 0))
  (hpR : 0 < cross (p - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hpF : cross (P.v ⟨1,by omega⟩ - P.v 0) (p - P.v 0) +
   cross (p - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0) <
   cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0)) :
  ∀ z ∈ segment ℝ (P.v 0) p,z ∉ ((P.shift 1).spL (n - 2) hk2 hkn hdiag').bd := by
 set a := P.v 0
 set b := P.v ⟨1,by omega⟩
 set c := P.v ⟨n - 1,by omega⟩
 set D := cross (b - a) (c - a)
 let sL : ℂ → ℝ := fun z => cross (b - a) (z - a)
 let sR : ℂ → ℝ := fun z => cross (z - a) (c - a)
 set P' := P.shift 1
 set P₁ := P'.spL (n - 2) hk2 hkn hdiag'
 have hP'_v : ∀ i : Fin n,P'.v i = P.v ⟨(i.val + 1) % n,Nat.mod_lt _ (by omega)⟩ := fun i => by
  dsimp [P',SPoly.shift];congr 1;ext;exact val_finRotate_pow 1 i
 have hP'0 : P'.v 0 = b := by
  rw [hP'_v];congr 1;apply Fin.ext;simp only [Fin.val_zero];rw [Nat.mod_eq_of_lt (by omega)]
 have hP'k : P'.v ⟨n - 2,by omega⟩ = c := by
  rw [hP'_v];congr 1;ext;dsimp only;rw [Nat.mod_eq_of_lt (by omega)];omega
 intro z hz hbd
 rcases mem_seg.mp hz with ⟨t,⟨ht0,ht1⟩,rfl⟩
 by_cases ht : t = 0
 · rw [ht] at hbd;simp at hbd;exact ha_not_P1 hbd
 · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
   set z₀ := (1 - t) • a + t • p
   have hzL : 0 < sL z₀ := by
    have : sL z₀ = t * sL p := by
     dsimp [sL,z₀,cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [this];exact mul_pos ht_pos hpL
   have hzR : 0 < sR z₀ := by
    have : sR z₀ = t * sR p := by
     dsimp [sR,z₀,cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [this];exact mul_pos ht_pos hpR
   have hzF : sL z₀ + sR z₀ < D := by
    have : sL z₀ + sR z₀ = t * (sL p + sR p) := by
     dsimp [sL,sR,z₀,cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [this];nlinarith
   rcases mem_iUnion.mp hbd with ⟨j,hj⟩
   by_cases hjk : j.val < n - 2
   · have hjrot : (finRotate (n - 2 + 1) j).val = j.val + 1 := by
      rw [val_rot];rw [if_neg (by omega)]
     have hjP : z₀ ∈ P.edge ⟨j.val + 1,by omega⟩ := by
      dsimp only [SPoly.edge,P₁,SPoly.spL] at hj ⊢
      rw [hP'_v,hP'_v] at hj
      have h1 : (⟨(j.val + 1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1,by omega⟩ := by
       ext;dsimp;exact Nat.mod_eq_of_lt (by omega)
      have h2 : (⟨((finRotate (n - 2 + 1) j).val + 1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n) =
        finRotate n ⟨j.val + 1,by omega⟩ := by
       ext;dsimp only;rw [hjrot,Nat.mod_eq_of_lt (by omega),val_rot]
       dsimp only;rw [if_neg (by omega)]
      rwa [h1,h2] at hj
     set r : Fin n := ⟨j.val + 1,by omega⟩
     have hr0 : r ≠ 0 := fun h => by have := congrArg Fin.val h;simp [r] at this
     have hrL : r ≠ ⟨n - 1,by omega⟩ := fun h => by have := congrArg Fin.val h;dsimp [r] at this;omega
     rcases mem_seg.mp hjP with ⟨s,⟨hs0,hs1⟩,hseq⟩
     have hlinF : (1 - s) * (sL (P.v r) + sR (P.v r)) +
       s * (sL (P.v (finRotate n r)) + sR (P.v (finRotate n r))) = sL z₀ + sR z₀ := by
      rw [← hseq];dsimp [sL,sR,cross];simp only [mul_re,mul_im,
       ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
     have hex_w : ∃ w : ℂ,(w = P.v r ∨ w = P.v (finRotate n r)) ∧
       sL w + sR w < D ∧ (sL w < 0 ∨ sR w < 0) := by
      have hend : ∀ u : Fin n,u ≠ 0 → sL (P.v u) + sR (P.v u) < D →
        sL (P.v u) < 0 ∨ sR (P.v u) < 0 := fun u hu0 huF => by
       have hu1 : u.val ≠ 1 := fun h => by
        have hub : P.v u = b := congrArg P.v (Fin.ext h)
        have : sL b + sR b = D := by dsimp [sL,sR,D,cross];ring
        rw [hub,this] at huF;linarith
       have huL : u.val ≠ n - 1 := fun h => by
        have huc : P.v u = c := congrArg P.v (Fin.ext h)
        have : sL c + sR c = D := by dsimp [sL,sR,D,cross];ring
        rw [huc,this] at huF;linarith
       have hnot := hno_in u (by have := Fin.val_ne_of_ne hu0;simp only [Fin.val_zero] at this;omega)
        (by have := u.isLt;omega)
       by_contra h;push Not at h;exact hnot ⟨h.1,h.2,huF.le⟩
      by_cases h1 : sL (P.v r) + sR (P.v r) < D
      · exact ⟨P.v r,Or.inl rfl,h1,hend r hr0 h1⟩
      · have h2 : sL (P.v (finRotate n r)) + sR (P.v (finRotate n r)) < D := by nlinarith
        have hfr0 : finRotate n r ≠ 0 := fun h => by
         have := congrArg Fin.val h;rw [val_rot] at this
         simp only [Fin.val_zero] at this;dsimp [r] at this
         rw [if_neg (by omega)] at this;omega
        exact ⟨P.v (finRotate n r),Or.inr rfl,h2,hend _ hfr0 h2⟩
     rcases hex_w with ⟨w,hw_end,hwF,hw_out⟩
     rcases segment_exit_cone_hits_side hpos hzL hzR hzF.le hwF hw_out with ⟨q',hq'open,hq'b,hq'c,hq'side⟩
     have hq'in : q' ∈ P.edge r := by
      have hw_mem : w ∈ P.edge r := by
       rcases hw_end with rfl | rfl
       · exact left_mem_segment ℝ _ _
       · exact right_mem_segment ℝ _ _
      have hsub := (convex_segment (P.v r) (P.v (finRotate n r))).segment_subset hjP hw_mem
      exact hsub (openSegment_subset_segment ℝ z₀ w hq'open)
     have hrot0 : finRotate n 0 = ⟨1,by omega⟩ := rot_zero (by omega)
     have hrotL : finRotate n ⟨n - 1,by omega⟩ = 0 := by
      ext;rw [val_rot];dsimp only;simp only [Fin.val_zero];split_ifs <;> omega
     rcases hq'side with hab | hca
     · have hsub := P.simple 0 r hr0.symm ⟨by rw [hrot0];exact hab,hq'in⟩
       rw [hrot0] at hsub
       rcases hsub.1 with hqa | hqb
       · rcases hsub.2 with h1 | h2
         · exact hr0 (P.inj (h1.symm.trans hqa))
         · have := congrArg Fin.val (P.inj (h2.symm.trans hqa));rw [val_rot] at this
           simp only [Fin.val_zero] at this;dsimp [r] at this
           rw [if_neg (by omega)] at this;omega
       · exact hq'b hqb
     · have hsub := P.simple ⟨n - 1,by omega⟩ r hrL.symm
        ⟨by rw [hrotL];exact hca,hq'in⟩
       rw [hrotL] at hsub
       rcases hsub.1 with hqc | hqa
       · exact hq'c hqc
       · rcases hsub.2 with h1 | h2
         · exact hr0 (P.inj (h1.symm.trans hqa))
         · have := congrArg Fin.val (P.inj (h2.symm.trans hqa));rw [val_rot] at this
           simp only [Fin.val_zero] at this;dsimp [r] at this
           rw [if_neg (by omega)] at this;omega
   · have hjeq : j = Fin.last (n - 2) := Fin.ext (by simp;omega)
     subst hjeq
     dsimp only [SPoly.edge,P₁,SPoly.spL] at hj
     rw [finRotate_last] at hj
     have h0e : (⟨(0 : Fin (n - 2 + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
     have hle : (⟨(Fin.last (n - 2)).val,by omega⟩ : Fin n) = ⟨n - 2,by omega⟩ := by ext;simp
     rw [h0e,hle,hP'0,hP'k] at hj
     rcases mem_seg.mp hj with ⟨s,_,heq⟩
     have hsum : sL ((1 - s) • c + s • b) + sR ((1 - s) • c + s • b) = D := by
      dsimp [sL,sR,D,cross];simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];ring
     rw [heq] at hsum;linarith
private lemma sp_ear_step {n : ℕ} [NeZero n] (P : SPoly n) (hn4 : 4 ≤ n)
  (hlex : ∀ j : Fin n,(P.v j).im < (P.v 0).im ∨ ((P.v j).im = (P.v 0).im ∧ (P.v j).re ≤ (P.v 0).re))
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hno_in : ∀ j : Fin n,2 ≤ j.val → j.val ≤ n - 2 →
   ¬ (0 ≤ cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v j - P.v 0) ∧
     0 ≤ cross (P.v j - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0) ∧
     cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v j - P.v 0) +
      cross (P.v j - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0) ≤
      cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0)))
  (hbc : ∀ q ∈ openSegment ℝ (P.v ⟨1,by omega⟩) (P.v ⟨n - 1,by omega⟩),q ∉ P.bd)
  (ih_orient : ∀ (Q : SPoly (n - 2 + 1)),
   ∃ σ : ℤ,(σ = 1 ∨ σ = -1) ∧
    (∑ i : Fin (n - 2 + 1),Q.tAng i = (σ : ℝ) * (2 * π)) ∧
    (∀ p ∉ Q.bd,sRt Q p = 0 ∨ sRt Q p = σ)) :
  (∑ i : Fin n,P.tAng i = 2 * π) ∧
  (∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1) := by
 set a := P.v 0
 set b := P.v ⟨1,by omega⟩
 set c := P.v ⟨n - 1,by omega⟩
 set D := cross (b - a) (c - a)
 let sL : ℂ → ℝ := fun z => cross (b - a) (z - a)
 let sR : ℂ → ℝ := fun z => cross (z - a) (c - a)
 let P' := P.shift 1
 have hP'_v : ∀ i : Fin n,P'.v i = P.v ⟨(i.val + 1) % n,Nat.mod_lt _ (by omega)⟩ := fun i => by
  dsimp [P',SPoly.shift];congr 1;ext;exact val_finRotate_pow 1 i
 have hP'0 : P'.v 0 = b := by
  rw [hP'_v];congr 1;apply Fin.ext;simp only [Fin.val_zero];rw [Nat.mod_eq_of_lt (by omega)]
 have hP'k : P'.v ⟨n - 2,by omega⟩ = c := by
  rw [hP'_v];congr 1;ext;dsimp only;rw [Nat.mod_eq_of_lt (by omega)];omega
 have hP'last : P'.v ⟨n - 1,by omega⟩ = a := by
  rw [hP'_v];congr 1;ext;dsimp only;rw [show n - 1 + 1 = n by omega,Nat.mod_self];rfl
 have hk2 : 2 ≤ n - 2 := by omega
 have hkn : (n - 2) + 2 ≤ n := by omega
 have hdiag' : ∀ q ∈ openSegment ℝ (P'.v 0) (P'.v ⟨n - 2,by omega⟩),q ∉ P'.bd := by
  rw [hP'0,hP'k,P.boundary_shift 1];exact hbc
 set P₁ := P'.spL (n - 2) hk2 hkn hdiag'
 set P₂ := P'.spR (n - 2) hk2 hkn hdiag'
 have hP₂_0 : P₂.v ⟨0,by omega⟩ = c := by
  dsimp only [P₂,SPoly.spR];rw [dif_pos (by omega)]
  have : (⟨n - 2 + 0,by omega⟩ : Fin n) = ⟨n - 2,by omega⟩ := rfl
  exact (congrArg P'.v this).trans hP'k
 have hP₂_1 : P₂.v ⟨1,by omega⟩ = a := by
  dsimp only [P₂,SPoly.spR];rw [dif_pos (by omega)]
  have : (⟨n - 2 + 1,by omega⟩ : Fin n) = ⟨n - 1,by omega⟩ := by ext;dsimp;omega
  exact (congrArg P'.v this).trans hP'last
 have hP₂_2 : P₂.v ⟨2,by omega⟩ = b := by
  dsimp only [P₂,SPoly.spR];rw [dif_neg (by omega),hP'0]
 have hP₂_pos : 0 < cross (P₂.v ⟨1,by omega⟩ - P₂.v ⟨0,by omega⟩) (P₂.v ⟨2,by omega⟩ - P₂.v ⟨0,by omega⟩) := by
  rw [hP₂_0,hP₂_1,hP₂_2]
  have : cross (a - c) (b - c) = D := by dsimp [D,cross];ring
  linarith
 have htri := triangle_ccw_of_eq (show n - (n - 2) + 1 = 3 by omega) P₂ hP₂_pos
 have h2_sr : ∀ p ∉ P₂.bd,sRt P₂ p = 0 ∨ sRt P₂ p = 1 := fun p hp => by
  by_cases hin : 0 < cross (P₂.v ⟨1,by omega⟩ - P₂.v ⟨0,by omega⟩) (p - P₂.v ⟨0,by omega⟩) ∧
    0 < cross (P₂.v ⟨2,by omega⟩ - P₂.v ⟨1,by omega⟩) (p - P₂.v ⟨1,by omega⟩) ∧
    0 < cross (P₂.v ⟨0,by omega⟩ - P₂.v ⟨2,by omega⟩) (p - P₂.v ⟨2,by omega⟩)
  · exact Or.inr (htri.2.1 p hp hin)
  · exact Or.inl (htri.2.2 p hp hin)
 have ha_not_P1 : a ∉ P₁.bd := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨j,hj⟩
  by_cases hjk : j.val < n - 2
  · have hjrot : (finRotate (n - 2 + 1) j).val = j.val + 1 := by
     rw [val_rot];rw [if_neg (by omega)]
    have hja : a ∈ P.edge ⟨j.val + 1,by omega⟩ := by
     dsimp only [SPoly.edge,P₁,SPoly.spL] at hj ⊢
     rw [hP'_v,hP'_v] at hj
     have h1 : (⟨(j.val + 1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨j.val + 1,by omega⟩ := by
      ext;dsimp;exact Nat.mod_eq_of_lt (by omega)
     have h2 : (⟨((finRotate (n - 2 + 1) j).val + 1) % n,Nat.mod_lt _ (by omega)⟩ : Fin n) =
       finRotate n ⟨j.val + 1,by omega⟩ := by
      ext;dsimp only;rw [hjrot,Nat.mod_eq_of_lt (by omega),val_rot]
      dsimp only;rw [if_neg (by omega)]
     rwa [h1,h2] at hj
    have hne0 : (0 : Fin n) ≠ ⟨j.val + 1,by omega⟩ := fun h => by
     have := congrArg Fin.val h;simp at this
    have hsub := P.simple 0 ⟨j.val + 1,by omega⟩ hne0 ⟨left_mem_segment ℝ _ _,hja⟩
    rcases hsub.2 with h1 | h2
    · have := congrArg Fin.val (P.inj h1);simp at this
    · have := congrArg Fin.val (P.inj h2);rw [val_rot] at this;dsimp at this
      rw [if_neg (by omega)] at this;omega
  · have hjeq : j = Fin.last (n - 2) := Fin.ext (by simp;omega)
    subst hjeq
    dsimp only [SPoly.edge,P₁,SPoly.spL] at hj
    rw [finRotate_last] at hj
    have h0e : (⟨(0 : Fin (n - 2 + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
    have hle : (⟨(Fin.last (n - 2)).val,by omega⟩ : Fin n) = ⟨n - 2,by omega⟩ := by ext;simp
    rw [h0e,hle,hP'0,hP'k] at hj
    rcases mem_seg.mp hj with ⟨t,_,heq⟩
    have hsum : sL ((1 - t) • c + t • b) + sR ((1 - t) • c + t • b) = D := by
     dsimp [sL,sR,D,cross];simp only [mul_re,mul_im,ofReal_re,
      ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [heq] at hsum
    have h0 : sL a + sR a = 0 := by dsimp [sL,sR,cross];ring
    linarith
 have hP1_a_zero : sRt P₁ a = 0 := by
  have hseg : ∀ z ∈ segment ℝ a (a + I),z ∉ P₁.bd := by
   intro z hz hbd
   rcases mem_seg.mp hz with ⟨t,⟨ht0,_⟩,rfl⟩
   by_cases ht : t = 0
   · rw [ht] at hbd;simp at hbd;exact ha_not_P1 hbd
   · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
     have hzim : a.im < ((1 - t) • a + t • (a + I)).im := by
      simp [real_smul];linarith
     rcases mem_iUnion.mp hbd with ⟨j,hj⟩
     rcases mem_seg.mp hj with ⟨s,⟨hs0,hs1⟩,heq⟩
     have hle_im : ∀ i : Fin (n - 2 + 1),(P₁.v i).im ≤ a.im := fun i => by
      dsimp [P₁,SPoly.spL];rw [hP'_v]
      rcases hlex ⟨(i.val + 1) % n,Nat.mod_lt _ (by omega)⟩ with hlt | ⟨he,_⟩ <;> linarith
     have hzim_le : ((1 - t) • a + t • (a + I)).im ≤ a.im := by
      rw [← heq];simp only [add_im,real_smul,mul_im,ofReal_re,
       ofReal_im,zero_mul,add_zero]
      nlinarith [hle_im j,hle_im (finRotate (n - 2 + 1) j)]
     linarith
  rw [← sRt_seg P₁ hseg]
  refine sRt_im_gt P₁ fun i => ?_
  have hle_im : (P₁.v i).im ≤ a.im := by
   dsimp [P₁,SPoly.spL];rw [hP'_v]
   rcases hlex ⟨(i.val + 1) % n,Nat.mod_lt _ (by omega)⟩ with hlt | ⟨he,_⟩ <;> linarith
  simp;linarith
 have hint_P1_zero : ∀ p : ℂ,0 < sL p → 0 < sR p → sL p + sR p < D →
   p ∉ P₁.bd ∧ sRt P₁ p = 0 := fun p hpL hpR hpF => by
  have hseg := ear_int_disj P hn4 hpos hno_in hk2 hkn hdiag' ha_not_P1 hpL hpR hpF
  exact ⟨hseg p (right_mem_segment ℝ a p),by rw [sRt_seg P₁ hseg,hP1_a_zero]⟩
 rcases ih_orient P₁ with ⟨σ₁,hσ₁,h1_sum,h1_sr⟩
 have hσ₁_eq : σ₁ = 1 := by
  let m := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • b
  have hlast_v : P₁.v (Fin.last (n - 2)) = c := by
   dsimp only [P₁,SPoly.spL]
   have : (⟨(Fin.last (n - 2)).val,by omega⟩ : Fin n) = ⟨n - 2,by omega⟩ := by ext;simp
   rw [this,hP'k]
  have h0_v : P₁.v (finRotate (n - 2 + 1) (Fin.last (n - 2))) = b := by
   rw [finRotate_last];dsimp only [P₁,SPoly.spL]
   have : (⟨(0 : Fin (n - 2 + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
   rw [this,hP'0]
  have hm_open : m ∈ openSegment ℝ (P₁.v (Fin.last (n - 2))) (P₁.v (finRotate (n - 2 + 1) (Fin.last (n - 2)))) := by
   rw [hlast_v,h0_v]
   exact mem_oseg.mpr ⟨1 / 2,⟨by norm_num,by norm_num⟩,by dsimp [m];norm_num⟩
  rcases sRt_jump P₁ (Fin.last (n - 2)) hm_open with ⟨ε₀,hε₀,hjump⟩
  let nL := I * (b - c)
  have hbc_ne : b - c ≠ 0 := by
   intro h
   have hcr0 : cross (b - a) (c - a) = 0 := by
    have : c = b := by linear_combination -h
    rw [this,cross_self]
   linarith
  have hsq_pos : 0 < (b - c).re ^ 2 + (b - c).im ^ 2 := by
   have := normSq_pos.mpr hbc_ne;rw [normSq_apply] at this;nlinarith
  have hsL_nL : ∀ ε : ℝ,sL (m - ε • nL) = D / 2 - ε * cross (b - a) nL := fun ε => by
   dsimp [sL,D,m,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  have hsR_nL : ∀ ε : ℝ,sR (m - ε • nL) = D / 2 - ε * cross nL (c - a) := fun ε => by
   dsimp [sR,D,m,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  have hsum_nL : ∀ ε : ℝ,sL (m - ε • nL) + sR (m - ε • nL) =
    D - ε * ((b - c).re ^ 2 + (b - c).im ^ 2) := fun ε => by
   dsimp [sL,sR,D,m,nL,cross];simp only [sub_re,
    sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
    I_re,I_im,zero_mul,one_mul,sub_zero,add_zero];ring
  let B := |cross (b - a) nL| + |cross nL (c - a)| + 1
  let ε := min (ε₀ / 2) (D / (4 * B))
  have hB_pos : 0 < B := by dsimp [B];linarith [abs_nonneg (cross (b - a) nL),abs_nonneg (cross nL (c - a))]
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hpos (by linarith))
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεB : ε * B ≤ D / 4 := by
   have h1 : ε ≤ D / (4 * B) := min_le_right _ _
   have h2 := mul_le_mul_of_nonneg_right h1 hB_pos.le
   have h3 : D / (4 * B) * B = D / 4 := by field_simp [hB_pos.ne']
   linarith
  have hpR_in : 0 < sL (m - ε • nL) ∧ 0 < sR (m - ε • nL) ∧ sL (m - ε • nL) + sR (m - ε • nL) < D := by
   refine ⟨?_,?_,?_⟩
   · rw [hsL_nL];have := le_abs_self (cross (b - a) nL)
     have : ε * cross (b - a) nL ≤ ε * B := by nlinarith [abs_nonneg (cross nL (c - a))]
     linarith
   · rw [hsR_nL];have := le_abs_self (cross nL (c - a))
     have : ε * cross nL (c - a) ≤ ε * B := by nlinarith [abs_nonneg (cross (b - a) nL)]
     linarith
   · rw [hsum_nL];nlinarith [mul_pos hε_pos hsq_pos]
  have hj := hjump ε hε_pos hε_lt
  rw [hlast_v,h0_v] at hj
  have hR0 := (hint_P1_zero (m - ε • nL) hpR_in.1 hpR_in.2.1 hpR_in.2.2).2
  have hL1 : sRt P₁ (m + ε • nL) = 1 := by
   have hj2 : sRt P₁ (m + ε • nL) - sRt P₁ (m - ε • nL) = 1 := hj.2.2
   omega
  have hL_sr := h1_sr (m + ε • nL) hj.1
  omega
 rw [hσ₁_eq] at h1_sum h1_sr
 simp only [Int.cast_one,one_mul] at h1_sum
 have hdisj : ∀ p,p ∉ P₁.bd → p ∉ P₂.bd →
   ¬ (sRt P₁ p = 1 ∧ sRt P₂ p = 1) := by
  intro p hp1 hp2 ⟨hs1,hs2⟩
  have hin : 0 < cross (P₂.v ⟨1,by omega⟩ - P₂.v ⟨0,by omega⟩) (p - P₂.v ⟨0,by omega⟩) ∧
    0 < cross (P₂.v ⟨2,by omega⟩ - P₂.v ⟨1,by omega⟩) (p - P₂.v ⟨1,by omega⟩) ∧
    0 < cross (P₂.v ⟨0,by omega⟩ - P₂.v ⟨2,by omega⟩) (p - P₂.v ⟨2,by omega⟩) := by
   by_contra hnot;have := htri.2.2 p hp2 hnot;omega
  rw [hP₂_0,hP₂_1,hP₂_2] at hin
  have hsL : 0 < sL p := hin.2.1
  have hsR : 0 < sR p := by
   have : sR p = cross (a - c) (p - c) := by dsimp [sR,cross];ring
   linarith [hin.1]
  have hsF : sL p + sR p < D := by
   have : D - (sL p + sR p) = cross (c - b) (p - b) := by dsimp [sL,sR,D,cross];ring
   linarith [hin.2.2]
  have h0 := (hint_P1_zero p hsL hsR hsF).2
  omega
 have hP'_ccw := sp_split_ccw P' (n - 2) hk2 hkn hdiag' h1_sum h1_sr htri.1 h2_sr hdisj
 refine ⟨?_,?_⟩
 · rw [← P.sum_turnAngle_shift 1];exact hP'_ccw.1
 · intro p hp
   rw [← signedRight_shift P 1 p]
   exact hP'_ccw.2 p (by rwa [P.boundary_shift 1])
private lemma split_bd_inter_and_miss {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd) :
  let P₁ := P.spL k hk2 hkn hdiag
  let P₂ := P.spR k hk2 hkn hdiag
  let a := P.v 0
  let d := P.v ⟨k,by omega⟩
  (∀ z,z ∈ P₁.bd → z ∈ P₂.bd → z ∈ segment ℝ a d) ∧
  (∀ (j : Fin (n - k + 1)),j.val < n - k → ∀ z ∈ P₂.edge j,z ≠ a → z ≠ d → z ∉ segment ℝ a d) ∧
  (∀ (i : Fin (k + 1)),i.val < k → ∀ z ∈ P₁.edge i,z ≠ a → z ≠ d → z ∉ segment ℝ a d) := by
 dsimp only
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 set a := P.v 0
 set d := P.v ⟨k,by omega⟩
 have hP1_edge : ∀ (i : Fin (k + 1)),i.val < k → P₁.edge i = P.edge ⟨i.val,by omega⟩ := fun i hi => by
  dsimp only [SPoly.edge,P₁,SPoly.spL]
  have hvr : (finRotate (k + 1) i).val = i.val + 1 := by rw [val_rot];rw [if_neg (by omega)]
  have he : (⟨(finRotate (k + 1) i).val,by omega⟩ : Fin n) = finRotate n ⟨i.val,by omega⟩ := by
   ext;dsimp only;rw [hvr,val_rot];dsimp only;rw [if_neg (by omega)]
  rw [he]
 have hP2_edge : ∀ (j : Fin (n - k + 1)) (hj : j.val < n - k),P₂.edge j = P.edge ⟨k + j.val,by omega⟩ := fun j hj => by
  dsimp only [SPoly.edge,P₂,SPoly.spR]
  rw [dif_pos hj]
  have hvr : (finRotate (n - k + 1) j).val = j.val + 1 := by rw [val_rot];rw [if_neg (by omega)]
  by_cases hj1 : j.val + 1 < n - k
  · rw [dif_pos (by omega)]
    have he : (⟨k + (finRotate (n - k + 1) j).val,by omega⟩ : Fin n) =
      finRotate n ⟨k + j.val,by omega⟩ := by
     ext;dsimp only;rw [hvr,val_rot];dsimp only;rw [if_neg (by omega)];omega
    rw [he]
  · rw [dif_neg (by omega)]
    have he : (0 : Fin n) = finRotate n ⟨k + j.val,by omega⟩ := by
     ext;rw [val_rot];dsimp only;simp only [Fin.val_zero];rw [if_pos (by omega)]
    rw [he]
 refine ⟨?_,?_,?_⟩
 · intro z hz1 hz2;by_contra hnd
   rcases mem_iUnion.mp hz1 with ⟨i,hi⟩
   rcases mem_iUnion.mp hz2 with ⟨j,hj⟩
   have hik : i.val < k := by
    by_contra hge;have hik' : i = Fin.last k := Fin.ext (by simp;omega)
    subst hik';apply hnd;dsimp only [SPoly.edge,P₁,SPoly.spL] at hi
    rw [finRotate_last,segment_symm ℝ] at hi
    have h1 : (⟨(0 : Fin (k + 1)).val,by omega⟩ : Fin n) = 0 := by ext;simp
    have h2 : (⟨(Fin.last k).val,by omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
    rwa [h1,h2] at hi
   have hjn : j.val < n - k := by
    by_contra hge;have hjn' : j = Fin.last (n - k) := Fin.ext (by simp;omega)
    subst hjn';apply hnd;dsimp only [SPoly.edge,P₂,SPoly.spR] at hj
    rw [dif_neg (by simp),finRotate_last,dif_pos (by simp;omega)] at hj
    have h2 : (⟨k + (0 : Fin (n - k + 1)).val,by simp;omega⟩ : Fin n) = ⟨k,by omega⟩ := by ext;simp
    rwa [h2] at hj
   rw [hP1_edge i hik] at hi
   rw [hP2_edge j hjn] at hj
   have hne : (⟨i.val,by omega⟩ : Fin n) ≠ ⟨k + j.val,by omega⟩ := fun h => by
    have := congrArg Fin.val h;dsimp at this;omega
   have hsub := P.simple _ _ hne ⟨hi,hj⟩
   have hset1 : ∀ x ∈ ({P.v ⟨i.val,by omega⟩,P.v (finRotate n ⟨i.val,by omega⟩)} : Set ℂ),
     ∃ r : Fin n,r.val ≤ k ∧ x = P.v r := by
    rintro x (rfl | rfl)
    · exact ⟨⟨i.val,by omega⟩,by dsimp;omega,rfl⟩
    · exact ⟨finRotate n ⟨i.val,by omega⟩,by rw [val_rot];dsimp;split_ifs <;> omega,rfl⟩
   have hset2 : ∀ x ∈ ({P.v ⟨k + j.val,by omega⟩,P.v (finRotate n ⟨k + j.val,by omega⟩)} : Set ℂ),
     ∃ s : Fin n,(s.val = 0 ∨ k ≤ s.val) ∧ x = P.v s := by
    rintro x (rfl | rfl)
    · exact ⟨⟨k + j.val,by omega⟩,Or.inr (by dsimp;omega),rfl⟩
    · exact ⟨finRotate n ⟨k + j.val,by omega⟩,by rw [val_rot];dsimp;split_ifs <;> omega,rfl⟩
   rcases hset1 z hsub.1 with ⟨r,hr,hzr⟩
   rcases hset2 z hsub.2 with ⟨s,hs,hzs⟩
   have hrs : r = s := P.inj (hzr.symm.trans hzs)
   subst hrs
   rcases hs with h0 | hge
   · apply hnd;rw [hzr,show r = 0 from Fin.ext (by simp [h0])];exact left_mem_segment ℝ a d
   · apply hnd;rw [hzr,show r = ⟨k,by omega⟩ from Fin.ext (by dsimp;omega)];exact right_mem_segment ℝ a d
 · intro j hj z hz hza hzd hseg
   have hopen : z ∈ openSegment ℝ a d := by
    rcases mem_seg_oe.mp hseg with ho | rfl | rfl
    · exact ho
    · exact absurd rfl hza
    · exact absurd rfl hzd
   rw [hP2_edge j hj] at hz
   exact hdiag z hopen (mem_iUnion.mpr ⟨⟨k + j.val,by omega⟩,hz⟩)
 · intro i hi z hz hza hzd hseg
   have hopen : z ∈ openSegment ℝ a d := by
    rcases mem_seg_oe.mp hseg with ho | rfl | rfl
    · exact ho
    · exact absurd rfl hza
    · exact absurd rfl hzd
   rw [hP1_edge i hi] at hz
   exact hdiag z hopen (mem_iUnion.mpr ⟨⟨i.val,by omega⟩,hz⟩)
private lemma spR_bd_l0 {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hpos1 : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨k,by omega⟩ - P.v 0))
  (hpos2 : 0 < cross (P.v ⟨k,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd)
  (h1_sr : ∀ p ∉ (P.spL k hk2 hkn hdiag).bd,
   sRt (P.spL k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spL k hk2 hkn hdiag) p = 1) :
  ∀ z ∈ (P.spR k hk2 hkn hdiag).bd,
   z ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) →
   sRt (P.spL k hk2 hkn hdiag) z = 0 := by
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 set a := P.v 0
 set b := P.v ⟨1,by omega⟩
 set c := P.v ⟨n - 1,by omega⟩
 set d := P.v ⟨k,by omega⟩
 have hba_ne : b - a ≠ 0 := by intro h;simp [h,cross] at hpos
 have hca_ne : c - a ≠ 0 := by intro h;simp [h,cross] at hpos
 have hda_ne : d - a ≠ 0 := by intro h;simp [h,cross] at hpos1
 rcases split_bd_inter_and_miss P k hk2 hkn hdiag with ⟨hbd_inter,hP2_edge_miss,_⟩
 have hP2_va : P₂.v (Fin.last (n - k)) = a := by dsimp [P₂,SPoly.spR];rw [dif_neg (by simp)]
 have hP2_vd : P₂.v 0 = d := by
  dsimp [P₂,SPoly.spR];simp only [show 0 < n - k by omega,↓reduceDIte];rfl
 have hP2_vc : P₂.v ⟨n - k - 1,by omega⟩ = c := by
  dsimp [P₂,SPoly.spR];rw [dif_pos (by omega)];congr 1;ext;dsimp;omega
 have hP1_v0 : P₁.v 0 = a := rfl
 have hP1_v1 : P₁.v (finRotate (k + 1) 0) = b := by
  rw [rot_zero (by omega)];rfl
 have hP1_vl : P₁.v ((finRotate (k + 1)).symm 0) = d := by
  have hlast : (finRotate (k + 1)).symm 0 = Fin.last k := by
   rw [← finRotate_last (n := k),Equiv.symm_apply_apply]
  rw [hlast];rfl
 rcases sRt_near_v P₁ 0 h1_sr with ⟨r₀,hr₀,hnear⟩
 rcases angle_in_exterior_arc hba_ne hda_ne hca_ne hpos1 hpos2 hpos with ⟨θ_c,hθ_c,hexp_c⟩
 let r := min (r₀ / 2) (‖c - a‖ / 2)
 have hr_pos : 0 < r := lt_min (by linarith) (div_pos (norm_pos_iff.mpr hca_ne) (by norm_num))
 have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 let q₂ := a + (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)
 have hq₂_sr : sRt P₁ q₂ = 0 := by
  have h := (hnear r hr_pos hr_lt).2 θ_c (by simpa only [hP1_v0,hP1_v1,hP1_vl] using hθ_c)
  simpa only [hP1_v0] using h.2
 have hq₂_open : q₂ ∈ openSegment ℝ c a := by
  rw [openSegment_symm,mem_oseg]
  refine ⟨r / ‖c - a‖,⟨div_pos hr_pos (norm_pos_iff.mpr hca_ne),
   (div_lt_one (norm_pos_iff.mpr hca_ne)).mpr
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [norm_pos_iff.mpr hca_ne]))⟩,?_⟩
  dsimp [q₂];rw [← hexp_c]
  simp only [ofReal_sub,ofReal_one,ofReal_div]
  ring
 have hP2_no_a : ∀ (j : Fin (n - k + 1)),j.val < n - k - 1 → a ∉ P₂.edge j := by
  intro j hj ha_mem
  have hne : j ≠ Fin.last (n - k) := fun h => by have := congrArg Fin.val h;simp at this;omega
  have hmem_l : a ∈ P₂.edge (Fin.last (n - k)) := by rw [← hP2_va];exact left_mem_segment ℝ _ _
  have hsub := P₂.simple j (Fin.last (n - k)) hne ⟨ha_mem,hmem_l⟩
  rcases hsub.1 with h1 | h2
  · have := congrArg Fin.val (P₂.inj (h1.symm.trans hP2_va.symm));simp at this;omega
  · have := congrArg Fin.val (P₂.inj (h2.symm.trans hP2_va.symm))
    rw [val_rot] at this;simp at this;split_ifs at this <;> omega
 have hP2_no_d : ∀ (j : Fin (n - k + 1)),1 ≤ j.val → j.val < n - k → d ∉ P₂.edge j := by
  intro j hj1 hjn hd_mem
  have hne : j ≠ 0 := fun h => by have := congrArg Fin.val h;simp only [Fin.val_zero] at this;omega
  have hmem_0 : d ∈ P₂.edge 0 := by rw [← hP2_vd];exact left_mem_segment ℝ _ _
  have hsub := P₂.simple j 0 hne ⟨hd_mem,hmem_0⟩
  rcases hsub.1 with h1 | h2
  · have := congrArg Fin.val (P₂.inj (h1.symm.trans hP2_vd.symm));simp only [Fin.val_zero] at this;omega
  · have := congrArg Fin.val (P₂.inj (h2.symm.trans hP2_vd.symm))
    rw [val_rot] at this;simp only [Fin.val_zero] at this;rw [if_neg (by omega)] at this;omega
 have hvert_zero : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjhi : j ≤ n - k - 1),sRt P₁ (P₂.v ⟨j,by omega⟩) = 0 := by
  intro j hj1 hjhi
  suffices ∀ (m : ℕ) (hm : m ≤ n - k - 2),sRt P₁ (P₂.v ⟨(n - k - 1) - m,by omega⟩) = 0 by
   have := this ((n - k - 1) - j) (by omega)
   rwa [show (⟨(n - k - 1) - ((n - k - 1) - j),by omega⟩ : Fin (n - k + 1)) = ⟨j,by omega⟩ from
    Fin.ext (by dsimp;omega)] at this
  intro m hm
  induction m with
  | zero =>
   have hidx : (⟨(n - k - 1) - 0,by omega⟩ : Fin (n - k + 1)) = ⟨n - k - 1,by omega⟩ := Fin.ext rfl
   rw [hidx,hP2_vc]
   have hrot_last : finRotate (n - k + 1) ⟨n - k - 1,by omega⟩ = Fin.last (n - k) := by
    ext;rw [val_rot];dsimp;rw [if_neg (by omega)];omega
   have hseg : ∀ w ∈ segment ℝ q₂ c,w ∉ P₁.bd := by
    intro w hw hbd1
    have hw_ca : w ∈ P₂.edge ⟨n - k - 1,by omega⟩ := by
     dsimp [SPoly.edge];rw [hP2_vc,hrot_last,hP2_va]
     exact (convex_segment c a).segment_subset (openSegment_subset_segment ℝ c a hq₂_open)
      (left_mem_segment ℝ c a) hw
    have hwa : w ≠ a := by
     rintro rfl
     rcases mem_oseg.mp hq₂_open with ⟨t0,⟨_,ht01⟩,hqeq⟩
     rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
     rw [← hqeq] at hweq
     have hcoef : ((1 - s) * (1 - t0) + s : ℝ) • (c - a) = 0 := by
      simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
       ofReal_mul] at hweq ⊢
      linear_combination hweq
     have hpos_c : 0 < (1 - s) * (1 - t0) + s := by nlinarith
     rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hca_ne h0]
    have hwd : w ≠ d := fun h => hP2_no_d ⟨n - k - 1,by omega⟩ (by dsimp;omega) (by dsimp;omega) (h ▸ hw_ca)
    exact hP2_edge_miss ⟨n - k - 1,by omega⟩ (by dsimp;omega) w hw_ca hwa hwd
     (hbd_inter w hbd1 (mem_iUnion.mpr ⟨_,hw_ca⟩))
   rw [sRt_seg P₁ hseg,hq₂_sr]
  | succ m ih =>
   have hprev := ih (by omega)
   set idx : Fin (n - k + 1) := ⟨n - k - 1 - (m + 1),by omega⟩
   have hrot_idx : finRotate (n - k + 1) idx = ⟨n - k - 1 - m,by omega⟩ := by
    ext;rw [val_rot];dsimp [idx];rw [if_neg (by omega)];omega
   have hseg : ∀ w ∈ segment ℝ (P₂.v idx) (P₂.v (finRotate (n - k + 1) idx)),w ∉ P₁.bd := by
    intro w hw hbd1
    have hwa : w ≠ a := fun h => hP2_no_a idx (by dsimp [idx];omega) (h ▸ hw)
    have hwd : w ≠ d := fun h => hP2_no_d idx (by dsimp [idx];omega) (by dsimp [idx];omega) (h ▸ hw)
    exact hP2_edge_miss idx (by dsimp [idx];omega) w hw hwa hwd
     (hbd_inter w hbd1 (mem_iUnion.mpr ⟨idx,hw⟩))
   rw [← sRt_seg P₁ hseg,hrot_idx,hprev]
 intro z hz hzd
 rcases mem_iUnion.mp hz with ⟨j,hj⟩
 have hjn : j.val < n - k := by
  by_contra hge;have hjeq : j = Fin.last (n - k) := Fin.ext (by simp;omega)
  subst hjeq;apply hzd;dsimp only [SPoly.edge] at hj
  rw [finRotate_last,hP2_va,hP2_vd] at hj;exact hj
 by_cases hj0 : j.val = 0
 · have hj_eq : j = 0 := Fin.ext hj0;subst hj_eq
   have hrot0 : finRotate (n - k + 1) 0 = ⟨1,by omega⟩ := rot_zero (by omega)
   have hseg : ∀ w ∈ segment ℝ z (P₂.v ⟨1,by omega⟩),w ∉ P₁.bd := by
    intro w hw hbd1
    have hw0 : w ∈ P₂.edge 0 := (convex_segment _ _).segment_subset hj
     (by rw [← hrot0];exact right_mem_segment ℝ _ _) hw
    have hwa : w ≠ a := fun h => hP2_no_a 0 (by simp;omega) (h ▸ hw0)
    have hwd : w ≠ d := by
     rintro rfl
     have hz_ne_d : z ≠ d := fun h => hzd (h ▸ right_mem_segment ℝ a d)
     have hv1_ne : P₂.v ⟨1,by omega⟩ ≠ d := fun h => by
      have := congrArg Fin.val (P₂.inj (h.trans hP2_vd.symm));simp at this
     rcases mem_seg.mp hj with ⟨t,⟨ht0,ht1⟩,hzeq⟩
     rw [hP2_vd,hrot0] at hzeq
     have ht_pos : 0 < t := by
      by_contra hle;have : t = 0 := le_antisymm (not_lt.mp hle) ht0
      rw [this] at hzeq;simp at hzeq;exact hz_ne_d hzeq.symm
     rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
     rw [← hzeq] at hweq
     have hcoef : ((1 - s) * t + s : ℝ) • (P₂.v ⟨1,by omega⟩ - d) = 0 := by
      simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
       ofReal_mul] at hweq ⊢
      linear_combination hweq
     have hpos_c : 0 < (1 - s) * t + s := by nlinarith
     rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hv1_ne (sub_eq_zero.mp h0)]
    exact hP2_edge_miss 0 (by simp;omega) w hw0 hwa hwd (hbd_inter w hbd1 (mem_iUnion.mpr ⟨0,hw0⟩))
   rw [← sRt_seg P₁ hseg,hvert_zero 1 le_rfl (by omega)]
 · have hj1 : 1 ≤ j.val := by omega
   have hseg : ∀ w ∈ segment ℝ z (P₂.v j),w ∉ P₁.bd := by
    intro w hw hbd1
    have hwj : w ∈ P₂.edge j := (convex_segment _ _).segment_subset hj (left_mem_segment ℝ _ _) hw
    have hwd : w ≠ d := fun h => hP2_no_d j hj1 hjn (h ▸ hwj)
    have hwa : w ≠ a := by
     rintro rfl
     by_cases hlast : j.val = n - k - 1
     · have hz_ne_a : z ≠ a := fun h => hzd (h ▸ left_mem_segment ℝ a d)
       have hrotj : finRotate (n - k + 1) j = Fin.last (n - k) := by
        ext;rw [val_rot];simp;rw [if_neg (by omega)];omega
       have hvj_ne : P₂.v j ≠ a := fun h => by
        have := congrArg Fin.val (P₂.inj (h.trans hP2_va.symm));simp at this;omega
       rcases mem_seg.mp hj with ⟨t,⟨ht0,ht1⟩,hzeq⟩
       rw [hrotj,hP2_va] at hzeq
       have ht_lt : t < 1 := by
        by_contra hge;have : t = 1 := le_antisymm ht1 (not_lt.mp hge)
        rw [this] at hzeq;simp at hzeq;exact hz_ne_a hzeq.symm
       rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
       rw [← hzeq] at hweq
       have hcoef : ((1 - s) * (1 - t) + s : ℝ) • (P₂.v j - a) = 0 := by
        simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
         ofReal_mul] at hweq ⊢
        linear_combination hweq
       have hpos_c : 0 < (1 - s) * (1 - t) + s := by nlinarith
       rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hvj_ne (sub_eq_zero.mp h0)]
     · exact hP2_no_a j (by omega) hwj
    exact hP2_edge_miss j hjn w hwj hwa hwd (hbd_inter w hbd1 (mem_iUnion.mpr ⟨j,hwj⟩))
   rw [← sRt_seg P₁ hseg]
   exact hvert_zero j.val hj1 (by omega)
private lemma spL_bd_r0 {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hpos1 : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨k,by omega⟩ - P.v 0))
  (hpos2 : 0 < cross (P.v ⟨k,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd)
  (h2_sr : ∀ p ∉ (P.spR k hk2 hkn hdiag).bd,
   sRt (P.spR k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spR k hk2 hkn hdiag) p = 1) :
  ∀ z ∈ (P.spL k hk2 hkn hdiag).bd,
   z ∉ segment ℝ (P.v 0) (P.v ⟨k,by omega⟩) →
   sRt (P.spR k hk2 hkn hdiag) z = 0 := by
 set P₁ := P.spL k hk2 hkn hdiag
 set P₂ := P.spR k hk2 hkn hdiag
 set a := P.v 0
 set b := P.v ⟨1,by omega⟩
 set c := P.v ⟨n - 1,by omega⟩
 set d := P.v ⟨k,by omega⟩
 have hba_ne : b - a ≠ 0 := by intro h;simp [h,cross] at hpos
 have hca_ne : c - a ≠ 0 := by intro h;simp [h,cross] at hpos
 have hda_ne : d - a ≠ 0 := by intro h;simp [h,cross] at hpos1
 rcases split_bd_inter_and_miss P k hk2 hkn hdiag with ⟨hbd_inter,_,hP1_edge_miss⟩
 have hP1_va : P₁.v 0 = a := rfl
 have hP1_vb : P₁.v ⟨1,by omega⟩ = b := rfl
 have hP1_vd : P₁.v (Fin.last k) = d := rfl
 have hP2_vl : P₂.v (Fin.last (n - k)) = a := by dsimp [P₂,SPoly.spR];rw [dif_neg (by simp)]
 have hP2_v0 : P₂.v (finRotate (n - k + 1) (Fin.last (n - k))) = d := by
  rw [finRotate_last];dsimp [P₂,SPoly.spR];simp only [show 0 < n - k by omega,↓reduceDIte];rfl
 have hP2_vp : P₂.v ((finRotate (n - k + 1)).symm (Fin.last (n - k))) = c := by
  have hlast : finRotate (n - k + 1) ⟨n - k - 1,by omega⟩ = Fin.last (n - k) := by
   ext;rw [val_rot];simp;rw [if_neg (by omega)];omega
  rw [← hlast,Equiv.symm_apply_apply]
  dsimp [P₂,SPoly.spR];rw [dif_pos (by omega)];congr 1;ext;dsimp;omega
 rcases sRt_near_v P₂ (Fin.last (n - k)) h2_sr with ⟨r₀,hr₀,hnear⟩
 have hcr_neg : cross (d - a) (b - a) < 0 := by
  have : cross (d - a) (b - a) = -cross (b - a) (d - a) := by dsimp [cross];ring
  linarith
 rcases angle_in_exterior_arc_neg hda_ne hca_ne hba_ne hpos2 hcr_neg with ⟨θ_b,hθ_b,hexp_b⟩
 let r := min (r₀ / 2) (‖b - a‖ / 2)
 have hr_pos : 0 < r := lt_min (by linarith) (div_pos (norm_pos_iff.mpr hba_ne) (by norm_num))
 have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 let q₁ := a + (r : ℂ) * Complex.exp ((θ_b : ℂ) * I)
 have hq₁_sr : sRt P₂ q₁ = 0 := by
  have h := (hnear r hr_pos hr_lt).2 θ_b (by simpa only [hP2_vl,hP2_v0,hP2_vp] using hθ_b)
  simpa only [hP2_vl] using h.2
 have hq₁_open : q₁ ∈ openSegment ℝ a b := by
  rw [mem_oseg]
  refine ⟨r / ‖b - a‖,⟨div_pos hr_pos (norm_pos_iff.mpr hba_ne),
   (div_lt_one (norm_pos_iff.mpr hba_ne)).mpr
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [norm_pos_iff.mpr hba_ne]))⟩,?_⟩
  dsimp [q₁];rw [← hexp_b]
  simp only [ofReal_sub,ofReal_one,ofReal_div]
  ring
 have hP1_no_a : ∀ (i : Fin (k + 1)),1 ≤ i.val → i.val < k → a ∉ P₁.edge i := by
  intro i hi1 hik ha_mem
  have hne : i ≠ 0 := fun h => by have := congrArg Fin.val h;simp only [Fin.val_zero] at this;omega
  have hmem_0 : a ∈ P₁.edge 0 := by rw [← hP1_va];exact left_mem_segment ℝ _ _
  have hsub := P₁.simple i 0 hne ⟨ha_mem,hmem_0⟩
  rcases hsub.1 with h1 | h2
  · have := congrArg Fin.val (P₁.inj (h1.symm.trans hP1_va.symm));simp only [Fin.val_zero] at this;omega
  · have := congrArg Fin.val (P₁.inj (h2.symm.trans hP1_va.symm))
    rw [val_rot] at this;simp only [Fin.val_zero] at this;rw [if_neg (by omega)] at this;omega
 have hP1_no_d : ∀ (i : Fin (k + 1)),i.val < k - 1 → d ∉ P₁.edge i := by
  intro i hi hd_mem
  have hne : i ≠ Fin.last k := fun h => by have := congrArg Fin.val h;simp at this;omega
  have hmem_l : d ∈ P₁.edge (Fin.last k) := by rw [← hP1_vd];exact left_mem_segment ℝ _ _
  have hsub := P₁.simple i (Fin.last k) hne ⟨hd_mem,hmem_l⟩
  rcases hsub.1 with h1 | h2
  · have := congrArg Fin.val (P₁.inj (h1.symm.trans hP1_vd.symm));simp at this;omega
  · have := congrArg Fin.val (P₁.inj (h2.symm.trans hP1_vd.symm))
    rw [val_rot] at this;simp at this;split_ifs at this <;> omega
 have hvert_zero : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjhi : j ≤ k - 1),sRt P₂ (P₁.v ⟨j,by omega⟩) = 0 := by
  intro j hj1 hjhi
  induction j with
  | zero => omega
  | succ m ih =>
   by_cases hm0 : m = 0
   · subst hm0
     rw [hP1_vb]
     have hrot0 : finRotate (k + 1) 0 = ⟨1,by omega⟩ := rot_zero (by omega)
     have hseg : ∀ w ∈ segment ℝ q₁ b,w ∉ P₂.bd := by
      intro w hw hbd2
      have hw0 : w ∈ P₁.edge 0 := by
       dsimp [SPoly.edge];rw [hrot0,hP1_va,hP1_vb]
       exact (convex_segment a b).segment_subset (openSegment_subset_segment ℝ a b hq₁_open)
        (right_mem_segment ℝ a b) hw
      have hwa : w ≠ a := by
       rintro rfl
       rcases mem_oseg.mp hq₁_open with ⟨t0,⟨ht00,_⟩,hqeq⟩
       rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
       rw [← hqeq] at hweq
       have hcoef : ((1 - s) * t0 + s : ℝ) • (b - a) = 0 := by
        simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
         ofReal_mul] at hweq ⊢
        linear_combination hweq
       have hpos_c : 0 < (1 - s) * t0 + s := by nlinarith
       rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hba_ne h0]
      have hwd : w ≠ d := fun h => hP1_no_d 0 (by simp;omega) (h ▸ hw0)
      exact hP1_edge_miss 0 (by simp;omega) w hw0 hwa hwd (hbd_inter w (mem_iUnion.mpr ⟨0,hw0⟩) hbd2)
     rw [sRt_seg P₂ hseg,hq₁_sr]
   · have hprev := ih (by omega) (by omega)
     set idx : Fin (k + 1) := ⟨m,by omega⟩
     have hrot_idx : finRotate (k + 1) idx = ⟨m + 1,by omega⟩ := by
      ext;rw [val_rot];dsimp [idx];rw [if_neg (by omega)]
     have hseg : ∀ w ∈ segment ℝ (P₁.v idx) (P₁.v (finRotate (k + 1) idx)),w ∉ P₂.bd := by
      intro w hw hbd2
      have hwa : w ≠ a := fun h => hP1_no_a idx (by dsimp [idx];omega) (by dsimp [idx];omega) (h ▸ hw)
      have hwd : w ≠ d := fun h => hP1_no_d idx (by dsimp [idx];omega) (h ▸ hw)
      exact hP1_edge_miss idx (by dsimp [idx];omega) w hw hwa hwd
       (hbd_inter w (mem_iUnion.mpr ⟨idx,hw⟩) hbd2)
     rw [← hrot_idx,sRt_seg P₂ hseg,hprev]
 intro z hz hzd
 rcases mem_iUnion.mp hz with ⟨i,hi⟩
 have hik : i.val < k := by
  by_contra hge;have hieq : i = Fin.last k := Fin.ext (by simp;omega)
  subst hieq;apply hzd;dsimp only [SPoly.edge] at hi
  rw [finRotate_last,segment_symm ℝ,hP1_va,hP1_vd] at hi;exact hi
 by_cases hi0 : i.val = 0
 · have hi_eq : i = 0 := Fin.ext hi0;subst hi_eq
   have hrot0 : finRotate (k + 1) 0 = ⟨1,by omega⟩ := rot_zero (by omega)
   have hseg : ∀ w ∈ segment ℝ z (P₁.v ⟨1,by omega⟩),w ∉ P₂.bd := by
    intro w hw hbd2
    have hw0 : w ∈ P₁.edge 0 := (convex_segment _ _).segment_subset hi
     (by rw [← hrot0];exact right_mem_segment ℝ _ _) hw
    have hwd : w ≠ d := fun h => hP1_no_d 0 (by simp;omega) (h ▸ hw0)
    have hwa : w ≠ a := by
     rintro rfl
     have hz_ne_a : z ≠ a := fun h => hzd (h ▸ left_mem_segment ℝ a d)
     rcases mem_seg.mp hi with ⟨t,⟨ht0,ht1⟩,hzeq⟩
     rw [hrot0,hP1_va,hP1_vb] at hzeq
     have ht_pos : 0 < t := by
      by_contra hle;have : t = 0 := le_antisymm (not_lt.mp hle) ht0
      rw [this] at hzeq;simp at hzeq;exact hz_ne_a hzeq.symm
     rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
     rw [hP1_vb,← hzeq] at hweq
     have hcoef : ((1 - s) * t + s : ℝ) • (b - a) = 0 := by
      simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
       ofReal_mul] at hweq ⊢
      linear_combination hweq
     have hpos_c : 0 < (1 - s) * t + s := by nlinarith
     rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hba_ne h0]
    exact hP1_edge_miss 0 (by simp;omega) w hw0 hwa hwd (hbd_inter w (mem_iUnion.mpr ⟨0,hw0⟩) hbd2)
   rw [← sRt_seg P₂ hseg,hvert_zero 1 le_rfl (by omega)]
 · have hi1 : 1 ≤ i.val := by omega
   have hseg : ∀ w ∈ segment ℝ z (P₁.v i),w ∉ P₂.bd := by
    intro w hw hbd2
    have hwi : w ∈ P₁.edge i := (convex_segment _ _).segment_subset hi (left_mem_segment ℝ _ _) hw
    have hwa : w ≠ a := fun h => hP1_no_a i hi1 hik (h ▸ hwi)
    have hwd : w ≠ d := by
     rintro rfl
     by_cases hlast : i.val = k - 1
     · have hz_ne_d : z ≠ d := fun h => hzd (h ▸ right_mem_segment ℝ a d)
       have hroti : finRotate (k + 1) i = Fin.last k := by
        ext;rw [val_rot];simp;rw [if_neg (by omega)];omega
       have hvi_ne : P₁.v i ≠ d := fun h => by
        have := congrArg Fin.val (P₁.inj (h.trans hP1_vd.symm));simp at this;omega
       rcases mem_seg.mp hi with ⟨t,⟨ht0,ht1⟩,hzeq⟩
       rw [hroti,hP1_vd] at hzeq
       have ht_lt : t < 1 := by
        by_contra hge;have : t = 1 := le_antisymm ht1 (not_lt.mp hge)
        rw [this] at hzeq;simp at hzeq;exact hz_ne_d hzeq.symm
       rcases mem_seg.mp hw with ⟨s,⟨hs0,hs1⟩,hweq⟩
       rw [← hzeq] at hweq
       have hcoef : ((1 - s) * (1 - t) + s : ℝ) • (P₁.v i - d) = 0 := by
        simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
         ofReal_mul] at hweq ⊢
        linear_combination hweq
       have hpos_c : 0 < (1 - s) * (1 - t) + s := by nlinarith
       rcases smul_eq_zero.mp hcoef with h0 | h0 <;> [linarith;exact hvi_ne (sub_eq_zero.mp h0)]
     · exact hP1_no_d i (by omega) hwi
    exact hP1_edge_miss i hik w hwi hwa hwd (hbd_inter w (mem_iUnion.mpr ⟨i,hwi⟩) hbd2)
   rw [← sRt_seg P₂ hseg]
   exact hvert_zero i.val hi1 (by omega)
private lemma simplePoly_ccw_diag_step {n : ℕ} [NeZero n] (P : SPoly n) (k : ℕ)
  (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
  (hpos : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hpos1 : 0 < cross (P.v ⟨1,by omega⟩ - P.v 0) (P.v ⟨k,by omega⟩ - P.v 0))
  (hpos2 : 0 < cross (P.v ⟨k,by omega⟩ - P.v 0) (P.v ⟨n - 1,by omega⟩ - P.v 0))
  (hdiag : ∀ q ∈ openSegment ℝ (P.v 0) (P.v ⟨k,by omega⟩),q ∉ P.bd)
  (h1_sum : ∑ i : Fin (k + 1),(P.spL k hk2 hkn hdiag).tAng i = 2 * π)
  (h1_sr : ∀ p ∉ (P.spL k hk2 hkn hdiag).bd,
   sRt (P.spL k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spL k hk2 hkn hdiag) p = 1)
  (h2_sum : ∑ i : Fin (n - k + 1),(P.spR k hk2 hkn hdiag).tAng i = 2 * π)
  (h2_sr : ∀ p ∉ (P.spR k hk2 hkn hdiag).bd,
   sRt (P.spR k hk2 hkn hdiag) p = 0 ∨
   sRt (P.spR k hk2 hkn hdiag) p = 1) :
  (∑ i : Fin n,P.tAng i = 2 * π) ∧
  (∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1) := by
 have h1_zero := spR_bd_l0 P k hk2 hkn hpos hpos1 hpos2 hdiag h1_sr
 have h2_zero := spL_bd_r0 P k hk2 hkn hpos hpos1 hpos2 hdiag h2_sr
 have hdisj := disj_int_split P k hk2 hkn hdiag h1_zero h2_zero
 exact sp_split_ccw P k hk2 hkn hdiag h1_sum h1_sr h2_sum h2_sr hdisj
private lemma sp_uml_aux :
  ∀ (n : ℕ) (hn3 : 3 ≤ n) (P : SPoly n),
   (∃ σ : ℤ,(σ = 1 ∨ σ = -1) ∧
    (∑ i : Fin n,P.tAng i = (σ : ℝ) * (2 * π)) ∧
    (∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = σ)) ∧
   ((∀ j : Fin n,(P.v j).im < (P.v ⟨0,by omega⟩).im ∨
     ((P.v j).im = (P.v ⟨0,by omega⟩).im ∧ (P.v j).re ≤ (P.v ⟨0,by omega⟩).re)) →
    0 < cross (P.v ⟨1,by omega⟩ - P.v ⟨0,by omega⟩) (P.v ⟨n - 1,by omega⟩ - P.v ⟨0,by omega⟩) →
    (∑ i : Fin n,P.tAng i = 2 * π) ∧
    (∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1)) := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro hn3 P
  have : NeZero n := ⟨by omega⟩
  have hpart2 : ∀ (Q : SPoly n),
    (∀ j : Fin n,(Q.v j).im < (Q.v 0).im ∨ ((Q.v j).im = (Q.v 0).im ∧ (Q.v j).re ≤ (Q.v 0).re)) →
    0 < cross (Q.v ⟨1,by omega⟩ - Q.v 0) (Q.v ⟨n - 1,by omega⟩ - Q.v 0) →
    (∑ i : Fin n,Q.tAng i = 2 * π) ∧
    (∀ p ∉ Q.bd,sRt Q p = 0 ∨ sRt Q p = 1) := by
   intro Q hlex hpos
   by_cases hn3' : n = 3
   · have htri := triangle_ccw_of_eq hn3' Q (by simpa [hn3'] using hpos)
     refine ⟨htri.1,fun p hp => ?_⟩
     by_cases hin : 0 < cross (Q.v ⟨1,by omega⟩ - Q.v ⟨0,by omega⟩) (p - Q.v ⟨0,by omega⟩) ∧
       0 < cross (Q.v ⟨2,by omega⟩ - Q.v ⟨1,by omega⟩) (p - Q.v ⟨1,by omega⟩) ∧
       0 < cross (Q.v ⟨0,by omega⟩ - Q.v ⟨2,by omega⟩) (p - Q.v ⟨2,by omega⟩)
     · exact Or.inr (htri.2.1 p hp hin)
     · exact Or.inl (htri.2.2 p hp hin)
   · have hn4 : 4 ≤ n := by omega
     rcases ex_split_diag Q hn4 hpos with ⟨hno_in,hbc⟩ | ⟨k,hk2,hkn,hpos1,hpos2,hdiag⟩
     · exact sp_ear_step Q hn4 hlex hpos hno_in hbc
        (fun R => (ih (n - 2 + 1) (by omega) (by omega) R).1)
     · set Q₁ := Q.spL k hk2 hkn hdiag
       set Q₂ := Q.spR k hk2 hkn hdiag
       have h1_ccw := (ih (k + 1) (by omega) (by omega) Q₁).2
        (fun j => hlex ⟨j.val,by omega⟩)
        (by
         have h1v : Q₁.v ⟨1,by omega⟩ = Q.v ⟨1,by omega⟩ := rfl
         have hkv : Q₁.v ⟨k + 1 - 1,by omega⟩ = Q.v ⟨k,by omega⟩ := rfl
         have h0v : Q₁.v ⟨0,by omega⟩ = Q.v 0 := rfl
         rw [h1v,hkv,h0v];exact hpos1)
       set Q₂' := Q₂.shift (n - k)
       have hQ₂'_v : ∀ j : Fin (n - k + 1),
         Q₂'.v j = Q₂.v ⟨(j.val + (n - k)) % (n - k + 1),Nat.mod_lt _ (by omega)⟩ := fun j => by
        dsimp [Q₂',SPoly.shift];congr 1;ext;exact val_finRotate_pow (n - k) j
       have hQ₂'0 : Q₂'.v ⟨0,by omega⟩ = Q.v 0 := by
        rw [hQ₂'_v];dsimp [Q₂,SPoly.spR]
        rw [dif_neg (by rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)];omega)]
       have hQ₂'1 : Q₂'.v ⟨1,by omega⟩ = Q.v ⟨k,by omega⟩ := by
        rw [hQ₂'_v];dsimp [Q₂,SPoly.spR]
        have hm : (1 + (n - k)) % (n - k + 1) = 0 := by
         rw [show 1 + (n - k) = n - k + 1 by omega,Nat.mod_self]
        rw [dif_pos (by omega)]
        congr 1;ext;dsimp;omega
       have hQ₂'L : Q₂'.v ⟨n - k + 1 - 1,by omega⟩ = Q.v ⟨n - 1,by omega⟩ := by
        rw [hQ₂'_v];dsimp [Q₂,SPoly.spR]
        have hm : (n - k + (n - k)) % (n - k + 1) = n - k - 1 := by
         have h1 : n - k + (n - k) = (n - k - 1) + (n - k + 1) := by omega
         rw [h1,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        rw [dif_pos (by rw [hm];omega)]
        congr 1;ext;dsimp;rw [hm];omega
       have h2'_lex : ∀ j : Fin (n - k + 1),(Q₂'.v j).im < (Q₂'.v ⟨0,by omega⟩).im ∨
         ((Q₂'.v j).im = (Q₂'.v ⟨0,by omega⟩).im ∧ (Q₂'.v j).re ≤ (Q₂'.v ⟨0,by omega⟩).re) := by
        intro j;rw [hQ₂'0,hQ₂'_v]
        dsimp [Q₂,SPoly.spR];split_ifs with hlt
        · exact hlex _
        · exact Or.inr ⟨rfl,le_rfl⟩
       have h2'_ccw := (ih (n - k + 1) (by omega) (by omega) Q₂').2 h2'_lex
        (by rw [hQ₂'0,hQ₂'1,hQ₂'L];exact hpos2)
       have h2_sum : ∑ i : Fin (n - k + 1),Q₂.tAng i = 2 * π := by
        rw [← Q₂.sum_turnAngle_shift (n - k)];exact h2'_ccw.1
       have h2_sr : ∀ p ∉ Q₂.bd,sRt Q₂ p = 0 ∨ sRt Q₂ p = 1 := fun p hp => by
        rw [← signedRight_shift Q₂ (n - k) p]
        exact h2'_ccw.2 p (by rwa [Q₂.boundary_shift (n - k)])
       exact simplePoly_ccw_diag_step Q k hk2 hkn hpos hpos1 hpos2 hdiag h1_ccw.1 h1_ccw.2 h2_sum h2_sr
  refine ⟨?_,hpart2 P⟩
  rcases exists_lexMax_vertex P with ⟨i₀,hi₀⟩
  set Q := P.shift i₀.val
  have hQ_v : ∀ j : Fin n,Q.v j = P.v ⟨(j.val + i₀.val) % n,Nat.mod_lt _ (by omega)⟩ := fun j => by
   dsimp [Q,SPoly.shift];congr 1;ext;exact val_finRotate_pow i₀.val j
  have hQ0 : Q.v 0 = P.v i₀ := by
   rw [hQ_v];congr 1;ext;simp [Nat.mod_eq_of_lt i₀.isLt]
  have hQ_lex : ∀ j : Fin n,(Q.v j).im < (Q.v 0).im ∨ ((Q.v j).im = (Q.v 0).im ∧ (Q.v j).re ≤ (Q.v 0).re) := by
   intro j;rw [hQ0,hQ_v];exact hi₀ _
  have hcr_ne : cross (Q.v ⟨1,by omega⟩ - Q.v 0) (Q.v ⟨n - 1,by omega⟩ - Q.v 0) ≠ 0 := by
   intro hcr0
   set u1 := Q.v ⟨1,by omega⟩ - Q.v 0
   set u2 := Q.v ⟨n - 1,by omega⟩ - Q.v 0
   have hu1_ne : u1 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congrArg Fin.val (Q.inj h);simp at this
   have hu2_ne : u2 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := congrArg Fin.val (Q.inj h);simp at this;omega
   have hu1_neg : u1.im < 0 ∨ (u1.im = 0 ∧ u1.re < 0) := by
    rcases hQ_lex ⟨1,by omega⟩ with hlt | ⟨heq,hle⟩
    · exact Or.inl (by dsimp [u1];linarith)
    · refine Or.inr ⟨by dsimp [u1];linarith,lt_of_le_of_ne (by dsimp [u1];linarith) fun hre => hu1_ne ?_⟩
      exact Complex.ext hre (by dsimp [u1];linarith)
   have hu2_neg : u2.im < 0 ∨ (u2.im = 0 ∧ u2.re < 0) := by
    rcases hQ_lex ⟨n - 1,by omega⟩ with hlt | ⟨heq,hle⟩
    · exact Or.inl (by dsimp [u2];linarith)
    · refine Or.inr ⟨by dsimp [u2];linarith,lt_of_le_of_ne (by dsimp [u2];linarith) fun hre => hu2_ne ?_⟩
      exact Complex.ext hre (by dsimp [u2];linarith)
   have hpos_c : ∃ c : ℝ,0 < c ∧ u1 = (c : ℂ) * u2 := by
    rcases hu2_neg with h2im | ⟨h2im,h2re⟩
    · rcases hu1_neg with h1im | ⟨h1im,h1re⟩
      · refine ⟨u1.im / u2.im,div_pos_of_neg_of_neg h1im h2im,Complex.ext ?_ ?_⟩
        · dsimp [cross] at hcr0;simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
          field_simp [h2im.ne];linarith
        · simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
          exact (div_mul_cancel₀ _ h2im.ne).symm
      · dsimp [cross] at hcr0;rw [h1im] at hcr0;nlinarith
    · rcases hu1_neg with h1im | ⟨h1im,h1re⟩
      · dsimp [cross] at hcr0;rw [h2im] at hcr0;nlinarith
      · refine ⟨u1.re / u2.re,div_pos_of_neg_of_neg h1re h2re,Complex.ext ?_ ?_⟩
        · simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
          exact (div_mul_cancel₀ _ h2re.ne).symm
        · simp [h1im,h2im]
   rcases hpos_c with ⟨c,hc,hceq⟩
   have hrot0 : finRotate n 0 = ⟨1,by omega⟩ := rot_zero (by omega)
   have hsym0 : (finRotate n).symm 0 = ⟨n - 1,by omega⟩ := by
    have hlast : finRotate n ⟨n - 1,by omega⟩ = 0 := by
     ext;rw [val_rot];dsimp only;simp only [Fin.val_zero];rw [if_pos (by omega)]
    rw [← hlast,Equiv.symm_apply_apply]
   apply not_neg_consec Q 0 c hc
   rw [hrot0,hsym0];linear_combination hceq
  rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
  · set R := Q.rev.shift (n - 1)
    have hR_v : ∀ j : Fin n,R.v j = Q.v ⟨n - 1 - ((j.val + (n - 1)) % n),by omega⟩ := fun j => by
     dsimp [R,SPoly.shift,SPoly.rev];congr 1;ext
     rw [Fin.val_rev,val_finRotate_pow];dsimp;omega
    have hR0 : R.v 0 = Q.v 0 := by
     rw [hR_v];congr 1;ext;simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    have hR1 : R.v ⟨1,by omega⟩ = Q.v ⟨n - 1,by omega⟩ := by
     rw [hR_v];congr 1;ext;dsimp only
     rw [show 1 + (n - 1) = n by omega,Nat.mod_self];omega
    have hRL : R.v ⟨n - 1,by omega⟩ = Q.v ⟨1,by omega⟩ := by
     rw [hR_v];congr 1;ext;dsimp only
     have hm : (n - 1 + (n - 1)) % n = n - 2 := by
      rw [show n - 1 + (n - 1) = (n - 2) + n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
     rw [hm];omega
    have hR_lex : ∀ j : Fin n,(R.v j).im < (R.v 0).im ∨ ((R.v j).im = (R.v 0).im ∧ (R.v j).re ≤ (R.v 0).re) := by
     intro j;rw [hR0,hR_v];exact hQ_lex _
    have hR_pos : 0 < cross (R.v ⟨1,by omega⟩ - R.v 0) (R.v ⟨n - 1,by omega⟩ - R.v 0) := by
     rw [hR0,hR1,hRL]
     have : cross (Q.v ⟨n - 1,by omega⟩ - Q.v 0) (Q.v ⟨1,by omega⟩ - Q.v 0) =
       -cross (Q.v ⟨1,by omega⟩ - Q.v 0) (Q.v ⟨n - 1,by omega⟩ - Q.v 0) := by dsimp [cross];ring
     linarith
    have hR_ccw := hpart2 R hR_lex hR_pos
    refine ⟨-1,Or.inr rfl,?_,?_⟩
    · have h1 := hR_ccw.1
      rw [Q.rev.sum_turnAngle_shift (n - 1),Q.sum_turnAngle_rev,P.sum_turnAngle_shift i₀.val] at h1
      push_cast;linarith
    · intro p hp
      have hpR : p ∉ R.bd := by
       rw [Q.rev.boundary_shift (n - 1),Q.boundary_rev,P.boundary_shift i₀.val];exact hp
      have hsr := hR_ccw.2 p hpR
      rw [signedRight_shift,signedRight_rev,signedRight_shift] at hsr
      omega
  · have hQ_ccw := hpart2 Q hQ_lex hpos
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · rw [← P.sum_turnAngle_shift i₀.val]
      change ∑ i : Fin n,Q.tAng i = ((1 : ℤ) : ℝ) * (2 * π)
      rw [hQ_ccw.1];simp
    · intro p hp
      rw [← signedRight_shift P i₀.val p]
      exact hQ_ccw.2 p (by rwa [P.boundary_shift i₀.val])
private lemma simplePoly_orient_umlaufsatz {n : ℕ} (P : SPoly n) :
  ∃ Q : SPoly n,(Q = P ∨ Q = P.rev) ∧
   (∑ i : Fin n,Q.tAng i = 2 * π) ∧
   (∀ p ∉ Q.bd,sRt Q p = 0 ∨ sRt Q p = 1) := by
 rcases (sp_uml_aux n P.hn P).1 with ⟨σ,rfl | rfl,hsum,hsr⟩
 · exact ⟨P,Or.inl rfl,by simpa using hsum,hsr⟩
 · refine ⟨P.rev,Or.inr rfl,?_,?_⟩
   · rw [P.sum_turnAngle_rev,hsum];push_cast;ring
   · intro p hp
     rw [signedRight_rev]
     have := hsr p (by rwa [P.boundary_rev] at hp)
     omega
private lemma signedRight_rot_eq_of_eq {n : ℕ} (P : SPoly n) {u₁ u₂ : ℂ}
  (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (heq : u₁ = u₂) (p : ℂ) :
  sRt (P.rot u₁ hu₁) (u₁ * p) = sRt (P.rot u₂ hu₂) (u₂ * p) := by
 subst heq;rfl
private lemma signedRight_rot_unit_inv {n : ℕ} (P : SPoly n) {u : ℂ} (hu_norm : ‖u‖ = 1)
  {p : ℂ} (hp : p ∉ P.bd) :
  sRt (P.rot u⁻¹ (inv_ne_zero (by intro h;rw [h,norm_zero] at hu_norm;norm_num at hu_norm)))
   (u⁻¹ * p) = sRt P p := by
 have hu_ne : u ≠ 0 := by intro h;rw [h,norm_zero] at hu_norm;norm_num at hu_norm
 have hu_exp : u⁻¹ = Complex.exp (((-arg u : ℝ) : ℂ) * I) := by
  have h1 := norm_mul_exp_arg_mul_I u
  rw [hu_norm,ofReal_one,one_mul] at h1
  apply mul_left_cancel₀ hu_ne
  rw [mul_inv_cancel₀ hu_ne]
  conv_rhs => lhs;rw [← h1]
  rw [← Complex.exp_add]
  have h0 : (arg u : ℂ) * I + ((-arg u : ℝ) : ℂ) * I = 0 := by
   push_cast;ring
  rw [h0,Complex.exp_zero]
 rw [signedRight_rot_eq_of_eq P _ (Complex.exp_ne_zero _) hu_exp p]
 exact signedRight_rot_eq P hp (-arg u)
private lemma ray_alt_ccw {n : ℕ} (P : SPoly n)
  (hccw : ∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1)
  (h0_not : (0 : ℂ) ∉ P.bd)
  (u : ℂ) (hu_norm : ‖u‖ = 1) (hgen : ∀ i : Fin n,cross u (P.v i) ≠ 0) :
  let σ : Fin n → ℤ := fun i =>
   if cross u (P.v i) < 0 ∧ 0 < cross u (P.v (finRotate n i)) ∧ 0 < cross (P.v i) (P.v (finRotate n i)) then 1
   else if cross u (P.v (finRotate n i)) < 0 ∧ 0 < cross u (P.v i) ∧ cross (P.v i) (P.v (finRotate n i)) < 0 then -1
   else 0
  let active : Finset (Fin n) := Finset.univ.filter fun i => σ i ≠ 0
  let rad : Fin n → ℝ := fun i =>
   cross (P.v i) (P.v (finRotate n i)) / (cross u (P.v (finRotate n i)) - cross u (P.v i))
  (∑ i ∈ active,σ i = sRt P 0) ∧
  (∀ i ∈ active,0 < rad i ∧ (rad i) • u ∈ openSegment ℝ (P.v i) (P.v (finRotate n i))) ∧
  (∀ i ∈ active,∀ j ∈ active,i ≠ j → rad i ≠ rad j) ∧
  (∀ i ∈ active,
   (σ i = 1 ↔ Even (active.filter fun j => rad i < rad j).card) ∧
   (σ i = -1 ↔ Odd (active.filter fun j => rad i < rad j).card) ∧
   (∑ j ∈ active.filter (fun j => rad i < rad j),σ j = if σ i = 1 then 0 else 1)) ∧
  (sRt P 0 = 1 ↔ Odd active.card) := by
 dsimp only
 set σ : Fin n → ℤ := fun i =>
  if cross u (P.v i) < 0 ∧ 0 < cross u (P.v (finRotate n i)) ∧ 0 < cross (P.v i) (P.v (finRotate n i)) then 1
  else if cross u (P.v (finRotate n i)) < 0 ∧ 0 < cross u (P.v i) ∧ cross (P.v i) (P.v (finRotate n i)) < 0 then -1
  else 0
 set active : Finset (Fin n) := Finset.univ.filter fun i => σ i ≠ 0
 set rad : Fin n → ℝ := fun i =>
  cross (P.v i) (P.v (finRotate n i)) / (cross u (P.v (finRotate n i)) - cross u (P.v i))
 have hu_ne : u ≠ 0 := by intro h;rw [h,norm_zero] at hu_norm;norm_num at hu_norm
 have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
  have h1 : normSq u = 1 := by rw [normSq_eq_norm_sq,hu_norm];norm_num
  rw [normSq_apply] at h1;linarith
 have hu_inv : u⁻¹ = starRingEnd ℂ u := by
  rw [inv_def,normSq_eq_norm_sq,hu_norm];simp
 have hrot_im : ∀ z : ℂ,(u⁻¹ * z).im = cross u z := fun z => by
  rw [hu_inv];dsimp [cross];simp [mul_im];ring
 have hrot_re : ∀ z : ℂ,(u⁻¹ * z).re = dot u z := fun z => by
  rw [hu_inv];dsimp [dot];simp [mul_re]
 have hrot_smul_re : ∀ (c : ℝ) (z : ℂ),(u⁻¹ * (c • z)).re = c * dot u z := fun c z => by
  rw [real_smul,mul_left_comm,mul_re,ofReal_re,ofReal_im,
   zero_mul,sub_zero,hrot_re]
 have hrot_smul_im : ∀ (c : ℝ) (z : ℂ),(u⁻¹ * (c • z)).im = c * cross u z := fun c z => by
  rw [real_smul,mul_left_comm,mul_im,ofReal_re,ofReal_im,
   zero_mul,add_zero,hrot_im]
 have hrot_cr : ∀ a b : ℂ,cross (u⁻¹ * a) (u⁻¹ * b) = cross a b := fun a b => by
  rw [hu_inv];dsimp [cross];simp only [mul_re,mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination (a.re * b.im - a.im * b.re) * hu_sq
 have hrot_cr_r : ∀ (a b : ℂ) (r : ℝ),
   cross (u⁻¹ * b - u⁻¹ * a) ((r : ℂ) - u⁻¹ * a) = cross a b - r * (cross u b - cross u a) := fun a b r => by
  have h1 : u⁻¹ * b - u⁻¹ * a = u⁻¹ * (b - a) := by ring
  have h2 : (r : ℂ) - u⁻¹ * a = u⁻¹ * ((r : ℂ) * u - a) := by
   rw [mul_sub,← mul_assoc,mul_comm u⁻¹ (r : ℂ),mul_assoc,inv_mul_cancel₀ hu_ne,mul_one]
  rw [h1,h2,hrot_cr]
  dsimp [cross];simp only [mul_re,mul_im,
   ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
 have hQ_ccw : ∀ r : ℝ,(r : ℂ) * u ∉ P.bd →
   sRt (P.rot u⁻¹ (inv_ne_zero hu_ne)) (r : ℂ) = 0 ∨
   sRt (P.rot u⁻¹ (inv_ne_zero hu_ne)) (r : ℂ) = 1 := by
  intro r hr
  have hmul : u⁻¹ * ((r : ℂ) * u) = (r : ℂ) := by
   rw [mul_left_comm,inv_mul_cancel₀ hu_ne,mul_one]
  rw [← hmul,signedRight_rot_unit_inv P hu_norm hr]
  exact hccw _ hr
 have hedge_eval : ∀ (i : Fin n) (r : ℝ),0 ≤ r → (i ∈ active → r ≠ rad i) →
   eSR (u⁻¹ * P.v i) (u⁻¹ * P.v (finRotate n i)) (r : ℂ) =
    if i ∈ active ∧ r < rad i then σ i else 0 := by
  intro i r hr0 hne
  set a := P.v i
  set b := P.v (finRotate n i)
  have ha_ne : cross u a ≠ 0 := hgen i
  have hb_ne : cross u b ≠ 0 := hgen (finRotate n i)
  dsimp only [eSR]
  rw [hrot_im a,hrot_im b,hrot_cr_r a b r,ofReal_im]
  by_cases h1 : cross u a < 0 ∧ 0 < cross u b
  · have hden_pos : 0 < cross u b - cross u a := by linarith
    have hnot2 : ¬ (cross u b ≤ 0 ∧ 0 < cross u a ∧ cross a b - r * (cross u b - cross u a) < 0) := by
     intro h;linarith
    rw [if_neg hnot2]
    by_cases hab : 0 < cross a b
    · have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
       dsimp [σ];rw [if_pos ⟨h1.1,h1.2,hab⟩];decide⟩
      have hσi : σ i = 1 := by dsimp [σ];rw [if_pos ⟨h1.1,h1.2,hab⟩]
      have hr_ne : r ≠ rad i := hne hi_act
      by_cases hlt : r < rad i
      · have hpos_cr : 0 < cross a b - r * (cross u b - cross u a) := by
         have := (lt_div_iff₀ hden_pos).mp hlt;linarith
        rw [if_pos ⟨h1.1.le,h1.2,hpos_cr⟩,if_pos ⟨hi_act,hlt⟩,hσi]
      · have hneg_cr : ¬ 0 < cross a b - r * (cross u b - cross u a) := by
         have hge : rad i < r := lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm
         have := (div_lt_iff₀ hden_pos).mp hge;linarith
        rw [if_neg (fun h => hneg_cr h.2.2),if_neg (fun h => hlt h.2)]
    · have hi_nact : i ∉ active := by
       simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
       dsimp [σ];rw [if_neg (fun h => hab h.2.2),if_neg (fun h => by linarith [h.1])]
      have hneg_cr : ¬ 0 < cross a b - r * (cross u b - cross u a) := by nlinarith
      rw [if_neg (fun h => hneg_cr h.2.2),if_neg (fun h => hi_nact h.1)]
  · by_cases h2 : cross u b < 0 ∧ 0 < cross u a
    · have hden_neg : cross u b - cross u a < 0 := by linarith
      have hnot1 : ¬ (cross u a ≤ 0 ∧ 0 < cross u b ∧ 0 < cross a b - r * (cross u b - cross u a)) := by
       intro h;linarith
      rw [if_neg hnot1]
      by_cases hab : cross a b < 0
      · have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
         dsimp [σ];rw [if_neg (fun h => by linarith [h.1]),if_pos ⟨h2.1,h2.2,hab⟩];decide⟩
        have hσi : σ i = -1 := by
         dsimp [σ];rw [if_neg (fun h => by linarith [h.1]),if_pos ⟨h2.1,h2.2,hab⟩]
        have hr_ne : r ≠ rad i := hne hi_act
        have hrad_neg : rad i = (-cross a b) / (cross u a - cross u b) := by
         dsimp [rad,a,b];rw [← neg_div_neg_eq];congr 1;ring
        by_cases hlt : r < rad i
        · have hneg_cr : cross a b - r * (cross u b - cross u a) < 0 := by
           have h1' : r < (-cross a b) / (cross u a - cross u b) := hrad_neg ▸ hlt
           have := (lt_div_iff₀ (show 0 < cross u a - cross u b by linarith)).mp h1'
           linarith
          rw [if_pos ⟨h2.1.le,h2.2,hneg_cr⟩,if_pos ⟨hi_act,hlt⟩,hσi]
        · have hpos_cr : ¬ cross a b - r * (cross u b - cross u a) < 0 := by
           have hge : (-cross a b) / (cross u a - cross u b) < r :=
            hrad_neg ▸ lt_of_le_of_ne (not_lt.mp hlt) hr_ne.symm
           have := (div_lt_iff₀ (show 0 < cross u a - cross u b by linarith)).mp hge
           linarith
          rw [if_neg (fun h => hpos_cr h.2.2),if_neg (fun h => hlt h.2)]
      · have hi_nact : i ∉ active := by
         simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
         dsimp [σ];rw [if_neg (fun h => by linarith [h.1]),if_neg (fun h => hab h.2.2)]
        have hpos_cr : ¬ cross a b - r * (cross u b - cross u a) < 0 := by nlinarith
        rw [if_neg (fun h => hpos_cr h.2.2),if_neg (fun h => hi_nact h.1)]
    · have hnot1 : ¬ (cross u a ≤ 0 ∧ 0 < cross u b ∧ 0 < cross a b - r * (cross u b - cross u a)) := fun h =>
       h1 ⟨lt_of_le_of_ne h.1 ha_ne,h.2.1⟩
      have hnot2 : ¬ (cross u b ≤ 0 ∧ 0 < cross u a ∧ cross a b - r * (cross u b - cross u a) < 0) := fun h =>
       h2 ⟨lt_of_le_of_ne h.1 hb_ne,h.2.1⟩
      have hi_nact : i ∉ active := by
       simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,not_not]
       dsimp [σ];rw [if_neg (fun h => h1 ⟨h.1,h.2.1⟩),if_neg (fun h => h2 ⟨h.1,h.2.1⟩)]
      rw [if_neg hnot1,if_neg hnot2,if_neg (fun h => hi_nact h.1)]
 have hact_prop : ∀ i ∈ active,0 < rad i ∧ (rad i) • u ∈ openSegment ℝ (P.v i) (P.v (finRotate n i)) := by
  intro i hi
  have hσ_ne : σ i ≠ 0 := (Finset.mem_filter.mp hi).2
  set a := P.v i;set b := P.v (finRotate n i)
  have hcases : (cross u a < 0 ∧ 0 < cross u b ∧ 0 < cross a b) ∨
    (cross u b < 0 ∧ 0 < cross u a ∧ cross a b < 0) := by
   dsimp [σ] at hσ_ne;split_ifs at hσ_ne with h1 h2
   · exact Or.inl h1
   · exact Or.inr h2
   · exact absurd rfl hσ_ne
  have hrad_pos : 0 < rad i := by
   dsimp [rad];rcases hcases with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
   · exact div_pos h3 (by linarith)
   · exact div_pos_of_neg_of_neg h3 (by linarith)
  refine ⟨hrad_pos,?_⟩
  rw [mem_oseg]
  let t := (-cross u a) / (cross u b - cross u a)
  have ht0 : 0 < t := by
   dsimp [t];rcases hcases with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩
   · exact div_pos (by linarith) (by linarith)
   · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have ht1 : t < 1 := by
   dsimp [t];rcases hcases with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩
   · rw [div_lt_one (by linarith)];linarith
   · rw [← neg_div_neg_eq,div_lt_one (by linarith)];linarith
  refine ⟨t,⟨ht0,ht1⟩,?_⟩
  have hden_ne : cross u b - cross u a ≠ 0 := by
   rcases hcases with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩ <;> linarith
  apply mul_left_cancel₀ (inv_ne_zero hu_ne)
  apply Complex.ext
  · have h1 : (u⁻¹ * ((1 - t) • a + t • b)).re = (1 - t) * dot u a + t * dot u b := by
     rw [mul_add,add_re,hrot_smul_re,hrot_smul_re]
    have h2 : (u⁻¹ * ((rad i) • u)).re = rad i := by
     rw [real_smul,mul_left_comm,inv_mul_cancel₀ hu_ne,mul_one,ofReal_re]
    rw [h1,h2];dsimp [t,rad,a,b] at hden_ne ⊢;field_simp [hden_ne]
    dsimp [dot,cross]
    linear_combination ((P.v i).re * (P.v (finRotate n i)).im - (P.v i).im * (P.v (finRotate n i)).re) * hu_sq
  · have h1 : (u⁻¹ * ((1 - t) • a + t • b)).im = (1 - t) * cross u a + t * cross u b := by
     rw [mul_add,add_im,hrot_smul_im,hrot_smul_im]
    have h2 : (u⁻¹ * ((rad i) • u)).im = 0 := by
     rw [real_smul,mul_left_comm,inv_mul_cancel₀ hu_ne,mul_one,ofReal_im]
    rw [h1,h2];dsimp [t];field_simp [hden_ne];ring
 have hrad_inj : ∀ i ∈ active,∀ j ∈ active,i ≠ j → rad i ≠ rad j := by
  intro i hi j hj hij heq
  have hi_o := (hact_prop i hi).2
  have hj_o := (hact_prop j hj).2
  rw [heq] at hi_o
  have hsub := P.simple i j hij ⟨openSegment_subset_segment ℝ _ _ hi_o,openSegment_subset_segment ℝ _ _ hj_o⟩
  rcases hsub.1 with h1 | h2
  · exact hgen i (by rw [← h1];dsimp [cross];simp;ring)
  · exact hgen (finRotate n i) (by rw [← h2];dsimp [cross];simp;ring)
 have hnot_bd_of_ne : ∀ r : ℝ,0 ≤ r → (∀ i ∈ active,r ≠ rad i) → (r : ℂ) * u ∉ P.bd := by
  intro r hr0 hne hmem
  by_cases hr : r = 0
  · rw [hr,ofReal_zero,zero_mul] at hmem;exact h0_not hmem
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    rcases mem_iUnion.mp hmem with ⟨i,hi⟩
    rcases mem_seg.mp hi with ⟨t,⟨ht0,ht1⟩,hteq⟩
    have hcross0 : (1 - t) * cross u (P.v i) + t * cross u (P.v (finRotate n i)) = 0 := by
     have h1 : (u⁻¹ * ((1 - t) • P.v i + t • P.v (finRotate n i))).im =
       (1 - t) * cross u (P.v i) + t * cross u (P.v (finRotate n i)) := by
      rw [mul_add,add_im,hrot_smul_im,hrot_smul_im]
     have h2 : (u⁻¹ * ((r : ℂ) * u)).im = 0 := by
      rw [mul_left_comm,inv_mul_cancel₀ hu_ne,mul_one,ofReal_im]
     rw [← h1,hteq,h2]
    have hre_eq : (1 - t) * dot u (P.v i) + t * dot u (P.v (finRotate n i)) = r := by
     have h1 : (u⁻¹ * ((1 - t) • P.v i + t • P.v (finRotate n i))).re =
       (1 - t) * dot u (P.v i) + t * dot u (P.v (finRotate n i)) := by
      rw [mul_add,add_re,hrot_smul_re,hrot_smul_re]
     have h2 : (u⁻¹ * ((r : ℂ) * u)).re = r := by
      rw [mul_left_comm,inv_mul_cancel₀ hu_ne,mul_one,ofReal_re]
     rw [← h1,hteq,h2]
    have ht_pos : 0 < t := by
     by_contra h;have ht' : t = 0 := le_antisymm (not_lt.mp h) ht0
     rw [ht'] at hcross0;simp only [sub_zero,one_mul,zero_mul,add_zero] at hcross0;exact hgen i hcross0
    have ht_lt1 : t < 1 := by
     by_contra h;have ht' : t = 1 := le_antisymm ht1 (not_lt.mp h)
     rw [ht'] at hcross0;simp only [sub_self,zero_mul,zero_add,one_mul] at hcross0;exact hgen (finRotate n i) hcross0
    have hden_ne : cross u (P.v (finRotate n i)) - cross u (P.v i) ≠ 0 := by
     intro h;have : cross u (P.v i) = 0 := by nlinarith
     exact hgen i this
    have ht_val : t = (-cross u (P.v i)) / (cross u (P.v (finRotate n i)) - cross u (P.v i)) := by
     field_simp [hden_ne];linarith
    have hr_eq : r = rad i := by
     rw [← hre_eq,ht_val];dsimp [rad];field_simp [hden_ne]
     dsimp [dot,cross]
     linear_combination ((P.v i).re * (P.v (finRotate n i)).im - (P.v i).im * (P.v (finRotate n i)).re) * hu_sq
    have hi_act : i ∈ active := by
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
     rcases lt_or_gt_of_ne (hgen i) with ha | ha <;> rcases lt_or_gt_of_ne (hgen (finRotate n i)) with hb | hb
     · nlinarith
     · have hab : 0 < cross (P.v i) (P.v (finRotate n i)) := by
        have := (div_pos_iff_of_pos_right (show 0 < cross u (P.v (finRotate n i)) - cross u (P.v i) by linarith)).mp
         (hr_eq ▸ hr_pos)
        exact this
       dsimp [σ];rw [if_pos ⟨ha,hb,hab⟩];decide
     · have hab : cross (P.v i) (P.v (finRotate n i)) < 0 := by
        have h1 : rad i = (-cross (P.v i) (P.v (finRotate n i))) / (cross u (P.v i) - cross u (P.v (finRotate n i))) := by
         dsimp [rad];rw [← neg_div_neg_eq];congr 1;ring
        have h2 := (div_pos_iff_of_pos_right (show 0 < cross u (P.v i) - cross u (P.v (finRotate n i)) by linarith)).mp
         (h1 ▸ hr_eq ▸ hr_pos)
        linarith
       dsimp [σ];rw [if_neg (fun h => by linarith [h.1]),if_pos ⟨hb,ha,hab⟩];decide
     · nlinarith
    exact hne i hi_act hr_eq
 have hS_eq : ∀ r : ℝ,0 ≤ r → (∀ i ∈ active,r ≠ rad i) →
   (∑ j ∈ active.filter (fun j => r < rad j),σ j) = sRt (P.rot u⁻¹ (inv_ne_zero hu_ne)) (r : ℂ) := by
  intro r hr0 hne
  dsimp only [sRt,SPoly.rot]
  have h1 : ∀ i : Fin n,eSR (u⁻¹ * P.v i) (u⁻¹ * P.v (finRotate n i)) (r : ℂ) =
    if i ∈ active ∧ r < rad i then σ i else 0 := fun i => hedge_eval i r hr0 (fun hi => hne i hi)
  simp_rw [h1,← Finset.sum_filter]
  congr 1;ext i;simp [active]
 have hsum0 : ∑ i ∈ active,σ i = sRt P 0 := by
  have h1 := hS_eq 0 le_rfl (fun i hi => (hact_prop i hi).1.ne)
  have hfilt : active.filter (fun j => 0 < rad j) = active :=
   Finset.filter_true_of_mem fun j hj => (hact_prop j hj).1
  rw [hfilt] at h1
  have hrot0 := signedRight_rot_unit_inv P hu_norm h0_not
  rw [mul_zero] at hrot0
  simpa [hrot0] using h1
 have hσ_pm : ∀ j ∈ active,σ j = 1 ∨ σ j = -1 := by
  intro j hj;have hne := (Finset.mem_filter.mp hj).2
  dsimp [σ] at hne ⊢;split_ifs at hne ⊢ <;> simp_all
 have hparity : ∀ S : Finset (Fin n),S ⊆ active →
   (Even (∑ j ∈ S,σ j) ↔ Even S.card) := by
  intro S hS
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
   rw [Finset.sum_insert has,Finset.card_insert_of_notMem has]
   have hsub : s ⊆ active := Finset.Subset.trans (Finset.subset_insert _ _) hS
   have ha : σ a = 1 ∨ σ a = -1 := hσ_pm a (hS (Finset.mem_insert_self _ _))
   have hih := ih hsub
   rcases ha with h1 | h1 <;> rw [h1] <;>
    simp [Int.even_add,Nat.even_add_one,hih]
 have halt : ∀ i ∈ active,
   (σ i = 1 ↔ Even (active.filter fun j => rad i < rad j).card) ∧
   (σ i = -1 ↔ Odd (active.filter fun j => rad i < rad j).card) ∧
   (∑ j ∈ active.filter (fun j => rad i < rad j),σ j = if σ i = 1 then 0 else 1) := by
  intro i hi
  set A := active.filter fun j => rad i < rad j
  set B := active.filter fun j => rad j < rad i
  have hhi : ∃ r_hi : ℝ,rad i < r_hi ∧ (∀ j ∈ A,r_hi < rad j) := by
   by_cases hA : A.Nonempty
   · rcases Finset.exists_min_image A rad hA with ⟨j₀,hj₀,hmin⟩
     have hlt : rad i < rad j₀ := (Finset.mem_filter.mp hj₀).2
     exact ⟨(rad i + rad j₀) / 2,by linarith,fun j hj => by linarith [hmin j hj]⟩
   · rw [Finset.not_nonempty_iff_eq_empty] at hA
     exact ⟨rad i + 1,by linarith,fun j hj => by rw [hA] at hj;simp at hj⟩
  have hlo : ∃ r_lo : ℝ,0 < r_lo ∧ r_lo < rad i ∧ (∀ j ∈ B,rad j < r_lo) := by
   by_cases hB : B.Nonempty
   · rcases Finset.exists_max_image B rad hB with ⟨j₀,hj₀,hmax⟩
     have hlt : rad j₀ < rad i := (Finset.mem_filter.mp hj₀).2
     have h0 : 0 < rad j₀ := (hact_prop j₀ (Finset.mem_filter.mp hj₀).1).1
     exact ⟨(rad j₀ + rad i) / 2,by linarith,by linarith,fun j hj => by linarith [hmax j hj]⟩
   · rw [Finset.not_nonempty_iff_eq_empty] at hB
     exact ⟨rad i / 2,div_pos (hact_prop i hi).1 (by norm_num),by linarith [(hact_prop i hi).1],
      fun j hj => by rw [hB] at hj;simp at hj⟩
  rcases hhi with ⟨r_hi,hri_hi,hA_hi⟩
  rcases hlo with ⟨r_lo,hrlo_pos,hrlo_lt,hB_lo⟩
  have hne_hi : ∀ j ∈ active,r_hi ≠ rad j := fun j hj heq => by
   by_cases hlt : rad i < rad j
   · linarith [hA_hi j (Finset.mem_filter.mpr ⟨hj,hlt⟩)]
   · linarith
  have hne_lo : ∀ j ∈ active,r_lo ≠ rad j := fun j hj heq => by
   by_cases hlt : rad j < rad i
   · linarith [hB_lo j (Finset.mem_filter.mpr ⟨hj,hlt⟩)]
   · linarith
  have hfilt_hi : active.filter (fun j => r_hi < rad j) = A := by
   ext j;simp only [A,Finset.mem_filter]
   constructor
   · rintro ⟨hj,hlt⟩;exact ⟨hj,lt_trans hri_hi hlt⟩
   · rintro ⟨hj,hlt⟩;exact ⟨hj,hA_hi j (Finset.mem_filter.mpr ⟨hj,hlt⟩)⟩
  have hfilt_lo : active.filter (fun j => r_lo < rad j) = insert i A := by
   ext j;simp only [A,Finset.mem_filter,Finset.mem_insert]
   constructor
   · rintro ⟨hj,hlt⟩
     by_cases hji : j = i
     · exact Or.inl hji
     · refine Or.inr ⟨hj,?_⟩
       rcases lt_or_gt_of_ne (hrad_inj i hi j hj (Ne.symm hji)) with h1 | h2
       · exact h1
       · exfalso;linarith [hB_lo j (Finset.mem_filter.mpr ⟨hj,h2⟩)]
   · rintro (rfl | ⟨hj,hlt⟩)
     · exact ⟨hi,hrlo_lt⟩
     · exact ⟨hj,lt_trans hrlo_lt hlt⟩
  have hi_not_A : i ∉ A := by simp [A]
  have hShi_val := hQ_ccw r_hi (hnot_bd_of_ne r_hi (by linarith [(hact_prop i hi).1]) hne_hi)
  have hSlo_val := hQ_ccw r_lo (hnot_bd_of_ne r_lo hrlo_pos.le hne_lo)
  rw [← hS_eq r_hi (by linarith [(hact_prop i hi).1]) hne_hi,hfilt_hi] at hShi_val
  rw [← hS_eq r_lo hrlo_pos.le hne_lo,hfilt_lo,Finset.sum_insert hi_not_A] at hSlo_val
  have hpm := hσ_pm i hi
  have hSA_eq : ∑ j ∈ A,σ j = if σ i = 1 then 0 else 1 := by
   rcases hpm with h1 | h1 <;> rw [h1] at hSlo_val ⊢ <;> simp <;> omega
  have hpar := hparity A (Finset.filter_subset _ _)
  refine ⟨?_,?_,hSA_eq⟩
  · constructor
    · intro h1;rw [h1] at hSA_eq;simp at hSA_eq;rw [← hpar,hSA_eq];exact Even.zero
    · intro hev;rw [← hpar] at hev
      rcases hpm with h1 | h1
      · exact h1
      · rw [h1] at hSA_eq;simp at hSA_eq;rw [hSA_eq] at hev;exact absurd hev (by decide)
  · constructor
    · intro h1;rw [h1] at hSA_eq;simp at hSA_eq
      rw [← Nat.not_even_iff_odd,← hpar,hSA_eq];decide
    · intro hodd
      rcases hpm with h1 | h1
      · rw [h1] at hSA_eq;simp at hSA_eq
        have hev : Even A.card := hpar.mp (by rw [hSA_eq];exact Even.zero)
        exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
      · exact h1
 refine ⟨hsum0,hact_prop,hrad_inj,halt,?_⟩
 have h0_val := hccw 0 h0_not
 have hpar := hparity active (Finset.Subset.refl _)
 rw [hsum0] at hpar
 constructor
 · intro h1;rw [← Nat.not_even_iff_odd,← hpar,h1];decide
 · intro hodd
   rcases h0_val with h0 | h1
   · exfalso;exact (Nat.not_even_iff_odd.mpr hodd) (hpar.mp (by rw [h0];exact Even.zero))
   · exact h1
private structure PPoly (n : ℕ) where
 P : SPoly n
 O : ℂ
 a : ℝ
 b : ℝ
 ha : 0 < a
 hb : 0 < b
 orig : Fin n → ℂ
 hv_eq : ∀ i,P.v i = diagMap a b O (orig i)
 horig_lt : ∀ i,‖orig i - O‖ < 1
 hunit : ∀ i,‖orig (finRotate n i) - orig i‖ = 1
 hdot : ∀ i,dot (P.v i) (P.v (finRotate n i)) < 0
 hcross : ∀ i j,i ≠ j → cross (P.v i) (P.v j) ≠ 0
 hsum_turn : ∑ i : Fin n,P.tAng i = 2 * π
 hccw : ∀ p ∉ P.bd,sRt P p = 0 ∨ sRt P p = 1
namespace PPoly
private abbrev v {n : ℕ} (G : PPoly n) (i : Fin n) : ℂ := G.P.v i
private abbrev prev {n : ℕ} (_G : PPoly n) (i : Fin n) : Fin n := (finRotate n).symm i
private abbrev isUp {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 0 < cross (G.v i) (G.v (finRotate n i))
private abbrev isLo {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 cross (G.v i) (G.v (finRotate n i)) < 0
private noncomputable def dTheta {n : ℕ} (G : PPoly n) (i : Fin n) : ℝ :=
 arg (G.v (finRotate n i) / G.v i)
private noncomputable def alpha {n : ℕ} (G : PPoly n) (i : Fin n) : ℝ :=
 arg ((G.v (finRotate n i) - G.v i) / G.v i)
private noncomputable def beta {n : ℕ} (G : PPoly n) (i : Fin n) : ℝ :=
 arg ((G.v (finRotate n i) - G.v i) / G.v (finRotate n i))
private abbrev isVU {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 G.isUp (G.prev i) ∧ G.isUp i
private abbrev isVL {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 G.isLo (G.prev i) ∧ G.isLo i
private abbrev isC {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 (G.isUp (G.prev i) ↔ ¬ G.isUp i) ∧ 0 < G.P.tAng i
private abbrev isR {n : ℕ} (G : PPoly n) (i : Fin n) : Prop :=
 (G.isUp (G.prev i) ↔ ¬ G.isUp i) ∧ G.P.tAng i < 0
private abbrev actAt {n : ℕ} (G : PPoly n) (u : ℂ) (e : Fin n) : Prop :=
 (cross u (G.v e) < 0 ∧ 0 < cross u (G.v (finRotate n e)) ∧ 0 < cross (G.v e) (G.v (finRotate n e))) ∨
 (cross u (G.v (finRotate n e)) < 0 ∧ 0 < cross u (G.v e) ∧ cross (G.v e) (G.v (finRotate n e)) < 0)
private noncomputable def rAt {n : ℕ} (G : PPoly n) (u : ℂ) (e : Fin n) : ℝ :=
 cross (G.v e) (G.v (finRotate n e)) / (cross u (G.v (finRotate n e)) - cross u (G.v e))
private lemma v_ne {n : ℕ} (G : PPoly n) (i : Fin n) : G.v i ≠ 0 := by
 intro h
 have hne : i ≠ finRotate n i := (rot_ne_self (by have := G.P.hn;omega) i).symm
 have hcr := G.hcross i (finRotate n i) hne
 change G.P.v i = 0 at h
 rw [h] at hcr;simp [cross] at hcr
private lemma cr_edge_ne {n : ℕ} (G : PPoly n) (i : Fin n) :
  cross (G.v i) (G.v (finRotate n i)) ≠ 0 :=
 G.hcross i (finRotate n i) (rot_ne_self (by have := G.P.hn;omega) i).symm
private lemma isLow_iff {n : ℕ} (G : PPoly n) (i : Fin n) :
  G.isLo i ↔ ¬ G.isUp i := by
 have hne := G.cr_edge_ne i
 constructor
 · intro h h';linarith
 · intro h;exact lt_of_le_of_ne (not_lt.mp h) hne
private lemma zero_not_bd {n : ℕ} (G : PPoly n) : (0 : ℂ) ∉ G.P.bd := by
 intro hmem
 rcases mem_iUnion.mp hmem with ⟨i,hi⟩
 rcases mem_seg.mp hi with ⟨t,⟨ht0,ht1⟩,hteq⟩
 have hne : t ≠ 0 := by
  intro h;rw [h] at hteq;simp at hteq;exact G.v_ne i hteq
 have hcr0 : cross (G.v i) ((1 - t) • G.v i + t • G.v (finRotate n i)) = 0 := by
  rw [hteq];simp [cross]
 have hcr1 : cross (G.v i) ((1 - t) • G.v i + t • G.v (finRotate n i)) =
   t * cross (G.v i) (G.v (finRotate n i)) := by
  dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 rw [hcr1] at hcr0
 rcases mul_eq_zero.mp hcr0 with h | h
 · exact hne h
 · exact G.cr_edge_ne i h
private lemma dTh_bds {n : ℕ} (G : PPoly n) (i : Fin n) :
  (G.isUp i → π / 2 < G.dTheta i ∧ G.dTheta i < π) ∧
  (G.isLo i → -π < G.dTheta i ∧ G.dTheta i < -(π / 2)) := by
 constructor
 · intro hU
   exact ⟨arg_div_gt_pi_div_two (G.hdot i) hU,(arg_div_pos hU).2⟩
 · intro hL
   exact ⟨(arg_div_neg hL).1,arg_div_lt_neg_pi_div_two (G.hdot i) hL⟩
private lemma alpha_sub_beta {n : ℕ} (G : PPoly n) (i : Fin n) :
  G.alpha i - G.beta i = G.dTheta i ∧
  (G.isUp i → 0 < G.alpha i ∧ G.alpha i < π ∧ 0 < G.beta i ∧ G.beta i < π) ∧
  (G.isLo i → -π < G.alpha i ∧ G.alpha i < 0 ∧ -π < G.beta i ∧ G.beta i < 0) := by
 set w1 := G.v i
 set w2 := G.v (finRotate n i)
 set u := w2 - w1
 have hw1 : w1 ≠ 0 := G.v_ne i
 have hw2 : w2 ≠ 0 := G.v_ne (finRotate n i)
 have hu : u ≠ 0 := sub_ne_zero.mpr (G.P.edge_ne i)
 have hcr1 : cross w1 u = cross w1 w2 := by dsimp [u,cross];ring
 have hcr2 : cross w2 u = cross w1 w2 := by dsimp [u,cross];ring
 have hU_ab : G.isUp i → 0 < G.alpha i ∧ G.alpha i < π ∧ 0 < G.beta i ∧ G.beta i < π := fun hU => by
  have hU' : 0 < cross w1 w2 := hU
  have h1 := arg_div_pos (hcr1.symm ▸ hU')
  have h2 := arg_div_pos (hcr2.symm ▸ hU')
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩
 have hL_ab : G.isLo i → -π < G.alpha i ∧ G.alpha i < 0 ∧ -π < G.beta i ∧ G.beta i < 0 := fun hL => by
  have hL' : cross w1 w2 < 0 := hL
  have h1 := arg_div_neg (hcr1.symm ▸ hL')
  have h2 := arg_div_neg (hcr2.symm ▸ hL')
  exact ⟨h1.1,h1.2,h2.1,h2.2⟩
 refine ⟨?_,hU_ab,hL_ab⟩
 have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
  intro z hz
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
 have h1 : Complex.exp (((G.alpha i - G.beta i - G.dTheta i : ℝ) : ℂ) * I) = 1 := by
  have hrew : (((G.alpha i - G.beta i - G.dTheta i : ℝ) : ℂ) * I) =
    (G.alpha i : ℂ) * I - (G.beta i : ℂ) * I - (G.dTheta i : ℂ) * I := by
   push_cast;ring
  have hn1 : (‖w1‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw1)
  have hn2 : (‖w2‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw2)
  have hnu : (‖u‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  rw [hrew,Complex.exp_sub,Complex.exp_sub]
  dsimp only [alpha,beta,dTheta]
  rw [hexp_eq (u / w1) (div_ne_zero hu hw1),hexp_eq (u / w2) (div_ne_zero hu hw2),
   hexp_eq (w2 / w1) (div_ne_zero hw2 hw1),norm_div,norm_div,norm_div]
  push_cast;field_simp [hn1,hn2,hnu,hw1,hw2,hu]
 rw [Complex.exp_eq_one_iff] at h1
 rcases h1 with ⟨k,hk⟩
 have hval : G.alpha i - G.beta i - G.dTheta i = k * (2 * π) := by
  have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
 have hk_bd : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
  rcases lt_or_gt_of_ne (G.cr_edge_ne i) with hL | hU
  · have hab := hL_ab hL;have hd := (G.dTh_bds i).2 hL
    exact ⟨by nlinarith only [hval,hab.1,hab.2.2.2,hd.2,pi_pos],
        by nlinarith only [hval,hab.2.1,hab.2.2.1,hd.1,pi_pos]⟩
  · have hab := hU_ab hU;have hd := (G.dTh_bds i).1 hU
    exact ⟨by nlinarith only [hval,hab.1,hab.2.2.2,hd.2,pi_pos],
        by nlinarith only [hval,hab.2.1,hab.2.2.1,hd.1,pi_pos]⟩
 have hk0 : k = 0 := by
  have h1' : (-1 : ℤ) < k := by exact_mod_cast hk_bd.1
  have h2' : k < 1 := by exact_mod_cast hk_bd.2
  omega
 rw [hk0] at hval;simp at hval;linarith
private lemma turnA_tele {n : ℕ} (G : PPoly n) :
  letI := Classical.decPred G.isUp
  letI := Classical.decPred G.isLo
  letI := Classical.decPred G.isVU
  letI := Classical.decPred G.isVL
  letI := Classical.decPred G.isC
  letI := Classical.decPred G.isR
  let U := (Finset.univ.filter G.isUp).card
  let L := (Finset.univ.filter G.isLo).card
  let VU := (Finset.univ.filter G.isVU).card
  let VL := (Finset.univ.filter G.isVL).card
  let C := (Finset.univ.filter G.isC).card
  let R := (Finset.univ.filter G.isR).card
  let m := (Finset.univ.filter fun i : Fin n => G.isUp (G.prev i) ∧ G.isLo i).card
  U + L = n ∧ C + R = 2 * m ∧ VU + m = U ∧ VL + m = L ∧
  2 * π - ∑ i : Fin n,G.dTheta i = π * ((C : ℝ) - (R : ℝ)) := by
 classical
 let U := (Finset.univ.filter G.isUp).card
 let L := (Finset.univ.filter G.isLo).card
 let VU := (Finset.univ.filter G.isVU).card
 let VL := (Finset.univ.filter G.isVL).card
 let C := (Finset.univ.filter G.isC).card
 let R := (Finset.univ.filter G.isR).card
 let Dset := Finset.univ.filter fun i : Fin n => G.isUp (G.prev i) ∧ G.isLo i
 let Bset := Finset.univ.filter fun i : Fin n => G.isLo (G.prev i) ∧ G.isUp i
 let m := Dset.card
 have hUL : U + L = n := by
  have hdisj : Disjoint (Finset.univ.filter G.isUp) (Finset.univ.filter G.isLo) :=
   Finset.disjoint_filter.mpr fun i _ h1 h2 => ((G.isLow_iff i).mp h2) h1
  have hunion : Finset.univ.filter G.isUp ∪ Finset.univ.filter G.isLo = Finset.univ := by
   ext i;simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true,
    G.isLow_iff];exact em _
  dsimp [U,L];rw [← Finset.card_union_of_disjoint hdisj,hunion,Finset.card_univ,Fintype.card_fin]
 have hBD : Bset.card = m := by
  have htel : ∑ i : Fin n,((if G.isUp i then (1 : ℤ) else 0) -
    (if G.isUp (G.prev i) then (1 : ℤ) else 0)) = 0 := by
   rw [Finset.sum_sub_distrib,sub_eq_zero]
   exact (Equiv.sum_comp (finRotate n).symm (fun i => if G.isUp i then (1 : ℤ) else 0)).symm
  have hpt : ∀ i : Fin n,
    (if G.isUp i then (1 : ℤ) else 0) - (if G.isUp (G.prev i) then (1 : ℤ) else 0) =
    (if i ∈ Bset then 1 else 0) - (if i ∈ Dset then 1 else 0) := fun i => by
   simp only [Bset,Dset,Finset.mem_filter,Finset.mem_univ,true_and,G.isLow_iff]
   by_cases h1 : G.isUp (G.prev i) <;> by_cases h2 : G.isUp i <;>
    simp only [h1,h2,not_true_eq_false,not_false_eq_true,and_self,and_false,false_and,↓reduceIte,sub_self]
  simp_rw [hpt] at htel
  rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole] at htel
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at htel
  have hEq : (Bset.card : ℤ) = (Dset.card : ℤ) := by linarith
  exact_mod_cast hEq
 have hfold_ne : ∀ i : Fin n,(G.isUp (G.prev i) ↔ ¬ G.isUp i) → G.P.tAng i ≠ 0 := by
  intro i hfold h0
  set u_out := G.v (finRotate n i) - G.v i
  set u_in := G.v i - G.v (G.prev i)
  have h1 := norm_mul_exp_arg_mul_I (u_out / u_in)
  change arg (u_out / u_in) = 0 at h0
  rw [h0,ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h1
  have hu_in_ne : u_in ≠ 0 := sub_ne_zero.mpr fun h => by
   have := congrArg (finRotate n) (G.P.inj h)
   rw [Equiv.apply_symm_apply] at this
   exact rot_ne_self (by have := G.P.hn;omega) i this
  have hu_out_ne : u_out ≠ 0 := sub_ne_zero.mpr (G.P.edge_ne i)
  have hc_pos : 0 < ‖u_out / u_in‖ := norm_pos_iff.mpr (div_ne_zero hu_out_ne hu_in_ne)
  have heq : u_out = (‖u_out / u_in‖ : ℂ) * u_in := by
   calc u_out = (u_out / u_in) * u_in := (div_mul_cancel₀ _ hu_in_ne).symm
    _ = (‖u_out / u_in‖ : ℂ) * u_in := by conv_lhs => rw [← h1]
  have hcr_out : cross (G.v i) u_out = cross (G.v i) (G.v (finRotate n i)) := by
   dsimp [u_out,cross];ring
  have hcr_in : cross (G.v i) u_in = cross (G.v (G.prev i)) (G.v i) := by
   dsimp [u_in,cross];ring
  have hcr_mul : cross (G.v i) u_out = ‖u_out / u_in‖ * cross (G.v i) u_in := by
   conv_lhs => rw [heq]
   dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  rw [hcr_out,hcr_in] at hcr_mul
  have hprev_rot : finRotate n (G.prev i) = i := Equiv.apply_symm_apply (finRotate n) i
  by_cases hU : G.isUp (G.prev i)
  · have h1' : 0 < cross (G.v (G.prev i)) (G.v i) := by
     have hU' : 0 < cross (G.v (G.prev i)) (G.v (finRotate n (G.prev i))) := hU
     rwa [hprev_rot] at hU'
    have h2' : ¬ 0 < cross (G.v i) (G.v (finRotate n i)) := hfold.mp hU
    nlinarith
  · have h1' : cross (G.v (G.prev i)) (G.v i) < 0 := by
     have hL' : cross (G.v (G.prev i)) (G.v (finRotate n (G.prev i))) < 0 :=
      (G.isLow_iff (G.prev i)).mpr hU
     rwa [hprev_rot] at hL'
    have h2' : 0 < cross (G.v i) (G.v (finRotate n i)) := by
     by_contra h;exact hU (hfold.mpr h)
    nlinarith
 let C_death := Finset.univ.filter fun i : Fin n => (G.isUp (G.prev i) ∧ G.isLo i) ∧ 0 < G.P.tAng i
 let R_death := Finset.univ.filter fun i : Fin n => (G.isUp (G.prev i) ∧ G.isLo i) ∧ G.P.tAng i < 0
 let C_birth := Finset.univ.filter fun i : Fin n => (G.isLo (G.prev i) ∧ G.isUp i) ∧ 0 < G.P.tAng i
 let R_birth := Finset.univ.filter fun i : Fin n => (G.isLo (G.prev i) ∧ G.isUp i) ∧ G.P.tAng i < 0
 have hD_split : C_death.card + R_death.card = m := by
  have hdisj : Disjoint C_death R_death := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1.2,h2.2]
  have hunion : C_death ∪ R_death = Dset := by
   ext i;simp only [C_death,R_death,Dset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   · intro h
     have hfold : G.isUp (G.prev i) ↔ ¬ G.isUp i :=
      ⟨fun _ => (G.isLow_iff i).mp h.2,fun _ => h.1⟩
     rcases lt_or_gt_of_ne (hfold_ne i hfold) with hlt | hgt
     · exact Or.inr ⟨h,hlt⟩
     · exact Or.inl ⟨h,hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj,hunion]
 have hB_split : C_birth.card + R_birth.card = m := by
  have hdisj : Disjoint C_birth R_birth := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1.2,h2.2]
  have hunion : C_birth ∪ R_birth = Bset := by
   ext i;simp only [C_birth,R_birth,Bset,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
   · intro h
     have hfold : G.isUp (G.prev i) ↔ ¬ G.isUp i :=
      ⟨fun h1 => absurd h1 ((G.isLow_iff _).mp h.1),fun h2 => absurd h.2 h2⟩
     rcases lt_or_gt_of_ne (hfold_ne i hfold) with hlt | hgt
     · exact Or.inr ⟨h,hlt⟩
     · exact Or.inl ⟨h,hgt⟩
  rw [← Finset.card_union_of_disjoint hdisj,hunion,hBD]
 have hC_eq : C = C_death.card + C_birth.card := by
  have hdisj : Disjoint C_death C_birth := Finset.disjoint_filter.mpr fun i _ h1 h2 =>
   ((G.isLow_iff i).mp h1.1.2) h2.1.2
  have hunion : C_death ∪ C_birth = Finset.univ.filter G.isC := by
   ext i;simp only [C_death,C_birth,isC,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    G.isLow_iff]
   by_cases h1 : G.isUp (G.prev i) <;> by_cases h2 : G.isUp i <;>
    simp only [h1,h2,not_true_eq_false,not_false_eq_true,and_self,and_false,false_and,
     true_and,and_true,or_false,false_or,iff_true,iff_false]
  dsimp [C];rw [← hunion,Finset.card_union_of_disjoint hdisj]
 have hR_eq : R = R_death.card + R_birth.card := by
  have hdisj : Disjoint R_death R_birth := Finset.disjoint_filter.mpr fun i _ h1 h2 =>
   ((G.isLow_iff i).mp h1.1.2) h2.1.2
  have hunion : R_death ∪ R_birth = Finset.univ.filter G.isR := by
   ext i;simp only [R_death,R_birth,isR,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    G.isLow_iff]
   by_cases h1 : G.isUp (G.prev i) <;> by_cases h2 : G.isUp i <;>
    simp only [h1,h2,not_true_eq_false,not_false_eq_true,and_self,and_false,false_and,
     true_and,and_true,or_false,false_or,iff_true,iff_false]
  dsimp [R];rw [← hunion,Finset.card_union_of_disjoint hdisj]
 have hVU_m : VU + m = U := by
  have hdisj : Disjoint (Finset.univ.filter G.isVU) Dset := Finset.disjoint_filter.mpr fun i _ h1 h2 =>
   ((G.isLow_iff i).mp h2.2) h1.2
  have hunion : Finset.univ.filter G.isVU ∪ Dset = Finset.univ.filter (fun i => G.isUp (G.prev i)) := by
   ext i;simp only [Dset,isVU,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    G.isLow_iff]
   by_cases h1 : G.isUp (G.prev i) <;> by_cases h2 : G.isUp i <;>
    simp only [h1,h2,not_true_eq_false,not_false_eq_true,and_self,and_false,
     and_true,or_false,false_or]
  have hcard_prev : (Finset.univ.filter fun i : Fin n => G.isUp (G.prev i)).card = U := by
   dsimp [U]
   exact Finset.card_bij (fun i _ => G.prev i) (fun i hi => by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi)
    (fun i₁ _ i₂ _ h => (finRotate n).symm.injective h)
    (fun j hj => ⟨finRotate n j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change G.isUp ((finRotate n).symm (finRotate n j))
      rw [Equiv.symm_apply_apply];exact (Finset.mem_filter.mp hj).2⟩,Equiv.symm_apply_apply _ _⟩)
  dsimp [VU,m];rw [← Finset.card_union_of_disjoint hdisj,hunion,hcard_prev]
 have hVL_m : VL + m = L := by
  have hdisj : Disjoint (Finset.univ.filter G.isVL) Bset := Finset.disjoint_filter.mpr fun i _ h1 h2 =>
   ((G.isLow_iff i).mp h1.2) h2.2
  have hunion : Finset.univ.filter G.isVL ∪ Bset = Finset.univ.filter (fun i => G.isLo (G.prev i)) := by
   ext i;simp only [Bset,isVL,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    G.isLow_iff]
   by_cases h1 : G.isUp (G.prev i) <;> by_cases h2 : G.isUp i <;>
    simp only [h1,h2,not_true_eq_false,not_false_eq_true,and_self,and_false,
     and_true,or_false,false_or]
  have hcard_prev : (Finset.univ.filter fun i : Fin n => G.isLo (G.prev i)).card = L := by
   dsimp [L]
   exact Finset.card_bij (fun i _ => G.prev i) (fun i hi => by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi)
    (fun i₁ _ i₂ _ h => (finRotate n).symm.injective h)
    (fun j hj => ⟨finRotate n j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change G.isLo ((finRotate n).symm (finRotate n j))
      rw [Equiv.symm_apply_apply];exact (Finset.mem_filter.mp hj).2⟩,Equiv.symm_apply_apply _ _⟩)
  rw [← hBD];dsimp [VL];rw [← Finset.card_union_of_disjoint hdisj,hunion,hcard_prev]
 have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
  intro z hz
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
 have hpt_ang : ∀ i : Fin n,
   G.P.tAng i - (G.alpha i - G.beta (G.prev i)) =
    (if i ∈ C_death then (2 * π : ℝ) else 0) - (if i ∈ R_birth then (2 * π : ℝ) else 0) := by
  intro i
  set u_out := G.v (finRotate n i) - G.v i
  set u_in := G.v i - G.v (G.prev i)
  have hprev_rot : finRotate n (G.prev i) = i := Equiv.apply_symm_apply (finRotate n) i
  have hbeta_eq : G.beta (G.prev i) = arg (u_in / G.v i) := by
   dsimp only [beta];rw [hprev_rot]
  have hu_out : u_out ≠ 0 := sub_ne_zero.mpr (G.P.edge_ne i)
  have hu_in : u_in ≠ 0 := sub_ne_zero.mpr fun h => by
   have := congrArg (finRotate n) (G.P.inj h);rw [hprev_rot] at this
   exact rot_ne_self (by have := G.P.hn;omega) i this
  have hwi : G.v i ≠ 0 := G.v_ne i
  have hexp1 : Complex.exp (((G.P.tAng i - (G.alpha i - G.beta (G.prev i)) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((G.P.tAng i - (G.alpha i - G.beta (G.prev i)) : ℝ) : ℂ) * I) =
     (G.P.tAng i : ℂ) * I - (G.alpha i : ℂ) * I + (G.beta (G.prev i) : ℂ) * I := by
    push_cast;ring
   have hno : (‖u_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_out)
   have hni : (‖u_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu_in)
   have hnw : (‖G.v i‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwi)
   rw [hrew,Complex.exp_add,Complex.exp_sub,hbeta_eq]
   dsimp only [SPoly.tAng,alpha]
   rw [hexp_eq (u_out / u_in) (div_ne_zero hu_out hu_in),hexp_eq (u_out / G.v i) (div_ne_zero hu_out hwi),
    hexp_eq (u_in / G.v i) (div_ne_zero hu_in hwi),norm_div,norm_div,norm_div]
   push_cast;field_simp [hno,hni,hnw,hu_out,hu_in,hwi]
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨k,hk⟩
  have hval : G.P.tAng i - (G.alpha i - G.beta (G.prev i)) = k * (2 * π) := by
   have him := congrArg Complex.im hk
   simp only [mul_im,mul_re,ofReal_re,ofReal_im,I_re,
    I_im,intCast_re,intCast_im,re_ofNat,im_ofNat,
    mul_one,mul_zero,add_zero,zero_mul,sub_zero] at him
   linarith
  have hτ := G.P.turnAngle_mem_Ioo i
  have ha := G.alpha_sub_beta i
  have hb := G.alpha_sub_beta (G.prev i)
  rcases lt_or_gt_of_ne (G.cr_edge_ne (G.prev i)) with hpL | hpU <;>
   rcases lt_or_gt_of_ne (G.cr_edge_ne i) with hiL | hiU
  ·
   have ha' := ha.2.2 hiL;have hb' := hb.2.2 hpL
   have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith only [hval,hτ.1,ha'.2.1,hb'.2.2.1,pi_pos])
   have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [hval,hτ.2,ha'.1,hb'.2.2.2,pi_pos])
   have hk0 : k = 0 := by omega
   have hnotD : i ∉ C_death := fun h => ((G.isLow_iff _).mp hpL) (Finset.mem_filter.mp h).2.1.1
   have hnotB : i ∉ R_birth := fun h => ((G.isLow_iff _).mp hiL) (Finset.mem_filter.mp h).2.1.2
   rw [if_neg hnotD,if_neg hnotB,hval,hk0];simp
  ·
   have ha' := ha.2.1 hiU;have hb' := hb.2.2 hpL
   have hfold : G.isUp (G.prev i) ↔ ¬ G.isUp i :=
    ⟨fun h => absurd h ((G.isLow_iff _).mp hpL),fun h => absurd hiU h⟩
   have hnotD : i ∉ C_death := fun h => ((G.isLow_iff _).mp hpL) (Finset.mem_filter.mp h).2.1.1
   rcases lt_or_gt_of_ne (hfold_ne i hfold) with hτ_neg | hτ_pos
   · have hinB : i ∈ R_birth := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hpL,hiU⟩,hτ_neg⟩
     have h1 : (-2 : ℤ) < k := by exact_mod_cast (show (-2 : ℝ) < k by nlinarith only [hval,hτ.1,ha'.2.1,hb'.2.2.1,pi_pos])
     have h2 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by nlinarith only [hval,hτ_neg,ha'.1,hb'.2.2.2,pi_pos])
     have hk1 : k = -1 := by omega
     rw [if_neg hnotD,if_pos hinB,hval,hk1];push_cast;ring
   · have hnotB : i ∉ R_birth := fun h => by linarith [(Finset.mem_filter.mp h).2.2]
     have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith only [hval,hτ_pos,ha'.2.1,hb'.2.2.1,pi_pos])
     have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [hval,hτ.2,ha'.1,hb'.2.2.2,pi_pos])
     have hk0 : k = 0 := by omega
     rw [if_neg hnotD,if_neg hnotB,hval,hk0];simp
  ·
   have ha' := ha.2.2 hiL;have hb' := hb.2.1 hpU
   have hfold : G.isUp (G.prev i) ↔ ¬ G.isUp i :=
    ⟨fun _ => (G.isLow_iff _).mp hiL,fun _ => hpU⟩
   have hnotB : i ∉ R_birth := fun h => ((G.isLow_iff _).mp hiL) (Finset.mem_filter.mp h).2.1.2
   rcases lt_or_gt_of_ne (hfold_ne i hfold) with hτ_neg | hτ_pos
   · have hnotD : i ∉ C_death := fun h => by linarith [(Finset.mem_filter.mp h).2.2]
     have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith only [hval,hτ.1,ha'.2.1,hb'.2.2.1,pi_pos])
     have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [hval,hτ_neg,ha'.1,hb'.2.2.2,pi_pos])
     have hk0 : k = 0 := by omega
     rw [if_neg hnotD,if_neg hnotB,hval,hk0];simp
   · have hinD : i ∈ C_death := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hpU,hiL⟩,hτ_pos⟩
     have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith only [hval,hτ_pos,ha'.2.1,hb'.2.2.1,pi_pos])
     have h2 : k < 2 := by exact_mod_cast (show (k : ℝ) < 2 by nlinarith only [hval,hτ.2,ha'.1,hb'.2.2.2,pi_pos])
     have hk1 : k = 1 := by omega
     rw [if_pos hinD,if_neg hnotB,hval,hk1];push_cast;ring
  ·
   have ha' := ha.2.1 hiU;have hb' := hb.2.1 hpU
   have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith only [hval,hτ.1,ha'.2.1,hb'.2.2.1,pi_pos])
   have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [hval,hτ.2,ha'.1,hb'.2.2.2,pi_pos])
   have hk0 : k = 0 := by omega
   have hnotD : i ∉ C_death := fun h => ((G.isLow_iff _).mp (Finset.mem_filter.mp h).2.1.2) hiU
   have hnotB : i ∉ R_birth := fun h => ((G.isLow_iff _).mp (Finset.mem_filter.mp h).2.1.1) hpU
   rw [if_neg hnotD,if_neg hnotB,hval,hk0];simp
 have hCR2m' : C + R = 2 * m := by omega
 refine ⟨by convert hUL,by convert hCR2m',by convert hVU_m,by convert hVL_m,?_⟩
 have hsum_eq := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt_ang i
 simp only [Finset.sum_sub_distrib,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at hsum_eq
 have hsum_beta : ∑ i : Fin n,G.beta (G.prev i) = ∑ i : Fin n,G.beta i :=
  Equiv.sum_comp (finRotate n).symm G.beta
 have hsum_ab : ∑ i : Fin n,G.alpha i - ∑ i : Fin n,G.beta i = ∑ i : Fin n,G.dTheta i := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (G.alpha_sub_beta i).1
 rw [G.hsum_turn,hsum_beta,hsum_ab] at hsum_eq
 have hCR_diff : (2 : ℝ) * ((C_death.card : ℝ) - (R_birth.card : ℝ)) = (C : ℝ) - (R : ℝ) := by
  have h1 : (C_death.card : ℝ) + (R_death.card : ℝ) = m := by exact_mod_cast hD_split
  have h2 : (C_birth.card : ℝ) + (R_birth.card : ℝ) = m := by exact_mod_cast hB_split
  have h3 : (C : ℝ) = C_death.card + C_birth.card := by exact_mod_cast hC_eq
  have h4 : (R : ℝ) = R_death.card + R_birth.card := by exact_mod_cast hR_eq
  linarith
 have hfinal : 2 * π - ∑ i : Fin n,G.dTheta i = π * ((C : ℝ) - (R : ℝ)) := by
  rw [hsum_eq,← hCR_diff];ring
 convert hfinal
private lemma inw_sRt_iff {n : ℕ} (G : PPoly n) (k : Fin n) :
  ∃ t₀ : ℝ,0 < t₀ ∧ t₀ < 1 ∧ ∀ t : ℝ,0 < t → t < t₀ →
   (1 - t) • G.v k ∉ G.P.bd ∧
   sRt G.P ((1 - t) • G.v k) = if G.isVU k ∨ G.isR k then 1 else 0 := by
 classical
 set v0 := G.v k
 set v_out := G.v (finRotate n k) - v0
 set v_in := G.v (G.prev k) - v0
 set w := -v0
 have hv0 : v0 ≠ 0 := G.v_ne k
 have hvo : v_out ≠ 0 := sub_ne_zero.mpr (G.P.edge_ne k)
 have hprev_rot : finRotate n (G.prev k) = k := Equiv.apply_symm_apply (finRotate n) k
 have hvi : v_in ≠ 0 := sub_ne_zero.mpr fun h => by
  have := congrArg (finRotate n) (G.P.inj h);rw [hprev_rot] at this
  exact rot_ne_self (by have := G.P.hn;omega) k this.symm
 have hw : w ≠ 0 := neg_ne_zero.mpr hv0
 have hcr_out : cross v_out w = cross v0 (G.v (finRotate n k)) := by dsimp [v_out,w,cross];ring
 have hcr_in : cross w v_in = cross (G.v (G.prev k)) v0 := by dsimp [v_in,w,cross];ring
 set θ_out := arg v_out
 set θ_in := if θ_out < arg v_in then arg v_in else arg v_in + 2 * π
 have hnot_pos : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * v_in := fun c hc h =>
  not_neg_consec G.P k c hc (by linear_combination h)
 have hlift := lift_sub hvo hvi hnot_pos
 have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
  intro z hz
  have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
 set θ_w := if θ_out < arg w then arg w else arg w + 2 * π
 have hnot_w : ∀ c : ℝ,0 < c → v_out ≠ (c : ℂ) * w := fun c hc h => by
  have : cross v_out w = 0 := by
   rw [h];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  rw [hcr_out] at this;exact G.cr_edge_ne k this
 have hlift_w := lift_sub hvo hw hnot_w
 have hexp_w : w / (‖w‖ : ℂ) = Complex.exp ((θ_w : ℂ) * I) := by
  dsimp [θ_w];split_ifs with h
  · exact (hexp_eq w hw).symm
  · push_cast;rw [add_mul,Complex.exp_add]
    have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
     simpa [mul_assoc] using exp_two_pi_mul_I
    rw [this,mul_one];exact (hexp_eq w hw).symm
 have hφ_in_eq : θ_in - θ_out = π - G.P.tAng k := by
  have h1 : v_out / (-v_in) = (G.v (finRotate n k) - G.v k) / (G.v k - G.v (G.prev k)) := by
   dsimp [v_out,v_in,v0];congr 1;ring
  rw [hlift.2.2,h1];rfl
 have hφ_w_pos_iff : cross v_out w > 0 → θ_w - θ_out < π := fun hpos => by
  have h1 := arg_div_pos hpos
  have hexp_d : Complex.exp (((θ_w - θ_out - arg (w / v_out) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_w - θ_out - arg (w / v_out) : ℝ) : ℂ) * I) =
     (θ_w : ℂ) * I - (θ_out : ℂ) * I - (arg (w / v_out) : ℂ) * I := by
    push_cast;ring
   have hno : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvo)
   have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
   rw [hrew,Complex.exp_sub,Complex.exp_sub,← hexp_w,hexp_eq v_out hvo,
    hexp_eq (w / v_out) (div_ne_zero hw hvo),norm_div]
   push_cast;field_simp [hno,hnw,hvo,hw]
  rw [Complex.exp_eq_one_iff] at hexp_d
  rcases hexp_d with ⟨m,hm⟩
  have hval : θ_w - θ_out - arg (w / v_out) = m * (2 * π) := by
   have him := congrArg Complex.im hm;simp [mul_im] at him;linarith
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith only [hval,hlift_w.1,h1.2,pi_pos])
  have hm2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith only [hval,hlift_w.2.1,h1.1,pi_pos])
  have hm0 : m = 0 := by omega
  rw [hm0] at hval;simp at hval;linarith
 have hφ_w_neg_iff : cross v_out w < 0 → π < θ_w - θ_out := fun hneg => by
  have h1 := arg_div_neg hneg
  have hexp_d : Complex.exp (((θ_w - θ_out - arg (w / v_out) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_w - θ_out - arg (w / v_out) : ℝ) : ℂ) * I) =
     (θ_w : ℂ) * I - (θ_out : ℂ) * I - (arg (w / v_out) : ℂ) * I := by
    push_cast;ring
   have hno : (‖v_out‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvo)
   have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
   rw [hrew,Complex.exp_sub,Complex.exp_sub,← hexp_w,hexp_eq v_out hvo,
    hexp_eq (w / v_out) (div_ne_zero hw hvo),norm_div]
   push_cast;field_simp [hno,hnw,hvo,hw]
  rw [Complex.exp_eq_one_iff] at hexp_d
  rcases hexp_d with ⟨m,hm⟩
  have hval : θ_w - θ_out - arg (w / v_out) = m * (2 * π) := by
   have him := congrArg Complex.im hm;simp [mul_im] at him;linarith
  have hm1 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by nlinarith only [hval,hlift_w.1,h1.2,pi_pos])
  have hm2 : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith only [hval,hlift_w.2.1,h1.1,pi_pos])
  have hm1' : m = 1 := by omega
  rw [hm1'] at hval;simp at hval;linarith
 have hrel_pos : cross w v_in > 0 → (θ_in - θ_w < π ∧ (θ_w < θ_in ∨ θ_in + π < θ_w)) := fun hpos => by
  have h1 := arg_div_pos hpos
  have hexp_in : Complex.exp ((θ_in : ℂ) * I) = v_in / (‖v_in‖ : ℂ) := by
   dsimp [θ_in];split_ifs with h
   · exact hexp_eq v_in hvi
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one];exact hexp_eq v_in hvi
  have hexp_d : Complex.exp (((θ_in - θ_w - arg (v_in / w) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_in - θ_w - arg (v_in / w) : ℝ) : ℂ) * I) =
     (θ_in : ℂ) * I - (θ_w : ℂ) * I - (arg (v_in / w) : ℂ) * I := by
    push_cast;ring
   have hni : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvi)
   have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp_in,← hexp_w,
    hexp_eq (v_in / w) (div_ne_zero hvi hw),norm_div]
   push_cast;field_simp [hni,hnw,hvi,hw]
  rw [Complex.exp_eq_one_iff] at hexp_d
  rcases hexp_d with ⟨m,hm⟩
  have hval : θ_in - θ_w - arg (v_in / w) = m * (2 * π) := by
   have him := congrArg Complex.im hm;simp [mul_im] at him;linarith
  have hm1 : (-2 : ℤ) < m := by exact_mod_cast (show (-2 : ℝ) < m by nlinarith only [hval,hlift.1,hlift_w.2.1,h1.2,pi_pos])
  have hm2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith only [hval,hlift.2.1,hlift_w.1,h1.1,pi_pos])
  have hm_cases : m = 0 ∨ m = -1 := by omega
  rcases hm_cases with rfl | rfl
  · simp at hval;exact ⟨by linarith,Or.inl (by linarith)⟩
  · simp at hval;exact ⟨by linarith,Or.inr (by linarith)⟩
 have hrel_neg : cross w v_in < 0 → (θ_w < θ_in - π ∨ θ_in < θ_w) := fun hneg => by
  have h1 := arg_div_neg hneg
  have hexp_in : Complex.exp ((θ_in : ℂ) * I) = v_in / (‖v_in‖ : ℂ) := by
   dsimp [θ_in];split_ifs with h
   · exact hexp_eq v_in hvi
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one];exact hexp_eq v_in hvi
  have hexp_d : Complex.exp (((θ_in - θ_w - arg (v_in / w) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((θ_in - θ_w - arg (v_in / w) : ℝ) : ℂ) * I) =
     (θ_in : ℂ) * I - (θ_w : ℂ) * I - (arg (v_in / w) : ℂ) * I := by
    push_cast;ring
   have hni : (‖v_in‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvi)
   have hnw : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp_in,← hexp_w,
    hexp_eq (v_in / w) (div_ne_zero hvi hw),norm_div]
   push_cast;field_simp [hni,hnw,hvi,hw]
  rw [Complex.exp_eq_one_iff] at hexp_d
  rcases hexp_d with ⟨m,hm⟩
  have hval : θ_in - θ_w - arg (v_in / w) = m * (2 * π) := by
   have him := congrArg Complex.im hm;simp [mul_im] at him;linarith
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith only [hval,hlift.1,hlift_w.2.1,h1.2,pi_pos])
  have hm2 : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith only [hval,hlift.2.1,hlift_w.1,h1.1,pi_pos])
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · simp at hval;exact Or.inr (by linarith)
  · simp at hval;exact Or.inl (by linarith)
 have hθ_class :
   ((G.isVU k ∨ G.isR k) → θ_w ∈ Ioo θ_out θ_in) ∧
   (¬ (G.isVU k ∨ G.isR k) → θ_w ∈ Ioo θ_in (θ_out + 2 * π)) := by
  rcases lt_or_gt_of_ne (G.cr_edge_ne (G.prev k)) with hpL | hpU <;>
   rcases lt_or_gt_of_ne (G.cr_edge_ne k) with hiL | hiU
  ·
   have hnot : ¬ (G.isVU k ∨ G.isR k) := by
    rintro (h | h)
    · exact ((G.isLow_iff _).mp hiL) h.2
    · exact ((G.isLow_iff _).mp hpL) (h.1.mpr ((G.isLow_iff _).mp hiL))
   have h1 : π < θ_w - θ_out := hφ_w_neg_iff (hcr_out.symm ▸ hiL)
   have h2 := hrel_neg (by rw [hcr_in];rwa [hprev_rot] at hpL)
   have hgt : θ_in < θ_w := by
    rcases h2 with h2a | h2b
    · exfalso;linarith [hlift.2.1]
    · exact h2b
   exact ⟨fun h => absurd h hnot,fun _ => ⟨hgt,hlift_w.2.1⟩⟩
  ·
   have h1 : θ_w - θ_out < π := hφ_w_pos_iff (hcr_out.symm ▸ hiU)
   have h2 := hrel_neg (by rw [hcr_in];rwa [hprev_rot] at hpL)
   have hnotVU : ¬ G.isVU k := fun h => ((G.isLow_iff _).mp hpL) h.1
   have hfold : G.isUp (G.prev k) ↔ ¬ G.isUp k :=
    ⟨fun h => absurd h ((G.isLow_iff _).mp hpL),fun h => absurd hiU h⟩
   constructor
   · intro h
     have hR : G.isR k := h.resolve_left hnotVU
     have hτ : G.P.tAng k < 0 := hR.2
     exact ⟨hlift_w.1,by linarith⟩
   · intro hnot
     have hτ_ge : 0 ≤ G.P.tAng k := by
      by_contra hlt;push Not at hlt;exact hnot (Or.inr ⟨hfold,hlt⟩)
     have hgt : θ_in < θ_w := by
      rcases h2 with h2a | h2b
      · exfalso;linarith [hlift_w.1]
      · exact h2b
     exact ⟨hgt,hlift_w.2.1⟩
  ·
   have h1 : π < θ_w - θ_out := hφ_w_neg_iff (hcr_out.symm ▸ hiL)
   have h2 := hrel_pos (by rw [hcr_in];rwa [hprev_rot] at hpU)
   have hnotVU : ¬ G.isVU k := fun h => ((G.isLow_iff _).mp hiL) h.2
   have hfold : G.isUp (G.prev k) ↔ ¬ G.isUp k :=
    ⟨fun _ => (G.isLow_iff _).mp hiL,fun _ => hpU⟩
   constructor
   · intro h
     have hR : G.isR k := h.resolve_left hnotVU
     have hτ : G.P.tAng k < 0 := hR.2
     have hlt : θ_w < θ_in := by
      rcases h2.2 with h2a | h2b
      · exact h2a
      · exfalso;linarith [hlift_w.2.1]
     exact ⟨hlift_w.1,hlt⟩
   · intro hnot
     have hτ_ge : 0 ≤ G.P.tAng k := by
      by_contra hlt;push Not at hlt;exact hnot (Or.inr ⟨hfold,hlt⟩)
     exact ⟨by linarith,hlift_w.2.1⟩
  ·
   have hVU : G.isVU k := ⟨hpU,hiU⟩
   have h1 : θ_w - θ_out < π := hφ_w_pos_iff (hcr_out.symm ▸ hiU)
   have h2 := hrel_pos (by rw [hcr_in];rwa [hprev_rot] at hpU)
   have hlt : θ_w < θ_in := by
    rcases h2.2 with h2a | h2b
    · exact h2a
    · exfalso;linarith [hlift.1]
   exact ⟨fun _ => ⟨hlift_w.1,hlt⟩,fun h => absurd (Or.inl hVU) h⟩
 rcases sRt_near_v G.P k G.hccw with ⟨r₀,hr₀,hnear⟩
 have hnv_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0
 let t₀ := min (1 / 2) (r₀ / ‖v0‖)
 refine ⟨t₀,lt_min (by norm_num) (div_pos hr₀ hnv_pos),lt_of_le_of_lt (min_le_left _ _) (by norm_num),
  fun t ht0 htt0 => ?_⟩
 have hr_lt : t * ‖v0‖ < r₀ := by
  have h1 : t < r₀ / ‖v0‖ := lt_of_lt_of_le htt0 (min_le_right _ _)
  exact (lt_div_iff₀ hnv_pos).mp h1
 have hpt_eq : (1 - t) • v0 = v0 + ((t * ‖v0‖ : ℝ) : ℂ) * Complex.exp ((θ_w : ℂ) * I) := by
  rw [← hexp_w]
  have hnw_eq : (‖w‖ : ℂ) = (‖v0‖ : ℂ) := by dsimp [w];rw [norm_neg]
  have hnvC : (‖v0‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnv_pos.ne'
  rw [hnw_eq];dsimp [w]
  simp only [ofReal_sub,ofReal_one,ofReal_mul]
  field_simp [hnvC];ring
 rw [hpt_eq]
 by_cases hcond : G.isVU k ∨ G.isR k
 · have h := (hnear (t * ‖v0‖) (mul_pos ht0 hnv_pos) hr_lt).1 θ_w (hθ_class.1 hcond)
   rw [if_pos hcond];exact h
 · have h := (hnear (t * ‖v0‖) (mul_pos ht0 hnv_pos) hr_lt).2 θ_w (hθ_class.2 hcond)
   rw [if_neg hcond];exact h
private lemma cr_exp_sin (θ : ℝ) (z : ℂ) :
  cross (Complex.exp ((θ : ℂ) * I)) z = ‖z‖ * Real.sin (arg z - θ) := by
 by_cases hz : z = 0
 · subst hz;simp [cross]
 · have h1 := norm_mul_exp_arg_mul_I z
   have hzre : z.re = ‖z‖ * Real.cos (arg z) := by
    have := congrArg Complex.re h1
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
     exp_ofReal_mul_I_re] at this
    exact this.symm
   have hzim : z.im = ‖z‖ * Real.sin (arg z) := by
    have := congrArg Complex.im h1
    simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,
     exp_ofReal_mul_I_im] at this
    exact this.symm
   dsimp [cross]
   rw [exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,hzre,hzim,Real.sin_sub]
   ring
private lemma cross_exp_between_iff {z₁ z₂ : ℂ} (hcr : 0 < cross z₁ z₂) (θ : ℝ) :
  let φ₁ := arg z₁
  let φ₂ := arg z₂
  let φ₂' := if φ₁ < φ₂ then φ₂ else φ₂ + 2 * π
  (cross (Complex.exp ((θ : ℂ) * I)) z₁ < 0 ∧
   0 < cross (Complex.exp ((θ : ℂ) * I)) z₂) ↔
   ∃ m : ℤ,φ₁ + m * (2 * π) < θ ∧ θ < φ₂' + m * (2 * π) := by
 dsimp only
 set φ₁ := arg z₁
 set φ₂ := arg z₂
 set φ₂' := if φ₁ < φ₂ then φ₂ else φ₂ + 2 * π
 have hz1 : z₁ ≠ 0 := by intro h;simp [h,cross] at hcr
 have hz2 : z₂ ≠ 0 := by intro h;simp [h,cross] at hcr
 have hn1 : 0 < ‖z₁‖ := norm_pos_iff.mpr hz1
 have hn2 : 0 < ‖z₂‖ := norm_pos_iff.mpr hz2
 have hnot : ∀ c : ℝ,0 < c → z₁ ≠ (c : ℂ) * z₂ := fun c hc h => by
  have : cross z₁ z₂ = 0 := by
   rw [h];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  linarith
 have hlift := lift_sub hz1 hz2 hnot
 have hφ_diff : φ₂' - φ₁ = arg (z₂ / z₁) := by
  have h1 := arg_div_pos hcr
  have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
   intro z hz
   have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
   rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
  have hexp2 : Complex.exp ((φ₂' : ℂ) * I) = z₂ / (‖z₂‖ : ℂ) := by
   dsimp [φ₂'];split_ifs with h
   · exact hexp_eq z₂ hz2
   · push_cast;rw [add_mul,Complex.exp_add]
     have : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     rw [this,mul_one];exact hexp_eq z₂ hz2
  have hexp_d : Complex.exp (((φ₂' - φ₁ - arg (z₂ / z₁) : ℝ) : ℂ) * I) = 1 := by
   have hrew : (((φ₂' - φ₁ - arg (z₂ / z₁) : ℝ) : ℂ) * I) =
     (φ₂' : ℂ) * I - (φ₁ : ℂ) * I - (arg (z₂ / z₁) : ℂ) * I := by
    push_cast;ring
   have hn1C : (‖z₁‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn1.ne'
   have hn2C : (‖z₂‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn2.ne'
   rw [hrew,Complex.exp_sub,Complex.exp_sub,hexp2,hexp_eq z₁ hz1,
    hexp_eq (z₂ / z₁) (div_ne_zero hz2 hz1),norm_div]
   push_cast;field_simp [hn1C,hn2C,hz1,hz2]
  rw [Complex.exp_eq_one_iff] at hexp_d
  rcases hexp_d with ⟨k,hk⟩
  have hval : φ₂' - φ₁ - arg (z₂ / z₁) = k * (2 * π) := by
   have him := congrArg Complex.im hk;simp [mul_im] at him;linarith
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith only [hval,hlift.1,h1.2,pi_pos])
  have hk2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith only [hval,hlift.2.1,h1.1,pi_pos])
  have hk0 : k = 0 := by omega
  rw [hk0] at hval;simp at hval;linarith
 have hδ : 0 < φ₂' - φ₁ ∧ φ₂' - φ₁ < π := hφ_diff ▸ arg_div_pos hcr
 have hsin2 : Real.sin (φ₂ - θ) = Real.sin (φ₂' - θ) := by
  dsimp [φ₂'];split_ifs with h
  · rfl
  · rw [show φ₂ + 2 * π - θ = (φ₂ - θ) + 2 * π by ring,Real.sin_add_two_pi]
 rw [cr_exp_sin,cr_exp_sin,hsin2]
 constructor
 · rintro ⟨h1,h2⟩
   have hs1 : 0 < Real.sin (θ - φ₁) := by
    have hneg : Real.sin (φ₁ - θ) < 0 := (mul_neg_iff.mp h1).resolve_right (fun h => by linarith [h.1]) |>.2
    have hrew : Real.sin (θ - φ₁) = -Real.sin (φ₁ - θ) := by rw [← Real.sin_neg];congr 1;ring
    linarith
   have hs2 : 0 < Real.sin (φ₂' - θ) := (mul_pos_iff.mp h2).resolve_right (fun h => by linarith [h.1]) |>.2
   let m : ℤ := ⌊(θ - φ₁) / (2 * π)⌋
   have hm_le : (m : ℝ) ≤ (θ - φ₁) / (2 * π) := Int.floor_le _
   have hm_lt : (θ - φ₁) / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
   have h2pi : 0 < 2 * π := by linarith [pi_pos]
   have hlo : φ₁ + m * (2 * π) ≤ θ := by have := (le_div_iff₀ h2pi).mp hm_le;linarith
   have hhi : θ < φ₁ + (m + 1) * (2 * π) := by have := (div_lt_iff₀ h2pi).mp hm_lt;linarith
   have hshift1 : Real.sin (θ - (φ₁ + m * (2 * π))) = Real.sin (θ - φ₁) := by
    rw [show θ - (φ₁ + m * (2 * π)) = (θ - φ₁) + (-m : ℤ) * (2 * π) by push_cast;ring,
     Real.sin_add_int_mul_two_pi]
   have hshift2 : Real.sin (φ₂' + m * (2 * π) - θ) = Real.sin (φ₂' - θ) := by
    rw [show φ₂' + m * (2 * π) - θ = (φ₂' - θ) + m * (2 * π) by ring,Real.sin_add_int_mul_two_pi]
   have hlt1 : φ₁ + m * (2 * π) < θ := by
    rcases lt_or_eq_of_le hlo with hlt | heq
    · exact hlt
    · exfalso;rw [← hshift1] at hs1;rw [← heq,sub_self,Real.sin_zero] at hs1;linarith
   have hlt_pi : θ - (φ₁ + m * (2 * π)) < π := by
    by_contra hge;push Not at hge
    have hsin_le : Real.sin (θ - (φ₁ + m * (2 * π))) ≤ 0 := by
     have h1' : Real.sin (θ - (φ₁ + m * (2 * π))) = -Real.sin (θ - (φ₁ + m * (2 * π)) - π) := by
      rw [Real.sin_sub_pi];ring
     rw [h1']
     linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - (φ₁ + m * (2 * π)) - π) (by linarith) (by linarith [hhi])]
    linarith
   have hlt2 : θ < φ₂' + m * (2 * π) := by
    by_contra hge;push Not at hge
    have hsin_le : Real.sin (φ₂' + m * (2 * π) - θ) ≤ 0 := by
     have h1' : Real.sin (φ₂' + m * (2 * π) - θ) = -Real.sin (θ - (φ₂' + m * (2 * π))) := by
      rw [← Real.sin_neg];congr 1;ring
     rw [h1']
     linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - (φ₂' + m * (2 * π))) (by linarith) (by linarith [hδ.1,hlt_pi])]
    linarith
   exact ⟨m,hlt1,hlt2⟩
 · rintro ⟨m,h1,h2⟩
   have hs1 : Real.sin (φ₁ - θ) < 0 := by
    have hrew : Real.sin (φ₁ - θ) = -Real.sin (θ - (φ₁ + m * (2 * π))) := by
     rw [show θ - (φ₁ + m * (2 * π)) = -(φ₁ - θ) + (-m : ℤ) * (2 * π) by push_cast;ring,
      Real.sin_add_int_mul_two_pi,Real.sin_neg];ring
    rw [hrew]
    linarith [sin_pos_of_pos_of_lt_pi (x := θ - (φ₁ + m * (2 * π))) (by linarith) (by linarith [hδ.2])]
   have hs2 : 0 < Real.sin (φ₂' - θ) := by
    have hrew : Real.sin (φ₂' - θ) = Real.sin (φ₂' + m * (2 * π) - θ) := by
     rw [show φ₂' + m * (2 * π) - θ = (φ₂' - θ) + m * (2 * π) by ring,Real.sin_add_int_mul_two_pi]
    rw [hrew];exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hδ.2])
   exact ⟨mul_neg_of_pos_of_neg hn1 hs1,mul_pos hn2 hs2⟩
private lemma sort_gaps_dTh {n : ℕ} [NeZero n] (G : PPoly n) :
  ∃ (ord : Fin n ≃ Fin n) (θ_gap : Fin n → ℝ),
   let φ : Fin n → ℝ := fun i => arg (G.v i)
   let lo : Fin n → ℝ := fun k => φ (ord k)
   let hi : Fin n → ℝ := fun k =>
    if h : k.val + 1 < n then φ (ord ⟨k.val + 1,h⟩) else φ (ord 0) + 2 * π
   (StrictMono (fun k : Fin n => φ (ord k))) ∧
   (∀ k : Fin n,lo k < θ_gap k ∧ θ_gap k < hi k) ∧
   (∀ k : Fin n,∀ i : Fin n,cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.v i) ≠ 0) ∧
   (∀ k : Fin n,∀ θ ∈ Ioo (lo k) (hi k),∀ e : Fin n,
    G.actAt (Complex.exp ((θ : ℂ) * I)) e ↔
    G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e) ∧
   (∑ k : Fin n,(hi k - lo k) = 2 * π) ∧
   (∀ e : Fin n,
    letI := Classical.decPred (fun k : Fin n => G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e)
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e),
     (hi k - lo k) = |G.dTheta e|) ∧
   (∑ i : Fin n,G.dTheta i = (sRt G.P 0 : ℝ) * (2 * π)) := by
 classical
 have hn3 : 3 ≤ n := G.P.hn
 let φ : Fin n → ℝ := fun i => arg (G.v i)
 have hφ_inj : Function.Injective φ := by
  intro i j hij
  by_contra hne
  have hcr := G.hcross i j hne
  have h1 := norm_mul_exp_arg_mul_I (G.v i)
  have h2 := norm_mul_exp_arg_mul_I (G.v j)
  have hnj : (‖G.v j‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.v_ne j))
  have hrel : G.v i = ((‖G.v i‖ / ‖G.v j‖ : ℝ) : ℂ) * G.v j := by
   change (‖G.v i‖ : ℂ) * Complex.exp ((φ i : ℂ) * I) = G.v i at h1
   change (‖G.v j‖ : ℂ) * Complex.exp ((φ j : ℂ) * I) = G.v j at h2
   conv_lhs => rw [← h1]
   conv_rhs => rhs;rw [← h2]
   rw [hij];push_cast;field_simp [hnj]
  have hcr0 : cross (G.v i) (G.v j) = 0 := by
   rw [hrel];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  exact hcr hcr0
 let S : Finset ℝ := Finset.univ.image φ
 have hS_card : S.card = n := by rw [Finset.card_image_of_injective _ hφ_inj,Finset.card_univ,Fintype.card_fin]
 let emb : Fin n ↪o ℝ := S.orderEmbOfFin hS_card
 have hemb_mem : ∀ k : Fin n,emb k ∈ S := fun k => Finset.orderEmbOfFin_mem S hS_card k
 have hex_v : ∀ k : Fin n,∃ i : Fin n,φ i = emb k := fun k => by
  rcases Finset.mem_image.mp (hemb_mem k) with ⟨i,_,hi⟩
  exact ⟨i,hi⟩
 let ordFun : Fin n → Fin n := fun k => Classical.choose (hex_v k)
 have hφ_ord : ∀ k : Fin n,φ (ordFun k) = emb k := fun k => Classical.choose_spec (hex_v k)
 have hord_inj : Function.Injective ordFun := fun k₁ k₂ h =>
  emb.injective (by rw [← hφ_ord k₁,← hφ_ord k₂,h])
 let ord : Fin n ≃ Fin n := Equiv.ofBijective ordFun (Finite.injective_iff_bijective.mp hord_inj)
 have hstrict : StrictMono (fun k : Fin n => φ (ord k)) := fun k₁ k₂ hlt => by
  change φ (ordFun k₁) < φ (ordFun k₂);rw [hφ_ord,hφ_ord];exact emb.strictMono hlt
 let lo : Fin n → ℝ := fun k => φ (ord k)
 let hi : Fin n → ℝ := fun k =>
  if h : k.val + 1 < n then φ (ord ⟨k.val + 1,h⟩) else φ (ord 0) + 2 * π
 have hlo_lt_hi : ∀ k : Fin n,lo k < hi k := fun k => by
  dsimp [lo,hi];split_ifs with h
  · exact hstrict (by exact Fin.mk_lt_mk.mpr (by omega))
  · linarith [neg_pi_lt_arg (G.v (ord 0)),arg_le_pi (G.v (ord k))]
 have hex_gap : ∀ k : Fin n,∃ θ : ℝ,lo k < θ ∧ θ < hi k ∧
   ∀ i : Fin n,cross (Complex.exp ((θ : ℂ) * I)) (G.v i) ≠ 0 := by
  intro k
  let bad : Set ℝ := ⋃ (i : Fin n) (m : Fin 9),{φ i + ((m.val : ℤ) - 4) * π}
  have hfin : bad.Finite := finite_iUnion fun _ => finite_iUnion fun _ => finite_singleton _
  have hinf : (Ioo (lo k) (hi k)).Infinite := Ioo_infinite (hlo_lt_hi k)
  rcases (hinf.sdiff hfin).nonempty with ⟨θ,⟨hlo,hhi⟩,hnot_bad⟩
  refine ⟨θ,hlo,hhi,fun i hcr0 => ?_⟩
  rw [cr_exp_sin] at hcr0
  have hsin0 : Real.sin (φ i - θ) = 0 := (mul_eq_zero.mp hcr0).resolve_left (norm_ne_zero_iff.mpr (G.v_ne i))
  rw [Real.sin_eq_zero_iff] at hsin0
  rcases hsin0 with ⟨m,hm⟩
  have hθ_bd1 : -π < θ := by
   have := neg_pi_lt_arg (G.v (ord k));dsimp [lo,φ] at hlo;linarith
  have hθ_bd2 : θ < 3 * π := by
   dsimp [hi] at hhi;split_ifs at hhi
   · linarith [arg_le_pi (G.v (ord ⟨k.val + 1,by omega⟩)),pi_pos]
   · linarith [arg_le_pi (G.v (ord 0)),pi_pos]
  have hm_gt : (-4 : ℝ) < -m := by nlinarith only [hm,hθ_bd1,arg_le_pi (G.v i),pi_pos]
  have hm_lt : (-m : ℝ) < 5 := by nlinarith only [hm,hθ_bd2,neg_pi_lt_arg (G.v i),pi_pos]
  have hm1 : (-4 : ℤ) < -m := by exact_mod_cast hm_gt
  have hm2 : -m < 5 := by exact_mod_cast hm_lt
  let idx : Fin 9 := ⟨(-m + 4).toNat,by omega⟩
  apply hnot_bad
  refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨idx,mem_singleton_iff.mpr ?_⟩⟩
  have hidx : ((idx.val : ℤ) - 4 : ℝ) = (-m : ℤ) := by
   have : (idx.val : ℤ) - 4 = -m := by dsimp [idx];omega
   exact_mod_cast this
  rw [hidx];push_cast;linarith
 let θ_gap : Fin n → ℝ := fun k => Classical.choose (hex_gap k)
 have hθ_spec : ∀ k : Fin n,lo k < θ_gap k ∧ θ_gap k < hi k ∧
   ∀ i : Fin n,cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.v i) ≠ 0 :=
  fun k => Classical.choose_spec (hex_gap k)
 have hgap_no_vert : ∀ (k : Fin n) (θ : ℝ),lo k < θ → θ < hi k →
   ∀ (i : Fin n) (m : ℤ),θ ≠ φ i + m * (2 * π) := by
  intro k θ hlo hhi i m heq
  set j := ord.symm i
  have hφi : φ i = φ (ord j) := by simp [j]
  rw [hφi] at heq
  have hφ_range : ∀ r : Fin n,-π < φ (ord r) ∧ φ (ord r) ≤ π := fun r =>
   ⟨neg_pi_lt_arg _,arg_le_pi _⟩
  have h0_le : ∀ r : Fin n,φ (ord 0) ≤ φ (ord r) := fun r => by
   by_cases h0 : r = 0
   · rw [h0]
   · exact (hstrict (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))))).le
  have hlt_2pi : ∀ r₁ r₂ : Fin n,φ (ord r₁) - φ (ord r₂) < 2 * π := fun r₁ r₂ => by
   linarith [(hφ_range r₁).2,(hφ_range r₂).1]
  dsimp [lo,hi] at hlo hhi
  split_ifs at hhi with hk
  · have hm0 : m = 0 := by
     have h1 : (-1 : ℝ) < m := by nlinarith only [heq,hlo,(hφ_range k).1,(hφ_range j).2,pi_pos]
     have h2 : (m : ℝ) < 1 := by nlinarith only [heq,hhi,(hφ_range ⟨k.val + 1,hk⟩).2,(hφ_range j).1,pi_pos]
     have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
     have h2' : m < 1 := by exact_mod_cast h2
     omega
    rw [hm0] at heq;simp at heq
    have hkj : k < j := hstrict.lt_iff_lt.mp (by linarith)
    have hjk1 : j < ⟨k.val + 1,hk⟩ := hstrict.lt_iff_lt.mp (by linarith)
    have : k.val < j.val := hkj
    have : j.val < k.val + 1 := hjk1
    omega
  · have hk_last : k.val = n - 1 := by omega
    have hle_k : φ (ord j) ≤ φ (ord k) := by
     by_cases hjk : j = k
     · rw [hjk]
     · exact (hstrict (by show j.val < k.val;have := j.isLt;have := Fin.val_ne_of_ne hjk;omega)).le
    have hm_cases : m = 0 ∨ m = 1 := by
     have h1 : (-1 : ℝ) < m := by nlinarith only [heq,hlo,(hφ_range k).1,(hφ_range j).2,pi_pos]
     have h2 : (m : ℝ) < 2 := by nlinarith only [heq,hhi,(hφ_range 0).2,(hφ_range j).1,pi_pos]
     have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
     have h2' : m < 2 := by exact_mod_cast h2
     omega
    rcases hm_cases with rfl | rfl
    · simp at heq;linarith
    · simp at heq;linarith [h0_le j]
 have hact_char : ∀ (k : Fin n) (θ : ℝ),lo k < θ → θ < hi k → ∀ e : Fin n,
   G.actAt (Complex.exp ((θ : ℂ) * I)) e ↔
    (let p := ord.symm e;let q := ord.symm (finRotate n e)
     if G.isUp e then
      (if p.val < q.val then p.val ≤ k.val ∧ k.val < q.val else p.val ≤ k.val ∨ k.val < q.val)
     else
      (if q.val < p.val then q.val ≤ k.val ∧ k.val < p.val else q.val ≤ k.val ∨ k.val < p.val)) := by
  intro k θ hlo hhi e
  have hpair : ∀ (i₁ i₂ : Fin n),0 < cross (G.v i₁) (G.v i₂) →
    ((cross (Complex.exp ((θ : ℂ) * I)) (G.v i₁) < 0 ∧
     0 < cross (Complex.exp ((θ : ℂ) * I)) (G.v i₂)) ↔
    (let p := ord.symm i₁;let q := ord.symm i₂
     if p.val < q.val then p.val ≤ k.val ∧ k.val < q.val else p.val ≤ k.val ∨ k.val < q.val)) := by
   intro i₁ i₂ hcr
   dsimp only
   set p := ord.symm i₁;set q := ord.symm i₂
   have hp_eq : φ i₁ = φ (ord p) := by simp [p]
   have hq_eq : φ i₂ = φ (ord q) := by simp [q]
   have hpq_ne : p ≠ q := fun h => by
    have : i₁ = i₂ := ord.symm.injective h
    rw [this,cross_self] at hcr;linarith
   have hcb := cross_exp_between_iff hcr θ
   dsimp only at hcb
   rw [hcb]
   change (∃ m : ℤ,φ i₁ + m * (2 * π) < θ ∧ θ < (if φ i₁ < φ i₂ then φ i₂ else φ i₂ + 2 * π) + m * (2 * π)) ↔ _
   rw [hp_eq,hq_eq]
   have hφ_lt_iff : φ (ord p) < φ (ord q) ↔ p.val < q.val := hstrict.lt_iff_lt
   have hθ_lo_ge : φ (ord 0) ≤ lo k := by
    dsimp [lo];by_cases h0 : k = 0;· rw [h0]
    · exact (hstrict (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))))).le
   have hθ_hi_le : hi k ≤ φ (ord 0) + 2 * π := by
    dsimp [hi];split_ifs with hk
    · linarith [neg_pi_lt_arg (G.v (ord 0)),arg_le_pi (G.v (ord ⟨k.val + 1,hk⟩))]
    · exact le_rfl
   have hθ_in : φ (ord 0) < θ ∧ θ < φ (ord 0) + 2 * π := ⟨lt_of_le_of_lt hθ_lo_ge hlo,lt_of_lt_of_le hhi hθ_hi_le⟩
   have hle_all : ∀ r : Fin n,φ (ord 0) ≤ φ (ord r) ∧ φ (ord r) < φ (ord 0) + 2 * π := fun r =>
    ⟨by
     by_cases h0 : r = 0
     · rw [h0]
     · exact (hstrict (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun hv => h0 (Fin.ext hv))))).le,
     by linarith [neg_pi_lt_arg (G.v (ord 0)),arg_le_pi (G.v (ord r))]⟩
   have hlo_lt_iff : ∀ r : Fin n,φ (ord r) < θ ↔ r.val ≤ k.val := fun r => by
    constructor
    · intro hlt;by_contra hgt
      have hkr : k.val + 1 ≤ r.val := by omega
      have hk1 : k.val + 1 < n := by have := r.isLt;omega
      have hhi_eq : hi k = φ (ord ⟨k.val + 1,hk1⟩) := by dsimp [hi];rw [dif_pos hk1]
      have hle : φ (ord ⟨k.val + 1,hk1⟩) ≤ φ (ord r) := by
       by_cases he : (⟨k.val + 1,hk1⟩ : Fin n) = r
       · rw [he]
       · exact (hstrict (by show k.val + 1 < r.val;have := Fin.val_ne_of_ne he;dsimp only at this;omega)).le
      linarith
    · intro hle
      have h1 : φ (ord r) ≤ lo k := by
       dsimp [lo];by_cases he : r = k;· rw [he]
       · exact (hstrict (by show r.val < k.val;have := Fin.val_ne_of_ne he;omega)).le
      linarith
   have hθ_lt_iff : ∀ r : Fin n,θ < φ (ord r) ↔ k.val < r.val := fun r => by
    have hne : θ ≠ φ (ord r) := by
     have := hgap_no_vert k θ hlo hhi (ord r) 0;simpa using this
    constructor
    · intro hlt;by_contra hle;exact absurd ((hlo_lt_iff r).mpr (by omega)) (by linarith)
    · intro hlt;by_contra hge
      have hgt : φ (ord r) < θ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
      have := (hlo_lt_iff r).mp hgt;omega
   by_cases hpq : p.val < q.val
   · rw [if_pos (hφ_lt_iff.mpr hpq),if_pos hpq]
     constructor
     · rintro ⟨m,h1,h2⟩
       have hm0 : m = 0 := by
        have h1' : (-1 : ℝ) < m := by nlinarith only [h2,hθ_in.1,(hle_all q).2,pi_pos]
        have h2' : (m : ℝ) < 1 := by nlinarith only [h1,hθ_in.2,(hle_all p).1,pi_pos]
        have ha : (-1 : ℤ) < m := by exact_mod_cast h1'
        have hb : m < 1 := by exact_mod_cast h2'
        omega
       rw [hm0] at h1 h2;simp at h1 h2
       exact ⟨(hlo_lt_iff p).mp h1,(hθ_lt_iff q).mp h2⟩
     · rintro ⟨h1,h2⟩
       exact ⟨0,by simp [(hlo_lt_iff p).mpr h1],by simp [(hθ_lt_iff q).mpr h2]⟩
   · rw [if_neg (mt hφ_lt_iff.mp hpq),if_neg hpq]
     constructor
     · rintro ⟨m,h1,h2⟩
       have hm_cases : m = 0 ∨ m = -1 := by
        have h1' : (-2 : ℝ) < m := by nlinarith only [h2,hθ_in.1,(hle_all q).2,pi_pos]
        have h2' : (m : ℝ) < 1 := by nlinarith only [h1,hθ_in.2,(hle_all p).1,pi_pos]
        have ha : (-2 : ℤ) < m := by exact_mod_cast h1'
        have hb : m < 1 := by exact_mod_cast h2'
        omega
       rcases hm_cases with rfl | rfl
       · simp at h1;exact Or.inl ((hlo_lt_iff p).mp h1)
       · simp at h2;exact Or.inr ((hθ_lt_iff q).mp (by linarith))
     · rintro (h1 | h2)
       · exact ⟨0,by simp [(hlo_lt_iff p).mpr h1],by simp;linarith [(hle_all q).1,hθ_in.2]⟩
       · exact ⟨-1,by simp;linarith [(hle_all p).2,hθ_in.1],by simp;linarith [(hθ_lt_iff q).mpr h2]⟩
  dsimp only [actAt]
  by_cases hU : G.isUp e
  · rw [if_pos hU]
    have hnotL : ¬ (cross (G.v e) (G.v (finRotate n e)) < 0) := by linarith
    constructor
    · rintro (⟨h1,h2,_⟩ | ⟨_,_,h3⟩)
      · exact (hpair e (finRotate n e) hU).mp ⟨h1,h2⟩
      · exact absurd h3 hnotL
    · intro h;exact Or.inl ⟨((hpair e (finRotate n e) hU).mpr h).1,((hpair e (finRotate n e) hU).mpr h).2,hU⟩
  · rw [if_neg hU]
    have hL : G.isLo e := (G.isLow_iff e).mpr hU
    have hcr' : 0 < cross (G.v (finRotate n e)) (G.v e) := by
     have : cross (G.v (finRotate n e)) (G.v e) = -cross (G.v e) (G.v (finRotate n e)) := by dsimp [cross];ring
     linarith
    constructor
    · rintro (⟨_,_,h3⟩ | ⟨h1,h2,_⟩)
      · exact absurd h3 hU
      · exact (hpair (finRotate n e) e hcr').mp ⟨h1,h2⟩
    · intro h;exact Or.inr ⟨((hpair (finRotate n e) e hcr').mpr h).1,((hpair (finRotate n e) e hcr').mpr h).2,hL⟩
 have hsum_range : ∀ (a b : ℕ),a ≤ b → b ≤ n →
   ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < b),(hi k - lo k) =
    (if h : b < n then φ (ord ⟨b,h⟩) else φ (ord 0) + 2 * π) -
    (if h : a < n then φ (ord ⟨a,h⟩) else φ (ord 0) + 2 * π) := by
  intro a b hab hbn
  induction b with
  | zero =>
   have ha0 : a = 0 := by omega
   subst ha0;simp
  | succ m ih =>
   by_cases ham : a = m + 1
   · subst ham;have hemp : Finset.univ.filter (fun k : Fin n => m + 1 ≤ k.val ∧ k.val < m + 1) = ∅ := by
      ext k;simp
     rw [hemp,Finset.sum_empty,sub_self]
   · have ham' : a ≤ m := by omega
     have hih := ih ham' (by omega)
     set idx : Fin n := ⟨m,by omega⟩
     have hsplit : Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < m + 1) =
       insert idx (Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < m)) := by
      ext k;simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,idx]
      constructor
      · intro ⟨h1,h2⟩
        by_cases hkm : k.val = m
        · exact Or.inl (Fin.ext hkm)
        · exact Or.inr ⟨h1,by omega⟩
      · rintro (rfl | ⟨h1,h2⟩)
        · dsimp;omega
        · omega
     have hnot : idx ∉ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < m) := by
      simp [idx]
     rw [hsplit,Finset.sum_insert hnot,hih]
     have hlo_m : lo idx = φ (ord ⟨m,by omega⟩) := rfl
     have hhi_m : hi idx = if h : m + 1 < n then φ (ord ⟨m + 1,h⟩) else φ (ord 0) + 2 * π := rfl
     rw [hlo_m,hhi_m,dif_pos (show m < n by omega)]
     ring
 have hsum_all : ∑ k : Fin n,(hi k - lo k) = 2 * π := by
  have hfilt : Finset.univ.filter (fun k : Fin n => 0 ≤ k.val ∧ k.val < n) = Finset.univ := by
   ext k;simp
  have h := hsum_range 0 n (by omega) le_rfl
  rw [hfilt,dif_neg (by omega),dif_pos (show 0 < n by omega)] at h
  simpa using h
 have hsum_edge : ∀ e : Fin n,
   ∑ k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e),
    (hi k - lo k) = |G.dTheta e| := by
  intro e
  set p := ord.symm e;set q := ord.symm (finRotate n e)
  have hfilt_eq : Finset.univ.filter (fun k : Fin n => G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e) =
    Finset.univ.filter (fun k : Fin n =>
     if G.isUp e then
      (if p.val < q.val then p.val ≤ k.val ∧ k.val < q.val else p.val ≤ k.val ∨ k.val < q.val)
     else
      (if q.val < p.val then q.val ≤ k.val ∧ k.val < p.val else q.val ≤ k.val ∨ k.val < p.val)) := by
   ext k;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   exact hact_char k (θ_gap k) (hθ_spec k).1 (hθ_spec k).2.1 e
  rw [hfilt_eq]
  have hpair_len : ∀ (i₁ i₂ : Fin n),0 < cross (G.v i₁) (G.v i₂) →
    (let a := ord.symm i₁;let b := ord.symm i₂
     ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
      if a.val < b.val then a.val ≤ k.val ∧ k.val < b.val else a.val ≤ k.val ∨ k.val < b.val),
      (hi k - lo k) = arg (G.v i₂ / G.v i₁)) := by
   intro i₁ i₂ hcr
   dsimp only
   set a := ord.symm i₁;set b := ord.symm i₂
   have ha_eq : φ (ord a) = φ i₁ := by simp [a]
   have hb_eq : φ (ord b) = φ i₂ := by simp [b]
   have harg_eq : (if a.val < b.val then φ i₂ - φ i₁ else φ i₂ + 2 * π - φ i₁) =
     arg (G.v i₂ / G.v i₁) := by
    have h1 := arg_div_pos hcr
    have hz1 : G.v i₁ ≠ 0 := G.v_ne i₁
    have hz2 : G.v i₂ ≠ 0 := G.v_ne i₂
    have hexp_eq : ∀ z : ℂ,z ≠ 0 → Complex.exp ((arg z : ℂ) * I) = z / (‖z‖ : ℂ) := by
     intro z hz
     have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
     rw [eq_div_iff hnz,mul_comm];exact norm_mul_exp_arg_mul_I z
    set lhs := if a.val < b.val then φ i₂ - φ i₁ else φ i₂ + 2 * π - φ i₁
    have hlhs_bd : 0 < lhs ∧ lhs < 2 * π := by
     dsimp [lhs];split_ifs with hab
     · have hlt : φ i₁ < φ i₂ := by rw [← ha_eq,← hb_eq];exact hstrict hab
       exact ⟨by linarith,by linarith [neg_pi_lt_arg (G.v i₁),arg_le_pi (G.v i₂)]⟩
     · have hne : a ≠ b := fun h => by
        have := ord.symm.injective h;rw [this,cross_self] at hcr;linarith
       have hlt : φ i₂ < φ i₁ := by
        rw [← ha_eq,← hb_eq]
        exact hstrict (by show b.val < a.val;have := Fin.val_ne_of_ne hne;omega)
       exact ⟨by linarith [neg_pi_lt_arg (G.v i₂),arg_le_pi (G.v i₁)],by linarith⟩
    have hexp_d : Complex.exp (((lhs - arg (G.v i₂ / G.v i₁) : ℝ) : ℂ) * I) = 1 := by
     have h2pi : Complex.exp ((2 * π : ℂ) * I) = 1 := by
      simpa [mul_assoc] using exp_two_pi_mul_I
     have hexp_lhs : Complex.exp ((lhs : ℂ) * I) =
       Complex.exp ((φ i₂ : ℂ) * I) / Complex.exp ((φ i₁ : ℂ) * I) := by
      dsimp [lhs];split_ifs
      · push_cast;rw [sub_mul,Complex.exp_sub]
      · push_cast;rw [sub_mul,add_mul,Complex.exp_sub,Complex.exp_add,h2pi,mul_one]
     have hrew : (((lhs - arg (G.v i₂ / G.v i₁) : ℝ) : ℂ) * I) =
       (lhs : ℂ) * I - (arg (G.v i₂ / G.v i₁) : ℂ) * I := by push_cast;ring
     have hn1 : (‖G.v i₁‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
     have hn2 : (‖G.v i₂‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
     rw [hrew,Complex.exp_sub,hexp_lhs,hexp_eq (G.v i₂) hz2,hexp_eq (G.v i₁) hz1,
      hexp_eq (G.v i₂ / G.v i₁) (div_ne_zero hz2 hz1),norm_div]
     push_cast;field_simp [hn1,hn2,hz1,hz2]
    rw [Complex.exp_eq_one_iff] at hexp_d
    rcases hexp_d with ⟨m,hm⟩
    have hval : lhs - arg (G.v i₂ / G.v i₁) = m * (2 * π) := by
     have him := congrArg Complex.im hm;simp [mul_im] at him;linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith only [hval,hlhs_bd.1,h1.2,pi_pos])
    have hm2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith only [hval,hlhs_bd.2,h1.1,pi_pos])
    have hm0 : m = 0 := by omega
    rw [hm0] at hval;simp at hval;linarith
   rw [← harg_eq]
   by_cases hab : a.val < b.val
   · simp only [if_pos hab]
     have h := hsum_range a.val b.val hab.le b.isLt.le
     rw [dif_pos b.isLt,dif_pos a.isLt] at h
     simpa [ha_eq,hb_eq] using h
   · simp only [if_neg hab]
     have hne : a ≠ b := fun h => by
      have := ord.symm.injective h;rw [this,cross_self] at hcr;linarith
     have hba : b.val < a.val := by have := Fin.val_ne_of_ne hne;omega
     have hdisj : Disjoint (Finset.univ.filter fun k : Fin n => a.val ≤ k.val ∧ k.val < n)
       (Finset.univ.filter fun k : Fin n => 0 ≤ k.val ∧ k.val < b.val) :=
      Finset.disjoint_filter.mpr fun k _ h1 h2 => by omega
     have hunion : Finset.univ.filter (fun k : Fin n => a.val ≤ k.val ∨ k.val < b.val) =
       (Finset.univ.filter fun k : Fin n => a.val ≤ k.val ∧ k.val < n) ∪
       (Finset.univ.filter fun k : Fin n => 0 ≤ k.val ∧ k.val < b.val) := by
      ext k;simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
      have := k.isLt;omega
     rw [hunion,Finset.sum_union hdisj,hsum_range a.val n a.isLt.le le_rfl,
      hsum_range 0 b.val (by omega) b.isLt.le,dif_neg (by omega),dif_pos a.isLt,
      dif_pos b.isLt,dif_pos (show 0 < n by omega)]
     simp only [Fin.eta,ha_eq,hb_eq]
     have h0_eq : (⟨0,show 0 < n by omega⟩ : Fin n) = 0 := rfl
     rw [h0_eq];ring
  by_cases hU : G.isUp e
  · simp only [if_pos hU]
    rw [hpair_len e (finRotate n e) hU,abs_of_pos (by linarith [(G.dTh_bds e).1 hU,pi_pos])]
    rfl
  · simp only [if_neg hU]
    have hL : G.isLo e := (G.isLow_iff e).mpr hU
    have hcr' : 0 < cross (G.v (finRotate n e)) (G.v e) := by
     have : cross (G.v (finRotate n e)) (G.v e) = -cross (G.v e) (G.v (finRotate n e)) := by dsimp [cross];ring
     linarith
    rw [hpair_len (finRotate n e) e hcr']
    have harg_inv : arg (G.v e / G.v (finRotate n e)) = -G.dTheta e := by
     have hlt_pi : G.dTheta e < π := by linarith [(G.dTh_bds e).2 hL,pi_pos]
     dsimp only [dTheta] at hlt_pi ⊢
     rw [show G.v e / G.v (finRotate n e) = (G.v (finRotate n e) / G.v e)⁻¹ by rw [inv_div],
      arg_inv,if_neg hlt_pi.ne]
    rw [harg_inv,abs_of_neg (by linarith [(G.dTh_bds e).2 hL,pi_pos])]
 have hsum_dTheta : ∑ i : Fin n,G.dTheta i = (sRt G.P 0 : ℝ) * (2 * π) := by
  let sgn : Fin n → ℝ := fun e => if G.isUp e then 1 else -1
  have hdTheta_eq : ∀ e : Fin n,G.dTheta e =
    ∑ k : Fin n,if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then
     sgn e * (hi k - lo k) else 0 := by
   intro e
   rw [← Finset.sum_filter,← Finset.mul_sum,hsum_edge e]
   dsimp [sgn];by_cases hU : G.isUp e
   · rw [if_pos hU,one_mul,abs_of_pos (by linarith [(G.dTh_bds e).1 hU,pi_pos])]
   · have hL := (G.isLow_iff e).mpr hU
     rw [if_neg hU,abs_of_neg (by linarith [(G.dTh_bds e).2 hL,pi_pos])];ring
  calc ∑ e : Fin n,G.dTheta e
    = ∑ e : Fin n,∑ k : Fin n,if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then
      sgn e * (hi k - lo k) else 0 := Finset.sum_congr rfl fun e _ => hdTheta_eq e
   _ = ∑ k : Fin n,∑ e : Fin n,if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then
      sgn e * (hi k - lo k) else 0 := Finset.sum_comm
   _ = ∑ k : Fin n,(sRt G.P 0 : ℝ) * (hi k - lo k) := by
     refine Finset.sum_congr rfl fun k _ => ?_
     have halt := ray_alt_ccw G.P G.hccw G.zero_not_bd
      (Complex.exp ((θ_gap k : ℂ) * I)) (norm_exp_ofReal_mul_I _) (hθ_spec k).2.2
     have hsum_k : (∑ e : Fin n,if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then sgn e else 0) =
       (sRt G.P 0 : ℝ) := by
      have h1 := congrArg (Int.cast : ℤ → ℝ) halt.1
      rw [Int.cast_sum] at h1
      rw [← h1,Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [actAt,sgn,isUp,v]
      by_cases h1' : cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) < 0 ∧
        0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) ∧
        0 < cross (G.P.v e) (G.P.v (finRotate n e))
      · have hσ : (if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) < 0 ∧
          0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) ∧
          0 < cross (G.P.v e) (G.P.v (finRotate n e)) then (1 : ℤ)
         else if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) < 0 ∧
          0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) ∧
          cross (G.P.v e) (G.P.v (finRotate n e)) < 0 then -1 else 0) = 1 := if_pos h1'
        rw [if_pos (Or.inl h1'),if_pos h1'.2.2]
        simp only [hσ,ne_eq,one_ne_zero,not_false_eq_true,↓reduceIte,Int.cast_one]
      · by_cases h2' : cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) < 0 ∧
          0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) ∧
          cross (G.P.v e) (G.P.v (finRotate n e)) < 0
        · have hnotU : ¬ 0 < cross (G.P.v e) (G.P.v (finRotate n e)) := by linarith [h2'.2.2]
          have hσ : (if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) ∧
            0 < cross (G.P.v e) (G.P.v (finRotate n e)) then (1 : ℤ)
           else if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) ∧
            cross (G.P.v e) (G.P.v (finRotate n e)) < 0 then -1 else 0) = -1 := by
           rw [if_neg h1',if_pos h2']
          rw [if_pos (Or.inr h2'),if_neg hnotU]
          simp only [hσ,ne_eq,neg_eq_zero,one_ne_zero,not_false_eq_true,↓reduceIte,
           Int.cast_neg,Int.cast_one]
        · have hnotOr : ¬ ((cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) ∧
            0 < cross (G.P.v e) (G.P.v (finRotate n e))) ∨
            (cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) ∧
            cross (G.P.v e) (G.P.v (finRotate n e)) < 0)) := fun h => h.elim h1' h2'
          have hσ : (if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) ∧
            0 < cross (G.P.v e) (G.P.v (finRotate n e)) then (1 : ℤ)
           else if cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v (finRotate n e)) < 0 ∧
            0 < cross (Complex.exp ((θ_gap k : ℂ) * I)) (G.P.v e) ∧
            cross (G.P.v e) (G.P.v (finRotate n e)) < 0 then -1 else 0) = 0 := by
           rw [if_neg h1',if_neg h2']
          rw [if_neg hnotOr]
          simp only [hσ,ne_eq,not_true_eq_false,↓reduceIte]
     calc ∑ e : Fin n,(if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then
         sgn e * (hi k - lo k) else 0)
      = (∑ e : Fin n,if G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e then sgn e else 0) *
        (hi k - lo k) := by rw [Finset.sum_mul];refine Finset.sum_congr rfl fun e _ => ?_;split_ifs <;> ring
      _ = (sRt G.P 0 : ℝ) * (hi k - lo k) := by rw [hsum_k]
   _ = (sRt G.P 0 : ℝ) * ∑ k : Fin n,(hi k - lo k) := by rw [← Finset.mul_sum]
   _ = (sRt G.P 0 : ℝ) * (2 * π) := by rw [hsum_all]
 refine ⟨ord,θ_gap,hstrict,fun k => ⟨(hθ_spec k).1,(hθ_spec k).2.1⟩,fun k => (hθ_spec k).2.2,
  fun k θ hθ e => ?_,hsum_all,fun e => by convert hsum_edge e,hsum_dTheta⟩
 rw [hact_char k θ hθ.1 hθ.2 e,hact_char k (θ_gap k) (hθ_spec k).1 (hθ_spec k).2.1 e]
private noncomputable def linFunc {n : ℕ} (G : PPoly n) (e : Fin n) (z : ℂ) : ℝ :=
 (cross z (G.v (finRotate n e)) + cross (G.v e) z) / cross (G.v e) (G.v (finRotate n e))
private noncomputable def dir {n : ℕ} (G : PPoly n) (v : Fin n) : ℂ :=
 G.v v / (‖G.v v‖ : ℂ)
private lemma norm_dir {n : ℕ} (G : PPoly n) (v : Fin n) : ‖G.dir v‖ = 1 := by
 dsimp [dir];rw [norm_div,Complex.norm_real,norm_of_nonneg (norm_nonneg _)]
 exact div_self (norm_ne_zero_iff.mpr (G.v_ne v))
private lemma n_smul_dir {n : ℕ} (G : PPoly n) (v : Fin n) :
  ‖G.v v‖ • G.dir v = G.v v := by
 dsimp [dir];exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.v_ne v)))
private lemma linFunc_seg {n : ℕ} (G : PPoly n) (e : Fin n) (x y : ℂ) (t : ℝ) :
  G.linFunc e ((1 - t) • x + t • y) = (1 - t) * G.linFunc e x + t * G.linFunc e y := by
 have hD : cross (G.v e) (G.v (finRotate n e)) ≠ 0 := G.cr_edge_ne e
 dsimp [linFunc,cross];simp only [mul_re,mul_im,ofReal_re,
  ofReal_im,zero_mul,sub_zero,add_zero]
 field_simp [hD];ring
private lemma lf_smul_act {n : ℕ} (G : PPoly n) {u : ℂ} {e : Fin n}
  (hact : G.actAt u e) (r : ℝ) :
  G.linFunc e (r • u) = r / G.rAt u e := by
 have hD : cross (G.v e) (G.v (finRotate n e)) ≠ 0 := G.cr_edge_ne e
 have hden : cross u (G.v (finRotate n e)) - cross u (G.v e) ≠ 0 := by
  rcases hact with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩ <;> linarith
 dsimp [linFunc,rAt]
 have hnum : cross ((r : ℂ) * u) (G.v (finRotate n e)) + cross (G.v e) ((r : ℂ) * u) =
   r * (cross u (G.v (finRotate n e)) - cross u (G.v e)) := by
  dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 rw [hnum];field_simp [hD,hden]
private lemma openCone_linFunc_eq_one_mem_openSegment {n : ℕ} (G : PPoly n) (e : Fin n) {z : ℂ}
  (h1 : 0 < cross z (G.v (finRotate n e)) / cross (G.v e) (G.v (finRotate n e)))
  (h2 : 0 < cross (G.v e) z / cross (G.v e) (G.v (finRotate n e)))
  (hf : G.linFunc e z = 1) :
  z ∈ openSegment ℝ (G.v e) (G.v (finRotate n e)) := by
 set D := cross (G.v e) (G.v (finRotate n e))
 have hD : D ≠ 0 := G.cr_edge_ne e
 set s := cross z (G.v (finRotate n e)) / D
 set t := cross (G.v e) z / D
 have hst : s + t = 1 := by
  have : s + t = G.linFunc e z := by dsimp [s,t,linFunc,D];rw [add_div]
  rw [this,hf]
 rw [mem_oseg]
 refine ⟨t,⟨h2,by linarith⟩,?_⟩
 have hcramer : D • z = cross z (G.v (finRotate n e)) • G.v e + cross (G.v e) z • G.v (finRotate n e) := by
  apply Complex.ext <;> dsimp [D,cross] <;>
   simp only [mul_re,mul_im,ofReal_re,ofReal_im,
    zero_mul,sub_zero,add_zero] <;> ring
 have hD_C : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD
 apply mul_left_cancel₀ hD_C
 have hs_eq : 1 - t = s := by linarith
 rw [hs_eq]
 simp only [real_smul,ofReal_div,s,t] at hcramer ⊢
 field_simp [hD_C];linear_combination -hcramer
private lemma rad_pos_open {n : ℕ} (G : PPoly n) {u : ℂ} (_hu : ‖u‖ = 1)
  {e : Fin n} (hact : G.actAt u e) :
  0 < G.rAt u e ∧ (G.rAt u e) • u ∈ openSegment ℝ (G.v e) (G.v (finRotate n e)) := by
 have hpos : 0 < G.rAt u e := by
  dsimp [rAt];rcases hact with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact div_pos h3 (by linarith)
  · exact div_pos_of_neg_of_neg h3 (by linarith)
 refine ⟨hpos,G.openCone_linFunc_eq_one_mem_openSegment e ?_ ?_ ?_⟩
 · have hcr : cross ((G.rAt u e) • u) (G.v (finRotate n e)) = G.rAt u e * cross u (G.v (finRotate n e)) := by
    dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [hcr]
   rcases hact with ⟨_,h2,h3⟩ | ⟨h1,_,h3⟩
   · exact div_pos (mul_pos hpos h2) h3
   · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpos h1) h3
 · have hcr : cross (G.v e) ((G.rAt u e) • u) = -(G.rAt u e * cross u (G.v e)) := by
    dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [hcr]
   rcases hact with ⟨h1,_,h3⟩ | ⟨_,h2,h3⟩
   · exact div_pos (by nlinarith) h3
   · exact div_pos_of_neg_of_neg (by nlinarith) h3
 · rw [G.lf_smul_act hact,div_self hpos.ne']
private lemma rad_ne {n : ℕ} (G : PPoly n) {u : ℂ} (hu : ‖u‖ = 1)
  {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂) (h1 : G.actAt u e₁) (h2 : G.actAt u e₂) :
  G.rAt u e₁ ≠ G.rAt u e₂ := by
 intro heq
 have ho1 := (G.rad_pos_open hu h1).2
 have ho2 := (G.rad_pos_open hu h2).2
 rw [heq] at ho1
 have hsub := G.P.simple e₁ e₂ hne ⟨openSegment_subset_segment ℝ _ _ ho1,openSegment_subset_segment ℝ _ _ ho2⟩
 have hcr0 : ∀ z : ℂ,z = (G.rAt u e₂) • u → cross u z = 0 := fun z hz => by
  rw [hz];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 rcases hsub.1 with ha | hb
 · have := hcr0 (G.v e₁) ha.symm;rcases h1 with ⟨c1,_,_⟩ | ⟨_,c2,_⟩ <;> linarith
 · have := hcr0 (G.v (finRotate n e₁)) hb.symm;rcases h1 with ⟨_,c2,_⟩ | ⟨c1,_,_⟩ <;> linarith
private lemma cone_pos {n : ℕ} (G : PPoly n) {u : ℂ} {e : Fin n}
  (hact : G.actAt u e) {r : ℝ} (hr : 0 < r) :
  0 < cross (r • u) (G.v (finRotate n e)) / cross (G.v e) (G.v (finRotate n e)) ∧
  0 < cross (G.v e) (r • u) / cross (G.v e) (G.v (finRotate n e)) := by
 have hcr1 : cross (r • u) (G.v (finRotate n e)) = r * cross u (G.v (finRotate n e)) := by
  dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 have hcr2 : cross (G.v e) (r • u) = -(r * cross u (G.v e)) := by
  dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
   ofReal_im,zero_mul,sub_zero,add_zero];ring
 rw [hcr1,hcr2]
 rcases hact with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
 · exact ⟨div_pos (mul_pos hr h2) h3,div_pos (by nlinarith) h3⟩
 · exact ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr h1) h3,div_pos_of_neg_of_neg (by nlinarith) h3⟩
private lemma no_cr_lf1 {n : ℕ} (G : PPoly n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  {p q : ℂ} (hp_open : p ∈ openSegment ℝ (G.v e₂) (G.v (finRotate n e₂)))
  (hq_seg : q ∈ G.P.edge e₂)
  (hp1 : 0 < cross p (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)))
  (hp2 : 0 < cross (G.v e₁) p / cross (G.v e₁) (G.v (finRotate n e₁)))
  (hq1 : 0 ≤ cross q (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)))
  (hq2 : 0 ≤ cross (G.v e₁) q / cross (G.v e₁) (G.v (finRotate n e₁)))
  (hopp : (G.linFunc e₁ p < 1 ∧ 1 < G.linFunc e₁ q) ∨ (1 < G.linFunc e₁ p ∧ G.linFunc e₁ q < 1)) :
  False := by
 set D := cross (G.v e₁) (G.v (finRotate n e₁))
 have hD : D ≠ 0 := G.cr_edge_ne e₁
 have hden : G.linFunc e₁ q - G.linFunc e₁ p ≠ 0 := by rcases hopp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> linarith
 let s := (1 - G.linFunc e₁ p) / (G.linFunc e₁ q - G.linFunc e₁ p)
 have hs0 : 0 < s := by
  dsimp [s];rcases hopp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
 have hs1 : s < 1 := by
  dsimp [s];rcases hopp with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [div_lt_one (by linarith)];linarith
  · rw [← neg_div_neg_eq,div_lt_one (by linarith)];linarith
 let z := (1 - s) • p + s • q
 have hz_f : G.linFunc e₁ z = 1 := by
  dsimp only [z];rw [G.linFunc_seg];dsimp [s];field_simp [hden];ring
 have hz_c1 : 0 < cross z (G.v (finRotate n e₁)) / D := by
  have hlin : cross z (G.v (finRotate n e₁)) / D =
    (1 - s) * (cross p (G.v (finRotate n e₁)) / D) + s * (cross q (G.v (finRotate n e₁)) / D) := by
   dsimp [z,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];field_simp [hD];ring
  rw [hlin];nlinarith
 have hz_c2 : 0 < cross (G.v e₁) z / D := by
  have hlin : cross (G.v e₁) z / D =
    (1 - s) * (cross (G.v e₁) p / D) + s * (cross (G.v e₁) q / D) := by
   dsimp [z,cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];field_simp [hD];ring
  rw [hlin];nlinarith
 have hz_e1 : z ∈ openSegment ℝ (G.v e₁) (G.v (finRotate n e₁)) :=
  G.openCone_linFunc_eq_one_mem_openSegment e₁ hz_c1 hz_c2 hz_f
 have hz_e2 : z ∈ G.P.edge e₂ :=
  (convex_segment _ _).segment_subset (openSegment_subset_segment ℝ _ _ hp_open) hq_seg
   (mem_seg.mpr ⟨s,⟨hs0.le,hs1.le⟩,rfl⟩)
 have hsub := G.P.simple e₁ e₂ hne ⟨openSegment_subset_segment ℝ _ _ hz_e1,hz_e2⟩
 rcases mem_oseg.mp hz_e1 with ⟨t,⟨ht0,ht1⟩,hzeq⟩
 rcases hsub.1 with hza | hzb
 · rw [hza] at hzeq
   have : t • (G.v (finRotate n e₁) - G.v e₁) = 0 := by
    simp only [real_smul,ofReal_sub,ofReal_one] at hzeq ⊢
    linear_combination hzeq
   rcases smul_eq_zero.mp this with h0 | h0
   · linarith
   · exact G.P.edge_ne e₁ (sub_eq_zero.mp h0)
 · rw [mem_singleton_iff] at hzb;rw [hzb] at hzeq
   have : (1 - t) • (G.v e₁ - G.v (finRotate n e₁)) = 0 := by
    simp only [real_smul,ofReal_sub,ofReal_one] at hzeq ⊢
    linear_combination hzeq
   rcases smul_eq_zero.mp this with h0 | h0
   · linarith
   · exact G.P.edge_ne e₁ (sub_eq_zero.mp h0).symm
private lemma rad_ord_inv {n : ℕ} (G : PPoly n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  {u₁ u₂ : ℂ} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
  (h11 : G.actAt u₁ e₁) (h12 : G.actAt u₁ e₂)
  (h21 : G.actAt u₂ e₁) (h22 : G.actAt u₂ e₂) :
  G.rAt u₁ e₁ < G.rAt u₁ e₂ ↔ G.rAt u₂ e₁ < G.rAt u₂ e₂ := by
 have hdir : ∀ {v₁ v₂ : ℂ},‖v₁‖ = 1 → ‖v₂‖ = 1 →
   G.actAt v₁ e₁ → G.actAt v₁ e₂ → G.actAt v₂ e₁ → G.actAt v₂ e₂ →
   G.rAt v₁ e₁ < G.rAt v₁ e₂ → G.rAt v₂ e₁ < G.rAt v₂ e₂ := by
  intro v₁ v₂ hv₁ hv₂ ha11 ha12 ha21 ha22 hlt
  by_contra hge
  have hgt : G.rAt v₂ e₂ < G.rAt v₂ e₁ :=
   lt_of_le_of_ne (not_lt.mp hge) (G.rad_ne hv₂ hne ha21 ha22).symm
  have hp := G.rad_pos_open hv₁ ha12
  have hq := G.rad_pos_open hv₂ ha22
  have hpc := G.cone_pos ha11 hp.1
  have hqc := G.cone_pos ha21 hq.1
  have hpf : 1 < G.linFunc e₁ ((G.rAt v₁ e₂) • v₁) := by
   rw [G.lf_smul_act ha11,one_lt_div (G.rad_pos_open hv₁ ha11).1];exact hlt
  have hqf : G.linFunc e₁ ((G.rAt v₂ e₂) • v₂) < 1 := by
   rw [G.lf_smul_act ha21,div_lt_one (G.rad_pos_open hv₂ ha21).1];exact hgt
  exact G.no_cr_lf1 hne hp.2 (openSegment_subset_segment ℝ _ _ hq.2)
   hpc.1 hpc.2 hqc.1.le hqc.2.le (Or.inr ⟨hpf,hqf⟩)
 exact ⟨hdir hu₁ hu₂ h11 h12 h21 h22,hdir hu₂ hu₁ h21 h22 h11 h12⟩
private lemma endpoint_radAt_lt {n : ℕ} (G : PPoly n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  {u : ℂ} (hu : ‖u‖ = 1) (h1 : G.actAt u e₁) (h2 : G.actAt u e₂)
  (hlt : G.rAt u e₁ < G.rAt u e₂)
  {v : Fin n} (hv_end : v = e₂ ∨ v = finRotate n e₂)
  (hv_act : G.actAt (G.dir v) e₁) :
  G.rAt (G.dir v) e₁ < ‖G.v v‖ := by
 have hnv : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
 have hrad_v : 0 < G.rAt (G.dir v) e₁ := (G.rad_pos_open (G.norm_dir v) hv_act).1
 have hne_rad : G.rAt (G.dir v) e₁ ≠ ‖G.v v‖ := by
  intro heq
  have ho := (G.rad_pos_open (G.norm_dir v) hv_act).2
  rw [heq,G.n_smul_dir v] at ho
  have hmem2 : G.v v ∈ G.P.edge e₂ := by
   rcases hv_end with rfl | rfl
   · exact left_mem_segment ℝ _ _
   · exact right_mem_segment ℝ _ _
  have hsub := G.P.simple e₁ e₂ hne ⟨openSegment_subset_segment ℝ _ _ ho,hmem2⟩
  rcases mem_oseg.mp ho with ⟨t,⟨ht0,ht1⟩,hveq⟩
  rcases hsub.1 with ha | hb
  · rw [ha] at hveq
    have : t • (G.v (finRotate n e₁) - G.v e₁) = 0 := by
     simp only [real_smul,ofReal_sub,ofReal_one] at hveq ⊢
     linear_combination hveq
    rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e₁ (sub_eq_zero.mp h0)]
  · rw [mem_singleton_iff] at hb;rw [hb] at hveq
    have : (1 - t) • (G.v e₁ - G.v (finRotate n e₁)) = 0 := by
     simp only [real_smul,ofReal_sub,ofReal_one] at hveq ⊢
     linear_combination hveq
    rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e₁ (sub_eq_zero.mp h0).symm]
 by_contra hge
 have hgt : ‖G.v v‖ < G.rAt (G.dir v) e₁ := lt_of_le_of_ne (not_lt.mp hge) hne_rad.symm
 have hp := G.rad_pos_open hu h2
 have hpc := G.cone_pos h1 hp.1
 have hqc := G.cone_pos hv_act hnv
 rw [G.n_smul_dir v] at hqc
 have hpf : 1 < G.linFunc e₁ ((G.rAt u e₂) • u) := by
  rw [G.lf_smul_act h1,one_lt_div (G.rad_pos_open hu h1).1];exact hlt
 have hqf : G.linFunc e₁ (G.v v) < 1 := by
  rw [← G.n_smul_dir v,G.lf_smul_act hv_act,div_lt_one hrad_v];exact hgt
 have hq_mem : G.v v ∈ G.P.edge e₂ := by
  rcases hv_end with rfl | rfl <;> [exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _]
 exact G.no_cr_lf1 hne hp.2 hq_mem hpc.1 hpc.2 hqc.1.le hqc.2.le (Or.inr ⟨hpf,hqf⟩)
private lemma radAt_lt_of_endpoints_in_cone {n : ℕ} (G : PPoly n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  {u : ℂ} (hu : ‖u‖ = 1) (h1 : G.actAt u e₁) (h2 : G.actAt u e₂)
  (hcone_a : 0 ≤ cross (G.v e₂) (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)) ∧
        0 ≤ cross (G.v e₁) (G.v e₂) / cross (G.v e₁) (G.v (finRotate n e₁)))
  (hcone_b : 0 ≤ cross (G.v (finRotate n e₂)) (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)) ∧
        0 ≤ cross (G.v e₁) (G.v (finRotate n e₂)) / cross (G.v e₁) (G.v (finRotate n e₁))) :
  G.rAt u e₁ < G.rAt u e₂ := by
 by_contra hge
 have hlt : G.rAt u e₂ < G.rAt u e₁ :=
  lt_of_le_of_ne (not_lt.mp hge) (G.rad_ne hu hne h1 h2).symm
 have hp := G.rad_pos_open hu h2
 have hpc := G.cone_pos h1 hp.1
 have hpf : G.linFunc e₁ ((G.rAt u e₂) • u) < 1 := by
  rw [G.lf_smul_act h1,div_lt_one (G.rad_pos_open hu h1).1];exact hlt
 have hfa_le : G.linFunc e₁ (G.v e₂) ≤ 1 := by
  by_contra hgt;push Not at hgt
  exact G.no_cr_lf1 hne hp.2 (left_mem_segment ℝ _ _)
   hpc.1 hpc.2 hcone_a.1 hcone_a.2 (Or.inl ⟨hpf,hgt⟩)
 have hfb_le : G.linFunc e₁ (G.v (finRotate n e₂)) ≤ 1 := by
  by_contra hgt;push Not at hgt
  exact G.no_cr_lf1 hne hp.2 (right_mem_segment ℝ _ _)
   hpc.1 hpc.2 hcone_b.1 hcone_b.2 (Or.inl ⟨hpf,hgt⟩)
 have htri_orig : ∀ (k : Fin n),
   0 ≤ cross (G.v k) (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)) →
   0 ≤ cross (G.v e₁) (G.v k) / cross (G.v e₁) (G.v (finRotate n e₁)) →
   G.linFunc e₁ (G.v k) ≤ 1 →
   ∃ ca cb cc : ℝ,0 ≤ ca ∧ 0 ≤ cb ∧ 0 ≤ cc ∧ ca + cb + cc = 1 ∧
    G.orig k = ca • G.O + cb • G.orig e₁ + cc • G.orig (finRotate n e₁) := by
  intro k hc1 hc2 hfk
  set D := cross (G.v e₁) (G.v (finRotate n e₁))
  have hD : D ≠ 0 := G.cr_edge_ne e₁
  let cb := cross (G.v k) (G.v (finRotate n e₁)) / D
  let cc := cross (G.v e₁) (G.v k) / D
  let ca := 1 - cb - cc
  have hcbcc : cb + cc = G.linFunc e₁ (G.v k) := by dsimp [cb,cc,linFunc,D];rw [add_div]
  refine ⟨ca,cb,cc,by dsimp [ca];linarith,hc1,hc2,by dsimp [ca];ring,?_⟩
  have hcramer : D • G.v k = cross (G.v k) (G.v (finRotate n e₁)) • G.v e₁ +
    cross (G.v e₁) (G.v k) • G.v (finRotate n e₁) := by
   apply Complex.ext <;> dsimp [D,cross] <;>
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,
     zero_mul,sub_zero,add_zero] <;> ring
  have hvk_eq : G.v k = cb • G.v e₁ + cc • G.v (finRotate n e₁) := by
   have hD_C : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD
   apply mul_left_cancel₀ hD_C
   simp only [real_smul,ofReal_div,cb,cc] at hcramer ⊢
   field_simp [hD_C];linear_combination hcramer
  apply diagMap_injective G.ha G.hb G.O
  rw [← G.hv_eq k]
  change G.v k = _
  rw [hvk_eq]
  change cb • G.P.v e₁ + cc • G.P.v (finRotate n e₁) = _
  rw [G.hv_eq e₁,G.hv_eq (finRotate n e₁)]
  apply Complex.ext <;> dsimp [diagMap] <;>
   simp only [mul_re,mul_im,
    ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] <;>
   · dsimp [ca];ring
 have horig_inj : Function.Injective G.orig := fun i j h => G.P.inj (by rw [G.hv_eq i,G.hv_eq j,h])
 have hne_pair : ¬ ((G.orig e₂ = G.orig e₁ ∧ G.orig (finRotate n e₂) = G.orig (finRotate n e₁)) ∨
   (G.orig e₂ = G.orig (finRotate n e₁) ∧ G.orig (finRotate n e₂) = G.orig e₁)) := by
  rintro (⟨h1',_⟩ | ⟨h1',h2'⟩)
  · exact hne (horig_inj h1').symm
  · have ha : e₂ = finRotate n e₁ := horig_inj h1'
    have hb : finRotate n e₂ = e₁ := horig_inj h2'
    have hrot2 : finRotate n (finRotate n e₁) = e₁ := by rw [← ha,hb]
    have hn3 : 3 ≤ n := G.P.hn
    have hv1 := congrArg Fin.val hrot2
    rw [val_rot,val_rot] at hv1
    have := e₁.isLt;split_ifs at hv1 <;> omega
 have hlt1 := triangle_diameter_strict_lt (G.horig_lt e₁) (G.horig_lt (finRotate n e₁)) (G.hunit e₁)
  (htri_orig e₂ hcone_a.1 hcone_a.2 hfa_le)
  (htri_orig (finRotate n e₂) hcone_b.1 hcone_b.2 hfb_le) hne_pair
 linarith [G.hunit e₂]
private lemma vtype_imm_bel {n : ℕ} (G : PPoly n) {v e : Fin n}
  (hact : G.actAt (G.dir v) e)
  (hlt : G.rAt (G.dir v) e < ‖G.v v‖)
  (himm : ∀ e' : Fin n,G.actAt (G.dir v) e' →
   ¬ (G.rAt (G.dir v) e < G.rAt (G.dir v) e' ∧ G.rAt (G.dir v) e' < ‖G.v v‖)) :
  (G.isVU v ∨ G.isR v) ↔ G.isLo e := by
 classical
 set u := G.dir v
 have hu_norm : ‖u‖ = 1 := G.norm_dir v
 have hnv_pos : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
 have hr_pos : 0 < G.rAt u e := (G.rad_pos_open hu_norm hact).1
 have hopen_rad_miss : ∀ r : ℝ,G.rAt u e < r → r < ‖G.v v‖ → r • u ∉ G.P.bd := by
  intro r hr1 hr2 hmem
  rcases mem_iUnion.mp hmem with ⟨e',he'⟩
  have hnot_inc : e' ≠ v ∧ finRotate n e' ≠ v := by
   constructor
   · intro h;subst h
     rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
     have hcr0 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) = 0 := by
      rw [hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];ring
     have hcr1 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
       t * cross u (G.v (finRotate n e')) := by
      have hu_v : cross u (G.v e') = 0 := by
       rw [← G.n_smul_dir e'];dsimp [u,cross];simp only [mul_re,mul_im,
        ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
      dsimp [cross] at hu_v ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination (1 - t) * hu_v
     rw [hcr1] at hcr0
     have hcr_ne : cross u (G.v (finRotate n e')) ≠ 0 := by
      intro h0;apply G.cr_edge_ne e'
      rw [← G.n_smul_dir e'];change cross (‖G.v e'‖ • u) _ = 0
      dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v e'‖ * h0
     have ht0' : t = 0 := (mul_eq_zero.mp hcr0).resolve_right hcr_ne
     rw [ht0'] at hteq;simp at hteq
     have hnorm := congrArg norm hteq
     rw [norm_mul,Complex.norm_real,norm_of_nonneg (by linarith),hu_norm,mul_one] at hnorm
     linarith
   · intro h
     rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
     rw [h] at hteq
     have hcr0 : cross u ((1 - t) • G.v e' + t • G.v v) = 0 := by
      rw [hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];ring
     have hcr1 : cross u ((1 - t) • G.v e' + t • G.v v) = (1 - t) * cross u (G.v e') := by
      have hu_v : cross u (G.v v) = 0 := by
       rw [← G.n_smul_dir v];dsimp [u,cross];simp only [mul_re,mul_im,
        ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
      dsimp [cross] at hu_v ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination t * hu_v
     rw [hcr1] at hcr0
     have hcr_ne : cross u (G.v e') ≠ 0 := by
      intro h0;apply G.cr_edge_ne e'
      rw [h,← G.n_smul_dir v];change cross _ (‖G.v v‖ • u) = 0
      dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination -‖G.v v‖ * h0
     have ht1' : t = 1 := by have := (mul_eq_zero.mp hcr0).resolve_right hcr_ne;linarith
     rw [ht1'] at hteq;simp at hteq
     have hnorm := congrArg norm hteq
     rw [norm_mul,Complex.norm_real,norm_of_nonneg (by linarith),hu_norm,mul_one] at hnorm
     linarith
  have hcr_e'1 : cross u (G.v e') ≠ 0 := by
   intro h0;apply G.hcross v e' hnot_inc.1.symm
   change cross (G.v v) _ = 0
   rw [← G.n_smul_dir v];change cross (‖G.v v‖ • u) _ = 0
   dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v v‖ * h0
  have hcr_e'2 : cross u (G.v (finRotate n e')) ≠ 0 := by
   intro h0;apply G.hcross v (finRotate n e') hnot_inc.2.symm
   change cross (G.v v) _ = 0
   rw [← G.n_smul_dir v];change cross (‖G.v v‖ • u) _ = 0
   dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v v‖ * h0
  rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
   have h1 : normSq u = 1 := by rw [normSq_eq_norm_sq,hu_norm];norm_num
   rw [normSq_apply] at h1;linarith
  have hcross0 : (1 - t) * cross u (G.v e') + t * cross u (G.v (finRotate n e')) = 0 := by
   have h1 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
     (1 - t) * cross u (G.v e') + t * cross u (G.v (finRotate n e')) := by
    dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [← h1,hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  have hdot_eq : (1 - t) * dot u (G.v e') + t * dot u (G.v (finRotate n e')) = r := by
   have h1 : dot u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
     (1 - t) * dot u (G.v e') + t * dot u (G.v (finRotate n e')) := by
    dsimp [dot];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [← h1,hteq];dsimp [dot];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination r * hu_sq
  have ht_pos : 0 < t := by
   by_contra h;have ht' : t = 0 := le_antisymm (not_lt.mp h) ht0
   rw [ht'] at hcross0;simp only [sub_zero,one_mul,zero_mul,add_zero] at hcross0;exact hcr_e'1 hcross0
  have ht_lt1 : t < 1 := by
   by_contra h;have ht' : t = 1 := le_antisymm ht1 (not_lt.mp h)
   rw [ht'] at hcross0;simp only [sub_self,zero_mul,zero_add,one_mul] at hcross0;exact hcr_e'2 hcross0
  have hden_ne : cross u (G.v (finRotate n e')) - cross u (G.v e') ≠ 0 := by
   intro h;have : cross u (G.v e') = 0 := by nlinarith
   exact hcr_e'1 this
  have ht_val : t = (-cross u (G.v e')) / (cross u (G.v (finRotate n e')) - cross u (G.v e')) := by
   field_simp [hden_ne];linarith
  have hr_eq : r = G.rAt u e' := by
   rw [← hdot_eq,ht_val];dsimp [rAt];field_simp [hden_ne]
   dsimp [dot,cross]
   linear_combination ((G.v e').re * (G.v (finRotate n e')).im -
    (G.v e').im * (G.v (finRotate n e')).re) * hu_sq
  have hact' : G.actAt u e' := by
   dsimp only [actAt]
   rcases lt_or_gt_of_ne hcr_e'1 with ha | ha <;> rcases lt_or_gt_of_ne hcr_e'2 with hb | hb
   · nlinarith
   · refine Or.inl ⟨ha,hb,?_⟩
     have hrad_pos : 0 < G.rAt u e' := by linarith
     dsimp only [rAt] at hrad_pos
     exact (div_pos_iff_of_pos_right (show 0 < cross u (G.v (finRotate n e')) - cross u (G.v e') by linarith)).mp hrad_pos
   · refine Or.inr ⟨hb,ha,?_⟩
     have h1 : G.rAt u e' = (-cross (G.v e') (G.v (finRotate n e'))) /
       (cross u (G.v e') - cross u (G.v (finRotate n e'))) := by
      dsimp [rAt];rw [← neg_div_neg_eq];congr 1;ring
     have hrad_pos : 0 < (-cross (G.v e') (G.v (finRotate n e'))) /
       (cross u (G.v e') - cross u (G.v (finRotate n e'))) := by linarith
     have h2 := (div_pos_iff_of_pos_right (show 0 < cross u (G.v e') - cross u (G.v (finRotate n e')) by linarith)).mp hrad_pos
     linarith
   · nlinarith
  exact himm e' hact' ⟨hr_eq ▸ hr1,hr_eq ▸ hr2⟩
 let r_mid := (G.rAt u e + ‖G.v v‖) / 2
 have hrm1 : G.rAt u e < r_mid := by dsimp [r_mid];linarith
 have hrm2 : r_mid < ‖G.v v‖ := by dsimp [r_mid];linarith
 rcases G.inw_sRt_iff v with ⟨t₀,ht₀,ht₀1,hinw⟩
 let t := min (t₀ / 2) ((‖G.v v‖ - r_mid) / (2 * ‖G.v v‖))
 have ht_pos : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by linarith))
 have ht_lt : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have hsr_inw := (hinw t ht_pos ht_lt).2
 have hrm_lt_pt : r_mid < (1 - t) * ‖G.v v‖ := by
  have h1 : t ≤ (‖G.v v‖ - r_mid) / (2 * ‖G.v v‖) := min_le_right _ _
  have h2 : t * (2 * ‖G.v v‖) ≤ ‖G.v v‖ - r_mid := (le_div_iff₀ (by linarith)).mp h1
  linarith
 have hsr_mid_eq : sRt G.P (r_mid • u) = if G.isVU v ∨ G.isR v then 1 else 0 := by
  have hseg : ∀ z ∈ segment ℝ ((1 - t) • G.v v) (r_mid • u),z ∉ G.P.bd := by
   intro z hz
   rcases mem_seg.mp hz with ⟨s,⟨hs0,hs1⟩,rfl⟩
   have heq : (1 - s) • ((1 - t) • G.v v) + s • (r_mid • u) =
     ((1 - s) * ((1 - t) * ‖G.v v‖) + s * r_mid) • u := by
    conv_lhs => rw [← G.n_smul_dir v]
    change (1 - s) • ((1 - t) • (‖G.v v‖ • u)) + s • (r_mid • u) = _
    simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
     ofReal_mul];ring
   rw [heq]
   exact hopen_rad_miss _ (by nlinarith) (by nlinarith)
  rw [sRt_seg G.P hseg,hsr_inw]
 let K' : Set ℂ := segment ℝ ((G.rAt u e) • u) (r_mid • u)
 let F_other : Set ℂ := ⋃ (e' : Fin n) (_ : e' ≠ e),G.P.edge e'
 have hK'_comp : IsCompact K' := by
  have hseg : K' = (fun s : ℝ => (1 - s) • ((G.rAt u e) • u) + s • (r_mid • u)) '' Icc 0 1 := by
   ext z;simp [K',mem_seg]
  rw [hseg];exact isCompact_Icc.image (by fun_prop)
 have hF_closed : IsClosed F_other := by
  refine isClosed_iUnion_of_finite fun e' => isClosed_iUnion_of_finite fun _ => ?_
  have hseg : G.P.edge e' = (fun s : ℝ => (1 - s) • G.v e' + s • G.v (finRotate n e')) '' Icc 0 1 := by
   ext z;simp [SPoly.edge,mem_seg]
  rw [hseg];exact (isCompact_Icc.image (by fun_prop)).isClosed
 have hK'_disj : Disjoint K' F_other := by
  rw [Set.disjoint_left]
  intro z hzK hzF
  rcases mem_seg.mp hzK with ⟨s,⟨hs0,hs1⟩,rfl⟩
  have hz_eq : (1 - s) • ((G.rAt u e) • u) + s • (r_mid • u) =
    ((1 - s) * G.rAt u e + s * r_mid) • u := by
   simp only [real_smul,ofReal_add,ofReal_sub,ofReal_one,
    ofReal_mul];ring
  rw [hz_eq] at hzF
  rcases mem_iUnion.mp hzF with ⟨e',he'⟩
  rcases mem_iUnion.mp he' with ⟨hne',hmem'⟩
  by_cases hs : s = 0
  · rw [hs] at hmem';simp only [sub_zero,one_mul,zero_mul,add_zero] at hmem'
    have ho := (G.rad_pos_open hu_norm hact).2
    have hsub := G.P.simple e e' hne'.symm ⟨openSegment_subset_segment ℝ _ _ ho,hmem'⟩
    rcases mem_oseg.mp ho with ⟨t1,⟨ht10,ht11⟩,hteq1⟩
    rcases hsub.1 with ha | hb
    · rw [ha] at hteq1
      have : t1 • (G.v (finRotate n e) - G.v e) = 0 := by
       simp only [real_smul,ofReal_sub,ofReal_one] at hteq1 ⊢
       linear_combination hteq1
      rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e (sub_eq_zero.mp h0)]
    · rw [mem_singleton_iff] at hb;rw [hb] at hteq1
      have : (1 - t1) • (G.v e - G.v (finRotate n e)) = 0 := by
       simp only [real_smul,ofReal_sub,ofReal_one] at hteq1 ⊢
       linear_combination hteq1
      rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e (sub_eq_zero.mp h0).symm]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    exact hopen_rad_miss _ (by nlinarith) (by nlinarith) (mem_iUnion.mpr ⟨e',hmem'⟩)
 have hex_ρ : ∃ ρ : ℝ,0 < ρ ∧ ∀ z ∈ K',∀ w ∈ F_other,ρ ≤ dist z w := by
  by_cases hFne : F_other.Nonempty
  · have hK_ne : K'.Nonempty := ⟨r_mid • u,right_mem_segment ℝ _ _⟩
    have hcont : Continuous (fun z : ℂ => Metric.infDist z F_other) := Metric.continuous_infDist_pt F_other
    rcases hK'_comp.exists_isMinOn hK_ne hcont.continuousOn with ⟨z₀,hz₀K,hmin⟩
    have hz₀_not : z₀ ∉ F_other := Set.disjoint_left.mp hK'_disj hz₀K
    have hpos_ρ : 0 < Metric.infDist z₀ F_other := (hF_closed.notMem_iff_infDist_pos hFne).mp hz₀_not
    refine ⟨Metric.infDist z₀ F_other,hpos_ρ,fun z hz w hw => le_trans (hmin hz) (Metric.infDist_le_dist_of_mem hw)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hFne
    exact ⟨1,zero_lt_one,fun _ _ w hw => by rw [hFne] at hw;simp at hw⟩
 rcases hex_ρ with ⟨ρ,hρ_pos,hρ_sep⟩
 rcases sRt_loc G.P (hopen_rad_miss r_mid hrm1 hrm2) with ⟨ρ₂,hρ₂_pos,hball_mid⟩
 have hex_u' : ∃ u' : ℂ,‖u'‖ = 1 ∧ (∀ i : Fin n,cross u' (G.v i) ≠ 0) ∧
   G.actAt u' e ∧ G.rAt u' e < r_mid ∧
   dist (r_mid • u') (r_mid • u) < ρ₂ ∧
   (∀ r : ℝ,G.rAt u' e ≤ r → r ≤ r_mid → ∃ z ∈ K',dist (r • u') z < ρ) := by
  set θ₀ := arg u
  have hu_exp : Complex.exp ((θ₀ : ℂ) * I) = u := by
   have h1 := norm_mul_exp_arg_mul_I u
   rw [hu_norm,ofReal_one,one_mul] at h1;exact h1
  let g : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * I)
  have hg_cont : Continuous g := by fun_prop
  have hcont_c1 : Continuous (fun θ : ℝ => cross (g θ) (G.v e)) := by
   dsimp [cross];fun_prop
  have hcont_c2 : Continuous (fun θ : ℝ => cross (g θ) (G.v (finRotate n e))) := by
   dsimp [cross];fun_prop
  have hden_ne : cross u (G.v (finRotate n e)) - cross u (G.v e) ≠ 0 := by
   rcases hact with ⟨h1,h2,_⟩ | ⟨h1,h2,_⟩ <;> linarith
  have hcont_rad : ContinuousAt (fun θ : ℝ => G.rAt (g θ) e) θ₀ := by
   dsimp only [rAt]
   exact ContinuousAt.div continuousAt_const
    (hcont_c2.continuousAt.sub hcont_c1.continuousAt) (by rw [show g θ₀ = u from hu_exp];exact hden_ne)
  have hev_act : ∀ᶠ θ in nhds θ₀,G.actAt (g θ) e := by
   dsimp only [actAt]
   rcases hact with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
   · have e1 := (hcont_c1.continuousAt (x := θ₀)).eventually (gt_mem_nhds (by dsimp only;rw [show g θ₀ = u from hu_exp];exact h1))
     have e2 := (hcont_c2.continuousAt (x := θ₀)).eventually (lt_mem_nhds (by dsimp only;rw [show g θ₀ = u from hu_exp];exact h2))
     filter_upwards [e1,e2] with θ hθ1 hθ2;exact Or.inl ⟨hθ1,hθ2,h3⟩
   · have e1 := (hcont_c2.continuousAt (x := θ₀)).eventually (gt_mem_nhds (by dsimp only;rw [show g θ₀ = u from hu_exp];exact h1))
     have e2 := (hcont_c1.continuousAt (x := θ₀)).eventually (lt_mem_nhds (by dsimp only;rw [show g θ₀ = u from hu_exp];exact h2))
     filter_upwards [e1,e2] with θ hθ1 hθ2;exact Or.inr ⟨hθ1,hθ2,h3⟩
  have hev_rad : ∀ᶠ θ in nhds θ₀,G.rAt (g θ) e < r_mid ∧ |G.rAt (g θ) e - G.rAt u e| < ρ / 2 := by
   have e1 := hcont_rad.eventually (gt_mem_nhds (by dsimp only;rw [show g θ₀ = u from hu_exp];exact hrm1))
   have e2 := hcont_rad.eventually (Metric.ball_mem_nhds _ (half_pos hρ_pos))
   filter_upwards [e1,e2] with θ hθ1 hθ2
   rw [show g θ₀ = u from hu_exp,Real.dist_eq] at hθ2
   exact ⟨hθ1,hθ2⟩
  have hrm_pos : 0 < r_mid := by linarith
  have hev_close : ∀ᶠ θ in nhds θ₀,dist (g θ) u < min (ρ₂ / r_mid) (ρ / (2 * r_mid)) :=
   (hg_cont.continuousAt (x := θ₀)).eventually
    (Metric.ball_mem_nhds _ (lt_min (div_pos hρ₂_pos hrm_pos) (div_pos hρ_pos (show (0 : ℝ) < 2 * r_mid by linarith))))
    |>.mono fun θ hθ => by simpa [g,hu_exp] using hθ
  have hev_all := hev_act.and (hev_rad.and hev_close)
  rcases Metric.eventually_nhds_iff.mp hev_all with ⟨δ,hδ_pos,hδ_prop⟩
  let bad : Set ℝ := ⋃ (i : Fin n) (m : Fin 11),{arg (G.v i) + ((m.val : ℤ) - 5) * π}
  have hfin : bad.Finite := finite_iUnion fun _ => finite_iUnion fun _ => finite_singleton _
  have hinf : (Ioo θ₀ (θ₀ + min δ 1)).Infinite := Ioo_infinite (by linarith [lt_min hδ_pos one_pos])
  rcases (hinf.sdiff hfin).nonempty with ⟨θ,⟨hθ1,hθ2⟩,hnot_bad⟩
  have hdist_θ : dist θ θ₀ < δ := by
   rw [Real.dist_eq,abs_of_pos (by linarith)]
   exact lt_of_lt_of_le (by linarith) (min_le_left δ 1)
  rcases hδ_prop hdist_θ with ⟨hact',⟨hrad',hrad_diff⟩,hclose'⟩
  refine ⟨g θ,norm_exp_ofReal_mul_I θ,?_,hact',hrad',?_,?_⟩
  · intro i hcr0
    rw [cr_exp_sin] at hcr0
    have hsin0 : Real.sin (arg (G.v i) - θ) = 0 :=
     (mul_eq_zero.mp hcr0).resolve_left (norm_ne_zero_iff.mpr (G.v_ne i))
    rw [Real.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨m,hm⟩
    have hθ_lo : -π < θ := by linarith [neg_pi_lt_arg u]
    have hθ_hi : θ < π + 1 := by linarith [arg_le_pi u,min_le_right δ 1]
    have hm1 : (-5 : ℤ) < -m := by exact_mod_cast (show (-5 : ℝ) < -m by nlinarith only [hm,hθ_lo,arg_le_pi (G.v i),pi_pos,Real.pi_gt_three])
    have hm2 : -m < 6 := by exact_mod_cast (show (-m : ℝ) < 6 by nlinarith only [hm,hθ_hi,neg_pi_lt_arg (G.v i),pi_pos,Real.pi_gt_three])
    let idx : Fin 11 := ⟨(-m + 5).toNat,by omega⟩
    apply hnot_bad
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨idx,mem_singleton_iff.mpr ?_⟩⟩
    have hidx : ((idx.val : ℤ) - 5 : ℝ) = (-m : ℤ) := by
     have : (idx.val : ℤ) - 5 = -m := by dsimp [idx];omega
     exact_mod_cast this
    rw [hidx];push_cast;linarith
  · rw [dist_eq_norm,show r_mid • g θ - r_mid • u = r_mid • (g θ - u) by rw [smul_sub],
     norm_smul,norm_of_nonneg hrm_pos.le]
    have h1 : ‖g θ - u‖ < ρ₂ / r_mid := by
     rw [← dist_eq_norm];exact lt_of_lt_of_le hclose' (min_le_left _ _)
    have h2 := (lt_div_iff₀ hrm_pos).mp h1
    linarith
  · intro r hr_lo hr_hi
    let r' := max (G.rAt u e) r
    have hr'_K : r' • u ∈ K' := by
     rw [mem_seg]
     refine ⟨(r' - G.rAt u e) / (r_mid - G.rAt u e),
      ⟨div_nonneg (by dsimp [r'];linarith [le_max_left (G.rAt u e) r]) (by linarith),
       (div_le_one (by linarith)).mpr (sub_le_sub_right (by dsimp [r'];exact max_le hrm1.le hr_hi) _)⟩,?_⟩
     have hden' : (r_mid : ℂ) - (G.rAt u e : ℂ) ≠ 0 := by
      rw [← ofReal_sub]
      exact ofReal_ne_zero.mpr (show r_mid - G.rAt u e ≠ 0 by linarith)
     simp only [real_smul,ofReal_sub,ofReal_one,ofReal_div]
     field_simp [hden'];ring
    refine ⟨r' • u,hr'_K,?_⟩
    have hrr' : |r - r'| < ρ / 2 := by
     dsimp [r']
     by_cases hle : G.rAt u e ≤ r
     · rw [max_eq_right hle,sub_self,abs_zero];exact half_pos hρ_pos
     · rw [max_eq_left (le_of_not_ge hle),abs_of_neg (by linarith)]
       rw [abs_lt] at hrad_diff;linarith
    have hr_nonneg : 0 ≤ r := le_trans (G.rad_pos_open (norm_exp_ofReal_mul_I θ) hact').1.le hr_lo
    have hclose_r : r * ‖g θ - u‖ < ρ / 2 := by
     have h1 : ‖g θ - u‖ < ρ / (2 * r_mid) := by
      rw [← dist_eq_norm];exact lt_of_lt_of_le hclose' (min_le_right _ _)
     have h2 : r_mid * ‖g θ - u‖ < ρ / 2 := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * r_mid)).mp h1;linarith
     nlinarith [norm_nonneg (g θ - u)]
    calc dist (r • g θ) (r' • u)
      ≤ dist (r • g θ) (r • u) + dist (r • u) (r' • u) := dist_triangle _ _ _
     _ = r * ‖g θ - u‖ + |r - r'| := by
       rw [dist_eq_norm,dist_eq_norm,← smul_sub,← sub_smul,norm_smul,norm_smul,
        norm_of_nonneg hr_nonneg,Real.norm_eq_abs,hu_norm,mul_one]
     _ < ρ := by linarith
 rcases hex_u' with ⟨u',hu'_norm,hgen',hact',hrad'_lt,hdist_mid,hK'_close⟩
 have halt := ray_alt_ccw G.P G.hccw G.zero_not_bd u' hu'_norm hgen'
 have hno_between : ∀ e' : Fin n,G.actAt u' e' →
   ¬ (G.rAt u' e < G.rAt u' e' ∧ G.rAt u' e' ≤ r_mid) := by
  intro e' he' ⟨hlo,hhi⟩
  have hne' : e' ≠ e := fun h => by subst h;linarith
  have ho' := (G.rad_pos_open hu'_norm he').2
  rcases hK'_close (G.rAt u' e') hlo.le hhi with ⟨z,hzK,hdist⟩
  have hmemF : (G.rAt u' e') • u' ∈ F_other :=
   mem_iUnion.mpr ⟨e',mem_iUnion.mpr ⟨hne',openSegment_subset_segment ℝ _ _ ho'⟩⟩
  have hge := hρ_sep z hzK _ hmemF
  rw [dist_comm] at hge;linarith
 have hsr_u'_mid : sRt G.P (r_mid • u') = if G.isUp e then 0 else 1 := by
  have hu'_ne : u' ≠ 0 := by intro h;rw [h,norm_zero] at hu'_norm;norm_num at hu'_norm
  have hnot_bd_mid : r_mid • u' ∉ G.P.bd := by
   intro hmem;rcases mem_iUnion.mp hmem with ⟨e',he'⟩
   by_cases hee' : e' = e
   · rw [hee'] at he'
     have hf1 : G.linFunc e (r_mid • u') = 1 := by
      rcases mem_seg.mp he' with ⟨s,_,hseq⟩
      rw [← hseq,G.linFunc_seg]
      have hfa : G.linFunc e (G.v e) = 1 := by
       dsimp [linFunc];rw [cross_self,add_zero,div_self (G.cr_edge_ne e)]
      have hfb : G.linFunc e (G.v (finRotate n e)) = 1 := by
       dsimp [linFunc];rw [cross_self,zero_add,div_self (G.cr_edge_ne e)]
      rw [hfa,hfb];ring
     rw [G.lf_smul_act hact',div_eq_one_iff_eq (G.rad_pos_open hu'_norm hact').1.ne'] at hf1
     linarith
   · rcases hK'_close r_mid hrad'_lt.le le_rfl with ⟨z,hzK,hdist⟩
     have hge := hρ_sep z hzK _ (mem_iUnion.mpr ⟨e',mem_iUnion.mpr ⟨hee',he'⟩⟩)
     rw [dist_comm] at hge;linarith
  have hrot_mid := signedRight_rot_unit_inv G.P hu'_norm hnot_bd_mid
  have hmul : u'⁻¹ * (r_mid • u') = (r_mid : ℂ) := by
   rw [real_smul,mul_left_comm,inv_mul_cancel₀ hu'_ne,mul_one]
  rw [hmul] at hrot_mid
  rw [← hrot_mid]
  have hu'_inv : u'⁻¹ = starRingEnd ℂ u' := by
   rw [inv_def,normSq_eq_norm_sq,hu'_norm];simp
  have hu'_sq : u'.re ^ 2 + u'.im ^ 2 = 1 := by
   have h1 : normSq u' = 1 := by rw [normSq_eq_norm_sq,hu'_norm];norm_num
   rw [normSq_apply] at h1;linarith
  have hrot_im : ∀ z : ℂ,(u'⁻¹ * z).im = cross u' z := fun z => by
   rw [hu'_inv];dsimp [cross];simp [mul_im];ring
  have hrot_cr : ∀ x y : ℂ,cross (u'⁻¹ * x) (u'⁻¹ * y) = cross x y := fun x y => by
   rw [hu'_inv];dsimp [cross];simp only [mul_re,mul_im,Complex.conj_re,Complex.conj_im]
   linear_combination (x.re * y.im - x.im * y.re) * hu'_sq
  have hrot_cr_r : ∀ (x y : ℂ) (r : ℝ),
    cross (u'⁻¹ * y - u'⁻¹ * x) ((r : ℂ) - u'⁻¹ * x) = cross x y - r * (cross u' y - cross u' x) := fun x y r => by
   have h1 : u'⁻¹ * y - u'⁻¹ * x = u'⁻¹ * (y - x) := by ring
   have h2 : (r : ℂ) - u'⁻¹ * x = u'⁻¹ * ((r : ℂ) * u' - x) := by
    rw [mul_sub,← mul_assoc,mul_comm u'⁻¹ (r : ℂ),mul_assoc,inv_mul_cancel₀ hu'_ne,mul_one]
   rw [h1,h2,hrot_cr]
   dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  let σ' : Fin n → ℤ := fun i =>
   if cross u' (G.v i) < 0 ∧ 0 < cross u' (G.v (finRotate n i)) ∧ 0 < cross (G.v i) (G.v (finRotate n i)) then 1
   else if cross u' (G.v (finRotate n i)) < 0 ∧ 0 < cross u' (G.v i) ∧ cross (G.v i) (G.v (finRotate n i)) < 0 then -1
   else 0
  have hact'_iff : ∀ i : Fin n,σ' i ≠ 0 ↔ G.actAt u' i := fun i => by
   dsimp only [σ',actAt]
   by_cases h1 : cross u' (G.v i) < 0 ∧ 0 < cross u' (G.v (finRotate n i)) ∧ 0 < cross (G.v i) (G.v (finRotate n i))
   · rw [if_pos h1];exact ⟨fun _ => Or.inl h1,fun _ => by decide⟩
   · by_cases h2 : cross u' (G.v (finRotate n i)) < 0 ∧ 0 < cross u' (G.v i) ∧ cross (G.v i) (G.v (finRotate n i)) < 0
     · rw [if_neg h1,if_pos h2];exact ⟨fun _ => Or.inr h2,fun _ => by decide⟩
     · rw [if_neg h1,if_neg h2];exact ⟨fun h => absurd rfl h,fun h => False.elim (h.elim h1 h2)⟩
  have hedge_r : ∀ i : Fin n,eSR (u'⁻¹ * G.v i) (u'⁻¹ * G.v (finRotate n i)) (r_mid : ℂ) =
    if G.actAt u' i ∧ G.rAt u' e < G.rAt u' i then σ' i else 0 := by
   intro i
   dsimp only [eSR]
   rw [hrot_im,hrot_im,hrot_cr_r,ofReal_im]
   have hi1 := hgen' i;have hi2 := hgen' (finRotate n i)
   by_cases ha : cross u' (G.v i) < 0 ∧ 0 < cross u' (G.v (finRotate n i)) ∧ 0 < cross (G.v i) (G.v (finRotate n i))
   · have hact_i : G.actAt u' i := Or.inl ha
     have hσi : σ' i = 1 := by dsimp [σ'];rw [if_pos ha]
     have hden_pos : 0 < cross u' (G.v (finRotate n i)) - cross u' (G.v i) := by linarith
     have hnot2 : ¬ (cross u' (G.v (finRotate n i)) ≤ 0 ∧ 0 < cross u' (G.v i) ∧
       cross (G.v i) (G.v (finRotate n i)) - r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) < 0) :=
      fun h => by linarith
     rw [if_neg hnot2]
     by_cases hgt : G.rAt u' e < G.rAt u' i
     · have hrm_lt_i : r_mid < G.rAt u' i := by
        by_contra hle;exact hno_between i hact_i ⟨hgt,not_lt.mp hle⟩
       have hpos_cr : 0 < cross (G.v i) (G.v (finRotate n i)) -
         r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) := by
        have := (lt_div_iff₀ hden_pos).mp hrm_lt_i;linarith
       rw [if_pos ⟨ha.1.le,ha.2.1,hpos_cr⟩,if_pos ⟨hact_i,hgt⟩,hσi]
     · have hle_rm : G.rAt u' i < r_mid := lt_of_le_of_lt (not_lt.mp hgt) hrad'_lt
       have hneg_cr : ¬ 0 < cross (G.v i) (G.v (finRotate n i)) -
         r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) := by
        have := (div_lt_iff₀ hden_pos).mp hle_rm;linarith
       rw [if_neg (fun h => hneg_cr h.2.2),if_neg (fun h => hgt h.2)]
   · by_cases hb : cross u' (G.v (finRotate n i)) < 0 ∧ 0 < cross u' (G.v i) ∧ cross (G.v i) (G.v (finRotate n i)) < 0
     · have hact_i : G.actAt u' i := Or.inr hb
       have hσi : σ' i = -1 := by dsimp [σ'];rw [if_neg ha,if_pos hb]
       have hden_pos : 0 < cross u' (G.v i) - cross u' (G.v (finRotate n i)) := by linarith
       have hnot1 : ¬ (cross u' (G.v i) ≤ 0 ∧ 0 < cross u' (G.v (finRotate n i)) ∧
         0 < cross (G.v i) (G.v (finRotate n i)) - r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i))) :=
        fun h => by linarith
       rw [if_neg hnot1]
       have hrad_rew : G.rAt u' i = (-cross (G.v i) (G.v (finRotate n i))) /
         (cross u' (G.v i) - cross u' (G.v (finRotate n i))) := by
        dsimp [rAt];rw [← neg_div_neg_eq];congr 1;ring
       by_cases hgt : G.rAt u' e < G.rAt u' i
       · have hrm_lt_i : r_mid < G.rAt u' i := by
          by_contra hle;exact hno_between i hact_i ⟨hgt,not_lt.mp hle⟩
         have hneg_cr : cross (G.v i) (G.v (finRotate n i)) -
           r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) < 0 := by
          have := (lt_div_iff₀ hden_pos).mp (hrad_rew ▸ hrm_lt_i);linarith
         rw [if_pos ⟨hb.1.le,hb.2.1,hneg_cr⟩,if_pos ⟨hact_i,hgt⟩,hσi]
       · have hle_rm : G.rAt u' i < r_mid := lt_of_le_of_lt (not_lt.mp hgt) hrad'_lt
         have hpos_cr : ¬ cross (G.v i) (G.v (finRotate n i)) -
           r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) < 0 := by
          have := (div_lt_iff₀ hden_pos).mp (hrad_rew ▸ hle_rm);linarith
         rw [if_neg (fun h => hpos_cr h.2.2),if_neg (fun h => hgt h.2)]
     · have hnact : ¬ G.actAt u' i := fun h => by rcases h with h1 | h2 <;> [exact ha h1;exact hb h2]
       have hnot1 : ¬ (cross u' (G.v i) ≤ 0 ∧ 0 < cross u' (G.v (finRotate n i)) ∧
         0 < cross (G.v i) (G.v (finRotate n i)) - r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i))) := by
        intro h;apply ha
        refine ⟨lt_of_le_of_ne h.1 hi1,h.2.1,?_⟩
        have : 0 < r_mid := by linarith
        nlinarith
       have hnot2 : ¬ (cross u' (G.v (finRotate n i)) ≤ 0 ∧ 0 < cross u' (G.v i) ∧
         cross (G.v i) (G.v (finRotate n i)) - r_mid * (cross u' (G.v (finRotate n i)) - cross u' (G.v i)) < 0) := by
        intro h;apply hb
        refine ⟨lt_of_le_of_ne h.1 hi2,h.2.1,?_⟩
        have : 0 < r_mid := by linarith
        nlinarith
       rw [if_neg hnot1,if_neg hnot2,if_neg (fun h => hnact h.1)]
  dsimp only [sRt,SPoly.rot]
  simp_rw [hedge_r,← Finset.sum_filter]
  have he_mem : e ∈ Finset.univ.filter (fun i : Fin n => σ' i ≠ 0) :=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hact'_iff e).mpr hact'⟩
  have hsum_e : ∑ j ∈ (Finset.univ.filter fun i : Fin n => σ' i ≠ 0).filter (fun j => G.rAt u' e < G.rAt u' j),
    σ' j = if σ' e = 1 then 0 else 1 := by
   convert (halt.2.2.2.1 e (by convert he_mem)).2.2 <;> rfl
  have hfilt_eq : Finset.univ.filter (fun i : Fin n => G.actAt u' i ∧ G.rAt u' e < G.rAt u' i) =
    (Finset.univ.filter fun i : Fin n => σ' i ≠ 0).filter (fun j => G.rAt u' e < G.rAt u' j) := by
   ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and,hact'_iff]
  rw [hfilt_eq,hsum_e]
  by_cases hU : G.isUp e
  · have hσe : σ' e = 1 := by
     rcases hact' with h1 | h2
     · dsimp [σ'];rw [if_pos h1]
     · exfalso;linarith [h2.2.2,hU]
    rw [if_pos hσe,if_pos hU]
  · have hσe : σ' e ≠ 1 := by
     rcases hact' with h1 | h2
     · exfalso;exact hU h1.2.2
     · dsimp [σ'];rw [if_neg (fun h => hU h.2.2),if_pos h2];decide
    rw [if_neg hσe,if_neg hU]
 have heq_sr : sRt G.P (r_mid • u') = sRt G.P (r_mid • u) := hball_mid (r_mid • u') hdist_mid
 rw [hsr_u'_mid,hsr_mid_eq] at heq_sr
 rw [G.isLow_iff]
 by_cases h1 : G.isVU v ∨ G.isR v <;> by_cases h2 : G.isUp e <;>
  simp only [h1,h2,↓reduceIte,not_true_eq_false,not_false_eq_true,iff_true,iff_false] at heq_sr ⊢ <;>
  try omega
private lemma endpoint_radAt_gt {n : ℕ} (G : PPoly n) {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  {u : ℂ} (hu : ‖u‖ = 1) (h1 : G.actAt u e₁) (h2 : G.actAt u e₂)
  (hlt : G.rAt u e₂ < G.rAt u e₁)
  {v : Fin n} (hv_end : v = e₂ ∨ v = finRotate n e₂)
  (hv_act : G.actAt (G.dir v) e₁) :
  ‖G.v v‖ < G.rAt (G.dir v) e₁ := by
 have hnv : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
 have hrad_v : 0 < G.rAt (G.dir v) e₁ := (G.rad_pos_open (G.norm_dir v) hv_act).1
 have hne_rad : G.rAt (G.dir v) e₁ ≠ ‖G.v v‖ := by
  intro heq
  have ho := (G.rad_pos_open (G.norm_dir v) hv_act).2
  rw [heq,G.n_smul_dir v] at ho
  have hmem2 : G.v v ∈ G.P.edge e₂ := by
   rcases hv_end with rfl | rfl <;> [exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _]
  have hsub := G.P.simple e₁ e₂ hne ⟨openSegment_subset_segment ℝ _ _ ho,hmem2⟩
  rcases mem_oseg.mp ho with ⟨t,⟨ht0,ht1⟩,hveq⟩
  rcases hsub.1 with ha | hb
  · rw [ha] at hveq
    have : t • (G.v (finRotate n e₁) - G.v e₁) = 0 := by
     simp only [real_smul,ofReal_sub,ofReal_one] at hveq ⊢
     linear_combination hveq
    rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e₁ (sub_eq_zero.mp h0)]
  · rw [mem_singleton_iff] at hb;rw [hb] at hveq
    have : (1 - t) • (G.v e₁ - G.v (finRotate n e₁)) = 0 := by
     simp only [real_smul,ofReal_sub,ofReal_one] at hveq ⊢
     linear_combination hveq
    rcases smul_eq_zero.mp this with h0 | h0 <;> [linarith;exact G.P.edge_ne e₁ (sub_eq_zero.mp h0).symm]
 by_contra hge
 have hlt' : G.rAt (G.dir v) e₁ < ‖G.v v‖ := lt_of_le_of_ne (not_lt.mp hge) hne_rad
 have hp := G.rad_pos_open hu h2
 have hpc := G.cone_pos h1 hp.1
 have hqc := G.cone_pos hv_act hnv
 rw [G.n_smul_dir v] at hqc
 have hpf : G.linFunc e₁ ((G.rAt u e₂) • u) < 1 := by
  rw [G.lf_smul_act h1,div_lt_one (G.rad_pos_open hu h1).1];exact hlt
 have hqf : 1 < G.linFunc e₁ (G.v v) := by
  rw [← G.n_smul_dir v,G.lf_smul_act hv_act,one_lt_div hrad_v];exact hlt'
 have hq_mem : G.v v ∈ G.P.edge e₂ := by
  rcases hv_end with rfl | rfl <;> [exact left_mem_segment ℝ _ _;exact right_mem_segment ℝ _ _]
 exact G.no_cr_lf1 hne hp.2 hq_mem hpc.1 hpc.2 hqc.1.le hqc.2.le (Or.inl ⟨hpf,hqf⟩)
private abbrev isBot {n : ℕ} (G : PPoly n) (v : Fin n) : Prop :=
 ∀ e : Fin n,G.actAt (G.dir v) e → ‖G.v v‖ < G.rAt (G.dir v) e
private lemma isBot_vtype {n : ℕ} (G : PPoly n) {v : Fin n} (hbot : G.isBot v) :
  (G.isVU v ∨ G.isR v) ↔ sRt G.P 0 = 1 := by
 set u := G.dir v
 have hu_norm : ‖u‖ = 1 := G.norm_dir v
 have hnv_pos : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
 have hrad_miss : ∀ r : ℝ,0 ≤ r → r < ‖G.v v‖ → r • u ∉ G.P.bd := by
  intro r hr0 hr_lt hmem
  by_cases hr_eq : r = 0
  · rw [hr_eq,zero_smul] at hmem;exact G.zero_not_bd hmem
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
  rcases mem_iUnion.mp hmem with ⟨e',he'⟩
  have hnot_inc : e' ≠ v ∧ finRotate n e' ≠ v := by
   constructor
   · intro h;subst h
     rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
     have hcr0 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) = 0 := by
      rw [hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];ring
     have hcr1 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
       t * cross u (G.v (finRotate n e')) := by
      have hu_v : cross u (G.v e') = 0 := by
       rw [← G.n_smul_dir e'];dsimp [u,cross];simp only [mul_re,mul_im,
        ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
      dsimp [cross] at hu_v ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination (1 - t) * hu_v
     rw [hcr1] at hcr0
     have hcr_ne : cross u (G.v (finRotate n e')) ≠ 0 := by
      intro h0;apply G.cr_edge_ne e'
      rw [← G.n_smul_dir e'];change cross (‖G.v e'‖ • u) _ = 0
      dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v e'‖ * h0
     have ht0' : t = 0 := (mul_eq_zero.mp hcr0).resolve_right hcr_ne
     rw [ht0'] at hteq;simp at hteq
     have hnorm := congrArg norm hteq
     rw [norm_mul,Complex.norm_real,norm_of_nonneg hr0,hu_norm,mul_one] at hnorm
     linarith
   · intro h
     rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
     rw [h] at hteq
     have hcr0 : cross u ((1 - t) • G.v e' + t • G.v v) = 0 := by
      rw [hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];ring
     have hcr1 : cross u ((1 - t) • G.v e' + t • G.v v) = (1 - t) * cross u (G.v e') := by
      have hu_v : cross u (G.v v) = 0 := by
       rw [← G.n_smul_dir v];dsimp [u,cross];simp only [mul_re,mul_im,
        ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
      dsimp [cross] at hu_v ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination t * hu_v
     rw [hcr1] at hcr0
     have hcr_ne : cross u (G.v e') ≠ 0 := by
      intro h0;apply G.cr_edge_ne e'
      rw [h,← G.n_smul_dir v];change cross _ (‖G.v v‖ • u) = 0
      dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
       ofReal_im,zero_mul,sub_zero,add_zero];linear_combination -‖G.v v‖ * h0
     have ht1' : t = 1 := by have := (mul_eq_zero.mp hcr0).resolve_right hcr_ne;linarith
     rw [ht1'] at hteq;simp at hteq
     have hnorm := congrArg norm hteq
     rw [norm_mul,Complex.norm_real,norm_of_nonneg hr0,hu_norm,mul_one] at hnorm
     linarith
  have hcr_e'1 : cross u (G.v e') ≠ 0 := by
   intro h0;apply G.hcross v e' hnot_inc.1.symm
   change cross (G.v v) _ = 0
   rw [← G.n_smul_dir v];change cross (‖G.v v‖ • u) _ = 0
   dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v v‖ * h0
  have hcr_e'2 : cross u (G.v (finRotate n e')) ≠ 0 := by
   intro h0;apply G.hcross v (finRotate n e') hnot_inc.2.symm
   change cross (G.v v) _ = 0
   rw [← G.n_smul_dir v];change cross (‖G.v v‖ • u) _ = 0
   dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination ‖G.v v‖ * h0
  rcases mem_seg.mp he' with ⟨t,⟨ht0,ht1⟩,hteq⟩
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
   have h1 : normSq u = 1 := by rw [normSq_eq_norm_sq,hu_norm];norm_num
   rw [normSq_apply] at h1;linarith
  have hcross0 : (1 - t) * cross u (G.v e') + t * cross u (G.v (finRotate n e')) = 0 := by
   have h1 : cross u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
     (1 - t) * cross u (G.v e') + t * cross u (G.v (finRotate n e')) := by
    dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [← h1,hteq];dsimp [cross];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];ring
  have hdot_eq : (1 - t) * dot u (G.v e') + t * dot u (G.v (finRotate n e')) = r := by
   have h1 : dot u ((1 - t) • G.v e' + t • G.v (finRotate n e')) =
     (1 - t) * dot u (G.v e') + t * dot u (G.v (finRotate n e')) := by
    dsimp [dot];simp only [mul_re,mul_im,ofReal_re,
     ofReal_im,zero_mul,sub_zero,add_zero];ring
   rw [← h1,hteq];dsimp [dot];simp only [mul_re,mul_im,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_zero];linear_combination r * hu_sq
  have ht_pos : 0 < t := by
   by_contra h;have ht' : t = 0 := le_antisymm (not_lt.mp h) ht0
   rw [ht'] at hcross0;simp only [sub_zero,one_mul,zero_mul,add_zero] at hcross0;exact hcr_e'1 hcross0
  have ht_lt1 : t < 1 := by
   by_contra h;have ht' : t = 1 := le_antisymm ht1 (not_lt.mp h)
   rw [ht'] at hcross0;simp only [sub_self,zero_mul,zero_add,one_mul] at hcross0;exact hcr_e'2 hcross0
  have hden_ne : cross u (G.v (finRotate n e')) - cross u (G.v e') ≠ 0 := by
   intro h;have : cross u (G.v e') = 0 := by nlinarith
   exact hcr_e'1 this
  have ht_val : t = (-cross u (G.v e')) / (cross u (G.v (finRotate n e')) - cross u (G.v e')) := by
   field_simp [hden_ne];linarith
  have hr_eq : r = G.rAt u e' := by
   rw [← hdot_eq,ht_val];dsimp [rAt];field_simp [hden_ne]
   dsimp [dot,cross]
   linear_combination ((G.v e').re * (G.v (finRotate n e')).im -
    (G.v e').im * (G.v (finRotate n e')).re) * hu_sq
  have hact' : G.actAt u e' := by
   dsimp only [actAt]
   rcases lt_or_gt_of_ne hcr_e'1 with ha | ha <;> rcases lt_or_gt_of_ne hcr_e'2 with hb | hb
   · nlinarith
   · refine Or.inl ⟨ha,hb,?_⟩
     have hrad_pos : 0 < G.rAt u e' := by linarith
     dsimp only [rAt] at hrad_pos
     exact (div_pos_iff_of_pos_right (show 0 < cross u (G.v (finRotate n e')) - cross u (G.v e') by linarith)).mp hrad_pos
   · refine Or.inr ⟨hb,ha,?_⟩
     have h1 : G.rAt u e' = (-cross (G.v e') (G.v (finRotate n e'))) /
       (cross u (G.v e') - cross u (G.v (finRotate n e'))) := by
      dsimp [rAt];rw [← neg_div_neg_eq];congr 1;ring
     have hrad_pos : 0 < (-cross (G.v e') (G.v (finRotate n e'))) /
       (cross u (G.v e') - cross u (G.v (finRotate n e'))) := by linarith
     have h2 := (div_pos_iff_of_pos_right (show 0 < cross u (G.v e') - cross u (G.v (finRotate n e')) by linarith)).mp hrad_pos
     linarith
   · nlinarith
  linarith [hbot e' hact']
 rcases G.inw_sRt_iff v with ⟨t₀,ht₀,ht₀1,hinw⟩
 let t := min (t₀ / 2) (1 / 2)
 have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
 have ht_lt : t < t₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have hseg : ∀ z ∈ segment ℝ (0 : ℂ) ((1 - t) • G.v v),z ∉ G.P.bd := by
  intro z hz
  rcases mem_seg.mp hz with ⟨s,⟨hs0,hs1⟩,rfl⟩
  have heq : (1 - s) • (0 : ℂ) + s • ((1 - t) • G.v v) = (s * ((1 - t) * ‖G.v v‖)) • u := by
   conv_lhs => rw [← G.n_smul_dir v]
   change (1 - s) • (0 : ℂ) + s • ((1 - t) • (‖G.v v‖ • u)) = _
   simp only [smul_zero,zero_add,real_smul,ofReal_mul,ofReal_sub,
    ofReal_one];ring
  rw [heq]
  have hprod_pos : 0 < (1 - t) * ‖G.v v‖ := mul_pos (by linarith) hnv_pos
  have hprod_lt : (1 - t) * ‖G.v v‖ < ‖G.v v‖ := by nlinarith
  exact hrad_miss _ (mul_nonneg hs0 hprod_pos.le) (by nlinarith)
 have hsr_eq : sRt G.P 0 = if G.isVU v ∨ G.isR v then 1 else 0 := by
  rw [← sRt_seg G.P hseg,(hinw t ht_pos ht_lt).2]
 rcases G.hccw 0 G.zero_not_bd with h0 | h1
 · rw [h0] at hsr_eq ⊢
   by_cases hv : G.isVU v ∨ G.isR v
   · rw [if_pos hv] at hsr_eq;omega
   · exact ⟨fun h => absurd h hv,fun h => by norm_num at h⟩
 · rw [h1] at hsr_eq ⊢
   by_cases hv : G.isVU v ∨ G.isR v
   · exact ⟨fun _ => rfl,fun _ => hv⟩
   · rw [if_neg hv] at hsr_eq;omega
private lemma gap_v_trans {n : ℕ} [NeZero n] (G : PPoly n)
  (ord : Fin n ≃ Fin n) (θ_gap : Fin n → ℝ)
  (hstrict : StrictMono (fun k : Fin n => arg (G.v (ord k))))
  (hconst : ∀ (k : Fin n) (θ : ℝ),
   arg (G.v (ord k)) < θ ∧
   θ < (if h : k.val + 1 < n then arg (G.v (ord ⟨k.val + 1,h⟩))
      else arg (G.v (ord 0)) + 2 * π) →
   ∀ e : Fin n,G.actAt (Complex.exp ((θ : ℂ) * I)) e ↔
    G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e)
  (k e : Fin n) :
  let u_gap : Fin n → ℂ := fun j => Complex.exp ((θ_gap j : ℂ) * I)
  let v := ord k
  let k_prev := (finRotate n).symm k
  (v ≠ e ∧ v ≠ finRotate n e →
   (G.actAt (u_gap k_prev) e ↔ G.actAt (G.dir v) e) ∧
   (G.actAt (u_gap k) e ↔ G.actAt (G.dir v) e)) ∧
  (v = e ∨ v = finRotate n e →
   ¬ G.actAt (G.dir v) e ∧ (G.actAt (u_gap k_prev) e ↔ ¬ G.actAt (u_gap k) e)) := by
 dsimp only
 have hn3 : 3 ≤ n := G.P.hn
 let φ : Fin n → ℝ := fun i => arg (G.v i)
 let lo : Fin n → ℝ := fun j => φ (ord j)
 let hi : Fin n → ℝ := fun j =>
  if h : j.val + 1 < n then φ (ord ⟨j.val + 1,h⟩) else φ (ord 0) + 2 * π
 let u_gap : Fin n → ℂ := fun j => Complex.exp ((θ_gap j : ℂ) * I)
 let g : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * I)
 set v := ord k
 set k_prev := (finRotate n).symm k
 have hlo_lt_hi : ∀ j : Fin n,lo j < hi j := fun j => by
  dsimp [lo,hi];split_ifs with h
  · exact hstrict (Fin.mk_lt_mk.mpr (by omega))
  · linarith [neg_pi_lt_arg (G.v (ord 0)),arg_le_pi (G.v (ord j))]
 have hk_prev_hi : hi k_prev = if k.val = 0 then lo k + 2 * π else lo k := by
  have hrot_eq : finRotate n k_prev = k := Equiv.apply_symm_apply _ k
  have hv := congrArg Fin.val hrot_eq
  rw [val_rot] at hv
  dsimp [hi,lo]
  by_cases hk0 : k.val = 0
  · have hkp : k_prev.val = n - 1 := by split_ifs at hv <;> omega
    rw [if_pos hk0,dif_neg (by omega)]
    have hk_eq : k = 0 := Fin.ext hk0
    rw [hk_eq]
  · have hkp : k_prev.val + 1 = k.val := by split_ifs at hv <;> omega
    rw [if_neg hk0,dif_pos (by omega)]
    congr 2;exact Fin.ext hkp
 have hdir_exp : g (lo k) = G.dir v := by
  dsimp [g,lo,φ,dir]
  have h1 := norm_mul_exp_arg_mul_I (G.v v)
  have hnv : (‖G.v v‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.v_ne v))
  apply mul_left_cancel₀ hnv
  rw [h1,mul_div_cancel₀ _ hnv]
 have hdir_exp_prev : g (hi k_prev) = G.dir v := by
  rw [hk_prev_hi];split_ifs with hk0
  · dsimp [g];push_cast;rw [add_mul,Complex.exp_add]
    have : Complex.exp ((2 * π : ℂ) * I) = 1 := by simpa [mul_assoc] using exp_two_pi_mul_I
    rw [this,mul_one];exact hdir_exp
  · exact hdir_exp
 have hcross_near : ∀ (i : Fin n),cross (G.dir v) (G.v i) ≠ 0 →
   ∃ δ > 0,(∀ θ,hi k_prev - δ < θ → θ < hi k_prev →
     (0 < cross (g θ) (G.v i) ↔ 0 < cross (G.dir v) (G.v i)) ∧
     (cross (g θ) (G.v i) < 0 ↔ cross (G.dir v) (G.v i) < 0)) ∧
    (∀ θ,lo k < θ → θ < lo k + δ →
     (0 < cross (g θ) (G.v i) ↔ 0 < cross (G.dir v) (G.v i)) ∧
     (cross (g θ) (G.v i) < 0 ↔ cross (G.dir v) (G.v i) < 0)) := by
  intro i hne
  have hcont : Continuous (fun θ : ℝ => cross (g θ) (G.v i)) := by dsimp [cross,g];fun_prop
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e1 := (hcont.continuousAt (x := hi k_prev)).eventually (gt_mem_nhds (by dsimp only;rw [hdir_exp_prev];exact hlt))
    have e2 := (hcont.continuousAt (x := lo k)).eventually (gt_mem_nhds (by dsimp only;rw [hdir_exp];exact hlt))
    rcases Metric.eventually_nhds_iff.mp e1 with ⟨δ₁,hδ₁,h1⟩
    rcases Metric.eventually_nhds_iff.mp e2 with ⟨δ₂,hδ₂,h2⟩
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun θ hlo' hhi' => ?_,fun θ hlo' hhi' => ?_⟩
    · have hv1 := h1 (y := θ) (by rw [Real.dist_eq,abs_of_neg (by linarith)];linarith [min_le_left δ₁ δ₂])
      exact ⟨⟨fun h => by linarith,fun h => by linarith⟩,⟨fun _ => hlt,fun _ => hv1⟩⟩
    · have hv2 := h2 (y := θ) (by rw [Real.dist_eq,abs_of_pos (by linarith)];linarith [min_le_right δ₁ δ₂])
      exact ⟨⟨fun h => by linarith,fun h => by linarith⟩,⟨fun _ => hlt,fun _ => hv2⟩⟩
  · have e1 := (hcont.continuousAt (x := hi k_prev)).eventually (lt_mem_nhds (by dsimp only;rw [hdir_exp_prev];exact hgt))
    have e2 := (hcont.continuousAt (x := lo k)).eventually (lt_mem_nhds (by dsimp only;rw [hdir_exp];exact hgt))
    rcases Metric.eventually_nhds_iff.mp e1 with ⟨δ₁,hδ₁,h1⟩
    rcases Metric.eventually_nhds_iff.mp e2 with ⟨δ₂,hδ₂,h2⟩
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun θ hlo' hhi' => ?_,fun θ hlo' hhi' => ?_⟩
    · have hv1 := h1 (y := θ) (by rw [Real.dist_eq,abs_of_neg (by linarith)];linarith [min_le_left δ₁ δ₂])
      exact ⟨⟨fun _ => hgt,fun _ => hv1⟩,⟨fun h => by linarith,fun h => by linarith⟩⟩
    · have hv2 := h2 (y := θ) (by rw [Real.dist_eq,abs_of_pos (by linarith)];linarith [min_le_right δ₁ δ₂])
      exact ⟨⟨fun _ => hgt,fun _ => hv2⟩,⟨fun h => by linarith,fun h => by linarith⟩⟩
 have hcr_dir_ne : ∀ i : Fin n,v ≠ i → cross (G.dir v) (G.v i) ≠ 0 := by
  intro i hne h0
  apply G.hcross v i hne
  change cross (G.v v) _ = 0
  rw [← G.n_smul_dir v]
  dsimp [cross] at h0 ⊢;simp only [mul_re,mul_im,
   ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
  linear_combination ‖G.v v‖ * h0
 constructor
 · rintro ⟨hne1,hne2⟩
   rcases hcross_near e (hcr_dir_ne e hne1) with ⟨δ₁,hδ₁,ha1,hb1⟩
   rcases hcross_near (finRotate n e) (hcr_dir_ne (finRotate n e) hne2) with ⟨δ₂,hδ₂,ha2,hb2⟩
   let δ := min (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)) / 2
   have hδ_pos : 0 < δ := by
    dsimp [δ];exact half_pos (lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith [hlo_lt_hi k_prev]) (by linarith [hlo_lt_hi k])))
   have h2δ : 2 * δ = min (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)) := by dsimp [δ];ring
   have hδ_lt1 : δ < δ₁ := by linarith [min_le_left (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left δ₁ δ₂]
   have hδ_lt2 : δ < δ₂ := by linarith [min_le_left (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right δ₁ δ₂]
   have hδ_gp : δ < hi k_prev - lo k_prev := by linarith [min_le_right (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left (hi k_prev - lo k_prev) (hi k - lo k)]
   have hδ_gk : δ < hi k - lo k := by linarith [min_le_right (min δ₁ δ₂) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right (hi k_prev - lo k_prev) (hi k - lo k)]
   let θ₁ := hi k_prev - δ
   let θ₂ := lo k + δ
   constructor
   · rw [← hconst k_prev θ₁ ⟨by dsimp [θ₁];linarith,by dsimp [θ₁];linarith⟩ e]
     have c1 := ha1 θ₁ (by dsimp [θ₁];linarith) (by dsimp [θ₁];linarith)
     have c2 := ha2 θ₁ (by dsimp [θ₁];linarith) (by dsimp [θ₁];linarith)
     dsimp only [actAt];rw [c1.1,c1.2,c2.1,c2.2]
   · rw [← hconst k θ₂ ⟨by dsimp [θ₂];linarith,by dsimp [θ₂];linarith⟩ e]
     have c1 := hb1 θ₂ (by dsimp [θ₂];linarith) (by dsimp [θ₂];linarith)
     have c2 := hb2 θ₂ (by dsimp [θ₂];linarith) (by dsimp [θ₂];linarith)
     dsimp only [actAt];rw [c1.1,c1.2,c2.1,c2.2]
 · intro hinc
   have hcr_v_zero : cross (G.dir v) (G.v v) = 0 := by
    rw [← G.n_smul_dir v];dsimp [cross];simp only [mul_re,
     mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
   have hnot_dir : ¬ G.actAt (G.dir v) e := by
    rintro (⟨h1,h2,_⟩ | ⟨h1,h2,_⟩)
    · rcases hinc with h | h
      · rw [← h] at h1;linarith
      · rw [← h] at h2;linarith
    · rcases hinc with h | h
      · rw [← h] at h2;linarith
      · rw [← h] at h1;linarith
   refine ⟨hnot_dir,?_⟩
   have hv_sign : ∀ δ : ℝ,0 < δ → δ < π →
     0 < cross (g (hi k_prev - δ)) (G.v v) ∧ cross (g (lo k + δ)) (G.v v) < 0 := fun δ hδ0 hδpi => by
    have hnv : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
    constructor
    · rw [cr_exp_sin]
      have harg : arg (G.v v) - (hi k_prev - δ) = if k.val = 0 then δ - 2 * π else δ := by
       rw [hk_prev_hi];dsimp [lo,φ];split_ifs <;> ring
      rw [harg]
      have hsin : Real.sin (if k.val = 0 then δ - 2 * π else δ) = Real.sin δ := by
       split_ifs
       · rw [Real.sin_sub_two_pi]
       · rfl
      rw [hsin];exact mul_pos hnv (sin_pos_of_pos_of_lt_pi hδ0 hδpi)
    · rw [cr_exp_sin]
      have harg : arg (G.v v) - (lo k + δ) = -δ := by dsimp [lo,φ];ring
      rw [harg,Real.sin_neg]
      exact mul_neg_of_pos_of_neg hnv (neg_lt_zero.mpr (sin_pos_of_pos_of_lt_pi hδ0 hδpi))
   have hnv_pos : 0 < ‖G.v v‖ := norm_pos_iff.mpr (G.v_ne v)
   rcases hinc with hve | hve
   ·
    have hne_w : v ≠ finRotate n e := by rw [hve];exact (rot_ne_self (by omega) e).symm
    rcases hcross_near (finRotate n e) (hcr_dir_ne _ hne_w) with ⟨δ₁,hδ₁,ha,hb⟩
    let δ := min (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (lt_min hδ₁ pi_pos)
     (lt_min (by linarith [hlo_lt_hi k_prev]) (by linarith [hlo_lt_hi k])))
    have h2δ : 2 * δ = min (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)) := by dsimp [δ];ring
    have hδ_lt1 : δ < δ₁ := by linarith [min_le_left (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left δ₁ π]
    have hδ_ltpi : δ < π := by linarith [min_le_left (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right δ₁ π]
    have hδ_gp : δ < hi k_prev - lo k_prev := by linarith [min_le_right (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left (hi k_prev - lo k_prev) (hi k - lo k)]
    have hδ_gk : δ < hi k - lo k := by linarith [min_le_right (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right (hi k_prev - lo k_prev) (hi k - lo k)]
    rw [← hconst k_prev (hi k_prev - δ) ⟨by linarith,by linarith⟩ e,
      ← hconst k (lo k + δ) ⟨by linarith,by linarith⟩ e]
    have hvs := hv_sign δ hδ_pos hδ_ltpi
    have ca := ha (hi k_prev - δ) (by linarith) (by linarith)
    have cb := hb (lo k + δ) (by linarith) (by linarith)
    have hcr_rel : cross (G.v e) (G.v (finRotate n e)) = ‖G.v v‖ * cross (G.dir v) (G.v (finRotate n e)) := by
     conv_lhs => lhs;rw [← hve,← G.n_smul_dir v]
     dsimp [cross];simp only [mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [hve] at hvs
    dsimp only [actAt]
    rcases lt_or_gt_of_ne (G.cr_edge_ne e) with hL | hU
    · have hdw : cross (G.dir v) (G.v (finRotate n e)) < 0 := by nlinarith
      have hw1 : cross (g (hi k_prev - δ)) (G.v (finRotate n e)) < 0 := ca.2.mpr hdw
      have hw2 : cross (g (lo k + δ)) (G.v (finRotate n e)) < 0 := cb.2.mpr hdw
      constructor
      · intro _;rintro (⟨_,_,h3⟩ | ⟨_,h2,_⟩) <;> linarith
      · intro _;exact Or.inr ⟨hw1,hvs.1,hL⟩
    · have hdw : 0 < cross (G.dir v) (G.v (finRotate n e)) := by nlinarith
      have hw1 : 0 < cross (g (hi k_prev - δ)) (G.v (finRotate n e)) := ca.1.mpr hdw
      have hw2 : 0 < cross (g (lo k + δ)) (G.v (finRotate n e)) := cb.1.mpr hdw
      constructor
      · rintro (⟨h1,_,_⟩ | ⟨_,_,h3⟩) <;> linarith
      · intro hnot;exfalso;exact hnot (Or.inl ⟨hvs.2,hw2,hU⟩)
   ·
    have hne_w : v ≠ e := by rw [hve];exact rot_ne_self (by omega) e
    rcases hcross_near e (hcr_dir_ne _ hne_w) with ⟨δ₁,hδ₁,ha,hb⟩
    let δ := min (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (lt_min hδ₁ pi_pos)
     (lt_min (by linarith [hlo_lt_hi k_prev]) (by linarith [hlo_lt_hi k])))
    have h2δ : 2 * δ = min (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)) := by dsimp [δ];ring
    have hδ_lt1 : δ < δ₁ := by linarith [min_le_left (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left δ₁ π]
    have hδ_ltpi : δ < π := by linarith [min_le_left (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right δ₁ π]
    have hδ_gp : δ < hi k_prev - lo k_prev := by linarith [min_le_right (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_left (hi k_prev - lo k_prev) (hi k - lo k)]
    have hδ_gk : δ < hi k - lo k := by linarith [min_le_right (min δ₁ π) (min (hi k_prev - lo k_prev) (hi k - lo k)),min_le_right (hi k_prev - lo k_prev) (hi k - lo k)]
    rw [← hconst k_prev (hi k_prev - δ) ⟨by linarith,by linarith⟩ e,
      ← hconst k (lo k + δ) ⟨by linarith,by linarith⟩ e]
    have hvs := hv_sign δ hδ_pos hδ_ltpi
    have ca := ha (hi k_prev - δ) (by linarith) (by linarith)
    have cb := hb (lo k + δ) (by linarith) (by linarith)
    have hcr_rel : cross (G.v e) (G.v (finRotate n e)) = -(‖G.v v‖ * cross (G.dir v) (G.v e)) := by
     conv_lhs => rw [← hve,← G.n_smul_dir v]
     dsimp [cross];simp only [mul_re,mul_im,
      ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero];ring
    rw [hve] at hvs
    dsimp only [actAt]
    rcases lt_or_gt_of_ne (G.cr_edge_ne e) with hL | hU
    · have hdw : 0 < cross (G.dir v) (G.v e) := by nlinarith
      have hw1 : 0 < cross (g (hi k_prev - δ)) (G.v e) := ca.1.mpr hdw
      have hw2 : 0 < cross (g (lo k + δ)) (G.v e) := cb.1.mpr hdw
      constructor
      · rintro (⟨_,_,h3⟩ | ⟨h1,_,_⟩) <;> linarith
      · intro hnot;exfalso;exact hnot (Or.inr ⟨hvs.2,hw2,hL⟩)
    · have hdw : cross (G.dir v) (G.v e) < 0 := by nlinarith
      have hw1 : cross (g (hi k_prev - δ)) (G.v e) < 0 := ca.2.mpr hdw
      have hw2 : cross (g (lo k + δ)) (G.v e) < 0 := cb.2.mpr hdw
      constructor
      · intro _;rintro (⟨_,h2,_⟩ | ⟨_,_,h3⟩) <;> linarith
      · intro _;exact Or.inl ⟨hw1,hvs.1,hU⟩
private lemma radAt_lt_of_gap_subset {n : ℕ} (G : PPoly n)
  (ord : Fin n ≃ Fin n) (θ_gap : Fin n → ℝ)
  (htrans : ∀ k e : Fin n,
   (ord k ≠ e ∧ ord k ≠ finRotate n e →
    (G.actAt (Complex.exp ((θ_gap ((finRotate n).symm k) : ℂ) * I)) e ↔ G.actAt (G.dir (ord k)) e) ∧
    (G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e ↔ G.actAt (G.dir (ord k)) e)) ∧
   (ord k = e ∨ ord k = finRotate n e →
    ¬ G.actAt (G.dir (ord k)) e ∧
    (G.actAt (Complex.exp ((θ_gap ((finRotate n).symm k) : ℂ) * I)) e ↔
     ¬ G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e)))
  {e₁ e₂ : Fin n} (hne : e₁ ≠ e₂)
  (hsub : ∀ k : Fin n,
   G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e₂ →
   G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e₁)
  {k₀ : Fin n} (hk₀ : G.actAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e₂) :
  G.rAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e₁ <
   G.rAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e₂ := by
 have hcone : ∀ v : Fin n,v = e₂ ∨ v = finRotate n e₂ →
   0 ≤ cross (G.v v) (G.v (finRotate n e₁)) / cross (G.v e₁) (G.v (finRotate n e₁)) ∧
   0 ≤ cross (G.v e₁) (G.v v) / cross (G.v e₁) (G.v (finRotate n e₁)) := by
  intro v hv
  by_cases hv1 : v = e₁
  · subst hv1;rw [div_self (G.cr_edge_ne v),cross_self,zero_div];exact ⟨zero_le_one,le_rfl⟩
  by_cases hv2 : v = finRotate n e₁
  · subst hv2;rw [cross_self,zero_div,div_self (G.cr_edge_ne e₁)];exact ⟨le_rfl,zero_le_one⟩
  set k := ord.symm v
  have hord_k : ord k = v := Equiv.apply_symm_apply ord v
  have hflip := (htrans k e₂).2 (by rw [hord_k];exact hv)
  have hact1_dir : G.actAt (G.dir v) e₁ := by
   have ht1 := (htrans k e₁).1 (by rw [hord_k];exact ⟨hv1,hv2⟩)
   rw [hord_k] at ht1
   by_cases hk : G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e₂
   · exact ht1.2.mp (hsub k hk)
   · exact ht1.1.mp (hsub ((finRotate n).symm k) (hflip.2.mpr hk))
  have hc := G.cone_pos hact1_dir (norm_pos_iff.mpr (G.v_ne v))
  rw [G.n_smul_dir v] at hc
  exact ⟨hc.1.le,hc.2.le⟩
 exact G.radAt_lt_of_endpoints_in_cone hne (norm_exp_ofReal_mul_I (θ_gap k₀))
  (hsub k₀ hk₀) hk₀ (hcone e₂ (Or.inl rfl)) (hcone (finRotate n e₂) (Or.inr rfl))
private lemma ex_vis_wit {n : ℕ} (G : PPoly n)
  (ord : Fin n ≃ Fin n) (θ_gap : Fin n → ℝ)
  (htrans : ∀ k e : Fin n,
   (ord k ≠ e ∧ ord k ≠ finRotate n e →
    (G.actAt (Complex.exp ((θ_gap ((finRotate n).symm k) : ℂ) * I)) e ↔ G.actAt (G.dir (ord k)) e) ∧
    (G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e ↔ G.actAt (G.dir (ord k)) e)) ∧
   (ord k = e ∨ ord k = finRotate n e →
    ¬ G.actAt (G.dir (ord k)) e ∧
    (G.actAt (Complex.exp ((θ_gap ((finRotate n).symm k) : ℂ) * I)) e ↔
     ¬ G.actAt (Complex.exp ((θ_gap k : ℂ) * I)) e)))
  {e : Fin n} (hocc : ∃ k₀ e₀ : Fin n,
   G.actAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e ∧
   G.actAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e₀ ∧
   G.rAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e <
    G.rAt (Complex.exp ((θ_gap k₀ : ℂ) * I)) e₀) :
  ∃ v : Fin n,G.actAt (G.dir v) e ∧ G.rAt (G.dir v) e < ‖G.v v‖ ∧
   ∀ e' : Fin n,G.actAt (G.dir v) e' →
    ¬ (G.rAt (G.dir v) e < G.rAt (G.dir v) e' ∧ G.rAt (G.dir v) e' < ‖G.v v‖) := by
 classical
 have hn3 : 3 ≤ n := G.P.hn
 let u_gap : Fin n → ℂ := fun k => Complex.exp ((θ_gap k : ℂ) * I)
 have hu_norm : ∀ k : Fin n,‖u_gap k‖ = 1 := fun k => norm_exp_ofReal_mul_I (θ_gap k)
 rcases hocc with ⟨k₀,e₀,he₀,he₀',hlt₀⟩
 let Sabove : Finset (Fin n) := Finset.univ.filter fun e' =>
  G.actAt (u_gap k₀) e' ∧ G.rAt (u_gap k₀) e < G.rAt (u_gap k₀) e'
 have hS_ne : Sabove.Nonempty := ⟨e₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he₀',hlt₀⟩⟩
 rcases Finset.exists_min_image Sabove (fun e' => G.rAt (u_gap k₀) e') hS_ne with ⟨e_star,hes_mem,hes_min⟩
 rcases (Finset.mem_filter.mp hes_mem).2 with ⟨hes_act,hes_lt⟩
 have hes_ne : e_star ≠ e := fun h => by subst h;linarith
 have hes_imm0 : ∀ e' : Fin n,G.actAt (u_gap k₀) e' →
   ¬ (G.rAt (u_gap k₀) e < G.rAt (u_gap k₀) e' ∧ G.rAt (u_gap k₀) e' < G.rAt (u_gap k₀) e_star) := by
  intro e' he' ⟨h1,h2⟩
  have := hes_min e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he',h1⟩)
  linarith
 have hex_k1 : ∃ k₁ : Fin n,G.actAt (u_gap k₁) e ∧ ¬ G.actAt (u_gap k₁) e_star := by
  by_contra hnot;push Not at hnot
  have hcontra := G.radAt_lt_of_gap_subset ord θ_gap htrans hes_ne hnot he₀
  linarith
 rcases hex_k1 with ⟨k₁,hk₁_e,hk₁_not⟩
 have hrot_iter_val : ∀ (x : Fin n) (j : ℕ),((finRotate n)^[j] x).val = (x.val + j) % n := by
  intro x j;induction j with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ j ih =>
   rw [Function.iterate_succ_apply',val_rot,ih]
   split_ifs with hlt
   · have h1 : (x.val + j) % n + 1 = n := by omega
     have h2 : (x.val + (j + 1)) % n = ((x.val + j) % n + 1) % n := by rw [← add_assoc,Nat.mod_add_mod]
     rw [h2,h1,Nat.mod_self]
   · have hlt_m : (x.val + j) % n < n := Nat.mod_lt _ (by omega)
     have h2 : (x.val + (j + 1)) % n = ((x.val + j) % n + 1) % n := by rw [← add_assoc,Nat.mod_add_mod]
     rw [h2];exact (Nat.mod_eq_of_lt (by omega)).symm
 have hmod_add : ∀ a j : ℕ,a < n → j < n → (a + j) % n = if a + j < n then a + j else a + j - n := by
  intro a j ha hj
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hrew : a + j = (a + j - n) + n := by omega
    conv_lhs => rw [hrew]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
 let d : ℕ := if k₀.val ≤ k₁.val then k₁.val - k₀.val else k₁.val + n - k₀.val
 have hd_lt : d < n := by dsimp [d];have := k₀.isLt;have := k₁.isLt;split_ifs <;> omega
 have hd_pos : 0 < d := by
  by_contra h;have hd0 : d = 0 := by omega
  have hk_eq : k₀ = k₁ := Fin.ext (by
   dsimp [d] at hd0;have := k₀.isLt;have := k₁.isLt;split_ifs at hd0 <;> omega)
  rw [hk_eq] at hes_act;exact hk₁_not hes_act
 have hrot_d : (finRotate n)^[d] k₀ = k₁ := Fin.ext (by
  rw [hrot_iter_val,hmod_add k₀.val d k₀.isLt hd_lt]
  dsimp [d];have := k₀.isLt;have := k₁.isLt;split_ifs <;> omega)
 have hrot_n : (finRotate n)^[n] k₀ = k₀ := Fin.ext (by
  rw [hrot_iter_val];simp [Nat.mod_eq_of_lt k₀.isLt])
 have hrot_inj : ∀ j₁ j₂ : ℕ,j₁ < n → j₂ < n →
   (finRotate n)^[j₁] k₀ = (finRotate n)^[j₂] k₀ → j₁ = j₂ := by
  intro j₁ j₂ h1 h2 heq
  have hv := congrArg Fin.val heq
  rw [hrot_iter_val,hrot_iter_val,hmod_add k₀.val j₁ k₀.isLt h1,hmod_add k₀.val j₂ k₀.isLt h2] at hv
  have := k₀.isLt;split_ifs at hv <;> omega
 have hflip_only : ∀ w : Fin n,
   (G.actAt (u_gap ((finRotate n).symm w)) e ↔ ¬ G.actAt (u_gap w) e) →
   w = ord.symm e ∨ w = ord.symm (finRotate n e) := by
  intro w hfl
  by_contra hnot;push Not at hnot
  have hne1 : ord w ≠ e := fun h => hnot.1 (by rw [← h,Equiv.symm_apply_apply])
  have hne2 : ord w ≠ finRotate n e := fun h => hnot.2 (by rw [← h,Equiv.symm_apply_apply])
  have hsame := (htrans w e).1 ⟨hne1,hne2⟩
  have hiff : G.actAt (u_gap ((finRotate n).symm w)) e ↔ G.actAt (u_gap w) e :=
   hsame.1.trans hsame.2.symm
  exact iff_not_self (hiff.symm.trans hfl)
 have hstep : ∀ (g g' w : Fin n),
   ((g = (finRotate n).symm w ∧ g' = w) ∨ (g = w ∧ g' = (finRotate n).symm w)) →
   G.actAt (u_gap g) e → G.actAt (u_gap g') e →
   G.actAt (u_gap g) e_star →
   G.rAt (u_gap g) e < G.rAt (u_gap g) e_star →
   (∀ e' : Fin n,G.actAt (u_gap g) e' →
    ¬ (G.rAt (u_gap g) e < G.rAt (u_gap g) e' ∧ G.rAt (u_gap g) e' < G.rAt (u_gap g) e_star)) →
   (G.actAt (G.dir (ord w)) e ∧ G.rAt (G.dir (ord w)) e < ‖G.v (ord w)‖ ∧
    ∀ e' : Fin n,G.actAt (G.dir (ord w)) e' →
     ¬ (G.rAt (G.dir (ord w)) e < G.rAt (G.dir (ord w)) e' ∧
       G.rAt (G.dir (ord w)) e' < ‖G.v (ord w)‖)) ∨
   (G.actAt (u_gap g') e_star ∧
    G.rAt (u_gap g') e < G.rAt (u_gap g') e_star ∧
    ∀ e' : Fin n,G.actAt (u_gap g') e' →
     ¬ (G.rAt (u_gap g') e < G.rAt (u_gap g') e' ∧
       G.rAt (u_gap g') e' < G.rAt (u_gap g') e_star)) := by
  intro g g' w hadj hge hg'e hgs hlt_g himm_g
  set v := ord w
  have hact_both : ∀ f : Fin n,G.actAt (u_gap g) f → G.actAt (u_gap g') f → G.actAt (G.dir v) f := by
   intro f h1 h2
   by_cases hinc : v = f ∨ v = finRotate n f
   · exfalso
     have hfl := (htrans w f).2 hinc
     rcases hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact (hfl.2.mp h1) h2
     · exact (hfl.2.mp h2) h1
   · push Not at hinc
     have ht := (htrans w f).1 hinc
     rcases hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · exact ht.2.mp h2
     · exact ht.2.mp h1
  have hdir_to_g : ∀ f : Fin n,G.actAt (G.dir v) f → G.actAt (u_gap g) f ∧ G.actAt (u_gap g') f := by
   intro f hf
   have hnot_inc : v ≠ f ∧ v ≠ finRotate n f :=
    ⟨fun h => ((htrans w f).2 (Or.inl h)).1 hf,fun h => ((htrans w f).2 (Or.inr h)).1 hf⟩
   have ht := (htrans w f).1 hnot_inc
   rcases hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   · exact ⟨ht.1.mpr hf,ht.2.mpr hf⟩
   · exact ⟨ht.2.mpr hf,ht.1.mpr hf⟩
  have hv_e : G.actAt (G.dir v) e := hact_both e hge hg'e
  by_cases hinc_s : v = e_star ∨ v = finRotate n e_star
  ·
   left
   refine ⟨hv_e,G.endpoint_radAt_lt hes_ne.symm (hu_norm g) hge hgs hlt_g hinc_s hv_e,?_⟩
   intro e' he' ⟨hlo',hhi'⟩
   have he'_g := (hdir_to_g e' he').1
   have hne_ee' : e ≠ e' := fun h => by subst h;linarith
   have hne_e's : e' ≠ e_star := fun h => by rw [h] at he';exact ((htrans w e_star).2 hinc_s).1 he'
   have hlt_ge' : G.rAt (u_gap g) e < G.rAt (u_gap g) e' :=
    (G.rad_ord_inv hne_ee' (G.norm_dir v) (hu_norm g) hv_e he' hge he'_g).mp hlo'
   rcases lt_or_gt_of_ne (G.rad_ne (hu_norm g) hne_e's he'_g hgs) with hlt_s | hgt_s
   · exact himm_g e' he'_g ⟨hlt_ge',hlt_s⟩
   · have hgt_v := G.endpoint_radAt_gt hne_e's (hu_norm g) he'_g hgs hgt_s hinc_s he'
     linarith
  ·
   push Not at hinc_s
   have ht_s := (htrans w e_star).1 hinc_s
   have hv_s : G.actAt (G.dir v) e_star := by
    rcases hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ht_s.1.mp hgs
    · exact ht_s.2.mp hgs
   have hg's : G.actAt (u_gap g') e_star := (hdir_to_g e_star hv_s).2
   have hlt_v : G.rAt (G.dir v) e < G.rAt (G.dir v) e_star :=
    (G.rad_ord_inv hes_ne.symm (hu_norm g) (G.norm_dir v) hge hgs hv_e hv_s).mp hlt_g
   have hlt_g' : G.rAt (u_gap g') e < G.rAt (u_gap g') e_star :=
    (G.rad_ord_inv hes_ne.symm (hu_norm g) (hu_norm g') hge hgs hg'e hg's).mp hlt_g
   by_cases hmid : G.rAt (G.dir v) e < ‖G.v v‖ ∧ ‖G.v v‖ < G.rAt (G.dir v) e_star
   ·
    left
    refine ⟨hv_e,hmid.1,?_⟩
    intro e' he' ⟨hlo',hhi'⟩
    have he'_g := (hdir_to_g e' he').1
    have hne_ee' : e ≠ e' := fun h => by subst h;linarith
    have hne_e's : e' ≠ e_star := fun h => by subst h;linarith
    have h1 := (G.rad_ord_inv hne_ee' (G.norm_dir v) (hu_norm g) hv_e he' hge he'_g).mp hlo'
    have h2 := (G.rad_ord_inv hne_e's (G.norm_dir v) (hu_norm g) he' hv_s he'_g hgs).mp (lt_trans hhi' hmid.2)
    exact himm_g e' he'_g ⟨h1,h2⟩
   ·
    right
    refine ⟨hg's,hlt_g',?_⟩
    intro e' he'_g' ⟨h1,h2⟩
    have hne_ee' : e ≠ e' := fun h => by subst h;linarith
    have hne_e's : e' ≠ e_star := fun h => by subst h;linarith
    by_cases hinc' : v = e' ∨ v = finRotate n e'
    · have hv_gt : G.rAt (G.dir v) e < ‖G.v v‖ :=
       G.endpoint_radAt_lt hne_ee' (hu_norm g') hg'e he'_g' h1 hinc' hv_e
      have hv_lt : ‖G.v v‖ < G.rAt (G.dir v) e_star :=
       G.endpoint_radAt_gt hne_e's.symm (hu_norm g') hg's he'_g' h2 hinc' hv_s
      exact hmid ⟨hv_gt,hv_lt⟩
    · push Not at hinc'
      have ht' := (htrans w e').1 hinc'
      have he'_g : G.actAt (u_gap g) e' := by
       rcases hadj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       · exact ht'.1.mpr (ht'.2.mp he'_g')
       · exact ht'.2.mpr (ht'.1.mp he'_g')
      have h1g := (G.rad_ord_inv hne_ee' (hu_norm g') (hu_norm g) hg'e he'_g' hge he'_g).mp h1
      have h2g := (G.rad_ord_inv hne_e's (hu_norm g') (hu_norm g) he'_g' hg's he'_g hgs).mp h2
      exact himm_g e' he'_g ⟨h1g,h2g⟩
 by_cases hfwd : ∀ j : ℕ,j ≤ d → G.actAt (u_gap ((finRotate n)^[j] k₀)) e
 ·
  by_contra hno_wit
  have hinv : ∀ j : ℕ,j ≤ d →
    G.actAt (u_gap ((finRotate n)^[j] k₀)) e_star ∧
    G.rAt (u_gap ((finRotate n)^[j] k₀)) e < G.rAt (u_gap ((finRotate n)^[j] k₀)) e_star ∧
    ∀ e' : Fin n,G.actAt (u_gap ((finRotate n)^[j] k₀)) e' →
     ¬ (G.rAt (u_gap ((finRotate n)^[j] k₀)) e < G.rAt (u_gap ((finRotate n)^[j] k₀)) e' ∧
       G.rAt (u_gap ((finRotate n)^[j] k₀)) e' < G.rAt (u_gap ((finRotate n)^[j] k₀)) e_star) := by
   intro j hj
   induction j with
   | zero => exact ⟨hes_act,hes_lt,hes_imm0⟩
   | succ j ih =>
    rcases ih (by omega) with ⟨hgs,hlt_g,himm_g⟩
    let g := (finRotate n)^[j] k₀
    let g' := (finRotate n)^[j + 1] k₀
    have hg_symm : g = (finRotate n).symm g' := by
     dsimp only [g,g'];rw [Function.iterate_succ_apply',Equiv.symm_apply_apply]
    rcases hstep g g' g' (Or.inl ⟨hg_symm,rfl⟩) (hfwd j (by omega)) (hfwd (j + 1) hj)
      hgs hlt_g himm_g with hwit | hnext
    · exfalso;exact hno_wit ⟨ord g',hwit⟩
    · exact hnext
  have hd_s := (hinv d le_rfl).1
  rw [hrot_d] at hd_s
  exact hk₁_not hd_s
 ·
  have hex_bad : ∃ j_bad : ℕ,j_bad ≤ d ∧ ¬ G.actAt (u_gap ((finRotate n)^[j_bad] k₀)) e := by
   by_contra h;exact hfwd fun j hj => by_contra fun hn => h ⟨j,hj,hn⟩
  rcases hex_bad with ⟨j_bad,hj_bad_le,hj_bad_not⟩
  have hj_bad_pos : 0 < j_bad := by
   by_contra h;have : j_bad = 0 := by omega
   subst this;exact hj_bad_not he₀
  have hj_bad_lt : j_bad < d := by
   by_contra h;have : j_bad = d := by omega
   subst this;rw [hrot_d] at hj_bad_not;exact hj_bad_not hk₁_e
  have hex_j1 : ∃ j₁ : ℕ,1 ≤ j₁ ∧ j₁ ≤ j_bad ∧
    G.actAt (u_gap ((finRotate n)^[j₁ - 1] k₀)) e ∧ ¬ G.actAt (u_gap ((finRotate n)^[j₁] k₀)) e := by
   have haux : ∀ m : ℕ,¬ G.actAt (u_gap ((finRotate n)^[m] k₀)) e →
     ∃ j₁ : ℕ,1 ≤ j₁ ∧ j₁ ≤ m ∧
      G.actAt (u_gap ((finRotate n)^[j₁ - 1] k₀)) e ∧ ¬ G.actAt (u_gap ((finRotate n)^[j₁] k₀)) e := by
    intro m;induction m with
    | zero => intro h;exact False.elim (h he₀)
    | succ m ih =>
     intro hm
     by_cases hprev : G.actAt (u_gap ((finRotate n)^[m] k₀)) e
     · exact ⟨m + 1,by omega,le_rfl,hprev,hm⟩
     · rcases ih hprev with ⟨j₁,h1,h2,h3,h4⟩;exact ⟨j₁,h1,by omega,h3,h4⟩
   exact haux j_bad hj_bad_not
  have hex_j2 : ∃ j₂ : ℕ,j_bad + 1 ≤ j₂ ∧ j₂ ≤ d ∧
    ¬ G.actAt (u_gap ((finRotate n)^[j₂ - 1] k₀)) e ∧ G.actAt (u_gap ((finRotate n)^[j₂] k₀)) e := by
   have haux : ∀ m : ℕ,j_bad ≤ m → G.actAt (u_gap ((finRotate n)^[m] k₀)) e →
     ∃ j₂ : ℕ,j_bad + 1 ≤ j₂ ∧ j₂ ≤ m ∧
      ¬ G.actAt (u_gap ((finRotate n)^[j₂ - 1] k₀)) e ∧ G.actAt (u_gap ((finRotate n)^[j₂] k₀)) e := by
    intro m;induction m with
    | zero => intro hle;omega
    | succ m ih =>
     intro hle hm
     have hltm : j_bad ≤ m := by
      by_contra h;have : j_bad = m + 1 := by omega
      subst this;exact hj_bad_not hm
     by_cases hprev : G.actAt (u_gap ((finRotate n)^[m] k₀)) e
     · rcases ih hltm hprev with ⟨j₂,h1,h2,h3,h4⟩;exact ⟨j₂,h1,by omega,h3,h4⟩
     · exact ⟨m + 1,by omega,le_rfl,hprev,hm⟩
   exact haux d hj_bad_lt.le (hrot_d ▸ hk₁_e)
  rcases hex_j1 with ⟨j₁,hj1_lo,hj1_hi,h1a,h1b⟩
  rcases hex_j2 with ⟨j₂,hj2_lo,hj2_hi,h2a,h2b⟩
  have hw1_symm : (finRotate n)^[j₁ - 1] k₀ = (finRotate n).symm ((finRotate n)^[j₁] k₀) := by
   have : j₁ = (j₁ - 1) + 1 := by omega
   conv_rhs => rw [this,Function.iterate_succ_apply',Equiv.symm_apply_apply]
  have hw2_symm : (finRotate n)^[j₂ - 1] k₀ = (finRotate n).symm ((finRotate n)^[j₂] k₀) := by
   have : j₂ = (j₂ - 1) + 1 := by omega
   conv_rhs => rw [this,Function.iterate_succ_apply',Equiv.symm_apply_apply]
  have hfl1 := hflip_only ((finRotate n)^[j₁] k₀) (by
   rw [← hw1_symm];exact ⟨fun _ => h1b,fun _ => h1a⟩)
  have hfl2 := hflip_only ((finRotate n)^[j₂] k₀) (by
   rw [← hw2_symm];exact ⟨fun h => False.elim (h2a h),fun h => False.elim (h h2b)⟩)
  have hne_w12 : (finRotate n)^[j₁] k₀ ≠ (finRotate n)^[j₂] k₀ := fun h => by
   have := hrot_inj j₁ j₂ (by omega) (by omega) h;omega
  have hno_flip_back : ∀ j : ℕ,d < j → j ≤ n →
    (G.actAt (u_gap ((finRotate n)^[j - 1] k₀)) e ↔ G.actAt (u_gap ((finRotate n)^[j] k₀)) e) := by
   intro j hj_lo hj_hi
   set w := (finRotate n)^[j] k₀
   have hw_ne_j1 : w ≠ (finRotate n)^[j₁] k₀ := by
    by_cases hjn : j = n
    · subst hjn;dsimp [w];rw [hrot_n]
      intro h;have := hrot_inj 0 j₁ (by omega) (by omega) h;omega
    · intro h;have := hrot_inj j j₁ (by omega) (by omega) h;omega
   have hw_ne_j2 : w ≠ (finRotate n)^[j₂] k₀ := by
    by_cases hjn : j = n
    · subst hjn;dsimp [w];rw [hrot_n]
      intro h;have := hrot_inj 0 j₂ (by omega) (by omega) h;omega
    · intro h;have := hrot_inj j j₂ (by omega) (by omega) h;omega
   have hw_not_fl : ord w ≠ e ∧ ord w ≠ finRotate n e := by
    have hpair : (w ≠ ord.symm e ∧ w ≠ ord.symm (finRotate n e)) := by
     rcases hfl1 with h1 | h1 <;> rcases hfl2 with h2 | h2
     · exfalso;exact hne_w12 (h1.trans h2.symm)
     · exact ⟨h1 ▸ hw_ne_j1,h2 ▸ hw_ne_j2⟩
     · exact ⟨h2 ▸ hw_ne_j2,h1 ▸ hw_ne_j1⟩
     · exfalso;exact hne_w12 (h1.trans h2.symm)
    exact ⟨fun h => hpair.1 (by rw [← h,Equiv.symm_apply_apply]),
        fun h => hpair.2 (by rw [← h,Equiv.symm_apply_apply])⟩
   have hsame := (htrans w e).1 hw_not_fl
   have hsymm : (finRotate n)^[j - 1] k₀ = (finRotate n).symm w := by
    dsimp [w];have : j = (j - 1) + 1 := by omega
    conv_rhs => rw [this,Function.iterate_succ_apply',Equiv.symm_apply_apply]
   rw [hsymm];exact hsame.1.trans hsame.2.symm
  have hback_e : ∀ t : ℕ,t ≤ n - d → G.actAt (u_gap ((finRotate n)^[n - t] k₀)) e := by
   intro t ht;induction t with
   | zero => rw [Nat.sub_zero,hrot_n];exact he₀
   | succ t ih =>
    have h1 := ih (by omega)
    have h2 := hno_flip_back (n - t) (by omega) (by omega)
    have hsub_eq : n - t - 1 = n - (t + 1) := by omega
    rw [hsub_eq] at h2
    exact h2.mpr h1
  by_contra hno_wit
  have hinv : ∀ t : ℕ,t ≤ n - d →
    G.actAt (u_gap ((finRotate n)^[n - t] k₀)) e_star ∧
    G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e < G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e_star ∧
    ∀ e' : Fin n,G.actAt (u_gap ((finRotate n)^[n - t] k₀)) e' →
     ¬ (G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e < G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e' ∧
       G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e' < G.rAt (u_gap ((finRotate n)^[n - t] k₀)) e_star) := by
   intro t ht;induction t with
   | zero => rw [Nat.sub_zero,hrot_n];exact ⟨hes_act,hes_lt,hes_imm0⟩
   | succ t ih =>
    rcases ih (by omega) with ⟨hgs,hlt_g,himm_g⟩
    let g := (finRotate n)^[n - t] k₀
    let g' := (finRotate n)^[n - (t + 1)] k₀
    have hg'_symm : g' = (finRotate n).symm g := by
     dsimp [g,g'];have : n - t = (n - (t + 1)) + 1 := by omega
     conv_rhs => rw [this,Function.iterate_succ_apply',Equiv.symm_apply_apply]
    rcases hstep g g' g (Or.inr ⟨rfl,hg'_symm⟩) (hback_e t (by omega)) (hback_e (t + 1) ht)
      hgs hlt_g himm_g with hwit | hnext
    · exfalso;exact hno_wit ⟨ord g,hwit⟩
    · exact hnext
  have hd_s := (hinv (n - d) le_rfl).1
  have hsub_nd : n - (n - d) = d := by omega
  rw [hsub_nd,hrot_d] at hd_s
  exact hk₁_not hd_s
private lemma cyclic_run_decomp {n : ℕ} (hn3 : 3 ≤ n) (f : Fin n → Option (Fin n))
  (hcard_le2 : (Finset.univ.filter fun k : Fin n => f ((finRotate n).symm k) ≠ f k).card ≤ 2) :
  (∃ c : Option (Fin n),∀ k : Fin n,f k = c) ∨
  ((Finset.univ.filter fun k : Fin n => f ((finRotate n).symm k) ≠ f k).card = 2 ∧
   ∃ k₁ k₂ : Fin n,k₁ ≠ k₂ ∧ ∀ k : Fin n,f k = f k₁ ∨ f k = f k₂) := by
 set S_chg : Finset (Fin n) := Finset.univ.filter fun k => f ((finRotate n).symm k) ≠ f k
 have hrot_iter_val : ∀ (x : Fin n) (j : ℕ),((finRotate n)^[j] x).val = (x.val + j) % n := by
  intro x j;induction j with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ j ih =>
   rw [Function.iterate_succ_apply',val_rot,ih]
   split_ifs with hlt
   · have h1 : (x.val + j) % n + 1 = n := by omega
     have h2 : (x.val + (j + 1)) % n = ((x.val + j) % n + 1) % n := by rw [← add_assoc,Nat.mod_add_mod]
     rw [h2,h1,Nat.mod_self]
   · have hlt_m : (x.val + j) % n < n := Nat.mod_lt _ (by omega)
     have h2 : (x.val + (j + 1)) % n = ((x.val + j) % n + 1) % n := by rw [← add_assoc,Nat.mod_add_mod]
     rw [h2];exact (Nat.mod_eq_of_lt (by omega)).symm
 have hmod_add : ∀ a j : ℕ,a < n → j < n → (a + j) % n = if a + j < n then a + j else a + j - n := by
  intro a j ha hj
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hrew : a + j = (a + j - n) + n := by omega
    conv_lhs => rw [hrew]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
 have hrot_reach : ∀ (x y : Fin n),∃ j : ℕ,j < n ∧ (finRotate n)^[j] x = y := fun x y =>
  ⟨if x.val ≤ y.val then y.val - x.val else y.val + n - x.val,
   by have := x.isLt;have := y.isLt;split_ifs <;> omega,
   Fin.ext (by
    have hlt_j : (if x.val ≤ y.val then y.val - x.val else y.val + n - x.val) < n := by
     have := x.isLt;have := y.isLt;split_ifs <;> omega
    rw [hrot_iter_val,hmod_add x.val _ x.isLt hlt_j]
    have := x.isLt;have := y.isLt;split_ifs <;> omega)⟩
 have hrot_inj : ∀ (k : Fin n) (j₁ j₂ : ℕ),j₁ < n → j₂ < n →
   (finRotate n)^[j₁] k = (finRotate n)^[j₂] k → j₁ = j₂ := by
  intro k j₁ j₂ h1 h2 heq
  have hv := congrArg Fin.val heq
  rw [hrot_iter_val,hrot_iter_val,hmod_add k.val j₁ k.isLt h1,hmod_add k.val j₂ k.isLt h2] at hv
  have := k.isLt;split_ifs at hv <;> omega
 by_cases h0 : S_chg.card = 0
 · left
   rw [Finset.card_eq_zero] at h0
   refine ⟨f ⟨0,by omega⟩,fun k => ?_⟩
   rcases hrot_reach ⟨0,by omega⟩ k with ⟨j,hj,rfl⟩
   induction j with
   | zero => rfl
   | succ j ih =>
    have hnot_mem : (finRotate n)^[j + 1] ⟨0,by omega⟩ ∉ S_chg := by rw [h0];simp
    have heq : f ((finRotate n).symm ((finRotate n)^[j + 1] ⟨0,by omega⟩)) =
      f ((finRotate n)^[j + 1] ⟨0,by omega⟩) := by
     by_contra hne;exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
    rw [Function.iterate_succ_apply',Equiv.symm_apply_apply] at heq
    rw [Function.iterate_succ_apply',← heq,ih (by omega)]
 by_cases h1 : S_chg.card = 1
 · exfalso
   rcases Finset.card_eq_one.mp h1 with ⟨k₁,hS1⟩
   have hwalk : ∀ j : ℕ,j < n → f ((finRotate n)^[j] k₁) = f k₁ := by
    intro j hj;induction j with
    | zero => rfl
    | succ j ih =>
     have hne_k1 : (finRotate n)^[j + 1] k₁ ≠ k₁ := fun heq => by
      have := hrot_inj k₁ (j + 1) 0 hj (by omega) heq;omega
     have hnot_mem : (finRotate n)^[j + 1] k₁ ∉ S_chg := by rw [hS1,Finset.mem_singleton];exact hne_k1
     have heq : f ((finRotate n).symm ((finRotate n)^[j + 1] k₁)) = f ((finRotate n)^[j + 1] k₁) := by
      by_contra hne;exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
     rw [Function.iterate_succ_apply',Equiv.symm_apply_apply] at heq
     rw [Function.iterate_succ_apply',← heq,ih (by omega)]
   have hprev_eq : (finRotate n)^[n - 1] k₁ = (finRotate n).symm k₁ := by
    apply (finRotate n).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [← Function.iterate_succ_apply' (finRotate n) (n - 1) k₁,show (n - 1).succ = n by omega,hrot_iter_val]
    simp [Nat.mod_eq_of_lt k₁.isLt]
   have hsame := hwalk (n - 1) (by omega)
   rw [hprev_eq] at hsame
   have hmem1 : k₁ ∈ S_chg := by rw [hS1];exact Finset.mem_singleton_self k₁
   exact (Finset.mem_filter.mp hmem1).2 hsame
 have hcard2 : S_chg.card = 2 := by omega
 right
 refine ⟨hcard2,?_⟩
 rcases Finset.card_eq_two.mp hcard2 with ⟨k₁,k₂,hk12,hS2⟩
 let d12 : ℕ := if k₁.val ≤ k₂.val then k₂.val - k₁.val else k₂.val + n - k₁.val
 have hd12_pos : 0 < d12 := by
  by_contra h;have hd0 : d12 = 0 := by omega
  apply hk12;apply Fin.ext;dsimp [d12] at hd0;have := k₁.isLt;have := k₂.isLt;split_ifs at hd0 <;> omega
 have hd12_lt : d12 < n := by dsimp [d12];have := k₁.isLt;have := k₂.isLt;split_ifs <;> omega
 have hrot_d12 : (finRotate n)^[d12] k₁ = k₂ := Fin.ext (by
  rw [hrot_iter_val,hmod_add k₁.val d12 k₁.isLt hd12_lt]
  dsimp [d12];have := k₁.isLt;have := k₂.isLt;split_ifs <;> omega)
 have hconst_I1 : ∀ j : ℕ,j < d12 → f ((finRotate n)^[j] k₁) = f k₁ := by
  intro j hj;induction j with
  | zero => rfl
  | succ j ih =>
   have hne1 : (finRotate n)^[j + 1] k₁ ≠ k₁ := fun h => by
    have := hrot_inj k₁ (j + 1) 0 (by omega) (by omega) h;omega
   have hne2 : (finRotate n)^[j + 1] k₁ ≠ k₂ := fun h => by
    have := hrot_inj k₁ (j + 1) d12 (by omega) hd12_lt (h.trans hrot_d12.symm);omega
   have hnot_mem : (finRotate n)^[j + 1] k₁ ∉ S_chg := by
    rw [hS2,Finset.mem_insert,Finset.mem_singleton];exact not_or.mpr ⟨hne1,hne2⟩
   have heq : f ((finRotate n).symm ((finRotate n)^[j + 1] k₁)) = f ((finRotate n)^[j + 1] k₁) := by
    by_contra hne;exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
   rw [Function.iterate_succ_apply',Equiv.symm_apply_apply] at heq
   rw [Function.iterate_succ_apply',← heq,ih (by omega)]
 have hconst_I2 : ∀ j : ℕ,d12 ≤ j → j < n → f ((finRotate n)^[j] k₁) = f k₂ := by
  intro j hlo hj;induction j with
  | zero => omega
  | succ j ih =>
   by_cases heq_d : j + 1 = d12
   · rw [heq_d,hrot_d12]
   · have hne1 : (finRotate n)^[j + 1] k₁ ≠ k₁ := fun h => by
      have := hrot_inj k₁ (j + 1) 0 hj (by omega) h;omega
     have hne2 : (finRotate n)^[j + 1] k₁ ≠ k₂ := fun h => by
      have := hrot_inj k₁ (j + 1) d12 hj hd12_lt (h.trans hrot_d12.symm);omega
     have hnot_mem : (finRotate n)^[j + 1] k₁ ∉ S_chg := by
      rw [hS2,Finset.mem_insert,Finset.mem_singleton];exact not_or.mpr ⟨hne1,hne2⟩
     have heq : f ((finRotate n).symm ((finRotate n)^[j + 1] k₁)) = f ((finRotate n)^[j + 1] k₁) := by
      by_contra hne;exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
     rw [Function.iterate_succ_apply',Equiv.symm_apply_apply] at heq
     rw [Function.iterate_succ_apply',← heq,ih (by omega) (by omega)]
 refine ⟨k₁,k₂,hk12,fun k => ?_⟩
 rcases hrot_reach k₁ k with ⟨j,hj,rfl⟩
 by_cases hlt : j < d12
 · exact Or.inl (hconst_I1 j hlt)
 · exact Or.inr (hconst_I2 j (by omega) hj)
private theorem odd_n {n : ℕ} (G : PPoly n) : Odd n := by
 classical
 have hn3 : 3 ≤ n := G.P.hn
 have : NeZero n := ⟨by omega⟩
 rcases G.turnA_tele with ⟨hUL_raw,hCR2m_raw,hVUm_raw,hVLm_raw,htel_eq_raw⟩
 rcases G.sort_gaps_dTh with
  ⟨ord,θ_gap,hstrict,hθ_in,hgen,hconst,hsum_all,hsum_edge_raw,hsum_dTheta⟩
 let φ : Fin n → ℝ := fun i => arg (G.v i)
 let lo : Fin n → ℝ := fun k => φ (ord k)
 let hi : Fin n → ℝ := fun k =>
  if h : k.val + 1 < n then φ (ord ⟨k.val + 1,h⟩) else φ (ord 0) + 2 * π
 let u_gap : Fin n → ℂ := fun k => Complex.exp ((θ_gap k : ℂ) * I)
 have hu_norm : ∀ k : Fin n,‖u_gap k‖ = 1 := fun k => norm_exp_ofReal_mul_I (θ_gap k)
 have hlo_lt_hi : ∀ k : Fin n,lo k < hi k := fun k => by
  have := hθ_in k;dsimp [lo,hi] at this ⊢;linarith
 have hsum_edge : ∀ e : Fin n,
   ∑ k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (u_gap k) e),(hi k - lo k) = |G.dTheta e| :=
  fun e => by convert hsum_edge_raw e
 have htrans := fun k e => G.gap_v_trans ord θ_gap hstrict hconst k e
 set W : ℤ := sRt G.P 0
 have hW_cases : W = 0 ∨ W = 1 := G.hccw 0 G.zero_not_bd
 let U_set := Finset.univ.filter G.isUp
 let L_set := Finset.univ.filter G.isLo
 let VU_set := Finset.univ.filter G.isVU
 let VL_set := Finset.univ.filter G.isVL
 let C_set := Finset.univ.filter G.isC
 let R_set := Finset.univ.filter G.isR
 let m := (Finset.univ.filter fun i : Fin n => G.isUp (G.prev i) ∧ G.isLo i).card
 have hUL : U_set.card + L_set.card = n := by convert hUL_raw
 have hCR2m : C_set.card + R_set.card = 2 * m := by convert hCR2m_raw
 have hVUm : VU_set.card + m = U_set.card := by convert hVUm_raw
 have hVLm : VL_set.card + m = L_set.card := by convert hVLm_raw
 have htel_eq : 2 * π - ∑ i : Fin n,G.dTheta i = π * ((C_set.card : ℝ) - (R_set.card : ℝ)) := by convert htel_eq_raw
 have hCR_eq : (C_set.card : ℤ) - (R_set.card : ℤ) = 2 - 2 * W := by
  have h1 : π * ((C_set.card : ℝ) - (R_set.card : ℝ)) = π * (2 - 2 * (W : ℝ)) := by
   have h2 : 2 * π - (W : ℝ) * (2 * π) = π * ((C_set.card : ℝ) - (R_set.card : ℝ)) := by
    rw [← hsum_dTheta];exact htel_eq
   linarith
  have h2 : (C_set.card : ℝ) - (R_set.card : ℝ) = 2 - 2 * (W : ℝ) :=
   mul_left_cancel₀ Real.pi_ne_zero h1
  exact_mod_cast h2
 let UR_set := VU_set ∪ R_set
 let LC_set := VL_set ∪ C_set
 have hdisj_VR : Disjoint VU_set R_set :=
  Finset.disjoint_filter.mpr fun i _ h1 h2 => (h2.1.mp h1.1) h1.2
 have hdisj_LC : Disjoint VL_set C_set :=
  Finset.disjoint_filter.mpr fun i _ h1 h2 =>
   ((G.isLow_iff _).mp h1.1) (h2.1.mpr ((G.isLow_iff _).mp h1.2))
 have hdisj_URLC : Disjoint UR_set LC_set := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rcases Finset.mem_union.mp hi1 with h1 | h1 <;> rcases Finset.mem_union.mp hi2 with h2 | h2
  · exact ((G.isLow_iff _).mp (Finset.mem_filter.mp h2).2.1) (Finset.mem_filter.mp h1).2.1
  · exact ((Finset.mem_filter.mp h2).2.1.mp (Finset.mem_filter.mp h1).2.1) (Finset.mem_filter.mp h1).2.2
  · exact ((G.isLow_iff _).mp (Finset.mem_filter.mp h2).2.1)
     ((Finset.mem_filter.mp h1).2.1.mpr ((G.isLow_iff _).mp (Finset.mem_filter.mp h2).2.2))
  · linarith [(Finset.mem_filter.mp h1).2.2,(Finset.mem_filter.mp h2).2.2]
 have hUR_card : UR_set.card = VU_set.card + R_set.card := Finset.card_union_of_disjoint hdisj_VR
 have hLC_card : LC_set.card = VL_set.card + C_set.card := Finset.card_union_of_disjoint hdisj_LC
 have hURLC_univ : UR_set ∪ LC_set = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_union_of_disjoint hdisj_URLC,hUR_card,hLC_card,Fintype.card_fin]
  omega
 have hmem_UR : ∀ i : Fin n,i ∈ UR_set ↔ G.isVU i ∨ G.isR i := fun i => by
  simp only [UR_set,VU_set,R_set,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
 have hmem_LC : ∀ i : Fin n,i ∈ LC_set ↔ ¬ (G.isVU i ∨ G.isR i) := fun i => by
  rw [← hmem_UR]
  constructor
  · intro hLC hUR;exact Finset.disjoint_left.mp hdisj_URLC hUR hLC
  · intro hnot
    have := Finset.mem_union.mp (hURLC_univ ▸ Finset.mem_univ i)
    exact this.resolve_left hnot
 let Sky : Finset (Fin n) := Finset.univ.filter fun e =>
  G.isUp e ∧ ∀ k : Fin n,G.actAt (u_gap k) e →
   ∀ e' : Fin n,G.actAt (u_gap k) e' → G.rAt (u_gap k) e' ≤ G.rAt (u_gap k) e
 have hSky_sub : Sky ⊆ U_set := fun e he =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
 have hSky_disj_gaps : ∀ e₁ ∈ Sky,∀ e₂ ∈ Sky,e₁ ≠ e₂ →
   Disjoint (Finset.univ.filter fun k : Fin n => G.actAt (u_gap k) e₁)
        (Finset.univ.filter fun k : Fin n => G.actAt (u_gap k) e₂) := by
  intro e₁ h1 e₂ h2 hne
  refine Finset.disjoint_filter.mpr fun k _ hk1 hk2 => ?_
  have hle1 := (Finset.mem_filter.mp h1).2.2 k hk1 e₂ hk2
  have hle2 := (Finset.mem_filter.mp h2).2.2 k hk2 e₁ hk1
  exact G.rad_ne (hu_norm k) hne hk1 hk2 (le_antisymm hle2 hle1)
 have hdTheta_abs : ∀ e : Fin n,π / 2 < |G.dTheta e| ∧ |G.dTheta e| < π := fun e => by
  rcases lt_or_gt_of_ne (G.cr_edge_ne e) with hL | hU
  · have hb := (G.dTh_bds e).2 hL
    rw [abs_of_neg (by linarith [pi_pos])];exact ⟨by linarith,by linarith⟩
  · have hb := (G.dTh_bds e).1 hU
    rw [abs_of_pos (by linarith [pi_pos])];exact hb
 have hSky_sum_le : ∀ (S_gaps : Finset (Fin n)),
   (∀ e ∈ Sky,∀ k,G.actAt (u_gap k) e → k ∈ S_gaps) →
   ∑ e ∈ Sky,|G.dTheta e| ≤ ∑ k ∈ S_gaps,(hi k - lo k) := by
  intro S_gaps hsub
  have heq : ∑ e ∈ Sky,|G.dTheta e| =
    ∑ e ∈ Sky,∑ k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (u_gap k) e),(hi k - lo k) := by
   refine Finset.sum_congr rfl fun e _ => ?_
   exact (hsum_edge e).symm
  rw [heq,← Finset.sum_biUnion (fun e₁ h1 e₂ h2 hne => hSky_disj_gaps e₁ h1 e₂ h2 hne)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => sub_nonneg.mpr (hlo_lt_hi k).le)
  intro k hk
  rcases Finset.mem_biUnion.mp hk with ⟨e,heSky,hke⟩
  exact hsub e heSky k (Finset.mem_filter.mp hke).2
 have hSky_le3 : Sky.card ≤ 3 := by
  by_contra hgt;push Not at hgt
  have hsum_gt : (Sky.card : ℝ) * (π / 2) < ∑ e ∈ Sky,|G.dTheta e| := by
   have hne : Sky.Nonempty := Finset.card_pos.mp (by omega)
   calc (Sky.card : ℝ) * (π / 2)
     = ∑ _e ∈ Sky,(π / 2) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ < ∑ e ∈ Sky,|G.dTheta e| := Finset.sum_lt_sum_of_nonempty hne fun e _ => (hdTheta_abs e).1
  have hsum_le : ∑ e ∈ Sky,|G.dTheta e| ≤ 2 * π := by
   rw [← hsum_all];exact hSky_sum_le Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have h4 : (4 : ℝ) ≤ Sky.card := by exact_mod_cast hgt
  nlinarith only [hsum_gt,hsum_le,h4,pi_pos]
 let Bot : Finset (Fin n) := Finset.univ.filter G.isBot
 have hBot_sub : (W = 0 → Bot ⊆ LC_set ∧ Disjoint UR_set Bot) ∧
   (W = 1 → Bot ⊆ UR_set ∧ Disjoint LC_set Bot) := by
  constructor
  · intro hW0
    have hsub : Bot ⊆ LC_set := fun v hv => by
     rw [hmem_LC];intro hUR
     have := (G.isBot_vtype (Finset.mem_filter.mp hv).2).mp hUR
     omega
    exact ⟨hsub,Finset.disjoint_of_subset_right hsub hdisj_URLC⟩
  · intro hW1
    have hsub : Bot ⊆ UR_set := fun v hv => by
     rw [hmem_UR];exact (G.isBot_vtype (Finset.mem_filter.mp hv).2).mpr hW1
    exact ⟨hsub,Finset.disjoint_of_subset_right hsub hdisj_URLC.symm⟩
 have hex_botGap : ∀ k : Fin n,∃ o : Option (Fin n),
   match o with
   | none => ∀ e : Fin n,¬ G.actAt (u_gap k) e
   | some b => G.actAt (u_gap k) b ∧
     ∀ e : Fin n,G.actAt (u_gap k) e → G.rAt (u_gap k) b ≤ G.rAt (u_gap k) e := fun k => by
  let A := Finset.univ.filter fun e : Fin n => G.actAt (u_gap k) e
  by_cases hA : A.Nonempty
  · rcases Finset.exists_min_image A (fun e => G.rAt (u_gap k) e) hA with ⟨b,hb,hmin⟩
    exact ⟨some b,(Finset.mem_filter.mp hb).2,fun e he => hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    exact ⟨none,fun e he => by
     have : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
     rw [hA] at this;exact Finset.notMem_empty _ this⟩
 let botGap : Fin n → Option (Fin n) := fun k => Classical.choose (hex_botGap k)
 have hbotGap_spec : ∀ k : Fin n,
   match botGap k with
   | none => ∀ e : Fin n,¬ G.actAt (u_gap k) e
   | some b => G.actAt (u_gap k) b ∧
     ∀ e : Fin n,G.actAt (u_gap k) e → G.rAt (u_gap k) b ≤ G.rAt (u_gap k) e :=
  fun k => Classical.choose_spec (hex_botGap k)
 let S_chg : Finset (Fin n) := Finset.univ.filter fun k => botGap ((finRotate n).symm k) ≠ botGap k
 have hchg_bot : ∀ k ∈ S_chg,ord k ∈ Bot := by
  intro k hk
  have hne_bg : botGap ((finRotate n).symm k) ≠ botGap k := (Finset.mem_filter.mp hk).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  set k_prev := (finRotate n).symm k
  set v := ord k
  have hdir_both : ∀ e : Fin n,G.actAt (G.dir v) e →
    G.actAt (u_gap k_prev) e ∧ G.actAt (u_gap k) e := fun e he => by
   have hnot_inc : v ≠ e ∧ v ≠ finRotate n e :=
    ⟨fun h => ((htrans k e).2 (Or.inl h)).1 he,fun h => ((htrans k e).2 (Or.inr h)).1 he⟩
   have ht := (htrans k e).1 hnot_inc
   exact ⟨ht.1.mpr he,ht.2.mpr he⟩
  have hsp_p := hbotGap_spec k_prev
  have hsp_c := hbotGap_spec k
  cases hp : botGap k_prev with
  | none =>
   rw [hp] at hsp_p
   intro e he;exact False.elim (hsp_p e (hdir_both e he).1)
  | some bp =>
   cases hc : botGap k with
   | none =>
    rw [hc] at hsp_c
    intro e he;exact False.elim (hsp_c e (hdir_both e he).2)
   | some bc =>
    rw [hp] at hsp_p;rw [hc] at hsp_c
    have hbp_ne_bc : bp ≠ bc := fun h => hne_bg (by rw [hp,hc,h])
    have hinc_one : (v = bp ∨ v = finRotate n bp) ∨ (v = bc ∨ v = finRotate n bc) := by
     by_contra hnot;push Not at hnot
     have htp := (htrans k bp).1 hnot.1
     have htc := (htrans k bc).1 hnot.2
     have hbp_c : G.actAt (u_gap k) bp := htp.2.mpr (htp.1.mp hsp_p.1)
     have hbc_p : G.actAt (u_gap k_prev) bc := htc.1.mpr (htc.2.mp hsp_c.1)
     have hlt_c : G.rAt (u_gap k) bc < G.rAt (u_gap k) bp :=
      lt_of_le_of_ne (hsp_c.2 bp hbp_c) (G.rad_ne (hu_norm k) hbp_ne_bc.symm hsp_c.1 hbp_c)
     have hlt_p := (G.rad_ord_inv hbp_ne_bc.symm (hu_norm k) (hu_norm k_prev)
      hsp_c.1 hbp_c hbc_p hsp_p.1).mp hlt_c
     linarith [hsp_p.2 bc hbc_p]
    intro e he
    have heb := hdir_both e he
    rcases hinc_one with hinc | hinc
    · have hne_be : bp ≠ e := fun h => by subst h;exact ((htrans k bp).2 hinc).1 he
      have hlt_p : G.rAt (u_gap k_prev) bp < G.rAt (u_gap k_prev) e :=
       lt_of_le_of_ne (hsp_p.2 e heb.1) (G.rad_ne (hu_norm k_prev) hne_be hsp_p.1 heb.1)
      exact G.endpoint_radAt_gt hne_be.symm (hu_norm k_prev) heb.1 hsp_p.1 hlt_p hinc he
    · have hne_be : bc ≠ e := fun h => by subst h;exact ((htrans k bc).2 hinc).1 he
      have hlt_c : G.rAt (u_gap k) bc < G.rAt (u_gap k) e :=
       lt_of_le_of_ne (hsp_c.2 e heb.2) (G.rad_ne (hu_norm k) hne_be hsp_c.1 heb.2)
      exact G.endpoint_radAt_gt hne_be.symm (hu_norm k) heb.2 hsp_c.1 hlt_c hinc he
 have hSchg_le_Bot : S_chg.card ≤ Bot.card := by
  have hsub : S_chg.image ord ⊆ Bot := fun v hv => by
   rcases Finset.mem_image.mp hv with ⟨k,hk,rfl⟩;exact hchg_bot k hk
  calc S_chg.card = (S_chg.image ord).card := (Finset.card_image_of_injective _ ord.injective).symm
   _ ≤ Bot.card := Finset.card_le_card hsub
 have hedge_active_some : ∀ e : Fin n,∃ k : Fin n,G.actAt (u_gap k) e := fun e => by
  set k := ord.symm e
  have hfl := (htrans k e).2 (Or.inl (Equiv.apply_symm_apply ord e))
  by_cases hk : G.actAt (u_gap k) e
  · exact ⟨k,hk⟩
  · exact ⟨(finRotate n).symm k,hfl.2.mpr hk⟩
 have hBot_bounds : (W = 1 → 3 ≤ Bot.card) ∧ (W = 0 → Sky.card ≤ Bot.card) := by
  by_cases h3 : 3 ≤ S_chg.card
  · exact ⟨fun _ => le_trans h3 hSchg_le_Bot,fun _ => le_trans hSky_le3 (le_trans h3 hSchg_le_Bot)⟩
  have hle2 : S_chg.card ≤ 2 := by omega
  rcases cyclic_run_decomp hn3 botGap (by convert hle2) with ⟨c,hconst_bg⟩ | ⟨hcard2_raw,k₁,k₂,_,hpart_bg⟩
  · exfalso
    cases c with
    | none =>
     rcases hedge_active_some ⟨0,by omega⟩ with ⟨k,hk⟩
     have hsp := hbotGap_spec k;rw [hconst_bg k] at hsp;exact hsp _ hk
    | some b =>
     have hall_b : ∀ k : Fin n,G.actAt (u_gap k) b := fun k => by
      have hsp := hbotGap_spec k;rw [hconst_bg k] at hsp;exact hsp.1
     have hfilt : Finset.univ.filter (fun k : Fin n => G.actAt (u_gap k) b) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => hall_b k
     have hwidth := hsum_edge b
     rw [hfilt,hsum_all] at hwidth
     linarith [(hdTheta_abs b).2,pi_pos]
  have hcard2 : S_chg.card = 2 := by convert hcard2_raw
  cases hbg1 : botGap k₁ with
  | none =>
   cases hbg2 : botGap k₂ with
   | none =>
    exfalso
    rcases hedge_active_some ⟨0,by omega⟩ with ⟨k,hk⟩
    have hsp := hbotGap_spec k
    rcases hpart_bg k with h | h <;> [rw [h,hbg1] at hsp;rw [h,hbg2] at hsp] <;> exact hsp _ hk
   | some b =>
    have hW_ne1 : W ≠ 1 := by
     intro hW1
     have halt := ray_alt_ccw G.P G.hccw G.zero_not_bd (u_gap k₁) (hu_norm k₁) (hgen k₁)
     dsimp only at halt
     have hodd := halt.2.2.2.2.mp hW1
     rcases Finset.card_pos.mp (Nat.pos_of_ne_zero (by intro h0;rw [h0] at hodd;exact Nat.not_odd_zero hodd)) with ⟨e,he⟩
     have hsp := hbotGap_spec k₁;rw [hbg1] at hsp
     have hact_e : G.actAt (u_gap k₁) e := by
      have hne0 := (Finset.mem_filter.mp he).2
      dsimp only [actAt]
      by_cases h1 : cross (u_gap k₁) (G.v e) < 0 ∧ 0 < cross (u_gap k₁) (G.v (finRotate n e)) ∧
        0 < cross (G.v e) (G.v (finRotate n e))
      · exact Or.inl h1
      · by_cases h2 : cross (u_gap k₁) (G.v (finRotate n e)) < 0 ∧ 0 < cross (u_gap k₁) (G.v e) ∧
          cross (G.v e) (G.v (finRotate n e)) < 0
        · exact Or.inr h2
        · exfalso;dsimp only [v] at h1 h2;rw [if_neg h1,if_neg h2] at hne0;exact hne0 rfl
     exact hsp e hact_e
    refine ⟨fun hW1 => False.elim (hW_ne1 hW1),fun _ => ?_⟩
    have hSky_in_b : ∀ e ∈ Sky,∀ k : Fin n,G.actAt (u_gap k) e →
      k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (u_gap k) b) := by
     intro e _ k hk
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
     have hsp := hbotGap_spec k
     rcases hpart_bg k with h | h
     · rw [h,hbg1] at hsp;exact False.elim (hsp e hk)
     · rw [h,hbg2] at hsp;exact hsp.1
    have hSky_le1 : Sky.card ≤ 1 := by
     by_contra hgt;push Not at hgt
     have hne : Sky.Nonempty := Finset.card_pos.mp (by omega)
     have hgt_sum : (Sky.card : ℝ) * (π / 2) < ∑ e ∈ Sky,|G.dTheta e| := by
      calc (Sky.card : ℝ) * (π / 2) = ∑ _e ∈ Sky,(π / 2) := by rw [Finset.sum_const,nsmul_eq_mul]
       _ < ∑ e ∈ Sky,|G.dTheta e| := Finset.sum_lt_sum_of_nonempty hne fun e _ => (hdTheta_abs e).1
     have hle_b := hSky_sum_le (Finset.univ.filter fun k => G.actAt (u_gap k) b) hSky_in_b
     rw [hsum_edge b] at hle_b
     have h2 : (2 : ℝ) ≤ Sky.card := by exact_mod_cast hgt
     nlinarith only [hgt_sum,hle_b,h2,(hdTheta_abs b).2,pi_pos]
    omega
  | some b₁ =>
   cases hbg2 : botGap k₂ with
   | none =>
    have hW_ne1 : W ≠ 1 := by
     intro hW1
     have halt := ray_alt_ccw G.P G.hccw G.zero_not_bd (u_gap k₂) (hu_norm k₂) (hgen k₂)
     dsimp only at halt
     have hodd := halt.2.2.2.2.mp hW1
     rcases Finset.card_pos.mp (Nat.pos_of_ne_zero (by intro h0;rw [h0] at hodd;exact Nat.not_odd_zero hodd)) with ⟨e,he⟩
     have hsp := hbotGap_spec k₂;rw [hbg2] at hsp
     have hact_e : G.actAt (u_gap k₂) e := by
      have hne0 := (Finset.mem_filter.mp he).2
      dsimp only [actAt]
      by_cases h1 : cross (u_gap k₂) (G.v e) < 0 ∧ 0 < cross (u_gap k₂) (G.v (finRotate n e)) ∧
        0 < cross (G.v e) (G.v (finRotate n e))
      · exact Or.inl h1
      · by_cases h2 : cross (u_gap k₂) (G.v (finRotate n e)) < 0 ∧ 0 < cross (u_gap k₂) (G.v e) ∧
          cross (G.v e) (G.v (finRotate n e)) < 0
        · exact Or.inr h2
        · exfalso;dsimp only [v] at h1 h2;rw [if_neg h1,if_neg h2] at hne0;exact hne0 rfl
     exact hsp e hact_e
    refine ⟨fun hW1 => False.elim (hW_ne1 hW1),fun _ => ?_⟩
    have hSky_in_b : ∀ e ∈ Sky,∀ k : Fin n,G.actAt (u_gap k) e →
      k ∈ Finset.univ.filter (fun k : Fin n => G.actAt (u_gap k) b₁) := by
     intro e _ k hk
     refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
     have hsp := hbotGap_spec k
     rcases hpart_bg k with h | h
     · rw [h,hbg1] at hsp;exact hsp.1
     · rw [h,hbg2] at hsp;exact False.elim (hsp e hk)
    have hSky_le1 : Sky.card ≤ 1 := by
     by_contra hgt;push Not at hgt
     have hne : Sky.Nonempty := Finset.card_pos.mp (by omega)
     have hgt_sum : (Sky.card : ℝ) * (π / 2) < ∑ e ∈ Sky,|G.dTheta e| := by
      calc (Sky.card : ℝ) * (π / 2) = ∑ _e ∈ Sky,(π / 2) := by rw [Finset.sum_const,nsmul_eq_mul]
       _ < ∑ e ∈ Sky,|G.dTheta e| := Finset.sum_lt_sum_of_nonempty hne fun e _ => (hdTheta_abs e).1
     have hle_b := hSky_sum_le (Finset.univ.filter fun k => G.actAt (u_gap k) b₁) hSky_in_b
     rw [hsum_edge b₁] at hle_b
     have h2 : (2 : ℝ) ≤ Sky.card := by exact_mod_cast hgt
     nlinarith only [hgt_sum,hle_b,h2,(hdTheta_abs b₁).2,pi_pos]
    omega
   | some b₂ =>
    exfalso
    let A1 := Finset.univ.filter fun k : Fin n => G.actAt (u_gap k) b₁
    let A2 := Finset.univ.filter fun k : Fin n => G.actAt (u_gap k) b₂
    have hunion : A1 ∪ A2 = Finset.univ := by
     ext k;simp only [A1,A2,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
     have hsp := hbotGap_spec k
     rcases hpart_bg k with h | h
     · rw [h,hbg1] at hsp;exact Or.inl hsp.1
     · rw [h,hbg2] at hsp;exact Or.inr hsp.1
    have h2pi_le : 2 * π ≤ |G.dTheta b₁| + |G.dTheta b₂| := by
     rw [← hsum_all,← hunion,← hsum_edge b₁,← hsum_edge b₂]
     have hsu := Finset.sum_union_inter (s₁ := A1) (s₂ := A2) (f := fun k => hi k - lo k)
     have hnn : 0 ≤ ∑ k ∈ A1 ∩ A2,(hi k - lo k) := Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hlo_lt_hi k).le
     linarith only [hsu,hnn]
    linarith only [h2pi_le,(hdTheta_abs b₁).2,(hdTheta_abs b₂).2]
 have hL_inj : L_set.card ≤ (UR_set \ Bot).card := by
  have hex_w : ∀ e ∈ L_set,∃ v ∈ UR_set \ Bot,
    G.actAt (G.dir v) e ∧ G.rAt (G.dir v) e < ‖G.v v‖ ∧
    ∀ e' : Fin n,G.actAt (G.dir v) e' →
     ¬ (G.rAt (G.dir v) e < G.rAt (G.dir v) e' ∧ G.rAt (G.dir v) e' < ‖G.v v‖) := by
   intro e heL
   have hLe : G.isLo e := (Finset.mem_filter.mp heL).2
   rcases hedge_active_some e with ⟨k₀,hk₀⟩
   have halt := ray_alt_ccw G.P G.hccw G.zero_not_bd (u_gap k₀) (hu_norm k₀) (hgen k₀)
   dsimp only at halt
   have hact_mem : e ∈ Finset.univ.filter (fun i : Fin n =>
     (if cross (u_gap k₀) (G.P.v i) < 0 ∧ 0 < cross (u_gap k₀) (G.P.v (finRotate n i)) ∧
       0 < cross (G.P.v i) (G.P.v (finRotate n i)) then (1 : ℤ)
      else if cross (u_gap k₀) (G.P.v (finRotate n i)) < 0 ∧ 0 < cross (u_gap k₀) (G.P.v i) ∧
       cross (G.P.v i) (G.P.v (finRotate n i)) < 0 then -1 else 0) ≠ 0) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases hk₀ with h1 | h2
    · exfalso;linarith [h1.2.2,hLe]
    · rw [if_neg (fun h => by linarith [h.2.2,hLe]),if_pos h2];decide
   have hσe : (if cross (u_gap k₀) (G.P.v e) < 0 ∧ 0 < cross (u_gap k₀) (G.P.v (finRotate n e)) ∧
     0 < cross (G.P.v e) (G.P.v (finRotate n e)) then (1 : ℤ)
     else if cross (u_gap k₀) (G.P.v (finRotate n e)) < 0 ∧ 0 < cross (u_gap k₀) (G.P.v e) ∧
      cross (G.P.v e) (G.P.v (finRotate n e)) < 0 then -1 else 0) = -1 := by
    rcases hk₀ with h1 | h2
    · exfalso;linarith [h1.2.2,hLe]
    · rw [if_neg (fun h => by linarith [h.2.2,hLe]),if_pos h2]
   have hodd_ab := (halt.2.2.2.1 e (by convert hact_mem)).2.1.mp hσe
   have hpos_ab : 0 < _ := Nat.pos_of_ne_zero fun h0 => Nat.not_odd_zero (h0 ▸ hodd_ab)
   rcases Finset.card_pos.mp hpos_ab with ⟨e₀,he₀⟩
   have he₀_ab := Finset.mem_filter.mp he₀
   have he₀_act : G.actAt (u_gap k₀) e₀ := by
    have hne0 := (Finset.mem_filter.mp he₀_ab.1).2
    dsimp only [actAt]
    by_cases h1 : cross (u_gap k₀) (G.v e₀) < 0 ∧ 0 < cross (u_gap k₀) (G.v (finRotate n e₀)) ∧
      0 < cross (G.v e₀) (G.v (finRotate n e₀))
    · exact Or.inl h1
    · by_cases h2 : cross (u_gap k₀) (G.v (finRotate n e₀)) < 0 ∧ 0 < cross (u_gap k₀) (G.v e₀) ∧
        cross (G.v e₀) (G.v (finRotate n e₀)) < 0
      · exact Or.inr h2
      · exfalso;dsimp only [v] at h1 h2;rw [if_neg h1,if_neg h2] at hne0;exact hne0 rfl
   rcases G.ex_vis_wit ord θ_gap htrans ⟨k₀,e₀,hk₀,he₀_act,he₀_ab.2⟩ with
    ⟨v,hv_act,hv_lt,hv_imm⟩
   have hv_UR : v ∈ UR_set := (hmem_UR v).mpr ((G.vtype_imm_bel hv_act hv_lt hv_imm).mpr hLe)
   have hv_notBot : v ∉ Bot := fun hB => by linarith [(Finset.mem_filter.mp hB).2 e hv_act]
   exact ⟨v,Finset.mem_sdiff.mpr ⟨hv_UR,hv_notBot⟩,hv_act,hv_lt,hv_imm⟩
  let f : Fin n → Fin n := fun e => if h : e ∈ L_set then Classical.choose (hex_w e h) else e
  have hf_maps : ∀ e ∈ L_set,f e ∈ UR_set \ Bot := fun e h => by
   dsimp [f];rw [dif_pos h];exact (Classical.choose_spec (hex_w e h)).1
  have hf_inj : Set.InjOn f (L_set : Set (Fin n)) := by
   intro e₁ h1 e₂ h2 heq
   have h1' : e₁ ∈ L_set := Finset.mem_coe.mp h1
   have h2' : e₂ ∈ L_set := Finset.mem_coe.mp h2
   dsimp [f] at heq;rw [dif_pos h1',dif_pos h2'] at heq
   set v := Classical.choose (hex_w e₁ h1')
   rcases Classical.choose_spec (hex_w e₁ h1') with ⟨_,ha1,hl1,hi1⟩
   rcases Classical.choose_spec (hex_w e₂ h2') with ⟨_,ha2,hl2,hi2⟩
   rw [← heq] at ha2 hl2 hi2
   by_contra hne
   rcases lt_or_gt_of_ne (G.rad_ne (G.norm_dir v) hne ha1 ha2) with hlt | hgt
   · exact hi1 e₂ ha2 ⟨hlt,hl2⟩
   · exact hi2 e₁ ha1 ⟨hgt,hl1⟩
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj
 have hU_inj : (U_set \ Sky).card ≤ (LC_set \ Bot).card := by
  have hex_w : ∀ e ∈ U_set \ Sky,∃ v ∈ LC_set \ Bot,
    G.actAt (G.dir v) e ∧ G.rAt (G.dir v) e < ‖G.v v‖ ∧
    ∀ e' : Fin n,G.actAt (G.dir v) e' →
     ¬ (G.rAt (G.dir v) e < G.rAt (G.dir v) e' ∧ G.rAt (G.dir v) e' < ‖G.v v‖) := by
   intro e he
   rcases Finset.mem_sdiff.mp he with ⟨heU,heNotSky⟩
   have hUe : G.isUp e := (Finset.mem_filter.mp heU).2
   have hocc : ∃ k₀ e₀ : Fin n,G.actAt (u_gap k₀) e ∧ G.actAt (u_gap k₀) e₀ ∧
     G.rAt (u_gap k₀) e < G.rAt (u_gap k₀) e₀ := by
    by_contra hnot
    exact heNotSky (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUe,fun k hk e' he' =>
     by_contra fun hgt => hnot ⟨k,e',hk,he',not_le.mp hgt⟩⟩)
   rcases G.ex_vis_wit ord θ_gap htrans hocc with ⟨v,hv_act,hv_lt,hv_imm⟩
   have hv_LC : v ∈ LC_set := (hmem_LC v).mpr (by
    rw [G.vtype_imm_bel hv_act hv_lt hv_imm,G.isLow_iff];exact not_not.mpr hUe)
   have hv_notBot : v ∉ Bot := fun hB => by linarith [(Finset.mem_filter.mp hB).2 e hv_act]
   exact ⟨v,Finset.mem_sdiff.mpr ⟨hv_LC,hv_notBot⟩,hv_act,hv_lt,hv_imm⟩
  let f : Fin n → Fin n := fun e => if h : e ∈ U_set \ Sky then Classical.choose (hex_w e h) else e
  have hf_maps : ∀ e ∈ U_set \ Sky,f e ∈ LC_set \ Bot := fun e h => by
   dsimp [f];rw [dif_pos h];exact (Classical.choose_spec (hex_w e h)).1
  have hf_inj : Set.InjOn f (↑(U_set \ Sky) : Set (Fin n)) := by
   intro e₁ h1 e₂ h2 heq
   have h1' : e₁ ∈ U_set \ Sky := Finset.mem_coe.mp h1
   have h2' : e₂ ∈ U_set \ Sky := Finset.mem_coe.mp h2
   dsimp [f] at heq;rw [dif_pos h1',dif_pos h2'] at heq
   set v := Classical.choose (hex_w e₁ h1')
   rcases Classical.choose_spec (hex_w e₁ h1') with ⟨_,ha1,hl1,hi1⟩
   rcases Classical.choose_spec (hex_w e₂ h2') with ⟨_,ha2,hl2,hi2⟩
   rw [← heq] at ha2 hl2 hi2
   by_contra hne
   rcases lt_or_gt_of_ne (G.rad_ne (G.norm_dir v) hne ha1 ha2) with hlt | hgt
   · exact hi1 e₂ ha2 ⟨hlt,hl2⟩
   · exact hi2 e₁ ha1 ⟨hgt,hl1⟩
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj
 have hUSky_card : (U_set \ Sky).card = U_set.card - Sky.card := Finset.card_sdiff_of_subset hSky_sub
 have hSky_le_U : Sky.card ≤ U_set.card := Finset.card_le_card hSky_sub
 rcases hW_cases with hW0 | hW1
 ·
  rcases hBot_sub.1 hW0 with ⟨hBot_LC,hDisj_UR⟩
  have hUR_diff : (UR_set \ Bot).card = VU_set.card + R_set.card := by
   rw [Finset.sdiff_eq_self_of_disjoint hDisj_UR,hUR_card]
  have hLC_diff : (LC_set \ Bot).card = VL_set.card + C_set.card - Bot.card := by
   rw [Finset.card_sdiff_of_subset hBot_LC,hLC_card]
  have hBot_le_LC : Bot.card ≤ VL_set.card + C_set.card := hLC_card ▸ Finset.card_le_card hBot_LC
  have hSky_le_Bot : Sky.card ≤ Bot.card := hBot_bounds.2 hW0
  rw [hUR_diff] at hL_inj
  rw [hUSky_card,hLC_diff] at hU_inj
  rw [hW0] at hCR_eq
  have hn_eq : n = 2 * L_set.card + 1 := by omega
  exact ⟨L_set.card,hn_eq⟩
 ·
  rcases hBot_sub.2 hW1 with ⟨hBot_UR,hDisj_LC⟩
  have hUR_diff : (UR_set \ Bot).card = VU_set.card + R_set.card - Bot.card := by
   rw [Finset.card_sdiff_of_subset hBot_UR,hUR_card]
  have hLC_diff : (LC_set \ Bot).card = VL_set.card + C_set.card := by
   rw [Finset.sdiff_eq_self_of_disjoint hDisj_LC,hLC_card]
  have hBot_le_UR : Bot.card ≤ VU_set.card + R_set.card := hUR_card ▸ Finset.card_le_card hBot_UR
  have h3_le_Bot : 3 ≤ Bot.card := hBot_bounds.1 hW1
  rw [hUR_diff] at hL_inj
  rw [hUSky_card,hLC_diff] at hU_inj
  rw [hW1] at hCR_eq
  have hn_eq : n = 2 * (L_set.card + 1) + 1 := by omega
  exact ⟨L_set.card + 1,hn_eq⟩
end PPoly
private theorem main_proof : type_of% @OMA.S_mo_481323.main := by
 intro n hn vertex hinj hsq hunit hsimple hne_sq
 let P₀ : SPoly n := {
  v := fun i => toC (vertex i)
  hn := hn
  inj := toC_injective.comp hinj
  simple := fun i j hij z ⟨hzi,hzj⟩ => by
   let x : OMA.S_mo_481323.Plane := WithLp.toLp 2 (![z.re,z.im] : Fin 2 → ℝ)
   have hx_toC : toC x = z := by apply Complex.ext <;> simp [toC,x]
   rw [← hx_toC] at hzi hzj ⊢
   have hsub := hsimple i j hij ⟨(toC_mem_segment_iff _ _ _).mpr hzi,(toC_mem_segment_iff _ _ _).mpr hzj⟩
   simp only [OMA.S_mo_481323.endpoints,Set.mem_inter_iff,Set.mem_insert_iff,mem_singleton_iff] at hsub
   constructor
   · rcases hsub.1 with h | h <;> [left;right] <;> exact congrArg toC h
   · rcases hsub.2 with h | h <;> [left;right] <;> exact congrArg toC h
 }
 have hsq_P0 : ∀ i : Fin n,(P₀.v i).re ∈ Icc (0 : ℝ) 1 ∧ (P₀.v i).im ∈ Icc (0 : ℝ) 1 := fun i =>
  ⟨hsq i 0,hsq i 1⟩
 have hunit_P0 : ∀ i : Fin n,‖P₀.v (finRotate n i) - P₀.v i‖ = 1 := fun i => by
  rw [norm_sub_rev,← dist_eq_norm,dist_toC];exact hunit i
 have hnot4 := not_four_fr hn vertex hinj hne_sq
 rcases ex_orig_scale P₀ hsq_P0 hunit_P0 hnot4 with
  ⟨O,a,b,ha,hb,horig_lt,hdot,hcross⟩
 let P₁ := P₀.mapDiag ha hb O
 rcases simplePoly_orient_umlaufsatz P₁ with ⟨Q,hQ_eq,hsum_turn,hccw⟩
 rcases hQ_eq with rfl | rfl
 · let G : PPoly n := {
    P := P₁,O := O,a := a,b := b,ha := ha,hb := hb,
    orig := P₀.v,hv_eq := fun _ => rfl,horig_lt := horig_lt,hunit := hunit_P0,
    hdot := hdot,hcross := hcross,hsum_turn := hsum_turn,hccw := hccw
   }
   exact G.odd_n
 · have hrot_rev : ∀ i : Fin n,finRotate n (finRotate n i).rev = i.rev := fun i => by
    apply Fin.ext
    simp only [val_rot,Fin.val_rev]
    have hi := i.isLt;split_ifs <;> omega
   let G : PPoly n := {
    P := P₁.rev,O := O,a := a,b := b,ha := ha,hb := hb,
    orig := fun i => P₀.v i.rev,
    hv_eq := fun _ => rfl,
    horig_lt := fun i => horig_lt i.rev,
    hunit := fun i => by
     rw [norm_sub_rev,← hrot_rev i]
     exact hunit_P0 (finRotate n i).rev,
    hdot := fun i => by
     dsimp [SPoly.rev,SPoly.mapDiag]
     rw [dot_comm,← hrot_rev i]
     exact hdot (finRotate n i).rev,
    hcross := fun i j hij => hcross i.rev j.rev (fun h => hij (Fin.rev_injective h)),
    hsum_turn := hsum_turn,
    hccw := hccw
   }
   exact G.odd_n
end OMA.S_mo_481323.Proof
theorem OMA.solution : type_of% @OMA.S_mo_481323.main :=
 OMA.S_mo_481323.Proof.main_proof
