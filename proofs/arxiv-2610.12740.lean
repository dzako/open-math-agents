import OMAStatements.S_arxiv_2610_12740
namespace H
open OMA.S_arxiv_2610_12740 MeasureTheory Finset Polynomial
open scoped ENNReal BigOperators
noncomputable section
abbrev U8:=@intervalIntegrable_iff_integrableOn_Ioc_of_le
abbrev U9:=@intervalIntegral.intervalIntegrable_rpow'
abbrev Ua:=@intervalIntegral.integral_comp_sub_right
abbrev Ub:=@StronglyMeasurable.integral_prod_right
abbrev Uc:=@Nat.choose_mul_factorial_mul_factorial
abbrev Ud:=@Real.rpow_le_one_of_one_le_of_nonpos
abbrev Ue:=@ofReal_integral_eq_lintegral_ofReal
abbrev Uf:=@intervalIntegral.integral_const_mul
abbrev Ug:=@enorm_integral_le_lintegral_enorm
abbrev Uh:=@Measurable.lintegral_prod_right'
abbrev Ui:=@Measure.isProbabilityMeasure_map
abbrev Uj:=@Real.rpow_le_rpow_of_exponent_le
abbrev Uk:Measurable Real.sqrt:=Real.continuous_sqrt.measurable
abbrev Ul:=@Measurable.lintegral_prod_left'
abbrev Um:=@intervalIntegral.integral_of_le
abbrev Un:=@Measure.measurePreserving_swap
abbrev Uo:=@ENNReal.toReal_le_of_le_ofReal
abbrev Up:=@StronglyMeasurable.measurable
abbrev Uq:=@ENNReal.ofReal_rpow_of_nonneg
abbrev Ur:=@Measure.measurePreserving_neg
abbrev Us:=@abs_integral_le_integral_abs
abbrev Ut:=@Set.inter_union_distrib_left
abbrev Uu:=@Finset.card_insert_of_notMem
abbrev Uv:=@Filter.Eventually.of_forall
abbrev Uw:=@Function.Embedding.coeFn_mk
abbrev Ux:=@hasFiniteIntegral_iff_enorm
abbrev Uy:=@div_le_div_iff_of_pos_right
abbrev Uz:=@mul_le_mul_of_nonneg_right
abbrev UA:=@div_le_div_of_nonneg_right
abbrev UB:=@Measure.restrict_congr_set
abbrev UC:=@Real.log_le_sub_one_of_pos
abbrev UD:=@ENNReal.mul_rpow_of_nonneg
abbrev UE:Measurable (abs : ℝ → ℝ):=continuous_abs.measurable
abbrev UF:=@mul_le_mul_of_nonneg_left
abbrev UG:=@Measure.ae_prod_iff_ae_ae
abbrev UH:=@Finset.abs_sum_le_sum_abs
abbrev UI:=@Measure.restrict_restrict
abbrev UJ:=@ENNReal.measurable_toReal
abbrev UK:=@Real.enorm_eq_ofReal_abs
abbrev UL:=@ENNReal.ofReal_le_ofReal
abbrev UM:=@lintegral_lintegral_swap
abbrev UN:=@mem_sphere_zero_iff_norm
abbrev UO:=@ENNReal.zero_rpow_of_pos
abbrev UP:=@ENNReal.toReal_sub_of_le
abbrev UQ:=@measurable_of_countable
abbrev UR:=@measurableSet_singleton
abbrev US:=@Finset.mem_powersetCard
abbrev UT:=@integral_mono_of_nonneg
abbrev UU:=@Set.indicator_of_notMem
abbrev UV:=@Finset.prod_mul_distrib
abbrev UW:=@MeasurableSet.singleton
abbrev UX:=@Finset.sum_add_distrib
abbrev UY:=@Finset.sum_sub_distrib
abbrev UZ:=@mul_le_of_le_one_right
abbrev T1:=@setLIntegral_congr_fun
abbrev T2:=@integral_integral_swap
abbrev T3:=@Measure.volume_eq_prod
abbrev T4:=@Finset.ne_of_mem_erase
abbrev T5:=@Real.volume_singleton
abbrev T6:=@Finset.sum_range_succ
abbrev T7:=@Finset.measurable_sum
abbrev T8:=@Fintype.sum_prod_type
abbrev T9:=@ENNReal.ofReal_ne_top
abbrev Ta:=@ENNReal.ofReal_lt_top
abbrev Tb:=@ENNReal.toReal_nonneg
abbrev Tc:=@ENNReal.toReal_ofReal
abbrev Td:=@setLIntegral_mono_ae'
abbrev Te:=@ENNReal.ofReal_toReal
abbrev Tf:=@integral_nonneg_of_ae
abbrev Tg:=@Set.mem_singleton_iff
abbrev Th:=@MeasurableSet.univ_pi
abbrev Ti:=@Function.update_of_ne
abbrev Tj:=@IsProbabilityMeasure
abbrev Tk:=@Real.rpow_def_of_pos
abbrev Tl:=@measurable_pi_lambda
abbrev Tn:=@Finset.single_le_sum
abbrev To:=@lintegral_const_mul'
abbrev Tp:=@lintegral_mul_const'
abbrev Tq:=@Set.indicator_of_mem
abbrev Tr:=@ENNReal.rpow_le_rpow
abbrev Ts:=@Real.enorm_eq_ofReal
abbrev Tt:=@Function.update_self
abbrev Tu:=@Measure.dirac_apply'
abbrev Tv:=@measurable_pi_apply
abbrev Tw:=@lintegral_indicator
abbrev Tx:=@setIntegral_mono_on
abbrev Ty:=@Integrable.of_bound
abbrev Tz:=@Real.add_one_le_exp
abbrev TA:=@Real.norm_of_nonneg
abbrev TB:=@ProbabilityMeasure
abbrev TC:=@Real.mul_self_sqrt
abbrev TD:=@Real.exp_one_lt_d9
abbrev TE:=@Finset.subset_univ
abbrev TF:=@Fin.succ_injective
abbrev TG:=@Fin.prod_univ_succ
abbrev TH:=@ENNReal.ofReal_mul
abbrev TI:=@ENNReal.ofReal_add
abbrev TJ:=@lintegral_add_left
abbrev TK:=@setLIntegral_const
abbrev TL:=@integral_const_mul
abbrev TM:=@integral_indicator
abbrev TN:=@integrableOn_const
abbrev TO:=@measure_Ioo_lt_top
abbrev TP:=@measure_Ico_lt_top
abbrev TQ:=@ENNReal.mul_ne_top
abbrev TR:=@div_mul_eq_mul_div
abbrev TS:=@Finset.prod_nonneg
abbrev TT:=@integral_finsetSum
abbrev TU:=@Bool.false_eq_true
abbrev TV:=@Set.Iic_subset_Iic
abbrev TW:=@Measure.map_dirac'
abbrev TX:=@Nat.factorial_succ
abbrev TY:=@MeasurePreserving
abbrev TZ:=@Real.rpow_le_rpow
abbrev G0:=@Real.rpow_natCast
abbrev G1:=@Real.sqrt_le_sqrt
abbrev G2:=@Real.sqrt_eq_rpow
abbrev G3:=@measurableSet_Ico
abbrev G4:=@measurableSet_Ioo
abbrev G5:=@measurableSet_Ioi
abbrev G6:=@measurableSet_Iic
abbrev G7:=@measurableSet_Ioc
abbrev G8:=@Finset.sum_le_sum
abbrev G9:=@Finset.sum_nonneg
abbrev Ga:=@Finset.prod_congr
abbrev Gb:=@decide_eq_true_eq
abbrev Gc:=@integral_congr_ae
abbrev Gd:=@setIntegral_const
abbrev Ge:=@Measure.prod_prod
abbrev Gf:=@Measure.map_apply
abbrev Gg:=@Set.mem_ofPred_eq
abbrev Gh:=@Finset.mem_filter
abbrev Gi:=@le_max_of_le_left
abbrev Gj:=@Real.rpow_nonneg
abbrev Gk:=@Real.sqrt_nonneg
abbrev Gl:=@Real.norm_eq_abs
abbrev Gm:=@measurable_const
abbrev Gn:=@measurableSet_lt
abbrev Go:=@measurableSet_le
abbrev Gp:=@Finset.sum_congr
abbrev Gq:=@Finset.sum_const
abbrev Gr:=@Finset.mem_range
abbrev Gs:=@Finset.card_univ
abbrev Gt:=@Fintype.sum_bool
abbrev Gu:=@Fintype.card_fin
abbrev Gv:=@Fin.succ_ne_zero
abbrev Gw:=@pow_le_pow_left₀
abbrev Gx:=@integrable_const
abbrev Gy:=@Measure.real_def
abbrev Gz:=@Set.mem_preimage
abbrev GA:=@Function.uncurry
abbrev GB:=@Fintype.prod_sum
abbrev GC:=@div_le_div_iff₀
abbrev GD:=@inv_mul_cancel₀
abbrev GE:=@div_mul_cancel₀
abbrev GF:=@Real.log_nonneg
abbrev GG:=@Real.exp_le_exp
abbrev GH:=@Real.log_lt_log
abbrev GI:=@Real.log_le_log
abbrev GJ:=@Real.volume_Ico
abbrev GK:=@Real.volume_Ioo
abbrev GM:=@measurable_swap
abbrev GN:=@ae_restrict_mem
abbrev GO:=@Finset.sum_comm
abbrev GP:=@Finset.mem_univ
abbrev GQ:=@Equiv.coe_fn_mk
abbrev GR:=@lintegral_congr
abbrev GS:=@lintegral_const
abbrev GT:=@MeasurableSpace
abbrev GU:=@Real.rpow_pos_of_pos
abbrev GV:=@Measure.map_map
abbrev GW:=@Nat.zero_lt_one
abbrev GX:=@Set.mem_univ_pi
abbrev GY:=@Nat.lt_succ_iff
abbrev GZ:=@Real.zero_rpow
abbrev J0:=@measurable_fst
abbrev J1:=@measurable_snd
abbrev J2:=@measurable_neg
abbrev J3:=@Measurable.ite
abbrev J4:=@Finset.mul_sum
abbrev J5:=@Finset.sum_mul
abbrev J6:=@Finset.mem_Icc
abbrev J7:=@Equiv.sum_comp
abbrev J8:=@lt_of_le_of_lt
abbrev J9:=@lt_of_lt_of_le
abbrev Ja:=@eq_or_lt_of_le
abbrev Jb:=@lintegral_mono
abbrev Jc:=@lintegral_prod
abbrev Jd:=@lintegral_zero
abbrev Je:=@measure_ne_top
abbrev Jf:=@mul_div_assoc'
abbrev Jg:=@sub_add_cancel
abbrev Jh:=@Nat.choose_pos
abbrev Ji:=@MeasurableSet
abbrev Jj:=@Real.rpow_mul
abbrev Jk:=@Real.rpow_add
abbrev Jl:=@Real.rpow_one
abbrev Jm:=@Real.rpow_neg
abbrev Jn:=@Real.mul_rpow
abbrev Jo:=@Real.sqrt_mul
abbrev Jp:=@Real.sqrt_div
abbrev Jq:=@Real.sqrt_pos
abbrev Jr:=@measurable_id
abbrev Js:=@abs_of_nonneg
abbrev Jt:=@abs_of_nonpos
abbrev Ju:=@mul_div_assoc
abbrev Jv:=@probReal_univ
abbrev Jw:=@Real.sq_sqrt
abbrev Jx:=@Real.sqrt_sq
abbrev Jy:=@Real.exp_pos
abbrev Jz:=@Real.exp_add
abbrev JA:=@Real.log_exp
abbrev JB:=@min_le_right
abbrev JC:=@le_max_right
abbrev JD:=@max_eq_right
abbrev JE:=@min_eq_right
abbrev JF:=@integral_add
abbrev JG:=@integral_sub
abbrev JH:=@nsmul_eq_mul
abbrev JI:=@measure_univ
abbrev JJ:=@Filter.atTop
abbrev JK:=@abs_sub_comm
abbrev JL:=@le_abs_self
abbrev JM:=@zero_le_one
abbrev JN:=@zero_le_two
abbrev JO:=@min_le_left
abbrev JP:=@le_max_left
abbrev JQ:=@max_eq_left
abbrev JR:=@min_eq_left
abbrev JS:=@smul_eq_mul
abbrev JT:=@Set.mem_Ioo
abbrev JU:=@Set.mem_Ioi
abbrev JV:=@le_antisymm
abbrev JW:=@div_le_iff₀
abbrev JX:=@Set.mem_Iic
abbrev JY:=@pow_le_one₀
abbrev JZ:=@Real.pi_pos
abbrev B0:=@Measurable
abbrev B1:=@mul_nonneg
abbrev B2:=@add_nonneg
abbrev B3:=@div_nonneg
abbrev B4:=@pow_nonneg
abbrev B5:=@abs_nonneg
abbrev B6:=@abs_of_pos
abbrev B7:=@abs_add_le
abbrev B8:=@neg_le_abs
abbrev B9:=@sub_nonneg
abbrev Ba:=@add_le_add
abbrev Bb:=@mul_le_mul
abbrev Bc:=@div_le_one
abbrev Bd:=@sq_nonneg
abbrev Be:=@mul_assoc
abbrev Bf:=@Direction
abbrev Bg:=@abs_zero
abbrev Bh:=@le_trans
abbrev Bi:=@le_of_lt
abbrev Bj:=@le_total
abbrev Bk:=@ne_of_gt
abbrev Bl:=@mul_comm
abbrev Bm:=@add_comm
abbrev Bn:=@sub_self
abbrev Bo:=@sub_zero
abbrev Bp:=@add_zero
abbrev Bq:=@zero_add
abbrev Br:=@zero_mul
abbrev Bs:=@mul_zero
abbrev Bt:=@and_comm
abbrev Bu:=@one_smul
abbrev Bv:=@Measure
abbrev Bw:=@mul_pos
abbrev Bx:=@div_pos
abbrev By:=@abs_sub
abbrev Bz:=@abs_mul
abbrev BA:=@abs_neg
abbrev BB:=@sub_pos
abbrev BC:=@mul_pow
abbrev BD:=@div_pow
abbrev BE:=@pow_mul
abbrev BF:=@mul_one
abbrev BG:=@one_mul
abbrev BH:=@abs_le
abbrev BI:=@le_rfl
abbrev BJ:=@not_le
abbrev BK:=@not_lt
abbrev BL:=@sq_abs
abbrev BM:=@le_min
abbrev BN:=@max_le
abbrev BO:=@if_pos
abbrev BP:=@if_neg
abbrev BQ:=@bot_le
abbrev Z:=ℝ≥0∞
abbrev W:=ℝ
end
end H
namespace P_L
open OMA.S_arxiv_2610_12740 MeasureTheory Finset
open Real hiding pi
open MeasureTheory.Measure (dirac)
open ENNReal (ofReal ofReal_mul ofReal_add ofReal_sum_of_nonneg ofReal_toReal ofReal_rpow_of_nonneg ofReal_le_ofReal measurable_ofReal ofReal_pos ofReal_sub ofReal_one ofReal_zero ofReal_ne_top toReal_ofReal toReal_pos one_ne_top add_le_add_iff_left)
open scoped ENNReal BigOperators Classical
open H
noncomputable section
abbrev cI:=Complex.I
abbrev mL:=@mul_le_mul_of_nonneg_left
abbrev mR:=@mul_le_mul_of_nonneg_right
abbrev mN:=@mul_nonneg
abbrev aN:=@abs_nonneg
abbrev aO:=@abs_of_nonneg
abbrev sN:=@sum_nonneg
abbrev ZR:=@prod_nonneg
abbrev sC:=@sum_congr
abbrev sL:=@sum_le_sum
abbrev lT:=@lt_of_lt_of_le
abbrev pO:=@pow_nonneg
abbrev dN:=@div_nonneg
abbrev sQ:=@sq_nonneg
abbrev aS:=@le_abs_self
abbrev mF:=@measurable_fst
abbrev mS:=@measurable_snd
abbrev mC:=@measurable_const
abbrev oS:=@ofReal_sum_of_nonneg
abbrev oP:=@ofReal_rpow_of_nonneg
abbrev oL:=@ofReal_le_ofReal
abbrev oM:=@measurable_ofReal
abbrev Y6:=@ofReal_mul
abbrev Ym:=@ofReal_add
abbrev sD:=@sum_sub_distrib
abbrev Yn:=@Fintype.prod_sum
abbrev Yd:=@mul_prod_erase
abbrev Ye:=@Measure.map_map
abbrev rN:=@rpow_nonneg
abbrev rP:=@rpow_pos_of_pos
abbrev mU:=@mem_univ
abbrev mP:=@mul_pos
abbrev dP:=@div_pos
abbrev pC:=@prod_congr
abbrev Yt:=@prod_eq_one
abbrev Ze (L:ℕ):=Option (Fin L×Bool)
def e1 (d:ℕ) (b:0<d):Point d:=EuclideanSpace.single ⟨0,b⟩ 1
lemma Zp (d:ℕ) (b:0<d):‖e1 d b‖=1:=by simp[e1]
lemma Zi (d:ℕ) (b:0<d) (θ:Bf d) (x:W):project θ (x • e1 d b)=x*project θ (e1 d b):=real_inner_smul_right _ _ _
lemma ZF (d:ℕ) (b:0<d):0<(volume:Bv (Point d)).toSphere Set.univ:=by rw[Measure.toSphere_apply_univ,show Module.finrank W (Point d)=d by simp[Point]];exact ENNReal.mul_pos (Nat.cast_pos.mpr b).ne' (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
lemma Zj (d:ℕ):(volume:Bv (Point d)).toSphere Set.univ≠⊤:=by rw[Measure.toSphere_apply_univ];exact TQ (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
lemma Yf (d:ℕ) (b:0<d):Tj (directionLaw d):=⟨by unfold directionLaw;simp only[Measure.smul_apply,JS];exact ENNReal.inv_mul_cancel (ZF d b).ne' (Zj d)⟩
def Yo (d:ℕ) (b:0<d) (p:W):Z:=∫⁻ θ,(ofReal |project θ (e1 d b)|)^p ∂directionLaw d
lemma ZS (d:ℕ) (b:0<d) (p:W) (e:0<p):Yo d b p<=1:=by
 have:=Yf d b;have c:∀ θ:Bf d,ofReal |project θ (e1 d b)| ^ p<=1:=fun θ=>by
  have h:|project θ (e1 d b)| <= 1:=(abs_real_inner_le_norm (θ:Point d) (e1 d b)).trans (by rw[UN.mp θ.2,Zp,BF]);have i:ofReal |project θ (e1 d b)| <= 1:=(by rw[<- ofReal_one];exact oL h);exact (Tr i e.le).trans_eq (ENNReal.one_rpow p)
 exact (Jb c).trans_eq (by simp)
lemma Yg (d:ℕ) (b:0<d) (p:W) (u:0<p):0<Yo d b p:=by
 let U:Set (Bf d):={θ | (1/2:W) < |project θ (e1 d b)|};have e:IsOpen U:=isOpen_lt continuous_const (continuous_abs.comp (continuous_subtype_val.inner continuous_const));have h:(⟨e1 d b,by simp[Zp]⟩:Bf d)∈U:=by change (1/2:W) < |inner W (e1 d b) (e1 d b)|;rw[real_inner_self_eq_norm_sq,Zp];norm_num
 let V:Set (Set.Ioi (0:W)):={r | (1/2:W)<(r:W)/\(r:W)<1};have o:IsOpen V:=(isOpen_lt continuous_const continuous_subtype_val).inter (isOpen_lt continuous_subtype_val continuous_const);let S:=(homeomorphUnitSphereProd (Point d)) ⁻¹' (U×ˢ V);have q:IsOpen S:=(e.prod o).preimage (homeomorphUnitSphereProd (Point d)).continuous;have i:0<(volume:Bv (Point d)) (Subtype.val '' S):=(isOpen_compl_singleton.isOpenMap_subtype_val S q).measure_pos volume ⟨_,⟨(homeomorphUnitSphereProd (Point d)).symm (⟨e1 d b,by simp[Zp]⟩,⟨3/4,by norm_num⟩),
  by change _∈U×ˢ V;rw[Homeomorph.apply_symm_apply];exact⟨h,by show (1/2:W)<3/4/\(3/4:W)<1;norm_num⟩,rfl⟩⟩
 have c:(volume:Bv (Point d)) (Subtype.val '' S)=(volume:Bv (Point d)).toSphere U*Measure.volumeIoiPow (Module.finrank W (Point d)-1) V:=by rw[<- Measure.comap_apply Subtype.val Subtype.val_injective (fun s w=>isOpen_compl_singleton.measurableSet.subtype_image w) volume q.measurableSet,(Measure.measurePreserving_homeomorphUnitSphereProd (volume:Bv (Point d))).measure_preimage (e.prod o).measurableSet.nullMeasurableSet,Ge]
 have j:0<(volume:Bv (Point d)).toSphere U:=by by_contra h0;rw[JV (BK.mp h0) zero_le,Br] at c;exact i.ne' c
 have k:0<directionLaw d U:=by unfold directionLaw;simp only[Measure.smul_apply,JS];exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (Zj d)) j.ne'
 have v:0<(ofReal (1/2:W))^p:=ENNReal.rpow_pos (ofReal_pos.mpr (by norm_num)) T9
 calc 0<(ofReal (1/2:W))^p*directionLaw d U:=ENNReal.mul_pos v.ne' k.ne'
  _=∫⁻ _ in U,(ofReal (1/2:W))^p ∂directionLaw d:=(TK _ _).symm
  _<=∫⁻ θ in U,(ofReal |project θ (e1 d b)|)^p ∂directionLaw d:=setLIntegral_mono' e.measurableSet fun θ l=>Tr (oL l.le) u.le
  _ <=Yo d b p:=setLIntegral_le_lintegral U _
lemma Yh (p:W) (μ b:Bv W):transportPower p μ b=transportPower p b μ:=by
 have e:B0 (fun z:W×W=>(ofReal |z.1-z.2|)^p):=(oM.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const p;have h:∀ μ b:Bv W,transportPower p μ b<=transportPower p b μ:=fun μ b=>le_iInf fun d=>by
  let c:Bv (W×W):=d.1.map Prod.swap;have i:c.fst=μ:=(by rw[Measure.fst,Ye mF GM];exact d.2.2);have j:c.snd=b:=by rw[Measure.snd,Ye mS GM];exact d.2.1
  refine iInf_le_of_le ⟨c,i,j⟩ ?_
  rw[lintegral_map e GM];exact le_of_eq (GR fun z=>by simp[Prod.swap,JK])
 exact JV (h μ b) (h b μ)
lemma Yi (d n m:ℕ) (p b:W):minimaxRisk d n m p b=minimaxRisk d m n p b:=by
 have h:∀ n m,minimaxRisk d n m p b<=minimaxRisk d m n p b:=fun n m=>le_iInf fun T=>by
  let e:{T:Sample d n m->W // B0 T}:=⟨fun z=>T.1 (z.2,z.1),T.2.comp GM⟩;refine iInf_le_of_le e (iSup_le fun μ=>iSup_le fun c=>le_iSup_of_le c (le_iSup_of_le μ ?_))
  have i:B0 (fun z:Sample d m n=>ofReal |T.1 z-(slicedPower p c.1 μ.1).toReal|):=oM.comp (UE.comp (T.2.sub mC));rw[show sampleLaw m n c.1 μ.1=(sampleLaw n m μ.1 c.1).map Prod.swap from Measure.prod_swap.symm,lintegral_map i GM];exact le_of_eq (GR fun z=>by simp[e,Prod.swap,slicedPower,Yh])
 exact JV (h n m) (h m n)
lemma ZT (p:W) (j:0<p) (P Q:Bv W) [Tj P] [Tj Q] (c:W) :transportPower p (P.map (c*·)) (Q.map (c*·))=(ofReal |c|)^p*transportPower p P Q:=by
 have e:∀ a:W,B0 (fun x:W=>a*x):=fun a=>mC.mul Jr;have b:B0 (fun z:W×W=>(ofReal |z.1-z.2|)^p):=(oM.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const p
 by_cases k:c=0
 . subst k
   have q:∀ R:Bv W,Tj R->R.map ((0:W)*·)=dirac 0:=fun R _=>by
    rw[show ((0:W)*·)=fun _=>(0:W) by ext;simp,Measure.map_const,JI,Bu]
   rw[q P inferInstance,q Q inferInstance,Bg,ofReal_zero,UO j,Br]
   exact JV (iInf_le_of_le ⟨dirac (0,0),
    by rw[Measure.fst,TW mF],by rw[Measure.snd,TW mS]⟩
    (by rw[lintegral_dirac' _ b];simp[UO j])) zero_le
 . have d:∀ (a:W),a≠0->∀ (A B:Bv W),transportPower p (A.map (a*·)) (B.map (a*·))<=(ofReal |a|)^p*transportPower p A B:=by
    intro a v A B;unfold transportPower;rw[ENNReal.mul_iInf_of_ne (ENNReal.rpow_pos (ofReal_pos.mpr (abs_pos.mpr v)) T9).ne' (ENNReal.rpow_ne_top_of_nonneg j.le T9)];refine le_iInf fun o=>?_
    let h:=o.1.map (Prod.map (a*·) (a*·));have r:h.fst=A.map (a*·):=(by rw[Measure.fst,Ye mF ((e a).prodMap (e a))];change o.1.map ((a*·)∘Prod.fst)=_;rw[<- Ye (e a) mF,<- Measure.fst,o.2.1])
    have u:h.snd=B.map (a*·):=by rw[Measure.snd,Ye mS ((e a).prodMap (e a))];change o.1.map ((a*·)∘Prod.snd)=_;rw[<- Ye (e a) mS,<- Measure.snd,o.2.2]
    refine iInf_le_of_le ⟨h,r,u⟩ ?_
    rw[lintegral_map b ((e a).prodMap (e a)),<- lintegral_const_mul _ b];exact le_of_eq (GR fun z=>by simp only[Prod.map];rw[<- mul_sub,Bz,Y6 (aN a),UD _ _ j.le])
   refine JV (d c k P Q) ?_
   have i:=d c⁻¹ (inv_ne_zero k) (P.map (c*·)) (Q.map (c*·));have l:∀ R:Bv W,(R.map (c*·)).map (c⁻¹*·)=R:=fun R=>by
    rw[Ye (e c⁻¹) (e c),show (c⁻¹*·)∘(c*·)=id by ext x;simp[k],Measure.map_id]
   rw[l P,l Q] at i
   calc (ofReal |c|)^p*transportPower p P Q
     <= (ofReal |c|)^p*((ofReal |c⁻¹|)^p*transportPower p (P.map (c*·)) (Q.map (c*·))):=by gcongr
    _ =transportPower p (P.map (c*·)) (Q.map (c*·)):=by rw[<- Be,<- UD _ _ j.le,<- Y6 (aN c),abs_inv,mul_inv_cancel₀ (abs_ne_zero.mpr k),ofReal_one,ENNReal.one_rpow,BG]
def Y7 (d:ℕ) (b:0<d) (x:W):Point d:=x • e1 d b
lemma Zc (d:ℕ) (b:0<d):B0 (Y7 d b):=Jr.smul_const _
def Yj (d:ℕ) (b:0<d) (P:TB W):TB (Point d):=⟨(P:Bv W).map (Y7 d b),Ui (Zc d b).aemeasurable⟩
lemma ZL (d:ℕ) (b:0<d) (p:W):B0 (fun θ:Bf d=>(ofReal |project θ (e1 d b)|)^p):=(oM.comp (continuous_abs.comp (continuous_subtype_val.inner continuous_const)).measurable).pow_const p
lemma Yp (d:ℕ) (b:0<d) (p:W) (hp:0<p) (P:TB W) :criticalMoment p (Yj d b P)=Yo d b p*(∫⁻ x,(ofReal |x|)^(2*p) ∂(P:Bv W))^(1/2:W):=by
 unfold criticalMoment Yo;rw[<- lintegral_mul_const _ (ZL d b p)];refine GR fun θ=>?_
 have c:B0 (fun y:Point d=>(ofReal |project θ y|)^(2*p)):=(oM.comp (continuous_abs.comp (continuous_const.inner continuous_id)).measurable).pow_const (2*p);have e:B0 (fun x:W=>(ofReal |x|)^(2*p)):=(oM.comp UE).pow_const (2*p);change (∫⁻ y,(ofReal |project θ y|)^(2*p) ∂((P:Bv W).map (Y7 d b)))^(1/2:W)=_;rw[lintegral_map c (Zc d b)];have h:(fun x:W=>(ofReal |project θ (Y7 d b x)|)^(2*p))=fun x=>(ofReal |project θ (e1 d b)|)^(2*p)*(ofReal |x|)^(2*p):=by ext x;unfold Y7;rw[Zi,Bz,Bl |x|,Y6 (aN _),UD _ _ (by linarith)]
 rw[h,lintegral_const_mul _ e,UD _ _ (by norm_num),<- ENNReal.rpow_mul,show 2*p*(1/2:W)=p by ring]
lemma Yq (d:ℕ) (b:0<d) (p:W) (e:0<p) (P Q:TB W) :slicedPower p (Yj d b P) (Yj d b Q)=Yo d b p*transportPower p (P:Bv W) (Q:Bv W):=by
 unfold slicedPower Yo;rw[<- lintegral_mul_const _ (ZL d b p)];refine GR fun θ=>?_
 have c:B0 (project θ):=(continuous_const.inner continuous_id).measurable;change transportPower p (((P:Bv W).map (Y7 d b)).map (project θ)) (((Q:Bv W).map (Y7 d b)).map (project θ))=_;rw[Ye c (Zc d b),Ye c (Zc d b),show project θ ∘ Y7 d b=(project θ (e1 d b)*·) by ext x;simp[Y7,Zi,Bl]];exact ZT p e _ _ _
lemma Zl {α b c:Type*} [GT α] [GT b] (s:Finset c) (μ:c->Bv α) {g:α->b} (d:B0 g) :(∑ i∈s,μ i).map g=∑ i∈s,(μ i).map g:=by
 classical induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[sum_insert ha,Measure.map_add _ _ d,ih,sum_insert ha]
def dM {α b:Type*} [GT α] [Fintype b] (w:b->W) (c:b->α):Bv α:=∑ i:b,ofReal (w i) • dirac (c i)
lemma ZG {α b:Type*} [GT α] [Fintype b] (w:b->W) (c:b->α) (d:∀ i,0<=w i) (e:∑ i,w i=1):Tj (dM w c):=⟨by unfold dM;simp only[Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,JS,JI,BF];rw[<- oS (fun i _=>d i),e,ofReal_one]⟩
lemma ZH {α c:Type*} [GT α] [Fintype c] (w:c->W) (b:c->α) {f:α->Z} (d:B0 f) :∫⁻ x,f x ∂dM w b=∑ i:c,ofReal (w i)*f (b i):=by unfold dM;rw[lintegral_finsetSum_measure];exact sC rfl fun i _=>by rw[lintegral_smul_measure,lintegral_dirac' _ d,JS]
lemma Yr {α d c:Type*} [GT α] [GT d] [Fintype c] (w:c->W) (b:c->α) {g:α->d} (e:B0 g) :(dM w b).map g=dM w (g∘b):=by unfold dM;rw[Zl _ _ e];exact sC rfl fun i _=>by rw[Measure.map_smul,TW e];rfl
lemma ZU {α c:Type*} [GT α] [Fintype c] (n:ℕ) (w:c->W) (b:c->α) (l:∀ i,0<=w i) (d:∑ i,w i=1) {g:(Fin n->α)->Z} (o:B0 g) :∫⁻ x,g x ∂Measure.pi (fun _:Fin n=>dM w b)=∑ f:Fin n->c,ofReal (∏ j:Fin n,w (f j))*g (fun j=>b (f j)):=by
 have:∀ _:Fin n,Tj (dM w b):=fun _=>ZG w b l d;have k:Measure.pi (fun _:Fin n=>dM w b)=∑ f:Fin n->c,ofReal (∏ j:Fin n,w (f j)) • dirac (fun j=>b (f j)):=Measure.pi_eq (μ:=fun _:Fin n=>dM w b) fun s d=>by
  simp only[Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,JS];have e:∀ f:Fin n->c,dirac (fun j=>b (f j)) (Set.univ.pi s)=∏ j:Fin n,dirac (b (f j)) (s j):=fun f=>by
   rw[Tu _ (Th d)]
   by_cases h:(fun j=>b (f j))∈Set.univ.pi s
   . rw[Tq h,Pi.one_apply];exact (Yt fun j _=>by rw[Tu _ (d j),Tq (h j (Set.mem_univ j)),Pi.one_apply]).symm
   . rw[UU h]
     simp only[GX,not_forall] at h;rcases h with ⟨j0,hj0⟩
     exact (prod_eq_zero (mU j0) (by rw[Tu _ (d j0),UU hj0])).symm
  calc ∑ f:Fin n->c,ofReal (∏ j,w (f j))*dirac (fun j=>b (f j)) (Set.univ.pi s)
    = ∑ f:Fin n->c,∏ j,(ofReal (w (f j))*dirac (b (f j)) (s j)):=sC rfl fun f _=>by rw[e f,ENNReal.ofReal_prod_of_nonneg (fun j _=>l (f j)),UV]
   _=∏ j:Fin n,∑ i:c,ofReal (w i)*dirac (b i) (s j):=by rw[Yn]
   _=∏ j:Fin n,dM w b (s j):=pC rfl fun j _=>by unfold dM;simp[Measure.coe_finsetSum,Finset.sum_apply,JS]
 rw[k,lintegral_finsetSum_measure];exact sC rfl fun f _=>by rw[lintegral_smul_measure,lintegral_dirac' _ o,JS]
lemma Y1 {d n m:ℕ} {p b:W} {A:Type*} [Fintype A] (c:{μ:TB (Point d) // criticalMoment p μ<=ofReal b}) (e:A->{μ:TB (Point d) // criticalMoment p μ<=ofReal b}) (i:A->W) (k:∀ α,0<=i α) (l:∑ α:A,i α=1) (h:Z) (o:∀ S:(Fin n->Point d)->W,B0 S->h<=∑ α:A,ofReal (i α)*∫⁻ x,ofReal |S x-(slicedPower p (e α).1 c.1).toReal| ∂Measure.pi (fun _:Fin n=>((e α).1:Bv (Point d)))) :h<=minimaxRisk d n m p b:=le_iInf fun T=>by
 set R:=⨆ μ:{μ:TB (Point d) // criticalMoment p μ<=ofReal b},⨆ ν:{μ:TB (Point d) // criticalMoment p μ<=ofReal b},∫⁻ z,ofReal |T.1 z-(slicedPower p μ.1 ν.1).toReal| ∂sampleLaw n m μ.1 ν.1
 have j:∀ α,B0 (fun z:Sample d n m=>ofReal |T.1 z-(slicedPower p (e α).1 c.1).toReal|):=fun _=>oM.comp (UE.comp (T.2.sub mC))
 have q:∀ α,B0 (fun y:Fin m->Point d=>ofReal (i α)*∫⁻ x,ofReal |T.1 (x,y)-(slicedPower p (e α).1 c.1).toReal| ∂Measure.pi (fun _:Fin n=>((e α).1:Bv (Point d)))):=fun α=>mC.mul (j α).lintegral_prod_left'
 calc h=∫⁻ _,h ∂Measure.pi (fun _:Fin m=>(c.1:Bv (Point d))):=by simp
  _<=∫⁻ y,(∑ α:A,ofReal (i α)*∫⁻ x,ofReal |T.1 (x,y)-(slicedPower p (e α).1 c.1).toReal| ∂Measure.pi (fun _:Fin n=>((e α).1:Bv (Point d)))) ∂Measure.pi (fun _:Fin m=>(c.1:Bv (Point d))):=Jb fun y=>o (fun x=>T.1 (x,y)) (T.2.comp (Jr.prodMk mC))
  _=∑ α:A,ofReal (i α)*∫⁻ z,ofReal |T.1 z-(slicedPower p (e α).1 c.1).toReal| ∂sampleLaw n m (e α).1 c.1:=by rw[lintegral_finsetSum _ fun α _=>q α];exact sC rfl fun α _=>by rw[lintegral_const_mul _ (j α).lintegral_prod_left',<- lintegral_prod_symm _ (j α).aemeasurable];rfl
  _<=∑ α:A,ofReal (i α)*R:=sL fun α _=>by gcongr;exact le_iSup_of_le (e α) (le_iSup_of_le c BI)
  _ =R:=by rw[<- J5,<- oS (fun α _=>k α),l,ofReal_one,BG]
def bB (p B:W) (L:ℕ) (k:Fin L):W:=(B^2/(L:W))^(1/(2*p))*(4:W)^(k:ℕ)
def bA (p B:W) (L:ℕ) (k:Fin L):W:=(3/4:W)*bB p B L k
def ZK (p:W) (L:ℕ) (k:Fin L):W:=(1/4:W)*(((16:W)^p)⁻¹)^(k:ℕ)
def Z6 (p B:W) (L:ℕ):Ze L->W
 | none=>0 | some (k,false)=>bA p B L k | some (k,true)=>bB p B L k
def bW {L:ℕ} (ω γ θ:Fin L->W):Ze L->W
 | none=>1-∑ k:Fin L,ω k | some (k,false)=>ω k/2+γ k*θ k | some (k,true)=>ω k/2-γ k*θ k
lemma Z2 {p B:W} (b:0<B) {L:ℕ} (c:1<=L) (k:Fin L):0<bB p B L k:=by
 have:(0:W)<L:=by exact_mod_cast (lT GW c)
 exact mP (rP (dP (sq_pos_of_pos b) this) _) (by positivity)
lemma ZV {p B:W} (d:0<B) {L:ℕ} (e:1<=L) {j k:Fin L} (b:j<k):bB p B L j<=bB p B L k/4:=by
 have c:(0:W)<L:=by exact_mod_cast (lT GW e)
 have h0:0<(B^2/(L:W))^(1/(2*p)):=rP (dP (sq_pos_of_pos d) c) _;have h4:(4:W)^j.val*4<=(4:W)^k.val:=by rw[<- pow_succ];exact pow_le_pow_right₀ (by norm_num) b
 unfold bB;nlinarith
lemma Yk {p B:W} (c:0<B) {L:ℕ} (d:1<=L):Function.Injective (Z6 p B L):=by
 intro i j b;rcases i with _ | ⟨k1,b1⟩ <;> rcases j with _ | ⟨k2,b2⟩
 . rfl
 . cases b2 <;> simp[Z6,bA] at b <;> linarith[Z2 (p:=p) c d k2]
 . cases b1 <;> simp[Z6,bA] at b <;> linarith[Z2 (p:=p) c d k1]
 . by_cases e:k1=k2
   . subst e;cases b1 <;> cases b2 <;> simp[Z6,bA] at b ⊢ <;> linarith[Z2 (p:=p) c d k1]
   . rcases lt_or_gt_of_ne e with h | h
     . cases b1 <;> cases b2 <;> simp[Z6,bA] at b <;> linarith[ZV (p:=p) c d h,Z2 (p:=p) c d k2]
     . cases b1 <;> cases b2 <;> simp[Z6,bA] at b <;> linarith[ZV (p:=p) c d h,Z2 (p:=p) c d k1]
lemma Yl (p:W) (L:ℕ) (k:Fin L):0<ZK p L k:=by have:=rP (by norm_num:(0:W)<16) p;unfold ZK;positivity
lemma ZX {p:W} (e:1<=p) (L:ℕ):∑ k:Fin L,ZK p L k<=1/2:=by
 have c:(16:W)<=(16:W)^p:=by simpa using rpow_le_rpow_of_exponent_le (by norm_num:(1:W)<=16) e
 set r:=((16:W)^p)⁻¹;have d:0<=r:=inv_nonneg.mpr (by linarith);have hr16:r<=1/16:=by rw[one_div];exact inv_anti₀ (by norm_num) c
 unfold ZK;rw[<- J4,Fin.sum_univ_eq_sum_range (fun k=>r^k),geom_sum_eq (by linarith)];have b:(r^L-1)/(r-1)=(1-r^L)/(1-r):=by field_simp[show r-1≠0 by linarith,show 1-r≠0 by linarith];ring
 rw[b];have h1:(1-r^L)/(1-r)<=2:=(JW (by linarith)).mpr (by linarith[pO d L]);linarith
lemma Zr {p B:W} (hp:1<=p) (h:0<B) {L:ℕ} (i:1<=L) (k:Fin L) :ZK p L k*(bB p B L k)^(2*p)=B^2/(4*(L:W)):=by
 have d:(0:W)<L:=by exact_mod_cast (lT GW i)
 have b:0<B^2/(L:W):=dP (sq_pos_of_pos h) d;unfold ZK bB;rw[mul_rpow (rN b.le _) (by positivity),<- rpow_mul b.le,one_div_mul_cancel (by linarith),rpow_one];have e:((4:W)^(k:ℕ))^(2*p)=((16:W)^p)^(k:ℕ):=by
  rw[<- rpow_natCast (4:W),<- rpow_mul (by norm_num),show (16:W)^p=(4:W)^(2*p) by rw[show (16:W)=(4:W)^(2:W) by norm_num,<- rpow_mul (by norm_num)],
   <- rpow_natCast ((4:W)^(2*p)),<- rpow_mul (by norm_num)];ring_nf
 have c:(((16:W)^p)⁻¹)^(k:ℕ)*((16:W)^p)^(k:ℕ)=1:=by rw[<- BC,GD (rP (by norm_num) p).ne',one_pow]
 rw[e];calc (1/4:W)*_*(B^2/L*_)=(1/4:W)*(B^2/L)*((((16:W)^p)⁻¹)^(k:ℕ)*((16:W)^p)^(k:ℕ)):=by ring
  _ =B^2/(4*L):=by rw[c];ring
lemma Zs {L:ℕ} {d e θ:Fin L->W} (hs:∑ k,d k<=1) (c:∀ k,0 ≤ e k) (h:∀ k,2*e k<=d k) (j:∀ k,|θ k| <= 1) (i:Ze L) :0<=bW d e θ i:=by
 rcases i with _ | ⟨k,b⟩
 . simp only[bW];linarith
 . have ⟨hlo,hhi⟩:=BH.mp (j k);have h1:=mL hhi (c k);have h2:=mL hlo (c k)
   cases b <;> simp only[bW] <;> linarith[h k]
lemma Zq {L:ℕ} {M:Type*} [AddCommMonoid M] (f:Ze L->M) :∑ i:Ze L,f i=f none+∑ k:Fin L,(f (some (k,false))+f (some (k,true))):=by rw[Fintype.sum_option,T8];congr 1;exact sC rfl fun k _=>by rw[Gt,Bm]
lemma Zm {L:ℕ} (b c θ:Fin L->W):∑ i:Ze L,bW b c θ i=1:=by rw[Zq];simp only[bW];rw[sC rfl fun k _=>show (b k/2+c k*θ k)+(b k/2-c k*θ k)=b k by ring];ring
lemma Y8 {p B:W} (r:1<=p) (u:0<B) {L:ℕ} (h:1<=L) (b θ:Fin L->W) (e:∀ k,0 ≤ b k) (j:∀ k,2*b k<=ZK p L k) (l:∀ k,|θ k| <= 1) :∫⁻ x,(ofReal |x|)^(2*p) ∂dM (bW (ZK p L) b θ) (Z6 p B L)<=ofReal (B^2):=by
 have c:0<2*p:=by linarith
 have o:=Zs ((ZX r L).trans (by norm_num)) e j l;have w:B0 (fun x:W=>(ofReal |x|)^(2*p)):=(oM.comp UE).pow_const (2*p);rw[ZH _ _ w];simp_rw[fun i=>show ofReal (bW (ZK p L) b θ i)*ofReal |Z6 p B L i| ^ (2*p)=ofReal (bW (ZK p L) b θ i * |Z6 p B L i| ^ (2*p)) by rw[Y6 (o i),oP (aN _) c.le]];rw[<- oS (fun i _=>mN (o i) (rN (aN _) _))];apply oL;rw[Zq];simp only[Z6,Bg,zero_rpow c.ne',Bs,Bq]
 have hL0:(0:W)<L:=by exact_mod_cast (lT GW h)
 have d:∀ k:Fin L,bW (ZK p L) b θ (some (k,false)) * |bA p B L k| ^ (2*p)+bW (ZK p L) b θ (some (k,true)) * |bB p B L k| ^ (2*p)<=ZK p L k*(bB p B L k)^(2*p):=fun k=>by
  have y:=Z2 (p:=p) u h k;have v:0<bA p B L k:=(by unfold bA;linarith);have q:=TZ v.le (show bA p B L k<=bB p B L k by unfold bA;linarith) c.le;rw[B6 v,B6 y];have z:=mL q (o (some (k,false)));simp only[bW] at z ⊢;linarith
 calc ∑ k:Fin L,(bW (ZK p L) b θ (some (k,false)) * |bA p B L k| ^ (2*p)+bW (ZK p L) b θ (some (k,true)) * |bB p B L k| ^ (2*p))
   <= ∑ k:Fin L,ZK p L k*(bB p B L k)^(2*p):=sL fun k _=>d k
  _=∑ _:Fin L,(B^2/(4*(L:W))):=sC rfl fun k _=>Zr r u h k
  _ =B^2/4:=by simp;field_simp
  _ <=B^2:=by nlinarith[sQ B]
lemma Y9 {p B:W} (hp:1<=p) (hB:0<B) {L:ℕ} (hL:1<=L) (e d θ:Fin L->W) (hs:∑ k,e k<=1) (c:∀ k,0 ≤ d k) (hm:∀ k,2*d k<=e k) (jf:∀ k,|θ k| <= 1) :transportPower p (dM (bW e d θ) (Z6 p B L)) (dM (bW e d 0) (Z6 p B L))=ofReal (∑ k:Fin L,|θ k| * d k*(bB p B L k/4)^p):=by
 have q:0<p:=by linarith
 have h7:B0 (fun z:W×W=>(ofReal |z.1-z.2|)^p):=(oM.comp (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const p;have h3:=Zs hs c hm jf;have j1:=Zs hs c hm (θ:=0) (fun _=>by simp);apply JV
 . let a:=bA p B L;let b:=bB p B L
   let bc:Fin L->Bv (W×W):=fun k=>if 0<=θ k then ofReal (e k/2) • dirac (a k,a k)+ofReal (d k*θ k) • dirac (a k,b k)+ofReal (e k/2-d k*θ k) • dirac (b k,b k)
    else ofReal (e k/2+d k*θ k) • dirac (a k,a k)+ofReal (d k*-θ k) • dirac (b k,a k)+ofReal (e k/2) • dirac (b k,b k)
   let h4:=ofReal (1-∑ k,e k) • dirac ((0:W),(0:W))+∑ k,bc k;have hq:∀ θ',dM (bW e d θ') (Z6 p B L)=ofReal (1-∑ k,e k) • dirac 0+∑ k,(ofReal (e k/2+d k*θ' k) • dirac (a k)+ofReal (e k/2-d k*θ' k) • dirac (b k)):=fun θ'=>by unfold dM;rw[Zq];rfl
   have hn:∀ {f:W×W->W} (_:B0 f) (u v w:W) (x y z:W×W),(ofReal u • dirac x+ofReal v • dirac y+ofReal w • dirac z).map f=ofReal u • dirac (f x)+ofReal v • dirac (f y)+ofReal w • dirac (f z):=fun hf u v w x y z=>by simp only[Measure.map_add _ _ hf,Measure.map_smul,TW hf]
   have j3:h4.fst=dM (bW e d θ) (Z6 p B L):=by
    rw[hq θ,Measure.fst,Measure.map_add _ _ mF,Measure.map_smul,TW mF,Zl _ _ mF]
    congr 1;refine sC rfl fun k _=>?_;dsimp only[bc];split_ifs with ht
    . rw[hn mF,<- add_smul,<- Ym (by linarith[c k,hm k]) (mN (c k) ht)]
    . rw[hn mF,add_assoc,<- add_smul,<- Ym (mN (c k) (by linarith)) (by linarith[c k,hm k])];congr 2;ring_nf
   have h5:h4.snd=dM (bW e d 0) (Z6 p B L):=by
    rw[hq 0,Measure.snd,Measure.map_add _ _ mS,Measure.map_smul,TW mS,Zl _ _ mS]
    congr 1;refine sC rfl fun k _=>?_;dsimp only[bc];simp only[Pi.zero_apply,Bs,Bp,Bo];split_ifs with ht
    . rw[hn mS,add_assoc,<- add_smul,<- Ym (mN (c k) ht) (by simpa[bW] using h3 (some (k,true)))];congr 2;ring_nf
    . rw[hn mS,<- add_smul,<- Ym (by simpa[bW] using h3 (some (k,false))) (mN (c k) (by linarith))];congr 2;ring_nf
   refine iInf_le_of_le ⟨h4,j3,h5⟩ ?_
   have h8:∀ x:W,∫⁻ z,(ofReal |z.1-z.2|)^p ∂dirac (x,x)=0:=fun x=>by
    rw[lintegral_dirac' _ h7];simp[UO q]
   rw[lintegral_add_measure,lintegral_smul_measure,h8 0,smul_zero,Bq,lintegral_finsetSum_measure];have jg:∀ k,∫⁻ z,(ofReal |z.1-z.2|)^p ∂bc k=ofReal (|θ k| * d k*(b k/4)^p):=fun k=>by
    have he:0<=b k/4:=(dP (Z2 hB hL k) (by norm_num)).le;have j4:|b k-a k| = b k/4:=by rw[show b k-a k=b k/4 by unfold a bA;ring,aO he]
    dsimp only[bc];split_ifs with ht
    . simp only[lintegral_add_measure,lintegral_smul_measure,h8,lintegral_dirac' _ h7,JS,Bs,Bq,Bp,JK (a k),j4];rw[aO ht,Bl (θ k),Y6 (mN (c k) ht),oP he q.le]
    . simp only[lintegral_add_measure,lintegral_smul_measure,h8,lintegral_dirac' _ h7,JS,Bs,Bq,Bp,j4];rw[abs_of_neg (lt_of_not_ge ht),Bl (-θ k),Y6 (mN (c k) (by linarith)),oP he q.le]
   simp_rw[jg];rw[<- oS fun k _=>mN (mN (aN _) (c k)) (rN (dP (Z2 hB hL k) (by norm_num)).le _)]
 . let l:Ze L->W
    | none=>0
    | some (k,false)=>(if 0<=θ k then 1 else -1)*((bB p B L k/4)^p/2)
    | some (k,true)=>(if 0<=θ k then -1 else 1)*((bB p B L k/4)^p/2)
   have ho:∀ k b,|l (some (k,b))| = (bB p B L k/4)^p/2:=fun k b=>by
    have h0:0<=(bB p B L k/4)^p/2:=dN (rN (dP (Z2 hB hL k) (by norm_num)).le _) (by norm_num)
    cases b <;> dsimp only[l] <;> split_ifs <;> simp[aO h0]
   have j5:∀ k b,|l none-l (some (k,b))| <= |Z6 p B L none-Z6 p B L (some (k,b))| ^ p:=fun k b=>by
    have hb:=Z2 (p:=p) hB hL k;simp only[l,zero_sub,BA,ho];have hd:bB p B L k/4 <= |Z6 p B L none-Z6 p B L (some (k,b))|:=by
     cases b <;> simp only[Z6,bA,zero_sub,BA] <;> [rw[B6 (by linarith)];rw[B6 hb]] <;> linarith
    calc (bB p B L k/4)^p/2<=(bB p B L k/4)^p:=by linarith[rN (dP hb (by norm_num:(0:W)<4)).le p]
     _ <=_:=TZ (dP hb (by norm_num:(0:W)<4)).le hd q.le
   have j7:∀ {k1 k2:Fin L} (_:k1<k2) (b1 b2:Bool),|l (some (k1,b1))-l (some (k2,b2))| <= |Z6 p B L (some (k1,b1))-Z6 p B L (some (k2,b2))| ^ p:=fun {k1 k2} hk b1 b2=>by
    have hle:=ZV (p:=p) hB hL hk;have hb1:=Z2 (p:=p) hB hL k1;have jh:=Z2 (p:=p) hB hL k2;have hd:bB p B L k2/4 <= |Z6 p B L (some (k1,b1))-Z6 p B L (some (k2,b2))|:=by
     rw[JK];refine Bh ?_ (aS _)
     cases b1 <;> cases b2 <;> simp only[Z6,bA] <;> linarith
    calc |l (some (k1,b1))-l (some (k2,b2))| <= (bB p B L k1/4)^p/2+(bB p B L k2/4)^p/2:=by rw[<- ho k1 b1,<- ho k2 b2];exact By _ _
     _ <=(bB p B L k2/4)^p:=by have:(bB p B L k1/4)^p<=(bB p B L k2/4)^p:=TZ (by linarith) (by linarith) q.le;linarith
     _ <=_:=TZ (dP jh (by norm_num)).le hd q.le
   have j8:∀ i j:Ze L,l i-l j <= |Z6 p B L i-Z6 p B L j| ^ p:=fun i j=>(aS _).trans <| by
    rcases i with _ | ⟨k1,b1⟩ <;> rcases j with _ | ⟨k2,b2⟩
    . simp[l,Z6,zero_rpow q.ne']
    . exact j5 k2 b2
    . rw[JK,JK (Z6 _ _ _ _)];exact j5 k1 b1
    . by_cases hk:k1=k2
      . subst hk;have hb:=Z2 (p:=p) hB hL k1;have h0:0<=(bB p B L k1/4)^p:=rN (dP hb (by norm_num)).le p
        cases b1 <;> cases b2
        . simp[zero_rpow q.ne']
        . rw[show |Z6 p B L (some (k1,false))-Z6 p B L (some (k1,true))| = bB p B L k1/4 by simp[Z6,bA];rw[abs_of_neg (by linarith)];ring]
          dsimp only[l];split_ifs <;> [rw[show (1:W)*((bB p B L k1/4)^p/2)-(-1)*((bB p B L k1/4)^p/2)=(bB p B L k1/4)^p by ring,aO h0];
           rw[show (-1:W)*((bB p B L k1/4)^p/2)-1*((bB p B L k1/4)^p/2)=-(bB p B L k1/4)^p by ring,BA,aO h0]]
        . rw[JK,JK (Z6 _ _ _ _),show |Z6 p B L (some (k1,false))-Z6 p B L (some (k1,true))| = bB p B L k1/4 by simp[Z6,bA];rw[abs_of_neg (by linarith)];ring]
          dsimp only[l];split_ifs <;> [rw[show (1:W)*((bB p B L k1/4)^p/2)-(-1)*((bB p B L k1/4)^p/2)=(bB p B L k1/4)^p by ring,aO h0];
           rw[show (-1:W)*((bB p B L k1/4)^p/2)-1*((bB p B L k1/4)^p/2)=-(bB p B L k1/4)^p by ring,BA,aO h0]]
        . simp[zero_rpow q.ne']
      . rcases lt_or_gt_of_ne hk with h | h
        . exact j7 h b1 b2
        . rw[JK,JK (Z6 _ _ _ _)];exact j7 h b2 b1
   let M:W:=∑ k:Fin L,(bB p B L k/4)^p;have ji:0<=M:=sN fun k _=>rN (dP (Z2 hB hL k) (by norm_num)).le p;have hr:∀ i,|l i| <= M:=fun i=>by
    rcases i with _ | ⟨k,b⟩;· simpa[l] using ji
    . rw[ho];have hk0:=rN (dP (Z2 (p:=p) hB hL k) (by norm_num:(0:W)<4)).le p;linarith[Tn (fun j _=>rN (dP (Z2 (p:=p) hB hL j) (by norm_num:(0:W)<4)).le p) (mU k)]
   let φ:W->W:=fun x=>∑ i:Ze L,if x=Z6 p B L i then l i else 0;have hv:B0 φ:=measurable_sum univ fun _ _=>J3 (measurableSet_eq_fun Jr mC) mC mC;have o:∀ i,φ (Z6 p B L i)=l i:=fun i=>by
    dsimp only[φ];rw[sum_eq_single i (fun j _ hji=>BP fun h=>hji (Yk hB hL h).symm) (fun hi=>absurd (mU i) hi)];simp
   let r:=fun x=>φ x+M;let h6:=fun y=>M-φ y;have h9:B0 (fun x=>ofReal (r x)):=oM.comp (hv.add mC);have hg:B0 (fun y=>ofReal (h6 y)):=oM.comp (mC.sub hv);have hh:∀ i,0 ≤ r (Z6 p B L i):=fun i=>by dsimp only[r];rw[o];linarith[(BH.mp (hr i)).1]
   have hl:∀ i,0 ≤ h6 (Z6 p B L i):=fun i=>by dsimp only[h6];rw[o];linarith[(BH.mp (hr i)).2]
   have ja:(∫⁻ x,ofReal (r x) ∂dM (bW e d θ) (Z6 p B L))+(∫⁻ y,ofReal (h6 y) ∂dM (bW e d 0) (Z6 p B L))=ofReal (2*M)+ofReal (∑ k:Fin L,|θ k| * d k*(bB p B L k/4)^p):=by
    rw[ZH _ _ h9,ZH _ _ hg];simp_rw[fun i=>show ofReal (bW e d θ i)*ofReal (r (Z6 p B L i))=ofReal (bW e d θ i*(l i+M)) by rw[<- Y6 (h3 i)];simp[r,o],fun i=>show ofReal (bW e d 0 i)*ofReal (h6 (Z6 p B L i))=ofReal (bW e d 0 i*(M-l i)) by rw[<- Y6 (j1 i)];simp[h6,o]];have hw:∀ i,0<=bW e d θ i*(l i+M):=fun i=>mN (h3 i) (by simpa[r,o] using hh i);have hx:∀ i,0<=bW e d 0 i*(M-l i):=fun i=>mN (j1 i) (by simpa[h6,o] using hl i)
    rw[<- oS (fun i _=>hw i),<- oS (fun i _=>hx i),
     <- Ym (sN fun i _=>hw i) (sN fun i _=>hx i),
     <- Ym (by linarith) (sN fun k _=>mN (mN (aN _) (c k)) (rN (dP (Z2 hB hL k) (by norm_num)).le p))]
    congr 1;have h1:∑ i,bW e d θ i*(l i+M)=(∑ i,bW e d θ i*l i)+M:=(by simp_rw[mul_add,UX,<- J5,Zm,BG]);have h2:∑ i,bW e d 0 i*(M-l i)=M-∑ i,bW e d 0 i*l i:=by simp_rw[mul_sub,sD,<- J5,Zm,BG]
    have hd:(∑ i,bW e d θ i*l i)-(∑ i,bW e d 0 i*l i)=∑ k:Fin L,|θ k| * d k*(bB p B L k/4)^p:=by
     rw[<- sD,Zq];simp only[l,Bs,Bn,Bq];refine sC rfl fun k _=>?_;simp only[bW,Pi.zero_apply,Bs,Bp,Bo]
     split_ifs with ht <;> [rw[aO ht];rw[abs_of_neg (lt_of_not_ge ht)]] <;> ring
    linarith
   refine le_iInf fun h4=>?_;rcases h4 with ⟨γm,hf,h5⟩
   refine (add_le_add_iff_left (a:=ofReal (2*M)) T9).mp ?_
   let E:=Set.range (Z6 p B L);have hy:Ji E:=(Set.finite_range _).measurableSet;have jb:∀ w,dM w (Z6 p B L) Eᶜ=0:=fun w=>by
    unfold dM;simp only[Measure.coe_finsetSum,Finset.sum_apply,Measure.smul_apply,JS];exact sum_eq_zero fun i _=>by rw[Tu _ hy.compl,UU (by simp[E]),Bs]
   have jj:∀ᵐ z ∂γm,z∈E×ˢ E:=by
    rw[ae_iff]
    refine measure_mono_null (t:=(Prod.fst ⁻¹' Eᶜ) ∪ (Prod.snd ⁻¹' Eᶜ)) (fun z hz=>by simp only[Gg,Set.mem_prod,not_and_or] at hz;exact hz)
     (measure_union_null (by rw[<- Gf mF hy.compl];rw[Measure.fst] at hf;rw[hf];exact jb _)
      (by rw[<- Gf mS hy.compl];rw[Measure.snd] at h5;rw[h5];exact jb _))
   have hu:γm Set.univ=1:=by have:=ZG _ (Z6 p B L) h3 (Zm e d θ);have h2:γm (Prod.fst ⁻¹' Set.univ)=dM (bW e d θ) (Z6 p B L) Set.univ:=(by rw[<- Gf mF MeasurableSet.univ];rw[Measure.fst] at hf;rw[hf]);simpa using h2
   have jc:B0 fun z:W×W=>ofReal (r z.1):=h9.comp mF;dsimp only
   rw[<- ja,<- hf,<- h5,Measure.fst,Measure.snd,lintegral_map h9 mF,lintegral_map hg mS,
    <- TJ jc,
    show ofReal (2*M)=∫⁻ _,ofReal (2*M) ∂γm by rw[GS,hu,BF],<- TJ mC]
   refine lintegral_mono_ae (jj.mono fun z ⟨⟨i,hi⟩,⟨j,hj⟩⟩=>?_)
   rw[<- hi,<- hj,<- Ym (hh i) (hl j),oP (aN _) q.le,
    <- Ym (by linarith) (rN (aN _) p)]
   apply oL;dsimp only[r,h6];rw[o,o];linarith[j8 i j]
lemma ZY:(1/2:W)<log 2:=by
 have b:exp 1<4:=lt_trans exp_one_lt_d9 (by norm_num);have c:exp (1/2:W)<2:=(by have:(exp (1/2:W))^2<2^2:=(by rw[<- exp_nat_mul];norm_num;exact b);nlinarith[exp_pos (1/2:W)])
 rw[<- log_exp (1/2:W)];exact log_lt_log (exp_pos _) c
lemma Zo (c:W) (b:0<c):∀ᶠ x:W in JJ,log x<=c*sqrt x:=by
 filter_upwards [(isLittleO_log_rpow_atTop (by norm_num:(0:W)<1/2)).bound b,Filter.eventually_ge_atTop (1:W)] with x hx hx1
 rwa [norm_eq_abs,norm_eq_abs,aO (log_nonneg hx1),<- sqrt_eq_rpow,aO (sqrt_nonneg x)] at hx
theorem Zh (p:W) (hp:1<=p) :∃ c_rate:W,0<c_rate/\∃ N₀:ℕ,∀ n:ℕ,N₀<=n->∃ L k₀:ℕ,16<=n/\1<=L/\1<=k₀/\4*(L:W)<=(2:W)^(2*k₀)/\128<=(L:W)*(1/(48*(k₀:W)))^2/\((16:W)^p)^L*((4*k₀+1:ℕ):W)<=4*(n:W)/\c_rate*sqrt (log (n:W)/((n:W)*log (log (n:W))))<=sqrt ((L:W)*((4*k₀+1:ℕ):W)/(n:W))*(1/(48*(k₀:W))):=by
 have hl16:(2:W)<log 16:=by rw[show (16:W)=(2:W)^(4:ℕ) by norm_num,log_pow];norm_num;linarith[ZY]
 have b:0<2*p*log 16:=by positivity
 let z:=1/(24*sqrt (8*p*log 16));refine⟨z,by positivity,?_⟩
 have h:Filter.Tendsto (fun n:ℕ=>log (n:W)) JJ JJ:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop;have d:0<(1:W)/(128*96^2*(4*p*log 16)):=by positivity
 have c:∀ᶠ x:W in JJ,(log x)^2<=(1/(128*96^2*(4*p*log 16)))*x:=by
  filter_upwards [Zo (sqrt _) (sqrt_pos.mpr d),Filter.eventually_ge_atTop (1:W)] with x hx hx1
  have o:=Gw (log_nonneg hx1) hx 2;rwa [BC,sq_sqrt d.le,sq_sqrt (by linarith)] at o
 have e:=(Filter.eventually_ge_atTop 16).and <| (h.eventually_ge_atTop (4*p*log 16)).and <|
  ((tendsto_log_atTop.comp h).eventually_ge_atTop 1).and <|
  (tendsto_natCast_atTop_atTop.eventually (Zo (2/5) (by norm_num))).and (h.eventually c)
 rw[Filter.eventually_atTop] at e;rcases e with ⟨N₀,hN₀⟩
 refine⟨N₀,fun n hn=>?_⟩
 rcases hN₀ n hn with ⟨hn16,hlg,hllg,hls,hch⟩
 dsimp only[Function.comp_apply] at hllg;have i:(0:W)<n:=by exact_mod_cast (lT (by norm_num) hn16)
 have h0:0<log n:=by linarith
 have hll0:0<log (log n):=by linarith
 let u:=log n/(2*p*log 16);let L:=Nat.floor u;let k₀:=Nat.log 2 (4*L)/2+1;have hu2:2<=u:=(le_div_iff₀ b).mpr (by linarith);have h2:(L:W)<=u:=Nat.floor_le (by linarith);have hL2:u/2<=L:=by linarith[Nat.sub_one_lt_floor u]
 have h3:1<=L:=by exact_mod_cast (show (1:W)<=L by linarith)
 have j:1<=k₀:=by omega
 have hk0:(0:W)<k₀:=by exact_mod_cast (lT GW j)
 have q:4*(L:W)<=(2:W)^(2*k₀):=by exact_mod_cast (Bi (Nat.lt_pow_succ_log_self (by norm_num:1<2) (4*L))).trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only[k₀];omega))
 have r:4*(L:W)<=log n:=by have h4le:(4:W)<=2*p*log 16:=(by nlinarith);have:4*u<=log n:=(by dsimp only[u];rw[Jf,JW b];nlinarith);linarith
 have k:(k₀:W)<=2*log (log n):=by
  have h4:(2:W)^(Nat.log 2 (4*L))<=log n:=(by exact_mod_cast Nat.pow_log_le_self 2 (by omega:4*L≠0):(2:W)^(Nat.log 2 (4*L))<=4*L).trans r;have h5:=log_le_log (by positivity) h4;rw[log_pow] at h5;have hnl:(Nat.log 2 (4*L):W)<=2*log (log n):=by nlinarith[ZY]
  have hd2:((Nat.log 2 (4*L)/2:ℕ):W)<=(Nat.log 2 (4*L):W)/2:=by have:(2:W)*((Nat.log 2 (4*L)/2:ℕ):W)<=Nat.log 2 (4*L):=(by exact_mod_cast Nat.mul_div_le _ 2);linarith
  have hkc:(k₀:W)=((Nat.log 2 (4*L)/2:ℕ):W)+1:=(by dsimp only[k₀];push_cast;rfl);linarith
 have v:log n/(4*p*log 16)<=L:=by linarith[show u/2=log n/(4*p*log 16) by dsimp only[u];ring]
 refine⟨L,k₀,hn16,h3,j,q,?_,?_,?_⟩
 . rw[one_div,inv_pow,<- div_eq_mul_inv,le_div_iff₀ (by positivity)];have o:=Gw (by positivity:(0:W)<=48*k₀) (by linarith:48*(k₀:W)<=96*log (log n)) 2
   have h5':128*(96*log (log n))^2<=log n/(4*p*log 16):=by rw[le_div_iff₀ (by positivity)];have hm:=mL hch (by positivity:0<=128*96^2*(4*p*log 16));field_simp at hm;nlinarith
   nlinarith
 . have w:((16:W)^p)^L<=sqrt n:=by
    rw[rpow_def_of_pos (by norm_num:(0:W)<16),Bl (log 16),<- exp_nat_mul]
    calc exp ((L:W)*(p*log 16))<=exp (log n/2):=
       exp_le_exp.mpr (by linarith[(le_div_iff₀ b).mp h2])
     _ =sqrt n:=by rw[<- sqrt_sq (exp_pos _).le,<- exp_nat_mul,show ((2:ℕ):W)*(log n/2)=log n by push_cast;ring,exp_log i]
   have y:((4*k₀+1:ℕ):W)<=4*sqrt n:=by
    have:log (log n)<=log n:=(by linarith[log_le_sub_one_of_pos h0]);have:(1:W)<=k₀:=by exact_mod_cast j
    push_cast;linarith
   calc ((16:W)^p)^L*((4*k₀+1:ℕ):W)<=sqrt n*(4*sqrt n):=
      Bb w y (by positivity) (sqrt_nonneg _)
    _ =4*(sqrt n*sqrt n):=by ring
    _ =4*n:=by rw[mul_self_sqrt i.le]
 . have hfrac:log n/(n*log (log n))/(8*p*log 16)<=L/(n*k₀):=by
    rw[div_div,GC (by positivity) (by positivity)];have h1:=Bb ((JW (by positivity)).mp v) (mL k i.le) (by positivity) (by positivity);linarith
   have l:sqrt (L*(4*(k₀:W))/n)*(1/(48*k₀))=(1/24:W)*sqrt (L/(n*k₀)):=by rw[show (L:W)*(4*k₀)/n=(2*k₀)^2*(L/(n*k₀)) by field_simp;ring,sqrt_mul (by positivity),sqrt_sq (by positivity)];field_simp;ring
   calc z*sqrt (log n/(n*log (log n)))
     = (1/24:W)*sqrt (log n/(n*log (log n))/(8*p*log 16)):=by dsimp only[z];rw[sqrt_div (by positivity:0<=log n/(n*log (log n))) (8*p*log 16)];ring
    _ <=(1/24:W)*sqrt (L/(n*k₀)):=by gcongr
    _ =sqrt (L*(4*(k₀:W))/n)*(1/(48*k₀)):=l.symm
    _ <=sqrt (L*((4*k₀+1:ℕ):W)/n)*(1/(48*k₀)):=by gcongr;push_cast;linarith
def Zf (b c:ℕ):W:=-Real.pi/2+Real.pi*(c:W)/(8*(b:W))
def Zz (b:ℕ) (c:W):W:=(1/(2*(b:W)))*((∑ a:Fin (2*b),cos (2*(a:W)*c))^2+(∑ a:Fin (2*b),sin (2*(a:W)*c))^2)
def Zk (b:ℕ) (s:Bool) (j:Fin (4*b)):W:=Zz b (Zf b (2*j.val+if s then 1 else 0))/(4*(b:W))
def Zb (b:ℕ) (s:Bool) (j:Fin (4*b)):W:=sin (Zf b (2*j.val+if s then 1 else 0))
lemma Ya (b:ℕ) (hk:1<=b) (s:Bool) (j:Fin (4*b)):0<=Zk b s j:=by unfold Zk Zz;positivity
lemma Zt (b:ℕ) (s:Bool) (j:Fin (4*b)):|Zb b s j| <= 1:=abs_sin_le_one _
lemma ZI {b c:ℕ} (hk:1<=b) (d:c<=8*b):Zf b (8*b-c)=-Zf b c:=by
 have:(b:W)≠0:=by positivity
 unfold Zf;rw[Nat.cast_sub d,Nat.cast_mul,Nat.cast_ofNat];field_simp;ring
lemma ZJ (b:ℕ) (c:W):Zz b (-c)=Zz b c:=by
 unfold Zz;have d:∀ a:Fin (2*b),cos (2*(a:W)*-c)=cos (2*(a:W)*c):=fun a=>by rw[show 2*(a:W)*(-c)=-(2*(a:W)*c) by ring,cos_neg]
 have e:∀ a:Fin (2*b),sin (2*(a:W)*-c)=-sin (2*(a:W)*c):=fun a=>by rw[show 2*(a:W)*(-c)=-(2*(a:W)*c) by ring,sin_neg]
 simp_rw[d,e,sum_neg_distrib,neg_sq]
lemma Zu (b:ℕ) (c:W) :(∑ a:Fin (2*b),cos (2*(a:W)*c))^2+(∑ a:Fin (2*b),sin (2*(a:W)*c))^2=Complex.normSq (∑ a:Fin (2*b),(Complex.exp (↑(2*c)*cI))^a.val):=by simp_rw[show ∀ a:Fin (2*b),(Complex.exp (↑(2*c)*cI))^a.val=Complex.exp (↑(2*(a:W)*c)*cI) from fun a=>by rw[<- Complex.exp_nat_mul];congr 1;push_cast;ring];rw[Complex.normSq_apply,Complex.re_sum,Complex.im_sum,sq,sq];simp_rw[Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
lemma ZM (θ:W):Complex.normSq (Complex.exp (↑(2*θ)*cI)-1)=4*sin θ^2:=by
 rw[Complex.normSq_apply];simp only[Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,Bo,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im];have b:cos (2*θ)=1-2*sin θ^2:=by rw[cos_two_mul'];linarith[sin_sq_add_cos_sq θ]
 rw[b,sin_two_mul];nlinarith[sin_sq_add_cos_sq θ]
lemma Za {b:ℕ} (hk:1<=b) (c:W):Zz b c*sin c^2=sin (2*(b:W)*c)^2/(2*(b:W)):=by
 set z:ℂ:=Complex.exp (↑(2*c)*cI);set S:ℂ:=∑ a:Fin (2*b),z^a.val;have d:Complex.normSq S*Complex.normSq (z-1)=Complex.normSq (z^(2*b)-1):=(by rw[<- map_mul];congr 1;change (∑ a:Fin (2*b),z^a.val)*(z-1)=_;rw[Fin.sum_univ_eq_sum_range (fun a=>z^a)];exact geom_sum_mul z (2*b))
 have e:z^(2*b)=Complex.exp (↑(2*(2*(b:W)*c))*cI):=by change (Complex.exp _)^_=_;rw[<- Complex.exp_nat_mul];congr 1;push_cast;ring
 rw[e,ZM c,ZM (2*(b:W)*c)] at d;have:(b:W)≠0:=by positivity
 unfold Zz;rw[Zu];field_simp;linarith
lemma ZB (c:ℕ) (d:W) :(Zz c d:ℂ)=(1/(2*(c:ℂ)))*∑ a:Fin (2*c),∑ b:Fin (2*c),(Complex.exp (↑(2*d)*cI))^((a:ℤ)-(b:ℤ)):=by
 set z:ℂ:=Complex.exp (↑(2*d)*cI);have e:z≠0:=Complex.exp_ne_zero _;have h:starRingEnd ℂ z=z⁻¹:=(by change starRingEnd ℂ (Complex.exp _)=(Complex.exp _)⁻¹;rw[<- Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.exp_neg])
 unfold Zz;rw[Zu,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast];change (1/(2*(c:ℂ)))*((Complex.normSq (∑ a:Fin (2*c),z^a.val):W):ℂ)=_;rw[<- Complex.mul_conj,map_sum];simp_rw[map_pow,h];rw[sum_mul_sum]
 congr 1;refine sC rfl fun a _=>sC rfl fun b _=>?_
 rw[inv_pow,<- zpow_natCast z a.val,<- zpow_natCast z b.val,<- zpow_neg,<- zpow_add₀ e,sub_eq_add_neg]
def Zn (b:ℕ):ℂ:=Complex.exp (↑(Real.pi/(8*(b:W)))*cI)
lemma ZC (b:ℕ) (m:ℤ):(Zn b)^m=Complex.exp (↑((m:W)*Real.pi/(8*(b:W)))*cI):=by unfold Zn;rw[<- Complex.exp_int_mul];congr 1;push_cast;ring
lemma Zv {b:ℕ} (hk:1<=b) {c:ℤ} (l:¬ ((8*(b:ℤ)) ∣ c)) :∑ ℓ:Fin (8*b),((Zn b)^(2*c))^ℓ.val=0:=by
 set w:ℂ:=(Zn b)^(2*c);have e:(b:W)≠0:=by positivity
 have h:w^(8*b)=1:=by
  change ((Zn b)^(2*c))^(8*b)=1;rw[ZC,<- Complex.exp_nat_mul];have o:(8*(b:W))*((2*(c:W))*Real.pi/(8*(b:W)))=(c:W)*(2*Real.pi):=by field_simp
  have q:(↑(8*b):ℂ)*(↑((↑(2*c):W)*Real.pi/(8*(b:W)))*cI)=(c:ℂ)*(2*↑Real.pi*cI):=by
   push_cast;calc 8*(b:ℂ)*(2*(c:ℂ)*↑Real.pi/(8*(b:ℂ))*cI)
    = (8*(b:ℂ)*(2*(c:ℂ)*↑Real.pi/(8*(b:ℂ))))*cI:=by ring
    _ =((c:ℂ)*(2*↑Real.pi))*cI:=congrArg (·*cI) (by exact_mod_cast o)
    _ =(c:ℂ)*(2*↑Real.pi*cI):=by ring
  rw[q,Complex.exp_int_mul_two_pi_mul_I]
 have d:w≠1:=fun i=>by
  change (Zn b)^(2*c)=1 at i;rw[ZC,Complex.exp_eq_one_iff] at i;rcases i with ⟨n,hn⟩
  have j:(↑(2*c):W)*Real.pi/(8*(b:W))=(n:W)*(2*Real.pi):=Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by rw[hn];push_cast;ring))
  push_cast at j;field_simp[e] at j
  exact l ⟨n,by exact_mod_cast (show (c:W)=(8*(b:W))*(n:W) by nlinarith[pi_ne_zero])⟩
 have k:(∑ ℓ:Fin (8*b),w^ℓ.val)*(w-1)=w^(8*b)-1:=by rw[Fin.sum_univ_eq_sum_range (fun ℓ=>w^ℓ)];exact geom_sum_mul w (8*b)
 rw[h,Bn] at k;exact (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr d)
lemma ZN (b c:ℕ):Complex.exp (↑(2*Zf b c)*cI)=-(Zn b)^(2*c):=by unfold Zf Zn;rw[<- Complex.exp_nat_mul,show ↑(2*(-Real.pi/2+Real.pi*(c:W)/(8*(b:W))))*cI=-(↑Real.pi*cI)+↑(2*c)*(↑(Real.pi/(8*(b:W)))*cI) by push_cast;ring,Complex.exp_add,Complex.exp_neg,Complex.exp_pi_mul_I];ring
lemma Z9 {M:Type*} [AddCommMonoid M] (n:ℕ) (f:ℕ->M) :∑ i:Fin (2*n),f i.val=∑ j:Fin n,(f (2*j.val)+f (2*j.val+1)):=by
 induction n with
 | zero=>simp
 | succ m ih =>
  have b:∑ i:Fin (2*(m+1)),f i.val=(∑ i:Fin (2*m),f i.val)+f (2*m)+f (2*m+1):=(by rw[show 2*(m+1)=(2*m+1)+1 by omega,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc];rfl);rw[b,ih,Fin.sum_univ_castSucc,add_assoc];rfl
lemma ZO {M:Type*} [AddCommMonoid M] (n:ℕ) (f:ℕ->M) :∑ i:Fin (4*n),f i.val=∑ j:Fin (2*n),(f j.val+f (2*n+j.val)):=by rw[show 4*n=2*n+2*n by omega,Fin.sum_univ_add,UX];rfl
lemma ZD (c:ℕ) (hk:1<=c) (r:ℕ) (hr:r<=4*c+1) :∑ j:Fin (4*c),Zk c true j*(Zb c true j)^r=∑ j:Fin (4*c),Zk c false j*(Zb c false j)^r:=by
 have hk0:(c:W)≠0:=by positivity
 rcases Nat.even_or_odd r with ⟨m,rfl⟩ | hodd
 . rw[show m+m=2*m by omega];have hm:m<=2*c:=by omega
   have e:∑ ℓ:Fin (8*c),(-1:W)^ℓ.val*Zz c (Zf c ℓ.val)*(sin (Zf c ℓ.val))^(2*m)=0:=by
    apply Complex.ofReal_injective;push_cast
    set ω:=Zn c;have h:ω≠0:=by unfold ω Zn;exact Complex.exp_ne_zero _
    have v:ω^(8*c)=-1:=by
     unfold ω Zn;rw[<- Complex.exp_nat_mul];have h2:(8*(c:W))*(Real.pi/(8*(c:W)))=Real.pi:=by field_simp
     rw[show (↑(8*c):ℂ)*(↑(Real.pi/(8*(c:W)))*cI)=↑Real.pi*cI by
      push_cast;rw[<- Be];exact congrArg (·*cI) (by exact_mod_cast h2),Complex.exp_pi_mul_I]
    have l:∀ ℓ:ℕ,(sin (Zf c ℓ):ℂ)=(-1/2:ℂ)*(ω^ℓ+(ω⁻¹)^ℓ):=fun ℓ=>by
     unfold Zf;rw[show -Real.pi/2+Real.pi*(ℓ:W)/(8*(c:W))=-(Real.pi/2-Real.pi*(ℓ:W)/(8*(c:W))) by ring,sin_neg,sin_pi_div_two_sub];rw[Complex.ofReal_neg,Complex.ofReal_cos,Complex.cos];unfold ω Zn;rw[<- Complex.exp_nat_mul,<- Complex.exp_neg,<- Complex.exp_nat_mul,show (↑(Real.pi*(ℓ:W)/(8*(c:W))):ℂ)*cI=↑ℓ*(↑(Real.pi/(8*(c:W)))*cI) by push_cast;ring,show -(↑(Real.pi*(ℓ:W)/(8*(c:W))):ℂ)*cI=↑ℓ*-(↑(Real.pi/(8*(c:W)))*cI) by push_cast;ring];ring
    have o:∀ ℓ:Fin (8*c),(-1:ℂ)^ℓ.val*(Zz c (Zf c ℓ.val):ℂ)*(sin (Zf c ℓ.val):ℂ)^(2*m)=(1/(2*(c:ℂ)))*(-1/2:ℂ)^(2*m)*∑ a:Fin (2*c),∑ b:Fin (2*c),∑ s∈range (2*m+1),((-1:ℂ)^((a:ℤ)-(b:ℤ))*((2*m).choose s:ℂ))*(ω^(2*(4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))))^ℓ.val:=fun ℓ=>by
     rw[ZB,ZN,l,BC,add_pow,show (-1:ℂ)^ℓ.val=(ω^(8*(c:ℤ)))^ℓ.val by rw[<- v,show (8*(c:ℤ))=((8*c:ℕ):ℤ) by push_cast;ring,zpow_natCast]];have h3:∀ a b:Fin (2*c),(-(ω^(2*ℓ.val)))^((a:ℤ)-(b:ℤ))=(-1:ℂ)^((a:ℤ)-(b:ℤ))*(ω^(2*((a:ℤ)-(b:ℤ))))^ℓ.val:=fun a b=>by
      rw[show -(ω^(2*ℓ.val))=(-1:ℂ)*ω^(2*ℓ.val) by ring,mul_zpow,<- zpow_natCast ω (2*ℓ.val),<- zpow_mul,<- zpow_natCast _ ℓ.val,<- zpow_mul];congr 2;push_cast;ring
     have k:∀ s∈range (2*m+1),(ω^ℓ.val)^s*((ω⁻¹)^ℓ.val)^(2*m-s)*((2*m).choose s:ℂ)=((2*m).choose s:ℂ)*(ω^(2*(s:ℤ)-2*(m:ℤ)))^ℓ.val:=fun s k=>by
      have h4:s<=2*m:=GY.mp (mem_range.mp k)
      rw[Bl _ ((2*m).choose s:ℂ),<- BE,<- BE,inv_pow,<- zpow_natCast ω (ℓ.val*s),
       <- zpow_natCast ω (ℓ.val*(2*m-s)),<- zpow_neg,<- zpow_add₀ h,<- zpow_natCast _ ℓ.val,<- zpow_mul]
      congr 2;have:((2*m-s:ℕ):ℤ)=2*(m:ℤ)-(s:ℤ):=by omega
      push_cast;rw[this];ring
     rw[sC rfl fun a _=>sC rfl fun b _=>h3 a b,sC rfl k];have hl:∀ (x y:ℂ),(ω^(8*(c:ℤ)))^ℓ.val*((1/(2*(c:ℂ)))*x)*((-1/2:ℂ)^(2*m)*y)=(1/(2*(c:ℂ)))*(-1/2:ℂ)^(2*m)*(x*((ω^(8*(c:ℤ)))^ℓ.val*y)):=fun _ _=>by ring
     rw[hl];congr 1;simp_rw[J5,J4];refine sC rfl fun a _=>sC rfl fun b _=>sC rfl fun s _=>?_
     have d:(ω^(2*((a:ℤ)-(b:ℤ))))^ℓ.val*((ω^(8*(c:ℤ)))^ℓ.val*(ω^(2*(s:ℤ)-2*(m:ℤ)))^ℓ.val)=(ω^(2*(4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))))^ℓ.val:=(by rw[<- BC,<- BC,<- zpow_add₀ h,<- zpow_add₀ h];congr 2;ring);rw[<- d];ring
    simp_rw[<- Complex.ofReal_sin];rw[sC rfl fun ℓ _=>o ℓ,<- J4,GO];refine mul_eq_zero_of_right _ (sum_eq_zero fun a _=>?_)
    rw[GO];refine sum_eq_zero fun b _=>?_;rw[GO];refine sum_eq_zero fun s k=>?_
    rw[<- J4];have h4:s<=2*m:=GY.mp (mem_range.mp k)
    have h5:¬ ((8*(c:ℤ)) ∣ (4*(c:ℤ)+(a:ℤ)-(b:ℤ)+(s:ℤ)-(m:ℤ))):=by rintro ⟨q,hq⟩;rcases (show q<=0\/1<=q by omega) with hq | hq <;> nlinarith[a.isLt,b.isLt]
    rw[Zv hk h5,Bs]
   rw[show 8*c=2*(4*c) by omega] at e;rw[Z9 (4*c) (fun ℓ=>(-1:W)^ℓ*Zz c (Zf c ℓ)*(sin (Zf c ℓ))^(2*m))] at e;have d:∑ j:Fin (4*c),(Zz c (Zf c (2*j.val))*(sin (Zf c (2*j.val)))^(2*m)-Zz c (Zf c (2*j.val+1))*(sin (Zf c (2*j.val+1)))^(2*m))=0:=by
    refine (sC rfl fun j _=>?_).symm.trans e
    have hp:(-1:W)^(2*j.val)=1:=(by rw[BE,neg_one_sq,one_pow]);rw[pow_succ,hp];ring
   rw[sD,sub_eq_zero] at d;unfold Zk Zb;simp only[↓reduceIte,TU,Bp];simp_rw[TR,<- sum_div];rw[d]
 . have i:∀ s:Bool,∑ j:Fin (4*c),Zk c s j*(Zb c s j)^r=0:=fun s=>by
    let f:Fin (4*c)->W:=fun j=>Zk c s j*(Zb c s j)^r
    cases s
    . have w:∀ j:Fin (4*c),f (-j)=-f j:=fun j=>by
       by_cases hj:j.val=0
       . have u:(-j).val=0:=(by rw[Fin.val_neg',hj];simp);dsimp only[f,Zk,Zb];simp only[TU,↓reduceIte,Bp,u,hj,Bs];have h0:=Za hk (-Real.pi/2);rw[show -Real.pi/2=-(Real.pi/2) by ring,sin_neg,sin_pi_div_two,show 2*(c:W)*-(Real.pi/2)=-((c:W)*Real.pi) by ring,sin_neg,sin_nat_mul_pi] at h0;have h7:Zz c (-(Real.pi/2))=0:=(by norm_num at h0;exact h0);rw[show Zf c 0=-(Real.pi/2) by unfold Zf;simp;ring,h7];ring
       . have u:(-j).val=4*c-j.val:=(by rw[Fin.val_neg'];exact Nat.mod_eq_of_lt (by omega));dsimp only[f,Zk,Zb];simp only[TU,↓reduceIte,Bp];rw[show 2*(-j).val=8*c-2*j.val by rw[u];omega,ZI hk (by omega),ZJ,sin_neg,hodd.neg_pow];ring
      have k:=(J7 (Equiv.neg (Fin (4*c))) f).symm;simp only[Equiv.neg_apply,w,sum_neg_distrib] at k;linarith
    . have z:∀ j:Fin (4*c),f (Fin.rev j)=-f j:=fun j=>by
       dsimp only[f,Zk,Zb];simp only[↓reduceIte];rw[show 2*(Fin.rev j).val+1=8*c-(2*j.val+1) by rw[Fin.val_rev];omega,ZI hk (by omega),ZJ,sin_neg,hodd.neg_pow];ring
      have k:=(J7 Fin.revPerm f).symm;simp only[Fin.revPerm_apply,z,sum_neg_distrib] at k;linarith
   rw[i true,i false]
lemma Y0 (c:ℕ) (u:1<=c) (s:Bool):∑ j:Fin (4*c),Zk c s j=1:=by
 have heq:∑ j:Fin (4*c),Zk c true j=∑ j:Fin (4*c),Zk c false j:=by simpa only[pow_zero,BF] using ZD c u 0 (by omega)
 have d:∑ ℓ:Fin (8*c),Zz c (Zf c ℓ.val)=8*(c:W):=by
  apply Complex.ofReal_injective;push_cast;set i:=Zn c
  have v:∀ ℓ:Fin (8*c),(Zz c (Zf c ℓ.val):ℂ)=(1/(2*(c:ℂ)))*∑ a:Fin (2*c),∑ b:Fin (2*c),(-1:ℂ)^((a:ℤ)-(b:ℤ))*(i^(2*((a:ℤ)-(b:ℤ))))^ℓ.val:=fun ℓ=>by
   rw[ZB,ZN];congr 1;refine sC rfl fun a _=>sC rfl fun b _=>?_
   rw[show -(i^(2*ℓ.val))=(-1:ℂ)*i^(2*ℓ.val) by ring,mul_zpow,<- zpow_natCast i (2*ℓ.val),<- zpow_mul,<- zpow_natCast _ ℓ.val,<- zpow_mul];congr 2;push_cast;ring
  simp_rw[v,<- J4];rw[GO];have k:∀ a:Fin (2*c),∑ ℓ:Fin (8*c),∑ b:Fin (2*c),(-1:ℂ)^((a:ℤ)-(b:ℤ))*(i^(2*((a:ℤ)-(b:ℤ))))^ℓ.val=8*(c:ℂ):=fun a=>by
   rw[GO,sum_eq_single a]
   . simp
   . intro b _ r;rw[<- J4]
     have l:¬ ((8*(c:ℤ)) ∣ ((a:ℤ)-(b:ℤ))):=by
      rintro ⟨q,hq⟩
      have o:(a:ℤ)-(b:ℤ)≠0:=fun h=>r (Fin.ext (by omega))
      rcases (show q<=-1\/q=0\/1<=q by omega) with hq | rfl | hq
      . nlinarith[a.isLt,b.isLt]
      . exact o (by simpa using hq)
      . nlinarith[a.isLt,b.isLt]
     rw[Zv u l,Bs]
   . exact fun w=>absurd (mU a) w
  simp_rw[k];simp only[Gq,card_univ,Gu,JH];have e:(c:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  push_cast;field_simp[e]
 have htot:(∑ j:Fin (4*c),Zk c false j)+(∑ j:Fin (4*c),Zk c true j)=2:=by rw[show 8*c=2*(4*c) by omega,Z9 (4*c) (fun ℓ=>Zz c (Zf c ℓ)),UX] at d;unfold Zk;simp only[TU,↓reduceIte,Bp];simp_rw[<- sum_div];have e:(c:W)≠0:=(by positivity);rw[<- add_div,d];field_simp[e];ring
 cases s <;> linarith
lemma Ys (b:ℕ) (hk:1<=b) :1/(48*(b:W))<=(∑ j:Fin (4*b),Zk b true j * |Zb b true j|)-(∑ j:Fin (4*b),Zk b false j * |Zb b false j|):=by
 let g:ℕ->W:=fun e=>Zz b (Zf b e) * |sin (Zf b e)|;set h:=Real.pi/(8*(b:W));have k:(b:W)≠0:=by positivity
 have l:0<h:=by positivity
 have hh8:h<=Real.pi/8:=(GC (by positivity) (by positivity)).mpr (by nlinarith[pi_pos,show (1:W)<=b by exact_mod_cast hk]);have o:∀ e ≤ 8*b,g (8*b-e)=g e:=fun e hd=>by dsimp only[g];rw[ZI hk hd,ZJ,sin_neg,BA]
 have z:∀ q:ℕ,g (4*q)=0:=fun q=>by
  dsimp only[g]
  by_cases v:sin (Zf b (4*q))=0
  . rw[v,Bg,Bs]
  . have hm:=Za hk (Zf b (4*q));have ha:2*(b:W)*Zf b (4*q)=(((q:ℤ)-(b:ℤ):ℤ):W)*Real.pi:=(by unfold Zf;push_cast;field_simp;ring);rw[ha,sin_int_mul_pi,zero_pow two_ne_zero,zero_div] at hm;rw[(mul_eq_zero.mp hm).resolve_right (pow_ne_zero 2 v),Br]
 have hf:∑ j:Fin (4*b),g (2*j.val+1)=2*∑ q:Fin b,(g (4*b+(4*q.val+1))+g (4*b+(4*q.val+3))):=by
  rw[ZO b (fun j=>g (2*j+1)),UX,Z9 b (fun j=>g (2*j+1)),Z9 b (fun j=>g (2*(2*b+j)+1))];have hL:∑ q:Fin b,(g (2*(2*q.val)+1)+g (2*(2*q.val+1)+1))=∑ q:Fin b,(g (4*b+(4*q.val+1))+g (4*b+(4*q.val+3))):=by
   rw[<- J7 Fin.revPerm];refine sC rfl fun q _=>?_
   have w:(Fin.revPerm q).val=b-(q.val+1):=Fin.val_rev q;rw[show 2*(2*(Fin.revPerm q).val)+1=8*b-(4*b+(4*q.val+3)) by rw[w];omega,show 2*(2*(Fin.revPerm q).val+1)+1=8*b-(4*b+(4*q.val+1)) by rw[w];omega,o _ (by omega),o _ (by omega),Bm]
  have hR:∑ q:Fin b,(g (2*(2*b+2*q.val)+1)+g (2*(2*b+(2*q.val+1))+1))=∑ q:Fin b,(g (4*b+(4*q.val+1))+g (4*b+(4*q.val+3))):=sC rfl fun q _=>by congr 1 <;> congr 1 <;> omega
  rw[hL,hR,two_mul]
 have hj:∑ j:Fin (4*b),g (2*j.val)=2*∑ q:Fin b,g (4*b+(4*q.val+2)):=by
  rw[ZO b (fun j=>g (2*j)),UX,Z9 b (fun j=>g (2*j)),Z9 b (fun j=>g (2*(2*b+j)))];have hL:∑ q:Fin b,(g (2*(2*q.val))+g (2*(2*q.val+1)))=∑ q:Fin b,g (4*b+(4*q.val+2)):=by
   rw[<- J7 Fin.revPerm];refine sC rfl fun q _=>?_
   have w:(Fin.revPerm q).val=b-(q.val+1):=Fin.val_rev q;rw[show 2*(2*(Fin.revPerm q).val)=4*(Fin.revPerm q).val by omega,z,Bq,show 2*(2*(Fin.revPerm q).val+1)=8*b-(4*b+(4*q.val+2)) by rw[w];omega,o _ (by omega)]
  have hR:∑ q:Fin b,(g (2*(2*b+2*q.val))+g (2*(2*b+(2*q.val+1))))=∑ q:Fin b,g (4*b+(4*q.val+2)):=sC rfl fun q _=>by rw[show 2*(2*b+2*q.val)=4*(b+q.val) by omega,z,Bq,show 2*(2*b+(2*q.val+1))=4*b+(4*q.val+2) by omega]
  rw[hL,hR,two_mul]
 have c:∀ r:ℕ,1<=r->r<4*b->0<sin ((r:W)*h):=fun r hr1 hr2=>sin_pos_of_pos_of_lt_pi (mP (by exact_mod_cast (by omega:0<r)) l) (by rw[show (r:W)*h=(r:W)*Real.pi/(8*b) by dsimp only[h];ring,div_lt_iff₀ (by positivity)];nlinarith[pi_pos,show (r:W)<4*b by exact_mod_cast hr2]);have d:∀ r:ℕ,1<=r->r<4*b->g (4*b+r)=sin ((r:W)*(Real.pi/4))^2/(2*(b:W)*sin ((r:W)*h)):=fun r hr1 hr2=>by
  have h4:Zf b (4*b+r)=(r:W)*h:=(by unfold Zf;dsimp only[h];push_cast;field_simp;ring);have v:=c r hr1 hr2;have hm:=Za hk ((r:W)*h);rw[show 2*(b:W)*((r:W)*h)=(r:W)*(Real.pi/4) by dsimp only[h];field_simp;ring] at hm;dsimp only[g];rw[h4,B6 v];have hK:Zz b ((r:W)*h)=sin ((r:W)*(Real.pi/4))^2/(2*(b:W)*sin ((r:W)*h)^2):=(by rw[eq_div_iff (mul_ne_zero (by positivity) (pow_ne_zero 2 v.ne'))];have:Zz b ((r:W)*h)*sin ((r:W)*h)^2*(2*(b:W))=sin ((r:W)*(Real.pi/4))^2:=(by rw[hm,GE _ (by positivity)]);linarith)
  rw[hK];field_simp[k,v.ne']
 have u:∀ (q:ℕ) (α:W),sin ((q:W)*Real.pi+α)^2=sin α^2:=fun q α=>by
  rw[Bm,sin_add_nat_mul_pi,BC,<- BE,Bl q 2,BE,neg_one_sq,one_pow,BG]
 let T:Fin b->W:=fun q=>(1/2:W)*(1/sin (((4*q.val+1:ℕ):W)*h)+1/sin (((4*q.val+3:ℕ):W)*h))-1/sin (((4*q.val+2:ℕ):W)*h);have h5:(∑ j:Fin (4*b),Zk b true j * |Zb b true j|)-(∑ j:Fin (4*b),Zk b false j * |Zb b false j|)=(1/(4*(b:W)^2))*∑ q:Fin b,T q:=by
  have h1:(∑ j:Fin (4*b),Zk b true j * |Zb b true j|)=(∑ j:Fin (4*b),g (2*j.val+1))/(4*(b:W)):=(by unfold Zk Zb;simp only[↓reduceIte,TR,<- sum_div];rfl);have h2:(∑ j:Fin (4*b),Zk b false j * |Zb b false j|)=(∑ j:Fin (4*b),g (2*j.val))/(4*(b:W)):=(by unfold Zk Zb;simp only[TU,↓reduceIte,Bp,TR,<- sum_div];rfl);rw[h1,h2,hf,hj,<- sub_div,<- mul_sub,<- sD];have w:∀ q:Fin b,(g (4*b+(4*q.val+1))+g (4*b+(4*q.val+3)))-g (4*b+(4*q.val+2))=(1/(2*(b:W)))*T q:=fun q=>by
   rw[d _ (by omega) (by omega),d _ (by omega) (by omega),d _ (by omega) (by omega),show ((4*q.val+1:ℕ):W)*(Real.pi/4)=(q.val:W)*Real.pi+Real.pi/4 by push_cast;ring,u,sin_pi_div_four,show ((4*q.val+2:ℕ):W)*(Real.pi/4)=(q.val:W)*Real.pi+Real.pi/2 by push_cast;ring,u,sin_pi_div_two,show ((4*q.val+3:ℕ):W)*(Real.pi/4)=(q.val:W)*Real.pi+(Real.pi-Real.pi/4) by push_cast;ring,u,sin_pi_sub,sin_pi_div_four,BD,sq_sqrt (by norm_num:(0:W)<=2)];dsimp only[T];ring
  simp_rw[w,<- J4];field_simp[k]
 have i:∀ x:W,sin (x-h)≠0->sin x≠0->sin (x+h)≠0->(1/2:W)*(1/sin (x-h)+1/sin (x+h))-1/sin x=(1-cos h)*(cos h+cos x^2)/(sin (x-h)*sin x*sin (x+h)):=fun x y s2 s3=>by
  field_simp[y,s2,s3];rw[sin_add,sin_sub];have hx:sin x^2=1-cos x^2:=(by linarith[sin_sq_add_cos_sq x]);have hh:sin h^2=1-cos h^2:=by linarith[sin_sq_add_cos_sq h]
  calc (sin x*cos h+cos x*sin h+(sin x*cos h-cos x*sin h))*sin x-2*(sin x*cos h-cos x*sin h)*(sin x*cos h+cos x*sin h)
    = 2*sin x^2*cos h-2*(sin x^2*cos h^2-cos x^2*sin h^2):=by ring
   _ =2*(1-cos x^2)*cos h-2*((1-cos x^2)*cos h^2-cos x^2*(1-cos h^2)):=by rw[hx,hh]
   _ =2*(1-cos h)*(cos h+cos x^2):=by ring
 have h6:∀ q:Fin b,0<=T q:=fun q=>by
  let x:=((4*q.val+2:ℕ):W)*h;have h7:x-h=((4*q.val+1:ℕ):W)*h:=(by dsimp only[x];push_cast;ring);have h8:x+h=((4*q.val+3:ℕ):W)*h:=(by dsimp only[x];push_cast;ring);have y:0<sin (x-h):=(by rw[h7];exact c _ (by omega) (by omega));have s2:0<sin x:=c _ (by omega) (by omega);have s3:0<sin (x+h):=by rw[h8];exact c _ (by omega) (by omega)
  have hn:0<=(1/2:W)*(1/sin (x-h)+1/sin (x+h))-1/sin x:=by rw[i x y.ne' s2.ne' s3.ne'];exact dN (mN (B9.mpr (cos_le_one h)) (B2 (cos_nonneg_of_mem_Icc ⟨by linarith[pi_pos],by linarith[pi_pos]⟩) (sQ _))) (by positivity)
  simpa only[T,h7,h8] using hn
 have ho:(b:W)/12<=T ⟨0,by omega⟩:=by
  have y:0<sin h:=sin_pos_of_pos_of_lt_pi l (by linarith[pi_pos]);have s2:0<sin (2*h):=sin_pos_of_pos_of_lt_pi (by linarith) (by linarith[pi_pos]);have s3:0<sin (3*h):=sin_pos_of_pos_of_lt_pi (by linarith) (by linarith[pi_pos]);have hp:T ⟨0,by omega⟩=(1-cos h)*(cos h+cos (2*h)^2)/(sin h*sin (2*h)*sin (3*h)):=(by have h0:=i (2*h) (by simpa[show 2*h-h=h by ring] using y.ne') s2.ne' (by simpa[show 2*h+h=3*h by ring] using s3.ne');simpa[T,show 2*h-h=h by ring,show 2*h+h=3*h by ring] using h0)
  have hch:(1/2:W)<=cos h:=(by rw[<- cos_pi_div_three];exact strictAntiOn_cos.antitoneOn ⟨l.le,by linarith[pi_pos]⟩ ⟨by linarith[pi_pos],by linarith[pi_pos]⟩ (by linarith[pi_pos]));have h1mc:sin h^2/2<=1-cos h:=(by nlinarith[sin_sq_add_cos_sq h,cos_le_one h]);have hnum:sin h^2/4<=(1-cos h)*(cos h+cos (2*h)^2):=by nlinarith[sQ (cos (2*h)),sQ (sin h)]
  have hden:sin h*sin (2*h)*sin (3*h)<=6*h*sin h^2:=by have:sin (2*h)<=2*sin h:=(by rw[sin_two_mul];nlinarith[cos_le_one h]);have h12:sin h*sin (2*h)<=2*sin h^2:=(by nlinarith);nlinarith[sin_le (by linarith:0<=3*h)]
  have hr:1/(24*h)<=T ⟨0,by omega⟩:=by rw[hp,GC (by positivity) (by positivity)];nlinarith[sq_pos_of_pos y]
  have h1:(b:W)/12<=1/(24*h):=by dsimp only[h];rw[GC (by positivity) (by positivity)];rw[show (b:W)*(24*(Real.pi/(8*(b:W))))=3*Real.pi by field_simp;ring];linarith[pi_lt_four]
  exact h1.trans hr
 rw[h5];have hc:(b:W)/12<=∑ q:Fin b,T q:=ho.trans (Tn (fun q _=>h6 q) (mU _))
 calc 1/(48*(b:W))=(1/(4*(b:W)^2))*((b:W)/12):=by field_simp[k];ring
  _ <=(1/(4*(b:W)^2))*∑ q:Fin b,T q:=mL hc (by positivity)
def Z0 (r:W) (k:ℕ):W:=exp (-r)*r^k/(k.factorial:W)
lemma Z1 {r:W} (hr:0<=r) (k:ℕ):0<=Z0 r k:=by unfold Z0;positivity
lemma Zw (r:W):HasSum (fun k:ℕ=>r^k/(k.factorial:W)) (exp r):=by rw[exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp r
lemma Z5 (r:W):HasSum (Z0 r) 1:=by have h:=(Zw r).mul_left (exp (-r));rw[<- exp_add,neg_add_cancel,exp_zero] at h;exact h.congr_fun fun k=>by unfold Z0;ring
lemma ZW (r:W):HasSum (fun k:ℕ=>((k:W)-r)^2*Z0 r k) r:=by
 have i:HasSum (fun k:ℕ=>(k:W)*Z0 r k) r:=by
  rw[<- hasSum_nat_add_iff' 1];simp only[sum_range_one,Nat.cast_zero,Br,Bo];have h:=(Z5 r).mul_left r;rw[BF] at h
  exact h.congr_fun fun k=>by
   unfold Z0;have b:((k+1:ℕ):W)≠0:=by positivity
   rw[TX,pow_succ];push_cast;field_simp[b]
 have j:HasSum (fun k:ℕ=>(k:W)*((k:W)-1)*Z0 r k) (r^2):=by
  rw[<- hasSum_nat_add_iff' 2];simp only[sum_range_succ,sum_range_zero,Nat.cast_zero,Br,Nat.cast_one,Bn,Bs,Bp,Bo];have h:=(Z5 r).mul_left (r^2);rw[BF] at h
  exact h.congr_fun fun k=>by
   unfold Z0;have c:((k+1:ℕ):W)≠0:=(by positivity);have d:((k+2:ℕ):W)≠0:=(by positivity);rw[TX,TX,pow_add];push_cast;field_simp[c,d];ring
 have e:=(j.add (i.mul_left (1-2*r))).add ((Z5 r).mul_left (r^2));rw[show r^2+(1-2*r)*r+r^2*1=r by ring] at e;exact e.congr_fun fun _=>by ring
lemma Y2 {n:ℕ} (i:16<=n):(7/8:W)<=∑' m:ℕ,if n<=m then Z0 (2*(n:W)) m else 0:=by
 set r:W:=2*(n:W);have c:0<=r:=by positivity
 have d:(0:W)<n:=by exact_mod_cast (by omega:0<n)
 have b:HasSum (fun m=>if m<n then Z0 r m else 0) (∑ m∈range n,Z0 r m):=by rw[<- sC rfl fun m j=>BO (mem_range.mp j),<- hasSum_nat_add_iff' n,Bn];exact hasSum_zero.congr_fun fun m=>by simp[show ¬ m+n<n by omega]
 have e:HasSum (fun m=>if n<=m then Z0 r m else 0) (1-∑ m∈range n,Z0 r m):=((Z5 r).sub b).congr_fun fun m=>by by_cases h:m<n <;> simp[h,show (¬ n<=m↔m<n) from Nat.not_le]
 rw[e.tsum_eq];have hle:(n:W)^2*∑ m∈range n,Z0 r m<=r:=by
  refine hasSum_le ?_ (b.mul_left ((n:W)^2)) (ZW r)
  intro m;split_ifs with hlt
  . have:(m:W)<n:=(by exact_mod_cast hlt);exact mR (by nlinarith) (Z1 c m)
  . rw[Bs];exact mN (sQ _) (Z1 c m)
 have h16:(16:W)<=n:=by exact_mod_cast i
 have hh:∑ m∈range n,Z0 r m<=1/8:=le_of_mul_le_mul_left (by nlinarith) (sq_pos_of_pos d);linarith
def ZP (α:Type*) [Fintype α] [DecidableEq α] (m:ℕ):Finset (α->ℕ):=(Fintype.piFinset fun _:α=>range (m+1)).filter fun C=>∑ x:α,C x=m
lemma Zd {α:Type*} [Fintype α] [DecidableEq α] {m:ℕ} {C:α->ℕ}:C∈ZP α m ↔ ∑ x:α,C x=m:=by unfold ZP;simp only[mem_filter,Fintype.mem_piFinset,mem_range,and_iff_right_iff_imp];exact fun hs x=>by have:=Tn (f:=C) (fun _ _=>Nat.zero_le _) (mU x);omega
def Z3 {α:Type*} [Fintype α] [DecidableEq α] (m:ℕ) (C:α->ℕ):Finset (Fin m->α):=univ.filter fun g=>∀ x:α,(univ.filter fun i:Fin m=>g i=x).card=C x
lemma Yb {α:Type*} [Fintype α] [DecidableEq α] {m:ℕ} {C:α->ℕ} {g:Fin m->α} (b:g∈Z3 m C) (q:α->W) :∏ i:Fin m,q (g i)=∏ x:α,(q x)^(C x):=by simp only[Z3,mem_filter,mU,true_and] at b;rw[<- prod_fiberwise_of_maps_to (t:=univ) (g:=g) (fun _ _=>mU _)];exact pC rfl fun x _=>by rw[pC rfl fun i c=>by rw[(mem_filter.mp c).2],prod_const,b x]
lemma Z8 {α:Type*} [Fintype α] [DecidableEq α] :∀ (m:ℕ) (C:α->ℕ),(∑ x:α,C x=m)->(Z3 m C).card*∏ x:α,(C x).factorial=m.factorial
 | 0,C,hs=>by
  have hz:∀ x,C x=0:=fun x=>(sum_eq_zero_iff.mp hs) x (mU x)
  have k:Z3 0 C=univ:=by ext g;simp only[Z3,mem_filter,mU,true_and,iff_true];exact fun x=>by rw[hz x,card_eq_zero];exact eq_empty_of_isEmpty _
  rw[Yt fun x _=>by rw[hz x,Nat.factorial_zero],k,card_univ,Fintype.card_unique,BF,Nat.factorial_zero]
 | m+1,C,hs=>by
  rw[card_eq_sum_card_fiberwise (t:=univ) (f:=fun g:Fin (m+1)->α=>g (Fin.last m)) (fun _ _=>mU _),J5];have v:∀ x₀:α,((Z3 (m+1) C).filter fun g=>g (Fin.last m)=x₀).card*∏ x:α,(C x).factorial=C x₀*m.factorial:=fun x₀=>by
   by_cases l:C x₀=0
   . have w:((Z3 (m+1) C).filter fun g=>g (Fin.last m)=x₀)=∅:=eq_empty_iff_forall_notMem.mpr fun g e=>by
      simp only[mem_filter,Z3,mU,true_and] at e;have r:0<(univ.filter fun i:Fin (m+1)=>g i=x₀).card:=card_pos.mpr ⟨Fin.last m,by simp[e.2]⟩;rw[e.1 x₀,l] at r;exact Nat.lt_irrefl 0 r
     rw[w,card_empty,Br,l,Br]
   . let b:=Function.update C x₀ (C x₀-1)
     have o:∑ x:α,b x=m:=by have h1:=(add_sum_erase univ b (mU x₀)).symm;have h2:=(add_sum_erase univ C (mU x₀)).symm;have h3:∑ x∈univ.erase x₀,b x=∑ x∈univ.erase x₀,C x:=sC rfl fun x d=>Ti (T4 d) _ _;have h4:b x₀=C x₀-1:=Tt _ _ _;omega
     have q:∏ x:α,(C x).factorial=C x₀*∏ x:α,(b x).factorial:=by rw[<- Yd univ (fun x=>(C x).factorial) (mU x₀),<- Yd univ (fun x=>(b x).factorial) (mU x₀),pC rfl fun x d=>congrArg Nat.factorial (Ti (T4 d) _ _).symm,<- Be];congr 1;rw[show b x₀=C x₀-1 from Tt _ _ _];exact (Nat.mul_factorial_pred l).symm
     have y:((Z3 (m+1) C).filter fun g=>g (Fin.last m)=x₀).card=(Z3 m b).card:=card_bij (fun g _ j=>g j.castSucc) (fun g e=>by
        simp only[mem_filter,Z3,mU,true_and] at e ⊢;intro x;have c:=e.1 x;rw[card_filter,Fin.sum_univ_castSucc,e.2] at c;rw[card_filter]
        by_cases d:x=x₀
        . subst d;simp only[↓reduceIte] at c;simp only[b,Tt];omega
        . simp only[Ne.symm d,↓reduceIte,Bp] at c;simp only[b,Ti d];exact c)
       (fun g₁ hg₁ g₂ hg₂ heq=>funext <| Fin.lastCases (by simp only[mem_filter] at hg₁ hg₂;rw[hg₁.2,hg₂.2]) (congrFun heq))
       (fun u h=>by
        simp only[Z3,mem_filter,mU,true_and] at h;refine⟨Fin.snoc (α:=fun _=>α) u x₀,?_,funext (Fin.snoc_castSucc (α:=fun _=>α) _ _)⟩
        simp only[mem_filter,Z3,mU,true_and];refine⟨fun x=>?_,Fin.snoc_last (α:=fun _=>α) _ _⟩
        rw[card_filter,Fin.sum_univ_castSucc,Fin.snoc_last (α:=fun _=>α),show ∑ j:Fin m,(if (Fin.snoc (α:=fun _=>α) u x₀) j.castSucc=x then 1 else 0)=b x by
          have:=h x;rw[card_filter] at this;simpa[Fin.snoc_castSucc] using this]
        by_cases d:x=x₀
        . subst d;simp only[↓reduceIte,b,Tt];omega
        . simp only[Ne.symm d,↓reduceIte,Bp,b,Ti d])
     rw[y,q,<- Be,Bl (Z3 m b).card (C x₀),Be,Z8 m b o]
  rw[sC rfl fun x₀ _=>v x₀,<- J5,hs,<- TX]
lemma Zg {α:Type*} [Fintype α] [DecidableEq α] {m:ℕ} {C:α->ℕ} (b:∑ x,C x=m):0<(Z3 m C).card:=Nat.pos_of_ne_zero fun h=>by have:=Z8 m C b;rw[h,Br] at this;have:=Nat.factorial_pos m;omega
lemma ZA {α:Type*} [Fintype α] [DecidableEq α] (m:ℕ) (F:(Fin m->α)->W) :∑ C∈ZP α m,∑ g∈Z3 m C,F g=∑ g:Fin m->α,F g:=by let b:(Fin m->α)->(α->ℕ):=fun g x=>(univ.filter fun i:Fin m=>g i=x).card;rw[<- sum_fiberwise_of_maps_to (s:=univ) (t:=ZP α m) (g:=b) (fun g _=>Zd.mpr (by change ∑ x,(univ.filter fun i:Fin m=>g i=x).card=m;rw[<- card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=g) (fun _ _=>mU _)];simp)) F];exact sC rfl fun C _=>sC (by ext g;simp only[Z3,mem_filter,mU,true_and,b,funext_iff]) fun _ _=>rfl
lemma Y3 {α:Type*} [Fintype α] [DecidableEq α] {b:W} {q:α->W} (i:∑ x,q x=1) {m:ℕ} {C:α->ℕ} (h:∑ x,C x=m) :∏ x:α,Z0 (b*q x) (C x)=Z0 b m*((Z3 m C).card:W)*∏ x:α,(q x)^(C x):=by
 have d:((Z3 m C).card:W)*∏ x:α,((C x).factorial:W)=(m.factorial:W):=by exact_mod_cast Z8 m C h
 have c:(∏ x:α,((C x).factorial:W))≠0:=prod_ne_zero_iff.mpr fun _ _=>Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _);have e:(m.factorial:W)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
 unfold Z0;rw[prod_div_distrib,UV,<- exp_sum,show ∑ x:α,-(b*q x)=-b by rw[show ∑ x:α,-(b*q x)=-b*∑ x,q x by rw[J4];exact sC rfl fun _ _=>by ring,i,BF],show ∏ x:α,(b*q x)^(C x)=b^m*∏ x:α,(q x)^(C x) by
  rw[pC rfl fun _ _=>BC _ _ _,UV,prod_pow_eq_pow_sum,h],
  eq_div_of_mul_eq c d];field_simp[e,c]
lemma Zx {α:Type*} [Fintype α] {n m:ℕ} (d:n<=m) {q:α->W} (h:∑ x,q x=1) (e:(Fin n->α)->W) :∑ g:Fin m->α,(∏ i:Fin m,q (g i))*e (fun i=>g (Fin.castLE d i))=∑ f:Fin n->α,(∏ i:Fin n,q (f i))*e f:=by
 let c:Fin n ⊕ Fin (m-n) ≃ Fin m:=finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le d));let b:(Fin n->α)×(Fin (m-n)->α) ≃ (Fin m->α):=(Equiv.sumArrowEquivProdArrow (Fin n) (Fin (m-n)) α).symm.trans (Equiv.arrowCongr c (Equiv.refl α));rw[<- J7 b,T8];have k:∀ fI fR,(∏ i:Fin m,q (b (fI,fR) i))*e (fun i=>b (fI,fR) (Fin.castLE d i))=((∏ i,q (fI i))*e fI)*∏ j,q (fR j):=fun fI fR=>by
  rw[show (fun i:Fin n=>b (fI,fR) (Fin.castLE d i))=fI from funext fun i=>by rw[show Fin.castLE d i=c (Sum.inl i) by ext;simp[c]];simp[b],show ∏ i:Fin m,q (b (fI,fR) i)=(∏ i,q (fI i))*∏ j,q (fR j) by rw[<- Equiv.prod_comp c,Fintype.prod_sum_type];simp[b]];ring
 simp_rw[k,<- J4];have l:∑ fR:Fin (m-n)->α,∏ j,q (fR j)=1:=by rw[<- Yn];simp[h]
 simp[l]
lemma Z4 {j c:Type*} {f:j->W} {g:c->W} {a b:W} (h:∀ x,0<=f x) (i:∀ y,0<=g y) (k:HasSum f a) (l:HasSum g b):HasSum (fun z:j×c=>f z.1*g z.2) (a*b):=by
 have d:Summable (fun x=>‖f x‖):=by simpa[norm_of_nonneg (h _)] using k.summable
 have e:Summable (fun y=>‖g y‖):=by simpa[norm_of_nonneg (i _)] using l.summable
 rw[<- k.tsum_eq,<- l.tsum_eq,tsum_mul_tsum_of_summable_norm d e];exact (summable_mul_of_summable_norm d e).hasSum
lemma Z7 {α:Type*}:∀ {L:ℕ} {f:Fin L->α->W} {a:Fin L->W},(∀ k x,0<=f k x)->(∀ k,HasSum (f k) (a k))->HasSum (fun y:Fin L->α=>∏ k,f k (y k)) (∏ k,a k)
 | 0,_,_,_,_=>by simp only[univ_eq_empty,prod_empty];exact hasSum_unique _
 | L+1,f,a,hf0,hf=>by
  rw[<- Equiv.hasSum_iff (Fin.consEquiv (fun _:Fin (L+1)=>α)),TG]
  exact (Z4 (hf0 0) (fun y=>ZR fun k _=>hf0 k.succ (y k)) (hf 0) (Z7 (fun k=>hf0 k.succ) (fun k=>hf k.succ))).congr_fun fun z=>by
   simp only[Function.comp_apply,TG,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
lemma Zy {α:Type*}:∀ {L:ℕ} {P₀ P₁:Fin L->α->W},(∀ k x,0<=P₀ k x)->(∀ k x,0<=P₁ k x)->(∀ k,HasSum (P₀ k) 1)->(∀ k,HasSum (P₁ k) 1)->Summable (fun y:Fin L->α=>|∏ k,P₁ k (y k)-∏ k,P₀ k (y k)|)/\(∑' y:Fin L->α,|∏ k,P₁ k (y k)-∏ k,P₀ k (y k)|)<=∑ k:Fin L,∑' x:α,|P₁ k x-P₀ k x|
 | 0,_,_,_,_,_,_=>by simp only[univ_eq_empty,prod_empty,Bn,Bg,sum_empty];exact⟨summable_zero,by simp⟩
 | L+1,P₀,P₁,h0,h1,hs0,hs1=>by
  have hsa:Summable (fun y:Fin (L+1)->α=>|∏ k,P₁ k (y k)-∏ k,P₀ k (y k)|):=Summable.of_nonneg_of_le (fun _=>aN _) (fun y=>(By _ _).trans_eq <| by
    rw[aO (ZR fun k _=>h1 k (y k)),aO (ZR fun k _=>h0 k (y k))])
    ((Z7 h1 hs1).summable.add (Z7 h0 hs0).summable)
  obtain⟨l,o⟩:=Zy (fun k=>h0 k.succ) (fun k=>h1 k.succ) (fun k=>hs0 k.succ) (fun k=>hs1 k.succ);have i:Summable (fun x:α=>|P₁ 0 x-P₀ 0 x|):=Summable.of_nonneg_of_le (fun _=>aN _) (fun x=>(By _ _).trans_eq <| by rw[aO (h1 0 x),aO (h0 0 x)]) ((hs1 0).summable.add (hs0 0).summable);have j:HasSum (fun y:Fin L->α=>∏ k,P₁ k.succ (y k)) 1:=(by simpa using Z7 (fun k=>h1 k.succ) (fun k=>hs1 k.succ));have q:=Z4 (fun _=>aN _) (fun y=>ZR fun k _=>h1 k.succ (y k)) i.hasSum j;have r:=Z4 (h0 0) (fun _=>aN _) (hs0 0) l.hasSum;refine⟨hsa,?_⟩;let e:=Fin.consEquiv (fun _:Fin (L+1)=>α);rw[<- Equiv.tsum_eq e]
  have hb:(∑' z:α×(Fin L->α),|∏ k,P₁ k (e z k)-∏ k,P₀ k (e z k)|)<=(∑' x,|P₁ 0 x-P₀ 0 x|)*1+1*(∑' y:Fin L->α,|∏ k,P₁ k.succ (y k)-∏ k,P₀ k.succ (y k)|):=(((Equiv.summable_iff e).mpr hsa).tsum_le_tsum (fun z=>by
    simp only[e,TG];set d:=P₁ 0 z.1;set b:=P₀ 0 z.1;set c:=∏ k,P₁ k.succ (z.2 k);set h:=∏ k,P₀ k.succ (z.2 k)
    calc |d*c-b*h| = |(d-b)*c+b*(c-h)|:=by ring_nf
     _ <= |d-b| * |c| + |b| * |c-h|:=(B7 _ _).trans_eq (by rw[Bz,Bz])
     _ = |d-b| * c+b * |c-h|:=by rw[aO (ZR fun k _=>h1 k.succ (z.2 k)),aO (h0 0 z.1)])
    (q.summable.add r.summable)).trans_eq (q.add r).tsum_eq
  calc _ <=(∑' x,|P₁ 0 x-P₀ 0 x|)+∑' y:Fin L->α,|∏ k,P₁ k.succ (y k)-∏ k,P₀ k.succ (y k)|:=by linarith
   _ <=(∑' x,|P₁ 0 x-P₀ 0 x|)+∑ k:Fin L,∑' x,|P₁ k.succ x-P₀ k.succ x|:=Ba BI o
   _=∑ k:Fin (L+1),∑' x,|P₁ k x-P₀ k x|:=(Fin.sum_univ_succ fun k:Fin (L+1)=>∑' x,|P₁ k x-P₀ k x|).symm
lemma Y4 {α:Type*} [Fintype α] [DecidableEq α] {f:(α->ℕ)->W} (h:Summable f) :∑' C:α->ℕ,f C=∑' m:ℕ,∑ C∈ZP α m,f C:=by
 let e:=Equiv.sigmaFiberEquiv (fun C:α->ℕ=>∑ x:α,C x);rw[<- Equiv.tsum_eq e]
 have b:∀ m,Summable (fun C:{C:α->ℕ // ∑ x,C x=m}=>(f∘e) ⟨m,C⟩):=fun m=>haveI:Fintype {C:α->ℕ // ∑ x,C x=m}:=Fintype.ofEquiv (ZP α m) (Equiv.subtypeEquivRight fun _=>Zd)
  Summable.of_finite
 change ∑' c,(f∘e) c=_;rw[((Equiv.summable_iff e).mpr h).tsum_sigma' b]
 exact tsum_congr fun m=>by
  have d:(fun C:{C:α->ℕ // ∑ x,C x=m}=>(f∘e) ⟨m,C⟩)=fun C=>f C.1:=rfl;rw[d,<- Equiv.tsum_eq (Equiv.subtypeEquivRight fun _=>Zd),tsum_fintype];exact sum_coe_sort _ _
lemma Y5 {D:ℕ} {J:Type} [Fintype J] (w θ:Bool->J->W) (h0:∀ s j,0<=w s j) (h7:∀ s,∑ j,w s j=1) (h8:∀ s j,|θ s j| <= 1) (h9:∀ r ≤ D,∑ j,w true j*(θ true j)^r=∑ j,w false j*(θ false j)^r) {c e:W} (q:0<c) (h1:0<=e) (heta1:e<=1) (hd:c*e^2<=(D:W)/8) :(∑' uv:ℕ×ℕ,|(∑ j,w true j*Z0 (c/2*(1+e*θ true j)) uv.1*Z0 (c/2*(1-e*θ true j)) uv.2)-(∑ j,w false j*Z0 (c/2*(1+e*θ false j)) uv.1*Z0 (c/2*(1-e*θ false j)) uv.2)|)<=(1/2:W)^(D/2):=by
 let i:ℕ×ℕ->W:=fun uv=>Z0 (c/2) uv.1*Z0 (c/2) uv.2;let R:Bool->ℕ×ℕ->W:=fun s uv=>∑ j,w s j*(1+e*θ s j)^uv.1*(1-e*θ s j)^uv.2;let P:Bool->ℕ×ℕ->W:=fun s uv=>∑ j,w s j*Z0 (c/2*(1+e*θ s j)) uv.1*Z0 (c/2*(1-e*θ s j)) uv.2;have l:∀ uv,0<=i uv:=fun uv=>mN (Z1 (by positivity) uv.1) (Z1 (by positivity) uv.2);have o:HasSum i 1:=by simpa[i] using Z4 (Z1 (by positivity)) (Z1 (by positivity)) (Z5 (c/2)) (Z5 (c/2))
 have k:∀ s j,0<=1+e*θ s j/\0<=1-e*θ s j:=fun s j=>by
  have:|e*θ s j| <= 1:=(by rw[Bz,aO h1];nlinarith[h8 s j]);exact⟨by linarith[(BH.mp this).1],by linarith[(BH.mp this).2]⟩
 have hf:∀ s uv,P s uv=i uv*R s uv:=fun s uv=>by
  simp only[P,R,i,J4];refine sC rfl fun j _=>?_;unfold Z0;rw[BC,BC];have he:exp (-(c/2*(1+e*θ s j)))*exp (-(c/2*(1-e*θ s j)))=exp (-(c/2))*exp (-(c/2)):=by rw[<- exp_add,<- exp_add];congr 1;ring
  calc w s j*_*_=w s j*(exp (-(c/2*(1+e*θ s j)))*exp (-(c/2*(1-e*θ s j)))) *
     ((c/2)^uv.1*(c/2)^uv.2)/((uv.1.factorial:W)*(uv.2.factorial:W))*((1+e*θ s j)^uv.1*(1-e*θ s j)^uv.2):=by ring
   _ =_:=by rw[he];ring
 have hg:∀ s uv,0<=P s uv:=fun s uv=>sN fun j _=>mN (mN (h0 s j) (Z1 (mN (by positivity) (k s j).1) uv.1)) (Z1 (mN (by positivity) (k s j).2) uv.2);have hh:∀ s,HasSum (P s) 1:=fun s=>by
  have hj:∀ j∈(univ:Finset J),HasSum (fun uv:ℕ×ℕ=>w s j*Z0 (c/2*(1+e*θ s j)) uv.1*Z0 (c/2*(1-e*θ s j)) uv.2) (w s j):=fun j _=>by
   rw[show w s j=w s j*(1*1) by ring]
   exact ((Z4 (Z1 (mN (dN q.le (by norm_num)) (k s j).1))
    (Z1 (mN (dN q.le (by norm_num)) (k s j).2))
    (Z5 (c/2*(1+e*θ s j))) (Z5 (c/2*(1-e*θ s j)))).mul_left (w s j)).congr_fun fun uv=>by ring
  simpa only[P,h7 s] using hasSum_sum hj
 have y:∀ uv,|P true uv-P false uv| = i uv * |R true uv-R false uv|:=fun uv=>by
  rw[hf true,hf false,<- mul_sub,Bz,aO (l uv)]
 have hi:Summable (fun uv=>i uv * |R true uv-R false uv|):=Summable.of_nonneg_of_le (fun uv=>mN (l uv) (aN _)) (fun uv=>by rw[<- y];exact (By _ _).trans_eq (by rw[aO (hg true uv),aO (hg false uv)])) ((hh true).summable.add (hh false).summable);set x:=c*e^2;let I:Bool->Bool->W:=fun d h=>∑ j₁,∑ j₂,w d j₁*w h j₂*exp (x*θ d j₁*θ h j₂);have h2:∀ d h,HasSum (fun uv:ℕ×ℕ=>i uv*(R d uv*R h uv)) (I d h):=fun d h=>by
  have hn:∀ j₁ j₂,HasSum (fun uv:ℕ×ℕ=>i uv*((1+e*θ d j₁)*(1+e*θ h j₂))^uv.1*((1-e*θ d j₁)*(1-e*θ h j₂))^uv.2) (exp (x*θ d j₁*θ h j₂)):=fun j₁ j₂=>by
   set a:=(1+e*θ d j₁)*(1+e*θ h j₂);set b:=(1-e*θ d j₁)*(1-e*θ h j₂);have ha:HasSum (fun u=>Z0 (c/2) u*a^u) (exp (-(c/2))*exp ((c/2)*a)):=((Zw ((c/2)*a)).mul_left (exp (-(c/2)))).congr_fun fun u=>by unfold Z0;rw[BC (c/2) a u];ring
   have hb:HasSum (fun v=>Z0 (c/2) v*b^v) (exp (-(c/2))*exp ((c/2)*b)):=((Zw ((c/2)*b)).mul_left (exp (-(c/2)))).congr_fun fun v=>by unfold Z0;rw[BC (c/2) b v];ring
   have hm:=Z4 (fun u=>mN (Z1 (by positivity) u) (pO (mN (k d j₁).1 (k h j₂).1) u)) (fun v=>mN (Z1 (by positivity) v) (pO (mN (k d j₁).2 (k h j₂).2) v)) ha hb
   rw[show (exp (-(c/2))*exp ((c/2)*a))*(exp (-(c/2))*exp ((c/2)*b))=exp (x*θ d j₁*θ h j₂) by
    rw[<- exp_add,<- exp_add,<- exp_add];congr 1;simp only[a,b,x];ring] at hm
   exact hm.congr_fun fun uv=>by simp only[i];ring
  exact (hasSum_sum fun j₁ _=>hasSum_sum fun j₂ _=>(hn j₁ j₂).mul_left (w d j₁*w h j₂)).congr_fun fun uv=>by
   simp only[R];rw[sum_mul_sum,J4];refine sC rfl fun j₁ _=>?_;rw[J4];exact sC rfl fun j₂ _=>by rw[BC (1+e*θ d j₁),BC (1-e*θ d j₁)];ring
 have h3:HasSum (fun uv:ℕ×ℕ=>i uv*(R true uv-R false uv)^2) (I true true-2*I true false+I false false):=(((h2 true true).sub ((h2 true false).mul_left 2)).add (h2 false false)).congr_fun fun _=>by ring
 let M:Bool->ℕ->W:=fun s r=>∑ j,w s j*(θ s j)^r;have h5:∀ d h,HasSum (fun r:ℕ=>(x^r/(r.factorial:W))*(M d r*M h r)) (I d h):=fun d h=>(hasSum_sum fun j₁ _=>hasSum_sum fun j₂ _=>(Zw (x*θ d j₁*θ h j₂)).mul_left (w d j₁*w h j₂)).congr_fun fun r=>by
  simp only[M];rw[sum_mul_sum,J4];refine sC rfl fun j₁ _=>?_;rw[J4];exact sC rfl fun j₂ _=>by rw[BC (x*θ d j₁),BC x];ring
 have hk:∀ s r,|M s r| <= 1:=fun s r=>(UH _ _).trans <|
  (sL fun j _=>by rw[Bz,aO (h0 s j),abs_pow];nlinarith[h0 s j,JY (aN (θ s j)) (h8 s j) (n:=r)]).trans_eq (h7 s)
 have z:I true true-2*I true false+I false false<=4*(1/4:W)^(D+1)*exp (4*x):=by
  have h6:HasSum (fun r:ℕ=>(x^r/(r.factorial:W))*(M true r-M false r)^2) (I true true-2*I true false+I false false):=(((h5 true true).sub ((h5 true false).mul_left 2)).add (h5 false false)).congr_fun fun _=>by ring
  refine hasSum_le ?_ h6 ((Zw (4*x)).mul_left (4*(1/4:W)^(D+1)))
  intro r;by_cases ho:r<=D
  . dsimp only[M];rw[sub_eq_zero.mpr (h9 r ho),zero_pow two_ne_zero,Bs];positivity
  . have hq:(M true r-M false r)^2<=4:=by
     have:|M true r-M false r| <= 2:=(By _ _).trans (by linarith[hk true r,hk false r]);rw[<- BL];nlinarith[aN (M true r-M false r)]
    have hp:(1/4:W)^r<=(1/4:W)^(D+1):=pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega);have hr:x^r/(r.factorial:W)=(1/4:W)^r*((4*x)^r/(r.factorial:W)):=by
     rw[BC (4:W)];have h4:(1/4:W)^r*(4:W)^r=1:=by rw[<- BC];norm_num
     calc x^r/(r.factorial:W)=((1/4:W)^r*(4:W)^r)*x^r/(r.factorial:W):=by rw[h4,BG]
      _ =_:=by ring
    calc (x^r/(r.factorial:W))*(M true r-M false r)^2<=(x^r/(r.factorial:W))*4:=mL hq (by positivity)
     _ =4*(1/4:W)^r*((4*x)^r/(r.factorial:W)):=by rw[hr];ring
     _ <=4*(1/4:W)^(D+1)*((4*x)^r/(r.factorial:W)):=mR (by linarith) (by positivity)
 have hhalf:I true true-2*I true false+I false false<=((1/2:W)^(D/2))^2:=by
  have hs:exp (1/2)<=2:=by have:exp (1/2)^2<2^2:=(by rw[sq,<- exp_add,show (1/2:W)+1/2=1 by norm_num];exact lt_trans exp_one_lt_d9 (by norm_num));nlinarith[exp_pos (1/2)]
  calc _ <=(1/4:W)^D*exp (4*x):=by rw[show (4:W)*(1/4:W)^(D+1)=(1/4:W)^D by rw[pow_succ];ring] at z;exact z
   _ <=(1/4:W)^D*(2:W)^D:=mL ((exp_le_exp.mpr (show 4*x<=(D:W)*(1/2) by dsimp only[x];linarith[hd])).trans <| by rw[exp_nat_mul];exact Gw (exp_pos _).le hs D) (by positivity)
   _ =(1/2:W)^D:=by rw[<- BC];norm_num
   _ <=((1/2:W)^(D/2))^2:=by rw[<- BE,Bl (D/2) 2];exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le D 2)
 set t:=∑' uv,i uv * |R true uv-R false uv|;have hcs:t^2<=I true true-2*I true false+I false false:=by
  have hc:=((h3.sub (hi.hasSum.mul_left (2*t))).add (o.mul_left (t^2))).tsum_eq;have hnn:0<=(I true true-2*I true false+I false false)-2*t*t+t^2*1:=by
   rw[<- hc];exact tsum_nonneg fun uv=>by
    rw[show i uv*(R true uv-R false uv)^2-2*t*(i uv * |R true uv-R false uv|)+t^2*i uv=i uv*(|R true uv-R false uv| - t)^2 by rw[<- BL (R true uv-R false uv)];ring];exact mN (l uv) (sQ _)
  nlinarith
 have hl:(∑' uv,|P true uv-P false uv|)=t:=tsum_congr y;have ht:0<=t:=tsum_nonneg fun uv=>mN (l uv) (aN _);rw[hl];nlinarith[ht,show (0:W)<=(1/2:W)^(D/2) by positivity]
lemma Yc {L:ℕ} {J:Type} [Fintype J] (p f:J->W) (e:∑ j,p j=1) (h:∑ j,p j*f j=0) :∑ α:Fin L->J,(∏ k,p (α k))*(∑ k,f (α k))^2=(L:W)*∑ j,p j*(f j)^2:=by
 simp_rw[show ∀ α:Fin L->J,(∏ k,p (α k))*(∑ k,f (α k))^2=∑ k₁,∑ k₂,(∏ k,p (α k))*(f (α k₁)*f (α k₂)) from fun α=>by rw[sq,sum_mul_sum,J4];exact sC rfl fun _ _=>J4 ..];rw[GO];simp_rw[GO (s:=univ (α:=Fin L->J))];have i:∀ k₁ k₂:Fin L,∑ α:Fin L->J,(∏ k,p (α k))*(f (α k₁)*f (α k₂))=if k₁=k₂ then ∑ j,p j*(f j)^2 else 0:=fun k₁ k₂=>by
  by_cases b:k₁=k₂
  . subst b;simp only[↓reduceIte];let g:Fin L->J->W:=fun k j=>if k=k₁ then p j*(f j)^2 else p j
    simp_rw[show ∀ α:Fin L->J,(∏ k,p (α k))*(f (α k₁)*f (α k₁))=∏ k,g k (α k) from fun α=>by
     rw[<- Yd univ (fun k=>p (α k)) (mU k₁),<- Yd univ (fun k=>g k (α k)) (mU k₁),pC rfl fun k c=>BP (T4 c)];simp only[g,↓reduceIte];ring]
    rw[<- Yn,<- Yd univ _ (mU k₁),Yt fun k c=>by simp only[g,BP (T4 c),e],BF];simp[g]
  . simp only[BP b];let g:Fin L->J->W:=fun k j=>if k=k₁ then p j*f j else if k=k₂ then p j*f j else p j
    simp_rw[show ∀ α:Fin L->J,(∏ k,p (α k))*(f (α k₁)*f (α k₂))=∏ k,g k (α k) from fun α=>by
     have d:k₂∈univ.erase k₁:=mem_erase.mpr ⟨Ne.symm b,mU k₂⟩
     rw[<- Yd univ (fun k=>p (α k)) (mU k₁),<- Yd _ (fun k=>p (α k)) d,
      <- Yd univ (fun k=>g k (α k)) (mU k₁),<- Yd _ (fun k=>g k (α k)) d,
      pC rfl fun k c=>(show g k (α k)=p (α k) by simp only[g,BP (T4 (mem_of_mem_erase c)),BP (T4 c)]).symm]
     simp only[g,↓reduceIte,BP (Ne.symm b)];ring]
    rw[<- Yn];exact prod_eq_zero (mU k₁) (by simp[g,h])
 simp_rw[i];simp
set_option maxHeartbeats 400000 in
lemma ZQ {L n D:ℕ} {J:Type} [Fintype J] [DecidableEq J] (hL:1<=L) (hn:16<=n) (w θ:Bool->J->W) (h7:∀ s j,0<=w s j) (hc:∀ s,∑ j,w s j=1) (ho:∀ s j,|θ s j| <= 1) (jf:∀ r ≤ D,∑ j,w true j*(θ true j)^r=∑ j,w false j*(θ false j)^r) (g:W) (hg0:0<g) (jg:g<=(∑ j,w true j * |θ true j|)-(∑ j,w false j * |θ false j|)) (j5:128<=(L:W)*g^2) (k3:4*(L:W)<=(2:W)^(D/2)) (c γ:Fin L->W) (h5:∀ k,0<c k) (jh:∑ k,c k<=1) (hj:∀ k,0 ≤ γ k) (hw:∀ k,2*γ k<=c k) (ji:∀ k,8*(n:W)*(γ k)^2/c k<=(D:W)/8) (cA:W) (j6:0<cA) (h:(Fin n->Ze L)->W) :(1/16:W)*(cA*(L:W)*g)<=(1/2:W)*(∑ α:Fin L->J,(∏ k,w false (α k))*∑ f:Fin n->Ze L,(∏ i,bW c γ (fun k=>θ false (α k)) (f i)) * |h f-(cA*∑ k,|θ false (α k)|)|)+(1/2:W)*(∑ α:Fin L->J,(∏ k,w true (α k))*∑ f:Fin n->Ze L,(∏ i,bW c γ (fun k=>θ true (α k)) (f i)) * |h f-(cA*∑ k,|θ true (α k)|)|):=by
 have j7:(0:W)<L:=by exact_mod_cast (by omega:0<L)
 have hn0:(0:W)<n:=by exact_mod_cast (by omega:0<n)
 let q:Bool->(Fin L->J)->Ze L->W:=fun s α=>bW c γ (fun k=>θ s (α k));have jj:∀ s α x,0<=q s α x:=fun s α=>Zs jh hj hw (fun k=>ho s (α k));have j8:∀ s α,∑ x,q s α x=1:=fun s α=>Zm _ _ _;have jk:∀ s,∑ α:Fin L->J,∏ k,w s (α k)=1:=fun s=>by rw[<- Yn];simp[hc s]
 have ht:∀ s α,∑ f:Fin n->Ze L,∏ i,q s α (f i)=1:=fun s α=>by rw[<- Yn];simp[j8 s α]
 let μ:Bool->W:=fun s=>∑ j,w s j * |θ s j|;let T:Bool->(Fin L->J)->W:=fun s α=>cA*∑ k,|θ s (α k)|;let d:=cA*((L:W)*μ false+(L:W)*g/4);let e:=cA*((L:W)*μ true-(L:W)*g/4);let j9:=(d+e)/2;let Δ:=(e-d)/2;have hy:cA*(L:W)*g/4<=Δ:=(by have jl:g<=μ true-μ false:=jg;have h1:(L:W)*g/2<=(L:W)*(μ true-μ false)-(L:W)*g/2:=(by nlinarith[jl,j7]);have h2:e-d=cA*((L:W)*(μ true-μ false)-(L:W)*g/2):=(by simp only[d,e];ring);dsimp only[Δ];nlinarith[h1,h2,j6])
 have jn:0<Δ:=lT (by positivity) hy;let φ:(Fin n->Ze L)->W:=fun f=>if j9<=h f then 1 else 0;let l:Bool->W:=fun s=>∑ α:Fin L->J,(∏ k,w s (α k))*∑ f:Fin n->Ze L,(∏ i,q s α (f i))*φ f;let E:Bool->W:=fun s=>∑ α:Fin L->J,(∏ k,w s (α k))*∑ f:Fin n->Ze L,(∏ i,q s α (f i)) * |h f-T s α|;have h8:∀ (s:Bool) (P:(Fin L->J)->Prop),(∀ α,P α->(L:W)*g/4 < |(∑ k,|θ s (α k)|)-(L:W)*μ s|)->∑ α:Fin L->J,(∏ k,w s (α k))*(if P α then 1 else 0)<=1/8:=fun s P hP=>by
  have hm:∑ j,w s j*(|θ s j| - μ s)=0:=(by simp_rw[mul_sub];rw[sD,<- J5,hc s,BG,Bn]);have jo:0<=μ s:=sN fun j _=>mN (h7 s j) (aN _);have jp:μ s<=1:=(sL fun j _=>mL (ho s j) (h7 s j)).trans_eq (by simp[hc s]);have hv1:∑ j,w s j*(|θ s j| - μ s)^2<=1:=(sL fun j _=>(mL (show (|θ s j| - μ s)^2<=1 by nlinarith[ho s j,aN (θ s j),jo,jp]) (h7 s j)).trans_eq (BF _)).trans_eq (hc s);have jq:∑ α:Fin L->J,(∏ k,w s (α k))*(∑ k,(|θ s (α k)| - μ s))^2<=L:=by rw[Yc (w s) _ (hc s) hm];nlinarith
  have h1:((L:W)*g/4)^2*∑ α:Fin L->J,(∏ k,w s (α k))*(if P α then 1 else 0)<=L:=by
   rw[J4];refine (sL fun α _=>?_).trans jq;rw[show ((L:W)*g/4)^2*((∏ k,w s (α k))*(if P α then 1 else 0))=(∏ k,w s (α k))*((if P α then 1 else 0)*((L:W)*g/4)^2) by ring];refine mL ?_ (ZR fun k _=>h7 s (α k))
   split_ifs with hp
   . rw[BG,show ∑ k,(|θ s (α k)| - μ s)=(∑ k,|θ s (α k)|)-(L:W)*μ s by rw[sD,Gq,card_univ,Gu,JH],<- BL ((∑ k,|θ s (α k)|)-(L:W)*μ s)];exact Gw (by positivity) (hP α hp).le 2
   . rw[Br];exact sQ _
  exact le_of_mul_le_mul_left (by nlinarith[j5,j7]) (by positivity:0<((L:W)*g/4)^2)
 let he:=∑ α:Fin L->J,(∏ k,w false (α k))*(if d<T false α then 1 else 0);let hi:=∑ α:Fin L->J,(∏ k,w true (α k))*(if T true α<e then 1 else 0);have jr:he<=1/8:=h8 false _ fun α ha=>by
  have:=lt_of_mul_lt_mul_left ha j6.le;exact lT (by linarith) (aS _)
 have js:hi<=1/8:=h8 true _ fun α ha=>by
  have:=lt_of_mul_lt_mul_left ha j6.le;exact lT (by linarith) (B8 _)
 have k4:Δ*(l false-he)<=E false:=by
  have jb:Δ*(l false-he)=∑ α:Fin L->J,(∏ k,w false (α k))*∑ f:Fin n->Ze L,(∏ i,q false α (f i))*(Δ*(φ f-if d<T false α then 1 else 0)):=by
   have hb:he=∑ α:Fin L->J,(∏ k,w false (α k))*∑ f:Fin n->Ze L,(∏ i,q false α (f i))*(if d<T false α then 1 else 0):=sC rfl fun α _=>by rw[<- J5,ht false α,BG]
   rw[hb];dsimp only[l];rw[<- sD,J4];refine sC rfl fun α _=>?_;rw[<- mul_sub,<- Be,Bl Δ,Be,<- sD,J4];congr 1;exact sC rfl fun _ _=>by ring
  rw[jb];refine sL fun α _=>mL (sL fun f _=>mL ?_ (ZR fun i _=>jj false α (f i))) (ZR fun k _=>h7 false (α k))
  dsimp only[φ];by_cases hb:d<T false α <;> simp only[hb,↓reduceIte,Bo] <;> split_ifs with hf
  . simp
  . nlinarith[aN (h f-T false α)]
  . rw[BF];exact (show Δ<=h f-T false α by dsimp only[Δ,j9] at hf ⊢;linarith).trans (aS _)
  . rw[Bs];exact aN _
 have k5:Δ*(1-l true-hi)<=E true:=by
  have jb:Δ*(1-l true-hi)=∑ α:Fin L->J,(∏ k,w true (α k))*∑ f:Fin n->Ze L,(∏ i,q true α (f i))*(Δ*(1-φ f-if T true α<e then 1 else 0)):=by
   have h1:(1:W)=∑ α:Fin L->J,(∏ k,w true (α k))*∑ f:Fin n->Ze L,(∏ i,q true α (f i))*1:=(by simp[ht true,jk true]);have hb:hi=∑ α:Fin L->J,(∏ k,w true (α k))*∑ f:Fin n->Ze L,(∏ i,q true α (f i))*(if T true α<e then 1 else 0):=sC rfl fun α _=>by rw[<- J5,ht true α,BG]
   conv_lhs=>rw[h1,hb]
   dsimp only[l];rw[<- sD,<- sD,J4];refine sC rfl fun α _=>?_;rw[<- mul_sub,<- mul_sub,<- Be,Bl Δ,Be,<- sD,<- sD,J4];congr 1;exact sC rfl fun _ _=>by ring
  rw[jb];refine sL fun α _=>mL (sL fun f _=>mL ?_ (ZR fun i _=>jj true α (f i))) (ZR fun k _=>h7 true (α k))
  dsimp only[φ];by_cases hb:T true α<e <;> simp only[hb,↓reduceIte,Bo] <;> split_ifs with hf
  . nlinarith[aN (h f-T true α)]
  . simp
  . simp
  . rw[Bo,BF];exact (show Δ<=T true α-h f by dsimp only[Δ,j9] at hf ⊢;linarith).trans (by rw[JK];exact aS _)
 have k6:l true-l false<=1/7:=by
  let Λ:W:=2*(n:W);let ψ:(Ze L->ℕ)->W:=fun C=>let m:=∑ x,C x;if hmn:n<=m then (1/((Z3 m C).card:W))*∑ g∈Z3 m C,φ (fun i=>g (Fin.castLE hmn i)) else 0;have j0:∀ C,0 ≤ ψ C:=fun C=>by
   dsimp only[ψ];split_ifs
   . exact mN (by positivity) (sN fun _ _=>by dsimp only[φ];split_ifs <;> norm_num)
   . rfl
  have j1:∀ C,ψ C<=1:=fun C=>by
   dsimp only[ψ];split_ifs with hmn
   . set m:=∑ x,C x;have k7:(0:W)<(Z3 m C).card:=by exact_mod_cast Zg (C:=C) (m:=m) rfl
     rw[one_div,inv_mul_le_iff₀ k7,BF]
     exact (sL fun g _=>show φ (fun i=>g (Fin.castLE hmn i))<=1 by dsimp only[φ];split_ifs <;> norm_num).trans_eq (by simp[m])
   . norm_num
  let pN:ℕ->W:=Z0 (Λ*(1-∑ k,c k));let pB:Bool->Fin L->ℕ×ℕ->W:=fun s k uv=>∑ j,w s j*Z0 ((2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s j)) uv.1*Z0 ((2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s j)) uv.2;let b:Bool->(Ze L->ℕ)->W:=fun s C=>∑ α:Fin L->J,(∏ k,w s (α k))*∏ x:Ze L,Z0 (Λ*q s α x) (C x);have jt:∀ s k j,Λ*(c k/2+γ k*θ s j)=(2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s j):=fun s k j=>by simp only[Λ];field_simp[(h5 k).ne']
  have ju:∀ s k j,Λ*(c k/2-γ k*θ s j)=(2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s j):=fun s k j=>by simp only[Λ];field_simp[(h5 k).ne']
  have j2:∀ s k j,0<=(2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s j):=fun s k j=>by rw[<- jt];exact mN (by positivity) (by nlinarith[(BH.mp (ho s j)).1,hj k,hw k])
  have j3:∀ s k j,0<=(2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s j):=fun s k j=>by rw[<- ju];exact mN (by positivity) (by nlinarith[(BH.mp (ho s j)).2,hj k,hw k])
  have hk:∀ u,0<=pN u:=fun u=>Z1 (mN (by positivity) (by linarith)) u;have h9:∀ s k uv,0<=pB s k uv:=fun s k uv=>sN fun j _=>mN (mN (h7 s j) (Z1 (j2 s k j) uv.1)) (Z1 (j3 s k j) uv.2);have hv:∀ s k,HasSum (pB s k) 1:=fun s k=>by
   have h:=hasSum_sum fun j (_:j∈univ)=>((Z4 (Z1 (j2 s k j)) (Z1 (j3 s k j)) (Z5 _) (Z5 _)).mul_left (w s j)).congr_fun (fun _=>Be _ _ _);simpa[pB,hc s] using h
  let eI:(Ze L->ℕ) ≃ ℕ×(Fin L->ℕ×ℕ):=⟨fun C=>(C none,fun k=>(C (some (k,false)),C (some (k,true)))),fun p=>fun | none=>p.1 | some (k,false)=>(p.2 k).1 | some (k,true)=>(p.2 k).2,fun C=>by funext x;rcases x with _ | ⟨k,_ | _⟩ <;> rfl,fun ⟨_,_⟩=>Prod.ext rfl (funext fun _=>Prod.ext rfl rfl)⟩
  have jd:∀ s C,b s C=pN (eI C).1*∏ k,pB s k ((eI C).2 k):=fun s C=>by
   simp only[b,pN,pB,eI,GQ]
   simp_rw[show ∀ α:Fin L->J,(∏ k,w s (α k))*∏ x:Ze L,Z0 (Λ*q s α x) (C x)=Z0 (Λ*(1-∑ k,c k)) (C none)*∏ k,(w s (α k)*Z0 ((2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s (α k))) (C (some (k,false)))*Z0 ((2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s (α k))) (C (some (k,true)))) from fun α=>by
    rw[Fintype.prod_option,Fintype.prod_prod_type];simp only[Fintype.prod_bool,q,bW,jt,ju]
    rw[<- Be,Bl (∏ k,w s (α k)),Be,<- UV];congr 1;exact pC rfl fun _ _=>by ring,<- J4]
   congr 1;exact (Yn (fun (k:Fin L) (j:J)=>w s j*Z0 ((2*(n:W)*c k)/2*(1+(2*γ k/c k)*θ s j)) (C (some (k,false)))*Z0 ((2*(n:W)*c k)/2*(1-(2*γ k/c k)*θ s j)) (C (some (k,true))))).symm
  have o:∀ s,HasSum (b s) 1:=fun s=>by
   rw[<- Equiv.hasSum_iff eI.symm];have k9:HasSum (fun y:Fin L->ℕ×ℕ=>∏ k,pB s k (y k)) 1:=(by simpa using Z7 (h9 s) (hv s));have hm:=Z4 hk (fun y=>ZR fun k _=>h9 s k (y k)) (Z5 _) k9;rw[BF] at hm;exact hm.congr_fun fun z=>by simp only[Function.comp_apply,jd,Equiv.apply_symm_apply]
  have hl:∀ s C,0<=b s C:=fun s C=>by rw[jd];exact mN (hk _) (ZR fun k _=>h9 s k _)
  have v:∀ s,Summable (fun C=>b s C*ψ C):=fun s=>Summable.of_nonneg_of_le (fun C=>mN (hl s C) (j0 C)) (fun C=>by nlinarith[hl s C,j1 C]) (o s).summable;let tP:=∑' m:ℕ,if n<=m then Z0 Λ m else 0;have j4:∀ s,∑' C,b s C*ψ C=tP*l s:=fun s=>by
   rw[Y4 (v s)];have jw:∀ m,∑ C∈ZP (Ze L) m,b s C*ψ C=(if n<=m then Z0 Λ m else 0)*l s:=fun m=>by
    by_cases hmn:n<=m
    . simp only[hmn,↓reduceIte]
      have kb:∀ C∈ZP (Ze L) m,b s C*ψ C=∑ α,(∏ k,w s (α k))*(Z0 Λ m*∑ g∈Z3 m C,(∏ i,q s α (g i))*φ (fun i=>g (Fin.castLE hmn i))):=fun C hC=>by
       have hx:=Zd.mp hC;have kc:((Z3 m C).card:W)≠0:=by exact_mod_cast (Zg hx).ne'
       have jx:ψ C=(1/((Z3 m C).card:W))*∑ g∈Z3 m C,φ (fun i=>g (Fin.castLE hmn i)):=by
        have je:∀ {m'} (_:m'=m) (h':n<=m'),(1/((Z3 m' C).card:W))*∑ g∈Z3 m' C,φ (fun i=>g (Fin.castLE h' i))=(1/((Z3 m C).card:W))*∑ g∈Z3 m C,φ (fun i=>g (Fin.castLE hmn i)):=by rintro _ rfl _;rfl
        dsimp only[ψ];split_ifs with h1
        . exact je hx h1
        . exact absurd (hx.symm ▸ hmn) h1
       rw[jx];simp only[b,J5];refine sC rfl fun α _=>?_;rw[Y3 (j8 s α) hx]
       calc (∏ k,w s (α k))*(Z0 Λ m*((Z3 m C).card:W)*∏ x,(q s α x)^(C x))*((1/((Z3 m C).card:W))*∑ g∈Z3 m C,φ (fun i=>g (Fin.castLE hmn i)))
         = (∏ k,w s (α k))*(Z0 Λ m*∑ g∈Z3 m C,(∏ x,(q s α x)^(C x))*φ (fun i=>g (Fin.castLE hmn i))):=by rw[<- J4];field_simp[kc]
        _ =_:=by congr 2;exact sC rfl fun g hg=>by rw[Yb hg]
      rw[sC rfl kb,GO];dsimp only[l];rw[J4];exact sC rfl fun α _=>by rw[<- J4,<- J4,ZA,Zx hmn (j8 s α)];ring
    . simp only[hmn,↓reduceIte,Br];exact sum_eq_zero fun C hC=>by rw[show ψ C=0 by simp only[ψ,Zd.mp hC,hmn,↓reduceDIte],Bs]
   simp_rw[jw,tsum_mul_right];rfl
  have jy:Summable (fun C=>|b true C-b false C|):=Summable.of_nonneg_of_le (fun _=>aN _) (fun C=>(By _ _).trans_eq (by rw[aO (hl true C),aO (hl false C)])) ((o true).summable.add (o false).summable);have jz:tP*(l true-l false)<=(1/2:W)*∑' C,|b true C-b false C|:=by
   have h1:Summable (fun C=>(b true C-b false C)*ψ C):=((v true).sub (v false)).congr fun _=>by ring
   have h2:Summable (fun C=>(1/2:W)*(b true C-b false C)):=((o true).summable.sub (o false).summable).mul_left (1/2);have hz:∑' C,(1/2:W)*(b true C-b false C)=0:=by rw[tsum_mul_left,((o true).sub (o false)).tsum_eq];ring
   rw[mul_sub,<- j4 true,<- j4 false,<- (v true).tsum_sub (v false),show (∑' C,(b true C*ψ C-b false C*ψ C))=∑' C,((b true C-b false C)*ψ C-(1/2:W)*(b true C-b false C)) by
    rw[h1.tsum_sub h2,hz,Bo];exact tsum_congr fun _=>by ring,<- tsum_mul_left]
   exact (h1.sub h2).tsum_le_tsum (fun C=>by
    have hh:|ψ C-1/2| <= 1/2:=BH.mpr ⟨by linarith[j0 C],by linarith[j1 C]⟩
    calc (b true C-b false C)*ψ C-(1/2:W)*(b true C-b false C)=(b true C-b false C)*(ψ C-1/2):=by ring
     _ <= |b true C-b false C| * |ψ C-1/2|:=(aS _).trans_eq (Bz _ _)
     _ <=(1/2:W) * |b true C-b false C|:=by nlinarith[aN (b true C-b false C)]) (jy.mul_left (1/2))
  have kd:(∑' C,|b true C-b false C|)<=1/4:=by
   obtain⟨kf,kg⟩:=Zy (h9 false) (h9 true) (hv false) (hv true);have k0:(∑' C,|b true C-b false C|)=∑' y:Fin L->ℕ×ℕ,|∏ k,pB true k (y k)-∏ k,pB false k (y k)|:=(by rw[<- Equiv.tsum_eq eI.symm];have hm:=Z4 hk (fun _=>aN _) (Z5 _) kf.hasSum;rw[BG] at hm;rw[<- hm.tsum_eq];exact tsum_congr fun z=>by simp only[jd,Equiv.apply_symm_apply];rw[<- mul_sub,Bz,aO (hk z.1)])
   rw[k0];have ke:∀ k:Fin L,(∑' uv,|pB true k uv-pB false k uv|)<=1/(4*(L:W)):=fun k=>
    (Y5 w θ h7 hc ho jf (by have:=h5 k;positivity) (dN (by linarith[hj k]) (h5 k).le)
     ((Bc (h5 k)).mpr (hw k)) (by rw[show (2*(n:W)*c k)*(2*γ k/c k)^2=8*(n:W)*(γ k)^2/c k by field_simp[(h5 k).ne'];ring];exact ji k)).trans
     (by rw[show (1/2:W)^(D/2)=1/(2:W)^(D/2) by rw[one_div,inv_pow,one_div]];exact one_div_le_one_div_of_le (by positivity) k3)
   calc _<=∑ k:Fin L,∑' uv,|pB true k uv-pB false k uv|:=kg
    _<=∑ _:Fin L,(1/(4*(L:W))):=sL fun k _=>ke k
    _ =1/4:=by simp;field_simp[j7.ne']
  have k1:(7/8:W)<=tP:=Y2 hn
  by_cases hp:0<=l true-l false
  . have:(7/8:W)*(l true-l false)<=1/8:=(mR k1 hp).trans (jz.trans (by linarith[kd]));linarith
  . linarith
 have h1:(17/224:W)*(cA*(L:W)*g)<=(1/2:W)*E false+(1/2:W)*E true:=by
  have h2:(cA*(L:W)*g/4)*(17/28:W)<=Δ*(17/28:W):=by linarith[hy]
  have k2:Δ*(1-he-hi-(l true-l false))<=E false+E true:=by rw[show Δ*(1-he-hi-(l true-l false))=Δ*(l false-he)+Δ*(1-l true-hi) by ring];exact Ba k4 k5
  have h3:Δ*(17/28:W)<=E false+E true:=(mL (by linarith[jr,js,k6]) jn.le).trans k2;linarith
 nlinarith[show 0<cA*(L:W)*g by positivity]
lemma ZE {p:W} (hp:1<=p) {cr:W} {d n m L c:ℕ} (hd:0<d) (h6:16<=n) (hL:1<=L) (e:1<=c) (h4Lp:4*(L:W)<=(2:W)^(2*c)) (hc:128<=(L:W)*(1/(48*(c:W)))^2) (ho:((16:W)^p)^L*((4*c+1:ℕ):W)<=4*(n:W)) (hrate:cr*rate n<=sqrt ((L:W)*((4*c+1:ℕ):W)/(n:W))*(1/(48*(c:W)))) {b:W} (hb:0<b):ofReal ((cr/(256*(4:W)^p))*b*rate n)<=minimaxRisk d n m p b:=by
 have h4:0<p:=by linarith
 have he:(0:W)<n:=by exact_mod_cast (lT (by norm_num) h6)
 have hf:(0:W)<L:=by exact_mod_cast (lT GW hL)
 have hk0:(0:W)<c:=by exact_mod_cast (lT GW e)
 let D:=4*c+1;have hy:(0:W)<D:=by exact_mod_cast (show 0<D by omega)
 let κ:=Yo d hd p;have h7:κ≠⊤:=ne_top_of_le_ne_top one_ne_top (ZS d hd p h4);let u:=κ.toReal;have j:0<u:=toReal_pos (Yg d hd p h4).ne' h7;have h8:ofReal u=κ:=Te h7;let B:=b/u;have h1:0<B:=dP hb j;let q:=ZK p L;have v:∀ k,0<q k:=Yl p L;have w:∑ k,q k<=1:=(ZX hp L).trans (by norm_num);let r:Fin L->W:=fun k=>sqrt (q k*(D:W)/(64*(n:W)));have l:∀ k,0 ≤ r k:=fun _=>sqrt_nonneg _;have h0:∀ k,(r k)^2=q k*(D:W)/(64*(n:W)):=fun k=>sq_sqrt (by have:=v k;positivity);have hq:∀ k,8*(n:W)*(r k)^2/q k<=(D:W)/8:=fun k=>by
  rw[h0 k];apply le_of_eq;field_simp[(v k).ne',he.ne'];ring
 have o:∀ k,2*r k<=q k:=fun k=>by
  have hz:(1:W)<=(16:W)^p:=one_le_rpow (by norm_num) h4.le;have h9:(0:W)<(16:W)^p:=(by linarith);have j0:((16:W)^p)^k.val*(D:W)<=4*n:=(mR (pow_le_pow_right₀ hz (Bi k.isLt)) hy.le).trans ho;have hr:((16:W)^p)^k.val*(((16:W)^p)⁻¹)^k.val=1:=by rw[<- BC,mul_inv_cancel₀ h9.ne',one_pow]
  have hs:(D:W)<=16*n*q k:=le_of_mul_le_mul_left (by
   rw[show ((16:W)^p)^k.val*(16*n*q k)=4*n by
    dsimp only[q,ZK];calc _ =4*(n:W)*(((16:W)^p)^k.val*(((16:W)^p)⁻¹)^k.val):=by ring
     _ =4*n:=by rw[hr,BF]];exact j0) (pow_pos h9 k.val)
  have hsq:(2*r k)^2<=(q k)^2:=by have ht:(D:W)/(16*(n:W))<=q k:=(JW (by positivity)).mpr (by linarith[hs]);rw[BC,h0 k,show (2:W)^2*(q k*(D:W)/(64*n))=q k*((D:W)/(16*n)) by ring,sq];exact mL ht (v k).le
  nlinarith[l k,v k]
 let y:=(b/(16*(4:W)^p))*sqrt ((D:W)/((L:W)*(n:W)));have j1:(0:W)<(4:W)^p:=rP (by norm_num) p;have hu:0<y:=by dsimp only[y];positivity
 have hv:∀ k,u*(r k*(bB p B L k/4)^p)=y:=fun k=>by
  have hg:=Z2 (p:=p) h1 hL k;refine (sq_eq_sq₀ (mN j.le (mN (l k) (rN (dP hg (by norm_num)).le p))) hu.le).mp ?_
  have hd:((bB p B L k/4)^p)^2=(bB p B L k)^(2*p)/((4:W)^p)^2:=by rw[div_rpow hg.le (by norm_num),BD,<- rpow_natCast ((bB p B L k)^p) 2,<- rpow_mul hg.le];congr 2;push_cast;ring
  calc (u*(r k*(bB p B L k/4)^p))^2=u^2*(q k*(bB p B L k)^(2*p))*((D:W)/(64*n*((4:W)^p)^2)):=by rw[BC,BC,h0 k,hd];ring
   _ =(b/(16*(4:W)^p))^2*((D:W)/(L*n)):=by rw[Zr hp h1 hL k];dsimp only[B];field_simp[j.ne',j1.ne',hf.ne',he.ne'];ring
   _ =y^2:=by dsimp only[y];rw[BC,sq_sqrt (by positivity)]
 let hh:∀ (θ:Fin L->W),(∀ k,|θ k| <= 1)->TB W:=fun θ h2=>⟨dM (bW q r θ) (Z6 p B L),ZG _ _ (Zs w l o h2) (Zm _ _ _)⟩
 let hi:∀ (θ:Fin L->W),(∀ k,|θ k| <= 1)->{μ:TB (Point d) // criticalMoment p μ<=ofReal b}:=fun θ h2=>⟨Yj d hd (hh θ h2),by
  rw[Yp d hd p h4 (hh θ h2)];have j2:(ofReal (B^2))^(1/2:W)=ofReal B:=by rw[oP (sQ B) (by norm_num),<- rpow_natCast B 2,<- rpow_mul h1.le];norm_num
  calc κ*(∫⁻ x,(ofReal |x|)^(2*p) ∂((hh θ h2):Bv W))^(1/2:W)
    <= κ*(ofReal (B^2))^(1/2:W):=by gcongr;exact Y8 hp h1 hL r θ l o h2
   _ =ofReal (u*B):=by rw[j2,<- h8,Y6 j.le]
   _ =ofReal b:=by dsimp only[B];rw[mul_div_cancel₀ b j.ne']⟩
 let h5:=hi 0 (fun _=>by simp)
 let z:Bool×(Fin L->Fin (4*c))->{μ:TB (Point d) // criticalMoment p μ<=ofReal b}:=fun a=>hi (fun k=>Zb c a.1 (a.2 k)) (fun k=>Zt c a.1 (a.2 k));let Pw:Bool×(Fin L->Fin (4*c))->W:=fun a=>(1/2:W)*∏ k,Zk c a.1 (a.2 k);have hk:∀ a,0<=Pw a:=fun ⟨s,α⟩=>mN (by norm_num) (ZR fun k _=>Ya c e s (α k));have j3:∑ a:Bool×(Fin L->Fin (4*c)),Pw a=1:=by
  rw[T8];have j4:∀ s,∑ α:Fin L->Fin (4*c),Pw (s,α)=1/2:=fun s=>by
   dsimp only[Pw];rw[<- J4,<- Yn];simp[Y0 c e s]
  simp_rw[j4];rw[Gt];norm_num
 have j5:∀ s α,(slicedPower p (z (s,α)).1 h5.1).toReal=y*∑ k,|Zb c s (α k)|:=fun s α=>by
  dsimp only[z,h5,hi];rw[Yq d hd p h4];change (κ*transportPower p (dM (bW q r (fun k=>Zb c s (α k))) (Z6 p B L)) (dM (bW q r 0) (Z6 p B L))).toReal=_;rw[Y9 hp h1 hL q r _ w l o (fun k=>Zt c s (α k)),<- h8,<- Y6 j.le,Tc (mN j.le (sN fun k _=>mN (mN (aN _) (l k)) (rN (dP (Z2 h1 hL k) (by norm_num)).le p))),J4,J4]
  exact sC rfl fun k _=>by have:=hv k;calc u*(|Zb c s (α k)| * r k*(bB p B L k/4)^p) = |Zb c s (α k)| * (u*(r k*(bB p B L k/4)^p)):=by ring
   _ =y * |Zb c s (α k)|:=by rw[this];ring
 refine Y1 h5 z Pw hk j3 _ fun S hS=>?_
 let h:(Fin n->Ze L)->W:=fun f=>S (fun i=>Y7 d hd (Z6 p B L (f i)));have j6:∀ s α,∫⁻ x,ofReal |S x-(slicedPower p (z (s,α)).1 h5.1).toReal| ∂Measure.pi (fun _:Fin n=>((z (s,α)).1:Bv (Point d)))=ofReal (∑ f:Fin n->Ze L,(∏ i,bW q r (fun k=>Zb c s (α k)) (f i)) * |h f-(y*∑ k,|Zb c s (α k)|)|):=fun s α=>by
  have hl:=Zs w l o (fun k=>Zt c s (α k));have j7:((z (s,α)).1:Bv (Point d))=dM (bW q r (fun k=>Zb c s (α k))) (Y7 d hd∘Z6 p B L):=Yr _ _ (Zc d hd);have j8:B0 (fun x:Fin n->Point d=>ofReal |S x-(y*∑ k,|Zb c s (α k)|)|):=oM.comp (UE.comp (hS.sub mC));rw[j5 s α,j7,ZU n _ _ hl (Zm _ _ _) j8]
  simp_rw[fun f=>show ofReal (∏ i,bW q r (fun k=>Zb c s (α k)) (f i))*ofReal |S (fun i=>(Y7 d hd∘Z6 p B L) (f i))-(y*∑ k,|Zb c s (α k)|)| =ofReal ((∏ i,bW q r (fun k=>Zb c s (α k)) (f i)) * |h f-(y*∑ k,|Zb c s (α k)|)|) by
   rw[<- Y6 (ZR fun i _=>hl (f i))];rfl]
  rw[<- oS fun f _=>mN (ZR fun i _=>hl (f i)) (aN _)]
 have hw:∑ a:Bool×(Fin L->Fin (4*c)),ofReal (Pw a)*∫⁻ x,ofReal |S x-(slicedPower p (z a).1 h5.1).toReal| ∂Measure.pi (fun _:Fin n=>((z a).1:Bv (Point d)))=ofReal ((1/2:W)*(∑ α:Fin L->Fin (4*c),(∏ k,Zk c false (α k))*∑ f:Fin n->Ze L,(∏ i,bW q r (fun k=>Zb c false (α k)) (f i)) * |h f-(y*∑ k,|Zb c false (α k)|)|)+(1/2:W)*(∑ α:Fin L->Fin (4*c),(∏ k,Zk c true (α k))*∑ f:Fin n->Ze L,(∏ i,bW q r (fun k=>Zb c true (α k)) (f i)) * |h f-(y*∑ k,|Zb c true (α k)|)|)):=by
  rw[sC rfl fun a _=>by rw[j6 a.1 a.2,<- Y6 (hk a)]];rw[<- oS fun ⟨s,α⟩ _=>mN (hk (s,α)) (sN fun f _=>mN (ZR fun i _=>Zs w l o (fun k=>Zt c s (α k)) (f i)) (aN _))];congr 1;rw[T8,Gt,Bm]
  congr 1 <;> (dsimp only[Pw];rw[J4];exact sC rfl fun _ _=>by ring)
 rw[hw];apply oL;have j9:=ZQ hL h6 (Zk c) (Zb c) (Ya c e) (Y0 c e) (Zt c) (ZD c e) (1/(48*(c:W))) (by positivity) (Ys c e) hc (by rwa [show D/2=2*c by dsimp only[D];omega])
  q r v w l o hq y hu h
 have ja:(cr/(256*(4:W)^p))*b*rate n<=(1/16:W)*(y*(L:W)*(1/(48*(c:W)))):=by
  have jb:sqrt ((D:W)/((L:W)*n))*L=sqrt ((L:W)*(D:W)/n):=by rw[show (L:W)*(D:W)/n=(L:W)^2*((D:W)/(L*n)) by field_simp[hf.ne',he.ne'],sqrt_mul (sQ _),sqrt_sq hf.le];ring
  rw[show (1/16:W)*(y*L*(1/(48*c)))=(b/(256*(4:W)^p))*(sqrt ((L:W)*(D:W)/n)*(1/(48*c))) by
   dsimp only[y];rw[show (1/16:W)*(b/(16*(4:W)^p)*sqrt ((D:W)/(L*n))*L*(1/(48*c)))=(b/(256*(4:W)^p))*((sqrt ((D:W)/(L*n))*L)*(1/(48*c))) by ring,jb]]
  calc (cr/(256*(4:W)^p))*b*rate n=(b/(256*(4:W)^p))*(cr*rate n):=by ring
   _ <=_:=by gcongr
 exact ja.trans j9
theorem lower_bound (p:W) (hp:1<=p) :∃ c:W,0<c/\∃ N₀:ℕ,∀ d n m:ℕ,0<d->3<=min n m->N₀<=min n m->∀ b:W,0<b->ENNReal.ofReal (c*b*rate (min n m))<=minimaxRisk d n m p b:=by
 rcases Zh p hp with ⟨cr,hcr,N₀,hN₀⟩
 have:(0:W)<(4:W)^p:=Real.rpow_pos_of_pos (by norm_num) p;refine⟨cr/(256*(4:W)^p),by positivity,N₀,fun d n m hd _ hN0 b hb=>?_⟩
 by_cases e:n<=m
 . rw[JR e] at hN0 ⊢
   rcases hN₀ n hN0 with ⟨L,k₀,hn16,hL,hk₀,h4L,hcheb,hblk,hrate⟩
   exact ZE hp hd hn16 hL hk₀ h4L hcheb hblk hrate hb
 . have h:m<=n:=le_of_not_ge e;rw[JE h] at hN0 ⊢;rw[Yi d n m p b]
   rcases hN₀ m hN0 with ⟨L,k₀,hm16,hL,hk₀,h4L,hcheb,hblk,hrate⟩
   exact ZE hp hd hm16 hL hk₀ h4L hcheb hblk hrate hb
end
end P_L
namespace P_U
open OMA.S_arxiv_2610_12740 MeasureTheory Finset Polynomial H
open Real (sqrt log exp cos sin)
open ENNReal (ofReal)
open Set (Ioi Ioo Ico Iic Ioc indicator)
open Nat (choose factorial)
open scoped ENNReal BigOperators
noncomputable section
abbrev U3 (h:ℕ):=Fin h->Bool
abbrev U4 (h:ℕ):=Fin h->ℝ
abbrev U5 (h:ℕ):=U4 h×U4 h
abbrev U6 {α:Type*} [MeasurableSpace α] (h:ℕ) (P:Measure α):=Measure.pi fun _:Fin h=>P
abbrev U7 {α:Type*} [MeasurableSpace α] (h:ℕ) (P Q:Measure α):=(U6 h P).prod (U6 h Q)
def Ya:ℕ->Polynomial W
 | 0 => 1
 | 1 => Polynomial.X
 | n+2 => 2*Polynomial.X*Ya (n+1)-Ya n
lemma V8 (n:ℕ) (θ:W) :(Ya n).eval (cos θ)=cos ((n:W)*θ):=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   match n with
   | 0 => simp[Ya]
   | 1 => simp[Ya]
   | m+2 =>
     simp only[Ya,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X];rw[ih (m+1) (by omega),ih m (by omega)];have hadd:=Real.cos_add (((m+1:ℕ):W)*θ) θ;have hsub:=Real.cos_sub (((m+1:ℕ):W)*θ) θ;have c:(((m+2:ℕ):W)*θ)=((m+1:ℕ):W)*θ+θ:=(by push_cast;ring);have d:((m:W)*θ)=((m+1:ℕ):W)*θ-θ:=(by push_cast;ring);rw[c,d];linarith
lemma V9 (n:ℕ) (x:W) :(Ya n).eval (-x)=(-1:W)^n*(Ya n).eval x:=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   match n with
   | 0 => simp[Ya]
   | 1 => simp[Ya]
   | m+2 =>
     simp only[Ya,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X];rw[ih (m+1) (by omega),ih m (by omega)];ring
lemma XD (n:ℕ):(Ya n).natDegree<=n:=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   match n with
   | 0 => simp[Ya]
   | 1 => simp[Ya]
   | m+2 =>
     simp only[Ya];refine Bh (Polynomial.natDegree_sub_le _ _) (BN ?_ ?_)
     . refine Bh (Polynomial.natDegree_mul_le) ?_
       have h2x:(2*Polynomial.X:Polynomial W).natDegree<=1:=by
         refine Bh (Polynomial.natDegree_mul_le) ?_
         simp
       have hm:=ih (m+1) (by omega);omega
     . exact Bh (ih m (by omega)) (by omega)
lemma YR {n j:ℕ} (c:n<j):(Ya n).coeff j=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (J8 (XD n) c)
lemma Vt (n:ℕ) :∑ j∈range (n+1),|(Ya n).coeff j| <= (3:W)^n:=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   match n with
   | 0 => simp[Ya]
   | 1 =>
     rw[T6,Finset.sum_range_one];simp[Ya]
   | m+2 =>
     have c:∀ j,|(Ya (m+2)).coeff j| <=2*(if j=0 then 0 else |(Ya (m+1)).coeff (j-1)|) + |(Ya m).coeff j|:=by
       intro j;simp only[Ya,Polynomial.coeff_sub,Be];have d:(2*(Polynomial.X*Ya (m+1))).coeff j=2*(if j=0 then 0 else (Ya (m+1)).coeff (j-1)):=by
         rw[Polynomial.coeff_ofNat_mul]
         cases j with
         | zero => simp
         | succ k => simp
       rw[d];refine Bh (By _ _) ?_
       rw[Bz,B6 (by norm_num:(0:W)<2)]
       split_ifs <;> simp
     calc
       ∑ j∈range (m+3),|(Ya (m+2)).coeff j|
           <= ∑ j∈range (m+3),(2*(if j=0 then 0 else |(Ya (m+1)).coeff (j-1)|)+ |(Ya m).coeff j|):=G8 fun j _=>c j
       _=2*(∑ j∈range (m+3),if j=0 then 0 else |(Ya (m+1)).coeff (j-1)|)+∑ j∈range (m+3),|(Ya m).coeff j|:=by rw[UX,<- J4]
       _=2*(∑ j∈range (m+2),|(Ya (m+1)).coeff j|)+∑ j∈range (m+1),|(Ya m).coeff j|:=by
             congr 1
             . congr 1;rw[Finset.sum_range_succ'];simp
             . rw[T6,T6,YR (by omega),YR (by omega)];simp
       _<=2*(3:W)^(m+1)+(3:W)^m:=by
             gcongr
             . exact ih (m+1) (by omega)
             . exact ih m (by omega)
       _<=(3:W)^(m+2):=by
             have h3:(0:W)<=(3:W)^m:=by positivity
             ring_nf
             linarith
def Zw (K:ℕ):Polynomial W:=Polynomial.C (2/Real.pi)+∑ k∈Icc 1 K,Polynomial.C ((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*Ya (2*k)
lemma XY (K:ℕ):(Zw K).natDegree<=2*K:=by
 unfold Zw;refine Bh (Polynomial.natDegree_add_le _ _) (BN (by simp) ?_)
 refine Bh (Polynomial.natDegree_sum_le _ _) ?_
 rw[Finset.fold_max_le];refine⟨Nat.zero_le _,fun k c=>?_⟩
 rw[J6] at c;refine Bh (Polynomial.natDegree_C_mul_le _ _) ?_
 exact Bh (XD (2*k)) (by omega)
lemma Wn (K:ℕ) (u:W) :(Zw K).eval (-u)=(Zw K).eval u:=by
 unfold Zw;simp only[Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_mul];congr 1;refine Gp rfl fun k _=>?_
 rw[V9 (2*k) u];have c:(-1:W)^(2*k)=1:=(by rw[BE];norm_num)
 rw[c,BG]
lemma WK (K:ℕ) :∑ m∈range (2*K+1),|(Zw K).coeff m| <= 2*(3:W)^(2*K):=by
 have hpi:(3:W)<Real.pi:=Real.pi_gt_three;have c:(0:W)<Real.pi:=JZ;have g:∀ n:ℕ,∑ k∈Icc 1 n,(2:W)/(4*(k:W)^2-1)=1-1/(2*(n:W)+1):=by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw[sum_Icc_succ_top (by omega),ih];have s:(4*((n+1:ℕ):W)^2-1)=(2*(n:W)+1)*(2*((n+1:ℕ):W)+1):=(by push_cast;ring);have hp1:(2*(n:W)+1)≠0:=(by positivity);have hp2:(2*((n+1:ℕ):W)+1)≠0:=(by positivity);rw[s];field_simp
    push_cast
    ring
 have d:∀ k∈Icc 1 K,(0:W)<=(4/Real.pi)/(4*(k:W)^2-1):=by intro k e;rw[J6] at e;have q:(1:W)<=(k:W):=(by exact_mod_cast e.1);exact B3 (B3 (by norm_num) (Bi c)) (by nlinarith)
 have i:∀ m∈range (2*K+1),|(Zw K).coeff m| <=(if m=0 then 2/Real.pi else 0)+∑ k∈Icc 1 K,((4/Real.pi)/(4*(k:W)^2-1)) * |(Ya (2*k)).coeff m|:=by
  intro m _;unfold Zw;rw[Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.finsetSum_coeff];refine Bh (B7 _ _) ?_
  have t:|if m=0 then 2/Real.pi else 0| = if m=0 then 2/Real.pi else 0:=by split_ifs <;> simp[Bi (Bx two_pos c)]
  rw[t]
  gcongr
  refine Bh (UH _ _) (G8 fun k e=>?_)
  rw[J6] at e;rw[Polynomial.coeff_C_mul,Bz];have j:(0:W)<4*(k:W)^2-1:=(by have q:(1:W)<=(k:W):=(by exact_mod_cast e.1);nlinarith)
  have v:|(4/Real.pi)*(-1:W)^(k-1)/(4*(k:W)^2-1)| =(4/Real.pi)/(4*(k:W)^2-1):=(by rw[abs_div,Bz,abs_pow,BA,abs_one,one_pow,BF,B6 (Bx (by norm_num) c),B6 j]);rw[v]
 calc
   ∑ m∈range (2*K+1),|(Zw K).coeff m|
       <= ∑ m∈range (2*K+1),((if m=0 then 2/Real.pi else 0)+∑ k∈Icc 1 K,((4/Real.pi)/(4*(k:W)^2-1)) * |(Ya (2*k)).coeff m|):=G8 i
   _=2/Real.pi+∑ k∈Icc 1 K,((4/Real.pi)/(4*(k:W)^2-1))*(∑ m∈range (2*K+1),|(Ya (2*k)).coeff m|):=by
         rw[UX,Finset.sum_ite_eq' (range (2*K+1)) 0];simp only[Gr,Nat.succ_pos',↓reduceIte];congr 1;rw[GO];refine Gp rfl fun k _=>?_
         rw[<- J4]
   _<=2/Real.pi+∑ k∈Icc 1 K,((4/Real.pi)/(4*(k:W)^2-1))*(3:W)^(2*k):=by
         refine Ba BI (G8 fun k e=>?_)
         refine UF ?_ (d k e)
         rw[J6] at e;have l:∑ m∈range (2*K+1),|(Ya (2*k)).coeff m| =∑ m∈range (2*k+1),|(Ya (2*k)).coeff m|:=by
           symm;refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm=>?_
           rw[Gr,BK] at hm;rw[YR (by omega),Bg]
         rw[l];exact Vt (2*k)
   _<=2/Real.pi+∑ k∈Icc 1 K,((4/Real.pi)/(4*(k:W)^2-1))*(3:W)^(2*K):=by
         refine Ba BI (G8 fun k e=>?_)
         refine UF ?_ (d k e)
         rw[J6] at e;exact pow_le_pow_right₀ (by norm_num) (by omega)
   _<=2/Real.pi+(2/Real.pi)*(3:W)^(2*K):=by
         rw[<- J5];have hsum_le:∑ k∈Icc 1 K,(4/Real.pi)/(4*(k:W)^2-1)<=2/Real.pi:=by
           have o:∑ k∈Icc 1 K,(4/Real.pi)/(4*(k:W)^2-1)=(2/Real.pi)*∑ k∈Icc 1 K,(2:W)/(4*(k:W)^2-1):=by
             rw[J4];refine Gp rfl fun k _=>?_
             ring
           rw[o,g K];have hle1:(1:W)-1/(2*(K:W)+1)<=1:=(by have:(0:W)<=1/(2*(K:W)+1):=(by positivity);linarith)
           nlinarith[Bx two_pos c]
         gcongr
   _<=2*(3:W)^(2*K):=by
         have hpow:(1:W)<=(3:W)^(2*K):=one_le_pow₀ (by norm_num);have h2pi:2/Real.pi<=1:=(by rw[Bc c];linarith)
         nlinarith
lemma Wo (K:ℕ) :|∑ i∈range K,(-1:W)^i/(2*(i:W)+1)-Real.pi/4| <=1/(2*(K:W)+1):=by
 let s:ℕ->W:=fun n=>∑ i∈range n,(-1:W)^i/(2*(i:W)+1);have t:Filter.Tendsto s JJ (nhds (Real.pi/4)):=Real.tendsto_sum_pi_div_four;have e:Monotone (fun m=>s (2*m)):=by
  refine monotone_nat_of_le_succ fun m=>?_
  have c:s (2*(m+1))=s (2*m)+1/(2*((2*m:ℕ):W)+1)-1/(2*((2*m+1:ℕ):W)+1):=by have w:2*(m+1)=(2*m+1)+1:=(by omega);rw[w];simp only[s,T6];have v:(-1:W)^(2*m)=1:=(by rw[BE];norm_num);have z:(-1:W)^(2*m+1)=-1:=(by rw[pow_succ,v];norm_num);rw[v,z];ring
  rw[c];have l:(0:W)<2*((2*m:ℕ):W)+1:=(by positivity);have x:2*((2*m:ℕ):W)+1<=2*((2*m+1:ℕ):W)+1:=(by push_cast;linarith);have y:(1:W)/(2*((2*m+1:ℕ):W)+1)<=1/(2*((2*m:ℕ):W)+1):=one_div_le_one_div_of_le l x;linarith
 have o:Antitone (fun m=>s (2*m+1)):=by
  refine antitone_nat_of_succ_le fun m=>?_
  have c:s (2*(m+1)+1)=s (2*m+1)-1/(2*((2*m+1:ℕ):W)+1)+1/(2*((2*m+2:ℕ):W)+1):=by have w:2*(m+1)+1=(2*m+2)+1:=(by omega);rw[w];simp only[s,T6];have v:(-1:W)^(2*m+1)=-1:=(by rw[pow_succ,BE];norm_num);have z:(-1:W)^(2*m+2)=1:=(by rw[pow_succ,v];norm_num);rw[v,z];ring
  rw[c];have l:(0:W)<2*((2*m+1:ℕ):W)+1:=(by positivity);have x:2*((2*m+1:ℕ):W)+1<=2*((2*m+2:ℕ):W)+1:=(by push_cast;linarith);have y:(1:W)/(2*((2*m+2:ℕ):W)+1)<=1/(2*((2*m+1:ℕ):W)+1):=one_div_le_one_div_of_le l x;linarith
 have g:Filter.Tendsto (fun m=>s (2*m)) JJ (nhds (Real.pi/4)):=t.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=>by omega⟩);have q:Filter.Tendsto (fun m=>s (2*m+1)) JJ (nhds (Real.pi/4)):=t.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=>by omega⟩);have d:∀ m,s (2*m)<=Real.pi/4:=fun m=>ge_of_tendsto g (Filter.eventually_atTop.mpr ⟨m,fun k hk=>e hk⟩);have j:∀ m,Real.pi/4<=s (2*m+1):=fun m=>le_of_tendsto q (Filter.eventually_atTop.mpr ⟨m,fun k hk=>o hk⟩)
 rcases Nat.even_or_odd K with ⟨m,rfl⟩ | ⟨m,rfl⟩
 . have c:s (m+m+1)=s (m+m)+1/(2*((m+m:ℕ):W)+1):=by
    simp only[s,T6];have v:(-1:W)^(m+m)=1:=(by rw[<- two_mul,BE];norm_num);rw[v]
   have h0:s (m+m)<=Real.pi/4:=(by rw[<- two_mul];exact d m);have h3:Real.pi/4<=s (m+m+1):=(by rw[<- two_mul];exact j m);rw[BH]
   constructor <;> linarith
 . have c:s (2*m+2)=s (2*m+1)-1/(2*((2*m+1:ℕ):W)+1):=by
    simp only[s,T6];have v:(-1:W)^(2*m+1)=-1:=(by rw[pow_succ,BE];norm_num);rw[v];ring
   have h0:s (2*m+2)<=Real.pi/4:=by have:2*m+2=2*(m+1):=(by omega);rw[this];exact d (m+1)
   have h3:Real.pi/4<=s (2*m+1):=j m;rw[BH]
   constructor <;> linarith
lemma XP (K:ℕ) (θ:W) :(1+2*∑ k∈Icc 1 K,(-1:W)^k*cos (2*(k:W)*θ))*cos θ=(-1:W)^K*cos ((2*(K:W)+1)*θ):=by
 induction K with
 | zero => simp
 | succ n ih =>
   rw[sum_Icc_succ_top (by omega)];rw[mul_add,<- add_assoc,add_mul,ih];have c:2*cos (2*((n+1:ℕ):W)*θ)*cos θ=cos ((2*((n+1:ℕ):W)+1)*θ)+cos ((2*(n:W)+1)*θ):=(by have e:=Real.cos_add (2*((n+1:ℕ):W)*θ) θ;have g:=Real.cos_sub (2*((n+1:ℕ):W)*θ) θ;have i:2*((n+1:ℕ):W)*θ+θ=(2*((n+1:ℕ):W)+1)*θ:=(by ring);have j:2*((n+1:ℕ):W)*θ-θ=(2*(n:W)+1)*θ:=(by push_cast;ring);rw[i] at e;rw[j] at g;linarith)
   have d:(-1:W)^(n+1)=-((-1:W)^n):=(by rw[pow_succ];ring);rw[d]
   calc
     (-1:W)^n*cos ((2*(n:W)+1)*θ)+2*(-(-1:W)^n*cos (2*((n+1:ℕ):W)*θ))*cos θ
         = (-1:W)^n*cos ((2*(n:W)+1)*θ)-(-1:W)^n*(2*cos (2*((n+1:ℕ):W)*θ)*cos θ):=by ring
     _=-(-1:W)^n*cos ((2*((n+1:ℕ):W)+1)*θ):=by rw[c];ring
theorem WF (K:ℕ) (u:W) (hu:u∈Set.Icc (-1:W) 1) :|(Zw K).eval u-abs u| <= 3/(2*(K:W)+1):=by
 suffices hnonneg:∀ x∈Set.Icc (0:W) 1,|(Zw K).eval x-x| <= 3/(2*(K:W)+1) by
  rcases Bj 0 u with hu0 | hu0
  . rw[Js hu0];exact hnonneg u ⟨hu0,hu.2⟩
  . rw[Jt hu0,<- Wn K u];exact hnonneg (-u) ⟨by linarith,by linarith[hu.1]⟩
 intro x hx;let S:W->W:=fun θ=>2/Real.pi+∑ k∈Icc 1 K,((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*cos (2*(k:W)*θ);let S':W->W:=fun θ=>∑ k∈Icc 1 K,-((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*(2*(k:W))*sin (2*(k:W)*θ);let q:W->W:=fun θ=>∑ k∈Icc 1 K,-((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*(4*(k:W)^2)*cos (2*(k:W)*θ);have j0:∀ θ,(Zw K).eval (cos θ)=S θ:=by
  intro θ;simp only[S,Zw,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_mul];congr 1;refine Gp rfl fun k _=>?_
  rw[V8 (2*k) θ]
  push_cast
  rfl
 have g:∀ θ,HasDerivAt S (S' θ) θ:=by
  intro θ;have hh:HasDerivAt (fun t=>∑ k∈Icc 1 K,((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*cos (2*(k:W)*t)) (S' θ) θ:=by
   have hd:=HasDerivAt.sum (u:=Icc 1 K) fun k _=>by
    have v:HasDerivAt (fun t:W=>2*(k:W)*t) (2*(k:W)) θ:=(by simpa using (hasDerivAt_id θ).const_mul (2*(k:W)));have j5:=(Real.hasDerivAt_cos (2*(k:W)*θ)).comp θ v;exact j5.const_mul ((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))
   have l:(∑ k∈Icc 1 K,((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*(-sin (2*(k:W)*θ)*(2*(k:W))))=S' θ:=by refine Gp rfl fun k _=>by ring
   rw[l] at hd
   exact hd.congr_of_eventuallyEq (Uv fun t=>by
    simp only[Finset.sum_apply,Function.comp_apply])
  simpa[S] using hh.const_add (2/Real.pi)
 have z:∀ θ,HasDerivAt S' (q θ) θ:=by
  intro θ;have hd:=HasDerivAt.sum (u:=Icc 1 K) fun k _=>by
   have v:HasDerivAt (fun t:W=>2*(k:W)*t) (2*(k:W)) θ:=(by simpa using (hasDerivAt_id θ).const_mul (2*(k:W)));have hi:=(Real.hasDerivAt_sin (2*(k:W)*θ)).comp θ v;exact hi.const_mul (-((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*(2*(k:W)))
  have l:(∑ k∈Icc 1 K,-((4/Real.pi)*((-1:W)^(k-1))/(4*(k:W)^2-1))*(2*(k:W))*(cos (2*(k:W)*θ)*(2*(k:W))))=q θ:=by refine Gp rfl fun k _=>by ring
  rw[l] at hd
  exact hd.congr_of_eventuallyEq (Uv fun t=>by
   simp only[S',Finset.sum_apply,Function.comp_apply])
 have j1:∀ θ,(q θ+S θ)*cos θ=(2/Real.pi)*(-1:W)^K*cos ((2*(K:W)+1)*θ):=by
  intro θ;have hh:q θ+S θ=(2/Real.pi)*(1+2*∑ k∈Icc 1 K,(-1:W)^k*cos (2*(k:W)*θ)):=by
   simp only[q,S];have hcomb :∑ k∈Icc 1 K,-((4/Real.pi)*(-1:W)^(k-1)/(4*(k:W)^2-1))*(4*(k:W)^2)*cos (2*(k:W)*θ)+∑ k∈Icc 1 K,(4/Real.pi)*(-1:W)^(k-1)/(4*(k:W)^2-1)*cos (2*(k:W)*θ)=(2/Real.pi)*(2*∑ k∈Icc 1 K,(-1:W)^k*cos (2*(k:W)*θ)):=by
    rw[<- UX,J4,J4];refine Gp rfl fun k hk=>?_
    rw[J6] at hk;have hw:(4*(k:W)^2-1)≠0:=(by have jj:(1:W)<=(k:W):=(by exact_mod_cast hk.1);nlinarith)
    have j6:(-1:W)^k=-((-1:W)^(k-1)):=by
     have jk:k=(k-1)+1:=by omega
     conv_lhs=>rw[jk]
     rw[pow_succ];ring
    rw[j6];field_simp;ring
   linarith
  rw[hh,Be,XP K θ];ring
 have hr:∀ θ,S' θ*cos θ+S θ*sin θ=(2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*θ)/(2*(K:W)+1):=by
  intro θ;let F:W->W:=fun t=>S' t*cos t+S t*sin t;let G:W->W:=fun t=>(2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*t)/(2*(K:W)+1);have h9:∀ t,HasDerivAt F ((q t+S t)*cos t) t:=(by intro t;have h1:=(z t).mul (Real.hasDerivAt_cos t);have h2:=(g t).mul (Real.hasDerivAt_sin t);have j7:=h1.add h2;have l:q t*cos t+S' t*-sin t+(S' t*sin t+S t*cos t)=(q t+S t)*cos t:=(by ring);rwa [l] at j7)
  have ha:∀ t,HasDerivAt G ((2/Real.pi)*(-1:W)^K*cos ((2*(K:W)+1)*t)) t:=by intro t;have v:HasDerivAt (fun s:W=>(2*(K:W)+1)*s) (2*(K:W)+1) t:=(by simpa using (hasDerivAt_id t).const_mul (2*(K:W)+1));have hi:=(Real.hasDerivAt_sin ((2*(K:W)+1)*t)).comp t v;have j8:=(hi.const_mul ((2/Real.pi)*(-1:W)^K)).div_const (2*(K:W)+1);have jl:(2*(K:W)+1)≠0:=(by positivity);have l:2/Real.pi*(-1:W)^K*(cos ((2*(K:W)+1)*t)*(2*(K:W)+1))/(2*(K:W)+1)=2/Real.pi*(-1:W)^K*cos ((2*(K:W)+1)*t):=(by field_simp);rwa [l] at j8
  have j:∀ t,HasDerivAt (fun s=>F s-G s) 0 t:=by intro t;have:=(h9 t).sub (ha t);rw[j1 t,Bn] at this;exact this
  have hconst:F θ-G θ=F 0-G 0:=is_const_of_deriv_eq_zero (fun t=>(j t).differentiableAt) (fun t=>(j t).deriv) θ 0;have hF0:F 0=0:=(by simp[F,S']);have hG0:G 0=0:=(by simp[G]);linarith
 have jm:|S 0-1| <= 6/(Real.pi*(2*(K:W)+1)):=by
  have jn:S 0=(4/Real.pi)*(∑ i∈range K,(-1:W)^i/(2*(i:W)+1))+(2/Real.pi)*((-1:W)^K/(2*(K:W)+1)):=by
   simp only[S,Bs,Real.cos_zero,BF];have hv:∑ k∈Icc 1 K,(4/Real.pi)*(-1:W)^(k-1)/(4*(k:W)^2-1)=(2/Real.pi)*∑ k∈Icc 1 K,((-1:W)^(k-1)/(2*(k:W)-1)-(-1:W)^(k-1)/(2*(k:W)+1)):=by
    rw[J4];refine Gp rfl fun k hk=>?_
    rw[J6] at hk;have jj:(1:W)<=(k:W):=(by exact_mod_cast hk.1);have h1:(2*(k:W)-1)≠0:=(by linarith);have h2:(2*(k:W)+1)≠0:=(by linarith);have h3:(4*(k:W)^2-1)=(2*(k:W)-1)*(2*(k:W)+1):=(by ring);rw[h3];field_simp;ring
   rw[hv]
   suffices hind:∀ n:ℕ,1+∑ k∈Icc 1 n,((-1:W)^(k-1)/(2*(k:W)-1)-(-1:W)^(k-1)/(2*(k:W)+1))=2*(∑ i∈range n,(-1:W)^i/(2*(i:W)+1))+(-1:W)^n/(2*(n:W)+1) by
    calc
      2/Real.pi+2/Real.pi*∑ k∈Icc 1 K,((-1:W)^(k-1)/(2*(k:W)-1)-(-1:W)^(k-1)/(2*(k:W)+1))
          = (2/Real.pi)*(1+∑ k∈Icc 1 K,((-1:W)^(k-1)/(2*(k:W)-1)-(-1:W)^(k-1)/(2*(k:W)+1))):=by ring
      _=(2/Real.pi)*(2*(∑ i∈range K,(-1:W)^i/(2*(i:W)+1))+(-1:W)^K/(2*(K:W)+1)):=by rw[hind K]
      _=4/Real.pi*∑ i∈range K,(-1:W)^i/(2*(i:W)+1)+2/Real.pi*((-1:W)^K/(2*(K:W)+1)):=by ring
   intro n
   induction n with
   | zero => simp
   | succ m ihm =>
     rw[sum_Icc_succ_top (by omega),T6,<- add_assoc,ihm];have h1:2*((m+1:ℕ):W)-1=2*(m:W)+1:=(by push_cast;ring);have h2:(-1:W)^(m+1)=-((-1:W)^m):=(by rw[pow_succ];ring);simp only[Nat.add_sub_cancel,h1,h2];ring
  rw[jn];have j9:(4/Real.pi)*(∑ i∈range K,(-1:W)^i/(2*(i:W)+1))+(2/Real.pi)*((-1:W)^K/(2*(K:W)+1))-1=(4/Real.pi)*(∑ i∈range K,(-1:W)^i/(2*(i:W)+1)-Real.pi/4)+(2/Real.pi)*((-1:W)^K/(2*(K:W)+1)):=(by have h6:Real.pi≠0:=Bk JZ;field_simp;ring)
  rw[j9];refine Bh (B7 _ _) ?_
  rw[Bz,Bz,B6 (Bx (by norm_num) JZ),B6 (Bx two_pos JZ),abs_div,abs_pow,BA,abs_one,one_pow,B6 (by positivity:(0:W)<2*(K:W)+1)];have hL:=Wo K
  calc
    (4/Real.pi) * |∑ i∈range K,(-1:W)^i/(2*(i:W)+1)-Real.pi/4| +(2/Real.pi)*(1/(2*(K:W)+1))
        <= (4/Real.pi)*(1/(2*(K:W)+1))+(2/Real.pi)*(1/(2*(K:W)+1)):=by gcongr
    _=6/(Real.pi*(2*(K:W)+1)):=by have h6:Real.pi≠0:=Bk JZ;have j2:(2*(K:W)+1)≠0:=(by positivity);field_simp;ring
 have d:∀ θ∈Ico (0:W) (Real.pi/2),|S θ-cos θ| <= 8/(Real.pi*(2*(K:W)+1)):=by
  intro θ hp;let E:W->W:=fun t=>S t-cos t;have c:∀ t∈Set.uIcc (0:W) θ,0<cos t:=(by intro t ht;rw[Set.uIcc_of_le hp.1] at ht;exact Real.cos_pos_of_mem_Ioo ⟨by linarith[JZ,ht.1],J8 ht.2 hp.2⟩)
  have o:∀ t∈Set.uIcc (0:W) θ,HasDerivAt (fun s=>E s/cos s) ((2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*t)/((2*(K:W)+1)*(cos t)^2)) t:=by
   intro t ht;have ja:cos t≠0:=Bk (c t ht);have jb:HasDerivAt E (S' t+sin t) t:=(by have h7:=(g t).sub (Real.hasDerivAt_cos t);rw[sub_neg_eq_add] at h7;exact h7)
   have hq:=jb.div (Real.hasDerivAt_cos t) ja;have l:((S' t+sin t)*cos t-E t*-sin t)/cos t^2=2/Real.pi*(-1:W)^K*sin ((2*(K:W)+1)*t)/((2*(K:W)+1)*(cos t)^2):=(by have jc:(S' t+sin t)*cos t-E t*-sin t=S' t*cos t+S t*sin t:=(by simp only[E];ring);rw[jc,hr t];have jl:(2*(K:W)+1)≠0:=(by positivity);field_simp)
   rwa [l] at hq
  have hj:ContinuousOn (fun t=>(2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*t)/((2*(K:W)+1)*(cos t)^2)) (Set.uIcc 0 θ):=by
   refine ContinuousOn.div ?_ ?_ ?_
   . fun_prop
   . fun_prop
   . intro t ht;exact mul_ne_zero (by positivity) (pow_ne_zero 2 (Bk (c t ht)))
  have jd:=intervalIntegral.integral_eq_sub_of_hasDerivAt o (hj.intervalIntegrable);have w:∀ t∈Set.uIcc (0:W) θ,HasDerivAt Real.tan (1/(cos t)^2) t:=(by intro t ht;simpa[one_div] using Real.hasDerivAt_tan (Bk (c t ht)))
  have e:ContinuousOn (fun t=>(1:W)/(cos t)^2) (Set.uIcc 0 θ):=by
   refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
   intro t ht;exact pow_ne_zero 2 (Bk (c t ht))
  have hb:=intervalIntegral.integral_eq_sub_of_hasDerivAt w (e.intervalIntegrable);have hl :|∫ t in (0:W)..θ,(2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*t)/((2*(K:W)+1)*(cos t)^2)| <=(2/(Real.pi*(2*(K:W)+1)))*Real.tan θ:=by
   have hc:(2/(Real.pi*(2*(K:W)+1)))*Real.tan θ=∫ t in (0:W)..θ,(2/(Real.pi*(2*(K:W)+1)))*(1/(cos t)^2):=(by rw[Uf,hb,Real.tan_zero,Bo]);rw[hc];refine Bh (intervalIntegral.abs_integral_le_integral_abs hp.1) ?_
   refine intervalIntegral.integral_mono_on hp.1 (hj.norm.intervalIntegrable) ((e.const_mul _).intervalIntegrable) fun t ht=>?_
   have je:0<(cos t)^2:=sq_pos_of_pos (c t (by rw[Set.uIcc_of_le hp.1];exact ht));have hw:0<(2*(K:W)+1)*(cos t)^2:=Bw (by positivity) je;rw[abs_div,Bz,Bz,B6 (Bx two_pos JZ),abs_pow,BA,abs_one,one_pow,BF,B6 hw];have hsin1:|sin ((2*(K:W)+1)*t)| <= 1:=Real.abs_sin_le_one _
   calc
     2/Real.pi * |sin ((2*(K:W)+1)*t)| / ((2*(K:W)+1)*(cos t)^2)
         <= 2/Real.pi*1/((2*(K:W)+1)*(cos t)^2):=by gcongr
     _=2/(Real.pi*(2*(K:W)+1))*(1/(cos t)^2):=by have h6:Real.pi≠0:=Bk JZ;have j2:(2*(K:W)+1)≠0:=(by positivity);have hc_ne:(cos t)^2≠0:=Bk je;field_simp
  have h8:0<cos θ:=c θ (Set.right_mem_uIcc);have he:|E θ/cos θ| <= |E 0| + (2/(Real.pi*(2*(K:W)+1)))*Real.tan θ:=by
   have h7:E θ/cos θ=E 0+∫ t in (0:W)..θ,(2/Real.pi)*(-1:W)^K*sin ((2*(K:W)+1)*t)/((2*(K:W)+1)*(cos t)^2):=by rw[jd,Real.cos_zero,div_one];ring
   rw[h7];exact Bh (B7 _ _) (Ba BI hl)
  have hf:|E θ| <= |E 0| * cos θ+(2/(Real.pi*(2*(K:W)+1)))*sin θ:=by have:=Uz he (Bi h8);rw[abs_div,B6 h8,GE _ (Bk h8),add_mul,Be,Real.tan_eq_sin_div_cos,GE _ (Bk h8)] at this;exact this
  have hcos_le1:cos θ<=1:=Real.cos_le_one θ;have hsin_le1:sin θ<=1:=Real.sin_le_one θ;have hE0':|E 0| <= 6/(Real.pi*(2*(K:W)+1)):=(by simpa[E] using jm);have hpos_coef:(0:W)<=2/(Real.pi*(2*(K:W)+1)):=by positivity
  calc
    |E θ| <= |E 0| * cos θ+(2/(Real.pi*(2*(K:W)+1)))*sin θ:=hf
    _<=(6/(Real.pi*(2*(K:W)+1)))*1+(2/(Real.pi*(2*(K:W)+1)))*1:=by gcongr
    _=8/(Real.pi*(2*(K:W)+1)):=by ring
 have hy:8/(Real.pi*(2*(K:W)+1))<=3/(2*(K:W)+1):=by have jf:(3:W)<Real.pi:=Real.pi_gt_three;have hz:(0:W)<2*(K:W)+1:=(by positivity);rw[GC (Bw JZ hz) hz];nlinarith
 let θ:=Real.arccos x;have y:θ∈Set.Icc (0:W) (Real.pi/2):=⟨Real.arccos_nonneg x,Real.arccos_le_pi_div_two.mpr hx.1⟩;have hm:cos θ=x:=Real.cos_arccos (by linarith[hx.1]) hx.2;rw[<- hm,j0 θ]
 rcases Ja y.2 with hpi2 | hlt
 . have ho:Continuous (fun t=>|S t-cos t|):=by
    refine Continuous.abs (Continuous.sub ?_ Real.continuous_cos)
    unfold S
    fun_prop
   have j3:Filter.Tendsto (fun n:ℕ=>Real.pi/2-1/((n:W)+2))
    JJ (nhds (Real.pi/2)):=by
    have h0:Filter.Tendsto (fun n:ℕ=>(1:W)/((n:W)+2)) JJ (nhds 0):=(tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
     fun n=>by simp only[Function.comp_apply];push_cast;ring_nf
    simpa using tendsto_const_nhds.sub h0
   have h4:Filter.Tendsto (fun n:ℕ=>|S (Real.pi/2-1/((n:W)+2))-cos (Real.pi/2-1/((n:W)+2))|) JJ (nhds |S (Real.pi/2)-cos (Real.pi/2)|):=(ho.tendsto (Real.pi/2)).comp j3;have jo:|S (Real.pi/2)-cos (Real.pi/2)| <= 8/(Real.pi*(2*(K:W)+1)):=by
    refine le_of_tendsto h4 (Filter.eventually_atTop.mpr ⟨0,fun n _=>?_⟩)
    refine d _ ⟨?_,?_⟩
    . have jf:(3:W)<Real.pi:=Real.pi_gt_three;have hn:(2:W)<=(n:W)+2:=(by linarith);have hinv:(1:W)/((n:W)+2)<=1/2:=one_div_le_one_div_of_le (by norm_num) hn;linarith
    . have:(0:W)<1/((n:W)+2):=(by positivity);linarith
   rw[hpi2];exact Bh jo hy
 . exact Bh (d θ ⟨y.1,hlt⟩) hy
def Zb (p:W) (b:Bool):W:=if b then p else 1-p
def Z0 {h:ℕ} (p:W) (a:U3 h):W:=∏ i:Fin h,Zb p (a i)
lemma Yo {p:W} (hp0:0<=p) (hp1:p<=1) (b:Bool) :0<=Zb p b:=by
 cases b <;> simp[Zb] <;> linarith
lemma Va (p:W):∑ b:Bool,Zb p b=1:=by simp[Zb]
lemma Z6 {h:ℕ} {p:W} (c:0<=p) (d:p<=1) (a:U3 h) :0<=Z0 p a:=TS fun i _=>Yo c d (a i)
lemma Y7 {h:ℕ} (p:W) (f:Fin h->Bool->W) :∑ a:U3 h,Z0 p a*(∏ i:Fin h,f i (a i))=∏ i:Fin h,∑ b:Bool,Zb p b*f i b:=by
 have c:∀ a:U3 h,Z0 p a*(∏ i:Fin h,f i (a i))=∏ i:Fin h,(Zb p (a i)*f i (a i)):=fun a=>by
  simp[Z0,UV]
 simp_rw[c];exact (GB fun i b=>Zb p b*f i b).symm
lemma Zi {h:ℕ} (p:W) :∑ a:U3 h,Z0 p a=1:=by have h:=Y7 (h:=h) p (fun _ _=>1);simpa[Zb] using h
def YS {h:ℕ} (a b:U3 h):U4 h:=fun i=>(if a i then (1:W) else 0)-(if b i then (1:W) else 0)
def ZJ {h:ℕ} (p q:W) (a b:U3 h):U4 h:=fun i=>YS a b i-(p-q)
def Y2 (h m:ℕ) (z:U4 h):W:=((choose h m:W)⁻¹)*∑ S∈powersetCard m (univ:Finset (Fin h)),∏ i∈S,z i
lemma Xy {h:ℕ} (p q:W) (f:Fin h->Bool->Bool->W) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i:Fin h,f i (a i) (b i))=∏ i:Fin h,∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*f i b1 b2:=by
 let e:(Fin h->Bool×Bool) ≃ (U3 h)×(U3 h):=
  { toFun:=fun c=>(fun i=>(c i).1,fun i=>(c i).2)
    invFun:=fun d i=>(d.1 i,d.2 i)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 calc
   ∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i:Fin h,f i (a i) (b i))
       = ∑ d:(U3 h)×(U3 h),Z0 p d.1*Z0 q d.2*(∏ i:Fin h,f i (d.1 i) (d.2 i)):=by rw[T8]
   _=∑ c:Fin h->Bool×Bool,∏ i:Fin h,(Zb p (c i).1*Zb q (c i).2*f i (c i).1 (c i).2):=by
         rw[<- J7 e];refine Gp rfl fun c _=>?_
         simp only[e,GQ,Z0];rw[<- UV,<- UV]
   _=∏ i:Fin h,∑ pair:Bool×Bool,Zb p pair.1*Zb q pair.2*f i pair.1 pair.2:=by exact (GB fun i (pair:Bool×Bool)=>Zb p pair.1*Zb q pair.2*f i pair.1 pair.2).symm
   _=∏ i:Fin h,∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*f i b1 b2:=by
         refine Ga rfl fun i _=>?_
         rw[T8]
lemma Vf (p q:W) :∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))=p-q:=by simp[Zb];ring
lemma Wp (p q:W) :∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*(((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q))=0:=by simp[Zb];ring
lemma WL (p q:W) :∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*(((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q))^2=p*(1-p)+q*(1-q):=by simp[Zb];ring
lemma WV {h:ℕ} (p q:W) (S:Finset (Fin h)) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i∈S,YS a b i)=(p-q)^S.card:=by
 have d:∀ a b:U3 h,∏ i∈S,YS a b i=∏ i:Fin h,(if i∈S then (if a i then (1:W) else 0)-(if b i then (1:W) else 0) else 1):=fun a b=>by
  simp only[YS];rw[prod_ite_mem,univ_inter]
 simp_rw[d];rw[Xy p q (fun i b1 b2=>if i∈S then (if b1 then (1:W) else 0)-(if b2 then (1:W) else 0) else 1)];have c:∀ i:Fin h,(∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*(if i∈S then (if b1 then (1:W) else 0)-(if b2 then (1:W) else 0) else 1))=if i∈S then p-q else 1:=by
  intro i;split_ifs
  . exact Vf p q
  . simp[Zb];ring
 simp_rw[c];rw[prod_ite_mem,univ_inter,prod_const]
lemma Vn {h m:ℕ} (g:m<=h) (p q:W) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*Y2 h m (YS a b)=(p-q)^m:=by
 unfold Y2;have c:(0:W)<(choose h m:W):=by exact_mod_cast Jh g
 have e :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(((choose h m:W)⁻¹)*∑ S∈powersetCard m (univ:Finset (Fin h)),∏ i∈S,YS a b i)=((choose h m:W)⁻¹)*∑ S∈powersetCard m (univ:Finset (Fin h)),∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i∈S,YS a b i):=by
  simp_rw[<- Be]
  calc
    ∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(choose h m:W)⁻¹*∑ S∈powersetCard m (univ:Finset (Fin h)),∏ i∈S,YS a b i
        = ∑ a:U3 h,∑ b:U3 h,(choose h m:W)⁻¹*∑ S∈powersetCard m (univ:Finset (Fin h)),Z0 p a*Z0 q b*(∏ i∈S,YS a b i):=by
          refine Gp rfl fun a _=>Gp rfl fun b _=>?_
          rw[J4,J4];refine Gp rfl fun S _=>by ring
    _=(choose h m:W)⁻¹*∑ a:U3 h,∑ b:U3 h,∑ S∈powersetCard m (univ:Finset (Fin h)),Z0 p a*Z0 q b*(∏ i∈S,YS a b i):=by rw[J4];refine Gp rfl fun a _=>by rw[J4]
    _=(choose h m:W)⁻¹*∑ S∈powersetCard m (univ:Finset (Fin h)),∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i∈S,YS a b i):=by
          congr 1
          trans ∑ a:U3 h,∑ S∈powersetCard m (univ:Finset (Fin h)),∑ b:U3 h,Z0 p a*Z0 q b*(∏ i∈S,YS a b i)
          . refine Gp rfl fun a _=>GO
          . exact GO
 rw[e];have d:∀ S∈powersetCard m (univ:Finset (Fin h)),(∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(∏ i∈S,YS a b i))=(p-q)^m:=(by intro S j;rw[WV p q S,(US.mp j).2])
 rw[Gp rfl d,Gq,card_powersetCard,Gs,Gu,JH];field_simp[Bk c]
lemma Wh {h:ℕ} (p q:W) (A B:Finset (Fin h)) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j))=if A=B then (p*(1-p)+q*(1-q))^A.card else 0:=by
 have k:∀ a b:U3 h,(∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j)=∏ i:Fin h,((if i∈A then ((if a i then (1:W) else 0)-(if b i then (1:W) else 0))-(p-q) else 1)*(if i∈B then ((if a i then (1:W) else 0)-(if b i then (1:W) else 0))-(p-q) else 1)):=fun a b=>by
  simp only[ZJ,YS];rw[UV,prod_ite_mem,prod_ite_mem,univ_inter,univ_inter]
 simp_rw[k];rw[Xy p q (fun i b1 b2=>(if i∈A then ((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q) else 1)*(if i∈B then ((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q) else 1))]
 by_cases e:A=B
 . subst e;rw[BO rfl]
   have g:∀ i:Fin h,(∑ b1:Bool,∑ b2:Bool,Zb p b1*Zb q b2*((if i∈A then ((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q) else 1)*(if i∈A then ((if b1 then (1:W) else 0)-(if b2 then (1:W) else 0))-(p-q) else 1)))=if i∈A then p*(1-p)+q*(1-q) else 1:=by
    intro i;split_ifs
    . simpa[sq] using WL p q
    . simp[Zb];ring
   simp_rw[g];rw[prod_ite_mem,univ_inter,prod_const]
 . rw[BP e]
   have l:∃ i:Fin h,(i∈A/\i ∉ B)\/(i ∉ A/\i∈B):=by
    by_contra hno
    push Not at hno;apply e
    ext i;constructor
    . intro c;exact (hno i).1 c
    . intro d;by_contra c;exact (hno i).2 c d
   rcases l with ⟨i₀,⟨c,d⟩ | ⟨c,d⟩⟩
   . refine Finset.prod_eq_zero (GP i₀) ?_
     simp only[c,d,↓reduceIte,BF];exact Wp p q
   . refine Finset.prod_eq_zero (GP i₀) ?_
     simp only[c,d,↓reduceIte,BG];exact Wp p q
lemma Vb {k:Type*} [DecidableEq k] (S:Finset k) (c:W) (g:k->W) :∏ i∈S,(c+g i)=∑ A∈S.powerset,c^(S.card-A.card)*(∏ i∈A,g i):=by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw[prod_insert ha,ih,Finset.powerset_insert,sum_union,Finset.sum_image,add_mul,J4,J4]
   . congr 1
     . refine Gp rfl fun A e=>?_
       have l:A.card<=S.card:=Finset.card_le_card (mem_powerset.mp e);rw[Uu ha,Nat.succ_sub l,pow_succ];ring
     . refine Gp rfl fun A e=>?_
       have d:a ∉ A:=fun h=>ha (mem_powerset.mp e h);rw[Uu ha,Uu d,Nat.succ_sub_succ_eq_sub,prod_insert d];ring
   . intro A e B q o;have d:a ∉ A:=fun h=>ha (mem_powerset.mp e h);have n:a ∉ B:=fun h=>ha (mem_powerset.mp q h);have:=congrArg (fun T=>T.erase a) o;simpa[Finset.erase_insert d,Finset.erase_insert n] using this
   . rw[Finset.disjoint_left];intro A e j
     rcases Finset.mem_image.mp j with ⟨B,_,rfl⟩
     exact ha (mem_powerset.mp e (Finset.mem_insert_self a B))
lemma W9 {h m:ℕ} (hm:m<=h) (p q:W) (a b:U3 h) :Y2 h m (YS a b)-(p-q)^m=∑ k∈Icc 1 m,(choose m k:W)*(p-q)^(m-k)*Y2 h k (ZJ p q a b):=by
 let c:W:=p-q;have g:(0:W)<(choose h m:W):=by exact_mod_cast Jh hm
 have o :∑ S∈powersetCard m (univ:Finset (Fin h)),∏ i∈S,YS a b i=∑ S∈powersetCard m (univ:Finset (Fin h)),∑ A∈S.powerset,c^(m-A.card)*(∏ i∈A,ZJ p q a b i):=by
  refine Gp rfl fun S hS=>?_
  have l:S.card=m:=(US.mp hS).2;have hz:∀ i,YS a b i=c+ZJ p q a b i:=fun i=>by simp[c,ZJ]
  simp_rw[hz];rw[Vb S c (ZJ p q a b),l]
 have w :∑ S∈powersetCard m (univ:Finset (Fin h)),∑ A∈S.powerset,c^(m-A.card)*(∏ i∈A,ZJ p q a b i)=∑ k∈range (m+1),∑ A∈powersetCard k (univ:Finset (Fin h)),(choose (h-k) (m-k):W)*c^(m-k)*(∏ i∈A,ZJ p q a b i):=by
  have x :∑ S∈powersetCard m (univ:Finset (Fin h)),∑ A∈S.powerset,c^(m-A.card)*(∏ i∈A,ZJ p q a b i)=∑ A∈(univ:Finset (Fin h)).powerset,∑ S∈(powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S),c^(m-A.card)*(∏ i∈A,ZJ p q a b i):=by
   have y:∀ S∈powersetCard m (univ:Finset (Fin h)),∑ A∈S.powerset,c^(m-A.card)*(∏ i∈A,ZJ p q a b i)=∑ A∈(univ:Finset (Fin h)).powerset,if A ⊆ S then c^(m-A.card)*(∏ i∈A,ZJ p q a b i) else 0:=by
    intro S _;rw[<- sum_filter];refine Gp ?_ fun _ _=>rfl
    ext A;simp
   rw[Gp rfl y,GO];refine Gp rfl fun A _=>by rw[sum_filter]
  rw[x];have s:∀ A:Finset (Fin h),A.card<=m->((powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S)).card=choose (h-A.card) (m-A.card):=by
   intro A hp;have ha:((powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S)).card=(powersetCard (m-A.card) (univ \ A)).card:=by
    refine Finset.card_bij (fun S _=>S \ A) ?_ ?_ ?_
    . intro S hS;simp only[Gh,US,TE,true_and] at hS;rw[US]
      exact⟨Finset.sdiff_subset_sdiff (TE _) (Subset.refl A),
       by rw[Finset.card_sdiff,Finset.inter_eq_left.mpr hS.2,hS.1]⟩
    . intro S1 hg S2 hh h7;simp only[Gh] at hg hh;have y:=Finset.sdiff_union_of_subset hg.2;have h2:=Finset.sdiff_union_of_subset hh.2;rw[<- y,<- h2,h7]
    . intro T hT;rw[US] at hT;refine⟨T ∪ A,?_,?_⟩
      . simp only[Gh,US,TE,true_and];have e:Disjoint T A:=Finset.disjoint_of_subset_left hT.1 Finset.sdiff_disjoint;exact⟨by rw[Finset.card_union_of_disjoint e,hT.2];omega,Finset.subset_union_right⟩
      . have e:Disjoint T A:=Finset.disjoint_of_subset_left hT.1 Finset.sdiff_disjoint;exact Finset.union_sdiff_cancel_right e
   rw[ha,card_powersetCard,Finset.card_sdiff,Finset.inter_eq_left.mpr (TE A),Gs,Gu]
  have z:∀ A:Finset (Fin h),m<A.card->((powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S))=∅:=by intro A hp;rw[Finset.filter_eq_empty_iff];intro S hS n;have l:=(US.mp hS).2;have hc:=Finset.card_le_card n;omega
  have d :∑ A∈(univ:Finset (Fin h)).powerset,∑ S∈(powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S),c^(m-A.card)*(∏ i∈A,ZJ p q a b i)=∑ k∈range (m+1),∑ A∈powersetCard k (univ:Finset (Fin h)),∑ S∈(powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S),c^(m-A.card)*(∏ i∈A,ZJ p q a b i):=by
   have h5 :∑ A∈(univ:Finset (Fin h)).powerset,∑ S∈(powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S),c^(m-A.card)*(∏ i∈A,ZJ p q a b i)=∑ A∈((univ:Finset (Fin h)).powerset).filter (fun A=>A.card<=m),∑ S∈(powersetCard m (univ:Finset (Fin h))).filter (fun S=>A ⊆ S),c^(m-A.card)*(∏ i∈A,ZJ p q a b i):=by
    symm;refine Finset.sum_subset (Finset.filter_subset _ _) fun A _ hA=>?_
    simp only[Gh,mem_powerset,TE,true_and,BJ] at hA;rw[z A hA,Finset.sum_empty]
   rw[h5];have hn:((univ:Finset (Fin h)).powerset).filter (fun A=>A.card<=m)=(range (m+1)).biUnion (fun k=>powersetCard k (univ:Finset (Fin h))):=by
    ext A;simp only[Gh,mem_powerset,TE,true_and,Finset.mem_biUnion,Gr,US];constructor
    . intro hc;exact⟨A.card,Nat.lt_succ_of_le hc,rfl⟩
    . rintro ⟨k,hk,rfl⟩;omega
   rw[hn,Finset.sum_biUnion];intro k1 _ k2 _ hq;change Disjoint _ _;rw[Finset.disjoint_left];intro A y h2;exact hq ((US.mp y).2.symm.trans (US.mp h2).2)
  rw[d];refine Gp rfl fun k hk=>?_
  have h6:k<=m:=GY.mp (Gr.mp hk);refine Gp rfl fun A hA=>?_
  have ho:A.card=k:=(US.mp hA).2;rw[Gq,s A (by omega),ho,JH,Be]
 have t:∀ k∈range (m+1),(choose h m:W)⁻¹*(choose (h-k) (m-k):W)=(choose m k:W)*(choose h k:W)⁻¹:=by
  intro k hk;have h6:k<=m:=GY.mp (Gr.mp hk);have hd:k<=h:=Bh h6 hm;have he:(0:W)<(choose h k:W):=by exact_mod_cast Jh hd
  have j:choose h m*choose m k=choose h k*choose (h-k) (m-k):=by
   have y:=Uc hm;have h2:=Uc h6;have h3:=Uc hd;have h4:=Uc (show m-k<=h-k by omega);have n:h-k-(m-k)=h-m:=(by omega);rw[n] at h4;have hf:0<k.factorial*(m-k).factorial*(h-m).factorial:=by positivity
   have h7:(choose h m*choose m k)*(k.factorial*(m-k).factorial*(h-m).factorial)=(choose h k*choose (h-k) (m-k))*(k.factorial*(m-k).factorial*(h-m).factorial):=by
    calc
      (choose h m*choose m k)*(k.factorial*(m-k).factorial*(h-m).factorial)
          = choose h m*(choose m k*k.factorial*(m-k).factorial)*(h-m).factorial:=by ring
      _=choose h m*m.factorial*(h-m).factorial:=by rw[h2]
      _=h.factorial:=y
      _=choose h k*k.factorial*(h-k).factorial:=h3.symm
      _=choose h k*k.factorial*(choose (h-k) (m-k)*(m-k).factorial*(h-m).factorial):=by rw[h4]
      _=(choose h k*choose (h-k) (m-k))*(k.factorial*(m-k).factorial*(h-m).factorial):=by ring
   exact Nat.eq_of_mul_eq_mul_right hf h7
  have hmul:(choose h m:W)*(choose m k:W)=(choose h k:W)*(choose (h-k) (m-k):W):=(by exact_mod_cast j);field_simp[Bk g,Bk he];linarith
 have h8:Y2 h m (YS a b)=∑ k∈range (m+1),(choose m k:W)*c^(m-k)*Y2 h k (ZJ p q a b):=by
  unfold Y2;rw[o,w,J4];refine Gp rfl fun k hk=>?_
  rw[J4,J4,J4];refine Gp rfl fun A _=>?_
  have hr:=t k hk
  calc
    (choose h m:W)⁻¹*((choose (h-k) (m-k):W)*c^(m-k)*∏ i∈A,ZJ p q a b i)
        = ((choose h m:W)⁻¹*(choose (h-k) (m-k):W))*c^(m-k)*∏ i∈A,ZJ p q a b i:=by ring
    _=((choose m k:W)*(choose h k:W)⁻¹)*c^(m-k)*∏ i∈A,ZJ p q a b i:=by rw[hr]
    _=(choose m k:W)*c^(m-k)*((choose h k:W)⁻¹*∏ i∈A,ZJ p q a b i):=by ring
 rw[h8];have v:range (m+1)=insert 0 (Icc 1 m):=by ext k;simp only[Gr,Finset.mem_insert,J6];omega
 rw[v,sum_insert (by simp)];have h0:(choose m 0:W)*c^(m-0)*Y2 h 0 (ZJ p q a b)=c^m:=by simp[Y2,Finset.powersetCard_zero]
 rw[h0];ring
lemma XU {h m:ℕ} (hm:m<=h) (p q:W) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h m (YS a b)-(p-q)^m)^2=∑ k∈Icc 1 m,(choose m k:W)^2*(p-q)^(2*(m-k))*(p*(1-p)+q*(1-q))^k/(choose h k:W):=by
 let v:W:=p*(1-p)+q*(1-q);let c:W:=p-q;have h0:∀ a b:U3 h,(Y2 h m (YS a b)-c^m)^2=∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)):=by
  intro a b;rw[W9 hm p q a b,sq,J5];refine Gp rfl fun k1 _=>?_
  rw[J4];refine Gp rfl fun k2 _=>by ring
 have l:∀ k1 k2:ℕ,k1<=h->k2<=h->∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b))=if k1=k2 then v^k1/(choose h k1:W) else 0:=by
  intro k1 k2 t z;have h2:(0:W)<(choose h k1:W):=(by exact_mod_cast Jh t);have hch2:(0:W)<(choose h k2:W):=(by exact_mod_cast Jh z);unfold Y2;have h3:∀ a b:U3 h,Z0 p a*Z0 q b*(((choose h k1:W)⁻¹*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∏ i∈A,ZJ p q a b i)*((choose h k2:W)⁻¹*∑ B∈powersetCard k2 (univ:Finset (Fin h)),∏ j∈B,ZJ p q a b j))=((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j)):=by
   intro a b
   calc
     Z0 p a*Z0 q b*(((choose h k1:W)⁻¹*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∏ i∈A,ZJ p q a b i)*((choose h k2:W)⁻¹*∑ B∈powersetCard k2 (univ:Finset (Fin h)),∏ j∈B,ZJ p q a b j))
         = ((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*((Z0 p a*Z0 q b)*((∑ A∈powersetCard k1 (univ:Finset (Fin h)),∏ i∈A,ZJ p q a b i)*(∑ B∈powersetCard k2 (univ:Finset (Fin h)),∏ j∈B,ZJ p q a b j))):=by ring
     _=((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j)):=by
           congr 1;rw[J5,J4];refine Gp rfl fun A _=>?_
           rw[J4,J4]
  simp_rw[h3];have w :∑ a:U3 h,∑ b:U3 h,((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j))=((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j)):=by
   have h1:∀ a,∑ b:U3 h,((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j))=((choose h k1:W)⁻¹*(choose h k2:W)⁻¹)*∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),∑ b:U3 h,Z0 p a*Z0 q b*((∏ i∈A,ZJ p q a b i)*(∏ j∈B,ZJ p q a b j)):=by intro a;rw[<- J4];congr 1;rw[GO];refine Gp rfl fun A _=>GO
   simp_rw[h1];rw[<- J4];congr 1;rw[GO];refine Gp rfl fun A _=>GO
  rw[w];simp_rw[Wh p q]
  by_cases g:k1=k2
  . subst g;rw[BO rfl]
    have x :∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k1 (univ:Finset (Fin h)),(if A=B then v^A.card else 0)=(choose h k1:W)*v^k1:=by
     have d:∀ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k1 (univ:Finset (Fin h)),(if A=B then v^A.card else 0)=v^k1:=by intro A hA;rw[Finset.sum_ite_eq,BO hA,(US.mp hA).2]
     rw[Gp rfl d,Gq,card_powersetCard,Gs,Gu,JH]
    rw[x];field_simp[Bk h2]
  . rw[BP g]
    have y :∑ A∈powersetCard k1 (univ:Finset (Fin h)),∑ B∈powersetCard k2 (univ:Finset (Fin h)),(if A=B then v^A.card else 0)=0:=by
     refine sum_eq_zero fun A hA=>sum_eq_zero fun B hB=>?_
     have h7:A≠B:=fun h=>g ((US.mp hA).2.symm.trans (h ▸ (US.mp hB).2));exact BP h7
    rw[y,Bs]
 have e :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h m (YS a b)-(p-q)^m)^2=∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)):=by
  refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  rw[show p-q=c from rfl,h0 a b]
 rw[e];have n :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b))=∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)):=by
  have h1:∀ a,∑ b:U3 h,Z0 p a*Z0 q b*∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b))=∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)):=by
   intro a
   trans ∑ b:U3 h,∑ k1∈Icc 1 m,∑ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(Z0 p a*Z0 q b*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)))
   . refine Gp rfl fun b _=>?_
     rw[J4];refine Gp rfl fun k1 _=>?_
     rw[J4];refine Gp rfl fun k2 _=>by ring
   . rw[GO]
     refine Gp rfl fun k1 _=>?_
     rw[GO];refine Gp rfl fun k2 _=>by rw[<- J4]
  simp_rw[h1];rw[GO];refine Gp rfl fun k1 _=>?_
  rw[GO];refine Gp rfl fun k2 _=>by rw[<- J4]
 rw[n];refine Gp rfl fun k1 t=>?_
 have o:k1<=h:=Bh (J6.mp t).2 hm;have d:∀ k2∈Icc 1 m,((choose m k1:W)*c^(m-k1))*((choose m k2:W)*c^(m-k2))*(∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h k1 (ZJ p q a b)*Y2 h k2 (ZJ p q a b)))=if k1=k2 then (choose m k1:W)^2*c^(2*(m-k1))*v^k1/(choose h k1:W)
  else 0:=by
  intro k2 z;have s:k2<=h:=Bh (J6.mp z).2 hm;rw[l k1 k2 o s]
  split_ifs with g
  . subst g;rw[BE];ring
  . ring
 rw[Gp rfl d,Finset.sum_ite_eq,BO t]
lemma WM {h m k:ℕ} (q:k<=m) (h2m:2*m<=h) :((choose h k:W)⁻¹)<=(2*(m:W)/(h:W))^k:=by
 rcases Nat.eq_zero_or_pos k with rfl | hk_pos
 . simp
 have n:k<=h:=by omega
 have c:(0:W)<(choose h k:W):=by exact_mod_cast Jh n
 have d:∀ j,j<=m->(factorial j:W)<=(m:W)^j:=by
  intro j
  induction j with
  | zero => intro _;simp
  | succ j ih =>
    intro s;rw[TX,pow_succ]
    push_cast
    have hj1:((j:W)+1)<=(m:W):=(by exact_mod_cast s);have o:=ih (by omega);nlinarith[show (0:W)<=(factorial j:W) by positivity]
 have e:∀ j,j<=m->((h:W)/2)^j<=(Nat.descFactorial h j:W):=by
  intro j
  induction j with
  | zero => intro _;simp
  | succ j ih =>
    intro s;rw[Nat.descFactorial_succ,pow_succ]
    push_cast
    have i:j<=h:=by omega
    have hhj:(h:W)/2<=((h-j:ℕ):W):=by rw[Nat.cast_sub i];have:(2*j:W)<=(h:W):=(by exact_mod_cast (show 2*j<=h by omega));linarith
    have o:=ih (by omega);have hnn:(0:W)<=((h:W)/2)^j:=(by positivity);nlinarith
 have hrel:(Nat.descFactorial h k:W)=(factorial k:W)*(choose h k:W):=by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose h k
 have g:(0:W)<(h:W):=by
  have:0<h:=by omega
  exact_mod_cast this
 have h1:(choose h k:W)*(2*(m:W)/(h:W))^k>=1:=by
  have h2:(factorial k:W)*(choose h k:W)>=((h:W)/2)^k:=(by linarith[e k q]);have h3:(m:W)^k*(choose h k:W)>=((h:W)/2)^k:=by nlinarith[d k q,Bi c]
  have l:(2*(m:W)/(h:W))^k=(m:W)^k/((h:W)/2)^k:=by rw[<- BD];congr 1;field_simp[Bk g]
  rw[l,Jf,ge_iff_le,one_le_div (by positivity)];linarith
 rw[inv_le_iff_one_le_mul₀' c];linarith
lemma WN {h m:ℕ} (y:2*m<=h) {p q M:W} (hp0:0<=p) (hp1:p<=1) (hq0:0<=q) (hq1:q<=1) (hM:0<M) (z:|p-q| <= M) (hvM:4*(m:W)*(p*(1-p)+q*(1-q))<=(h:W)*M^2) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h m (YS a b)-(p-q)^m)^2<=(4:W)^m*M^(2*m):=by
 have hm:m<=h:=by omega
 rw[XU hm p q];let v:W:=p*(1-p)+q*(1-q);have hv0:0<=v:=by nlinarith
 have l:∀ k∈Icc 1 m,(choose m k:W)^2*(p-q)^(2*(m-k))*v^k/(choose h k:W)<=(4:W)^m*M^(2*m)*((1/2:W)^k):=by
  intro k hk;have hk1:1<=k:=(J6.mp hk).1;have h0:k<=m:=(J6.mp hk).2;have c:(choose m k:W)<=(2:W)^m:=by
   have i:choose m k<=∑ j∈range (m+1),choose m j:=Tn (fun _ _=>Nat.zero_le _) (Gr.mpr (by omega));rw[Nat.sum_range_choose] at i
   exact_mod_cast i
  have d:(choose m k:W)^2<=(4:W)^m:=by have h1:(choose m k:W)^2<=((2:W)^m)^2:=Gw (by positivity) c 2;have h2:((2:W)^m)^2=(4:W)^m:=(by rw[<- BE,Bl,BE];norm_num);linarith
  have g:(p-q)^(2*(m-k))<=M^(2*(m-k)):=by rw[BE,BE,<- BL (p-q)];exact Gw (Bd _) (Gw (B5 _) z 2) (m-k)
  have w:((choose h k:W)⁻¹)<=(2*(m:W)/(h:W))^k:=WM h0 y;have h3:(0:W)<(h:W):=by
   have:0<h:=by omega
   exact_mod_cast this
  have e:(2*(m:W)/(h:W))*v<=(1/2:W)*M^2:=by rw[TR,JW h3];linarith
  have o:v^k/(choose h k:W)<=((1/2:W)*M^2)^k:=by
   rw[div_eq_mul_inv]
   calc
     v^k*(choose h k:W)⁻¹<=v^k*(2*(m:W)/(h:W))^k:=UF w (by positivity)
     _=((2*(m:W)/(h:W))*v)^k:=by rw[<- BC,Bl]
     _<=((1/2:W)*M^2)^k:=Gw (by positivity) e k
  have s:M^(2*(m-k))*(M^2)^k=M^(2*m):=by rw[<- BE,<- pow_add];congr 1;omega
  calc
    (choose m k:W)^2*(p-q)^(2*(m-k))*v^k/(choose h k:W)
        = (choose m k:W)^2*(p-q)^(2*(m-k))*(v^k/(choose h k:W)):=by ring
    _<=(4:W)^m*M^(2*(m-k))*((1/2:W)*M^2)^k:=by
          refine Bb ?_ o (by positivity) (by positivity)
          exact Bb d g (by rw[BE];positivity) (by positivity)
    _=(4:W)^m*(M^(2*(m-k))*(M^2)^k)*((1/2:W)^k):=by rw[BC];ring
    _=(4:W)^m*M^(2*m)*((1/2:W)^k):=by rw[s]
 have t:∑ k∈Icc 1 m,(1/2:W)^k<=1:=by
  have x:∀ n:ℕ,∑ k∈Icc 1 n,(1/2:W)^k=1-(1/2:W)^n:=by
   intro n
   induction n with
   | zero => simp
   | succ n ih =>
     rw[sum_Icc_succ_top (by omega),ih,pow_succ];ring
  rw[x m];have:(0:W)<=(1/2:W)^m:=(by positivity);linarith
 calc
   ∑ k∈Icc 1 m,(choose m k:W)^2*(p-q)^(2*(m-k))*v^k/(choose h k:W)
       <= ∑ k∈Icc 1 m,(4:W)^m*M^(2*m)*((1/2:W)^k):=G8 l
   _=(4:W)^m*M^(2*m)*∑ k∈Icc 1 m,(1/2:W)^k:=by rw[<- J4]
   _<=(4:W)^m*M^(2*m)*1:=UF t (by positivity)
   _=(4:W)^m*M^(2*m):=BF _
def ZK (D h:ℕ) (c:ℕ->W) (M:W) (a b:U3 h):W:=M*∑ m∈range (D+1),c m*M⁻¹^m*Y2 h m (YS a b)
lemma Wq {D h:ℕ} (e:D<=h) (c:ℕ->W) (M:W) (p q:W) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*ZK D h c M a b=M*∑ m∈range (D+1),c m*((p-q)/M)^m:=by
 unfold ZK;have d :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(M*∑ m∈range (D+1),c m*M⁻¹^m*Y2 h m (YS a b))=M*∑ m∈range (D+1),c m*M⁻¹^m*∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*Y2 h m (YS a b):=by
  have i:∀ a,∑ b:U3 h,Z0 p a*Z0 q b*(M*∑ m∈range (D+1),c m*M⁻¹^m*Y2 h m (YS a b))=M*∑ m∈range (D+1),c m*M⁻¹^m*∑ b:U3 h,Z0 p a*Z0 q b*Y2 h m (YS a b):=by
   intro a
   trans ∑ b:U3 h,M*∑ m∈range (D+1),(c m*M⁻¹^m)*(Z0 p a*Z0 q b*Y2 h m (YS a b))
   . refine Gp rfl fun b _=>?_
     rw[<- Be,Bl (Z0 p a*Z0 q b) M,Be];congr 1;rw[J4];refine Gp rfl fun m _=>by ring
   . rw[<- J4,GO];congr 1;refine Gp rfl fun m _=>by rw[<- J4]
  simp_rw[i];rw[<- J4,GO];congr 1;refine Gp rfl fun m _=>by rw[<- J4]
 rw[d];congr 1;refine Gp rfl fun m j=>?_
 have g:m<=h:=Bh (GY.mp (Gr.mp j)) e;rw[Vn g p q];rw[div_eq_mul_inv,BC];ring
lemma WG {c n:Type*} [Fintype c] (S:Finset n) (w:c->W) (o:∀ x,0<=w x) (f:n->c->W) (B:n->W) (s:∀ k∈S,0<=B k) (t:∀ k∈S,∑ x:c,w x*(f k x)^2<=(B k)^2) :∑ x:c,w x*(∑ k∈S,f k x)^2<=(∑ k∈S,B k)^2:=by
 have i:∑ x:c,w x*(∑ k∈S,f k x)^2=∑ k1∈S,∑ k2∈S,∑ x:c,w x*f k1 x*f k2 x:=by
  have v:∀ x:c,w x*(∑ k∈S,f k x)^2=∑ k1∈S,∑ k2∈S,w x*f k1 x*f k2 x:=by
   intro x;rw[sq,J5,J4];refine Gp rfl fun k1 _=>?_
   rw[J4,J4];refine Gp rfl fun k2 _=>by ring
  simp_rw[v];rw[GO];refine Gp rfl fun k1 _=>GO
 rw[i,sq,J5];refine G8 fun k1 j=>?_
 rw[J4];refine G8 fun k2 l=>?_
 have q:(∑ x:c,w x*f k1 x*f k2 x)^2<=(∑ x:c,w x*(f k1 x)^2)*(∑ x:c,w x*(f k2 x)^2):=by
  have e:∑ x:c,w x*f k1 x*f k2 x=∑ x:c,(sqrt (w x)*f k1 x)*(sqrt (w x)*f k2 x):=by
   refine Gp rfl fun x _=>?_
   have hs:=TC (o x)
   calc
     w x*f k1 x*f k2 x=(sqrt (w x)*sqrt (w x))*f k1 x*f k2 x:=by rw[hs]
     _=(sqrt (w x)*f k1 x)*(sqrt (w x)*f k2 x):=by ring
  have d:∀ k,∑ x:c,(sqrt (w x)*f k x)^2=∑ x:c,w x*(f k x)^2:=by
   intro k;refine Gp rfl fun x _=>?_
   rw[BC,Jw (o x)]
  rw[e,<- d k1,<- d k2];exact sum_mul_sq_le_sq_mul_sq univ _ _
 have g:(∑ x:c,w x*(f k1 x)^2)*(∑ x:c,w x*(f k2 x)^2)<=(B k1*B k2)^2:=by rw[BC];exact Bb (t k1 j) (t k2 l) (G9 fun x _=>B1 (o x) (Bd _)) (Bd _)
 have hsq:(∑ x:c,w x*f k1 x*f k2 x)^2<=(B k1*B k2)^2:=Bh q g;have hBnn:0<=B k1*B k2:=B1 (s k1 j) (s k2 l);nlinarith[BL (∑ x:c,w x*f k1 x*f k2 x),JL (∑ x:c,w x*f k1 x*f k2 x)]
lemma XQ {D h:ℕ} (h2D:2*D<=h) (c:ℕ->W) {p q M:W} (n:0<=p) (o:p<=1) (s:0<=q) (t:q<=1) (hM:0<M) (h1:|p-q| <= M) (hvM:4*(D:W)*(p*(1-p)+q*(1-q))<=(h:W)*M^2) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(ZK D h c M a b-M*∑ m∈range (D+1),c m*((p-q)/M)^m)^2<=(M*(2:W)^D*∑ m∈range (D+1),|c m|)^2:=by
 let w:(U3 h)×(U3 h)->W:=fun d=>Z0 p d.1*Z0 q d.2;have hw:∀ d,0<=w d:=fun d=>B1 (Z6 n o d.1) (Z6 s t d.2);let f:ℕ->(U3 h)×(U3 h)->W:=fun m d=>M*(c m*M⁻¹^m*(Y2 h m (YS d.1 d.2)-(p-q)^m));let B:ℕ->W:=fun m=>M * |c m| * (2:W)^D;have g:∀ a b:U3 h,ZK D h c M a b-M*∑ m∈range (D+1),c m*((p-q)/M)^m=∑ m∈range (D+1),f m (a,b):=by
  intro a b;unfold ZK;rw[<- mul_sub,<- UY,J4];refine Gp rfl fun m _=>?_
  simp only[f,div_eq_mul_inv,BC];ring
 have e :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(ZK D h c M a b-M*∑ m∈range (D+1),c m*((p-q)/M)^m)^2=∑ d:(U3 h)×(U3 h),w d*(∑ m∈range (D+1),f m d)^2:=by
  rw[T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  rw[g a b]
 rw[e];have i:∀ m∈range (D+1),∑ d:(U3 h)×(U3 h),w d*(f m d)^2<=(B m)^2:=by
  intro m hm;have v:m<=D:=GY.mp (Gr.mp hm);have h2:2*m<=h:=by omega
  have x:4*(m:W)*(p*(1-p)+q*(1-q))<=(h:W)*M^2:=by have hmn:(m:W)<=(D:W):=(by exact_mod_cast v);have hv0:0<=p*(1-p)+q*(1-q):=(by nlinarith);nlinarith
  have y:=WN h2 n o s t hM h1 x;have z:∑ d:(U3 h)×(U3 h),w d*(f m d)^2=(M*c m*M⁻¹^m)^2*∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h m (YS a b)-(p-q)^m)^2:=by
   rw[T8,J4];refine Gp rfl fun a _=>?_
   rw[J4];refine Gp rfl fun b _=>?_
   simp only[w,f];ring
  rw[z]
  calc
    (M*c m*M⁻¹^m)^2*∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*(Y2 h m (YS a b)-(p-q)^m)^2
        <= (M*c m*M⁻¹^m)^2*((4:W)^m*M^(2*m)):=UF y (Bd _)
    _=M^2*(c m)^2*(4:W)^m:=by
          have j:(M⁻¹^m)^2*M^(2*m)=1:=by rw[<- BE,Bl m 2,<- BC,GD (Bk hM),one_pow]
          calc
            (M*c m*M⁻¹^m)^2*((4:W)^m*M^(2*m))
                = M^2*(c m)^2*(4:W)^m*((M⁻¹^m)^2*M^(2*m)):=by ring
            _=M^2*(c m)^2*(4:W)^m:=by rw[j,BF]
    _<=M^2*(c m)^2*(4:W)^D:=by have h4:(4:W)^m<=(4:W)^D:=pow_le_pow_right₀ (by norm_num) v;exact UF h4 (by positivity)
    _=(B m)^2:=by simp only[B];have h3:((2:W)^D)^2=(4:W)^D:=(by rw[<- BE,Bl,BE];norm_num);rw[BC,BC,BL,h3]
 have h0:∀ m∈range (D+1),0<=B m:=fun m _=>by simp only[B];positivity
 have k:=WG (range (D+1)) w hw f B h0 i;have l:∑ m∈range (D+1),B m=M*(2:W)^D*∑ m∈range (D+1),|c m|:=(by rw[J4];refine Gp rfl fun m _=>by simp only[B];ring)
 rwa [l] at k
def Y4 (R x:W):W:=max (-R) (min R x)
lemma Wr {R:W} (hR:0<=R) (x:W):|Y4 R x| <= R:=by
 unfold Y4;rw[BH];constructor
 . exact JP (-R) _
 . exact BN (by linarith) (JO R x)
lemma WO {R:W} (x y:W) :|Y4 R x-Y4 R y| <= |x-y|:=by
 unfold Y4;have d:∀ a b c:W,|min c a-min c b| <= |a-b|:=by
  intro a b c
  rcases Bj c a with ha | ha <;> rcases Bj c b with hb | hb
  . rw[JR ha,JR hb,Bn,Bg];exact B5 _
  . rw[JR ha,JE hb,Js (by linarith),Js (by linarith)];linarith
  . rw[JE ha,JR hb,Jt (by linarith),Jt (by linarith)];linarith
  . rw[JE ha,JE hb]
 have e:∀ a b c:W,|max c a-max c b| <= |a-b|:=by
  intro a b c
  rcases Bj c a with ha | ha <;> rcases Bj c b with hb | hb
  . rw[JD ha,JD hb]
  . rw[JD ha,JQ hb,Js (by linarith),Js (by linarith)];linarith
  . rw[JQ ha,JD hb,Jt (by linarith),Jt (by linarith)];linarith
  . rw[JQ ha,JQ hb,Bn,Bg];exact B5 _
 exact Bh (e _ _ (-R)) (d x y R)
lemma Wu {R μ:W} (hR:0<R) (e:|μ| <= R/2) (x:W) :|Y4 R x-x| <= (2/R)*(x-μ)^2:=by
 by_cases d:|x| <= R
 . have k:Y4 R x=x:=by
    unfold Y4;rw[BH] at d;rw[JE d.2,JD d.1]
   rw[k,Bn,Bg];positivity
 . push Not at d
   have g:R/2 <= |x-μ|:=by have htri:|x| <= |x-μ| + |μ|:=(by simpa[Jg] using B7 (x-μ) μ);linarith
   have hclip_le:|Y4 R x-x| <= |x-μ|:=by
    unfold Y4
    rcases Bj 0 x with hx0 | hx0
    . have c:R<x:=(by rwa [Js hx0] at d);rw[JR (Bi c),JD (by linarith)];rw[Jt (by linarith)];have hμle:μ<=R/2:=(BH.mp e).2;have:x-μ <= |x-μ|:=JL _;linarith
    . have c:x < -R:=by
       rw[Jt hx0] at d;linarith
      rw[JE (by linarith),JQ (Bi c)];rw[Js (by linarith)];have hμge:-(R/2)<=μ:=(BH.mp e).1;have:-(x-μ) <= |x-μ|:=B8 _;linarith
   have l:|x-μ| <= (2/R) * |x-μ| ^ 2:=by have i:(R/2) * |x-μ| <= |x-μ| * |x-μ|:=Uz g (B5 _);rw[sq];have j:(0:W)<2/R:=(by positivity);have:=UF i (Bi j);have hcancel:(2/R)*(R/2 * |x-μ|) = |x-μ|:=(by field_simp);linarith
   rw[BL] at l;exact Bh hclip_le l
lemma Wv {c:Type*} [Fintype c] (w:c->W) (k:∀ x,0<=w x) (e:∑ x:c,w x=1) (R:W) (f:c->W) :∑ x:c,w x*(Y4 R (f x)-∑ y:c,w y*Y4 R (f y))^2<=∑ x:c,w x*(f x-∑ y:c,w y*f y)^2:=by
 have d:∀ g:c->W,∑ x:c,w x*(g x-∑ y:c,w y*g y)^2=(1/2:W)*∑ x:c,∑ y:c,w x*w y*(g x-g y)^2:=by
  intro g;set μ:=∑ y:c,w y*g y;have l:∑ x:c,w x*(g x-μ)^2=(∑ x:c,w x*(g x)^2)-μ^2:=by
   have i:∀ x,w x*(g x-μ)^2=w x*(g x)^2-2*μ*(w x*g x)+μ^2*w x:=fun x=>by ring
   simp_rw[i,UX,UY,<- J4,e];ring
  have j:∑ x:c,∑ y:c,w x*w y*(g x-g y)^2=2*((∑ x:c,w x*(g x)^2)-μ^2):=by
   have i:∀ x y,w x*w y*(g x-g y)^2=(w x*(g x)^2)*w y+w x*(w y*(g y)^2)-2*(w x*g x)*(w y*g y):=fun x y=>by ring
   simp_rw[i,UY,UX]
   have n:∑ x:c,∑ y:c,(w x*(g x)^2)*w y=∑ x:c,w x*(g x)^2:=by refine Gp rfl fun x _=>by rw[<- J4,e,BF]
   have o:∑ x:c,∑ y:c,w x*(w y*(g y)^2)=∑ y:c,w y*(g y)^2:=by simp_rw[<- J4,<- J5,e,BG]
   have q:∑ x:c,∑ y:c,2*(w x*g x)*(w y*g y)=2*μ^2:=by
    have:∀ x,∑ y:c,2*(w x*g x)*(w y*g y)=2*(w x*g x)*μ:=fun x=>by
     rw[<- J4]
    simp_rw[this,<- J5,<- J4];ring
   rw[n,o,q];ring
  rw[l,j];ring
 rw[d (fun x=>Y4 R (f x)),d f];refine UF (G8 fun x _=>G8 fun y _=>?_) (by norm_num)
 refine UF ?_ (B1 (k x) (k y))
 rw[<- BL (Y4 R (f x)-Y4 R (f y)),<- BL (f x-f y)];exact Gw (B5 _) (WO (f x) (f y)) 2
lemma V5 {c:Type*} [Fintype c] (w:c->W) (e:∀ x,0<=w x) {R:W} (g:0<R) (f:c->W) (d:|∑ x:c,w x*f x| <= R/2) :|∑ x:c,w x*Y4 R (f x)-∑ x:c,w x*f x| <=(2/R)*∑ x:c,w x*(f x-∑ y:c,w y*f y)^2:=by
 set μ:=∑ x:c,w x*f x
 calc
   |∑ x:c,w x*Y4 R (f x)-μ|
       = |∑ x:c,w x*(Y4 R (f x)-f x)|:=by rw[<- UY];congr 1;refine Gp rfl fun x _=>by ring
   _<=∑ x:c,|w x*(Y4 R (f x)-f x)|:=UH _ _
   _=∑ x:c,w x * |Y4 R (f x)-f x|:=by refine Gp rfl fun x _=>by rw[Bz,Js (e x)]
   _<=∑ x:c,w x*((2/R)*(f x-μ)^2):=G8 fun x _=>UF (Wu g d (f x)) (e x)
   _=(2/R)*∑ x:c,w x*(f x-μ)^2:=by rw[J4];refine Gp rfl fun x _=>by ring
def Z2 {h:ℕ} (a:U3 h):W:=(h:W)⁻¹*∑ i:Fin h,(if a i then (1:W) else 0)
lemma Wi {x:W} (d:|x| <= 1) :exp x<=1+x+x^2:=by
 have c:=Real.exp_bound d (show 0<2 by norm_num);rw[T6,Finset.sum_range_one] at c;simp only[pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one,Nat.factorial_two,Nat.cast_ofNat] at c;have hle:exp x-(1+x) <= |exp x-(1+x)|:=JL _;have hcoef:|x| ^ 2*((2+1:W)/(2*2))<=x^2:=(by rw[BL];nlinarith[Bd x])
 linarith
lemma WW {p c:W} (e:0<=p) (g:p<=1) (hlam:|c| <= 1) :∑ b:Bool,Zb p b*exp (c*((if b then (1:W) else 0)-p))<=exp (c^2*(p*(1-p))):=by
 have d:∀ b:Bool,exp (c*((if b then (1:W) else 0)-p))<=1+c*((if b then (1:W) else 0)-p)+(c*((if b then (1:W) else 0)-p))^2:=by
  intro b;refine Wi ?_
  rw[Bz];have hb1:|(if b then (1:W) else 0)-p| <= 1:=by
   cases b <;> simp only[↓reduceIte,TU,BH] <;> constructor <;> linarith
  nlinarith[B5 c,B5 ((if b then (1:W) else 0)-p)]
 calc
   ∑ b:Bool,Zb p b*exp (c*((if b then (1:W) else 0)-p))
       <= ∑ b:Bool,Zb p b*(1+c*((if b then (1:W) else 0)-p)+(c*((if b then (1:W) else 0)-p))^2):=G8 fun b _=>UF (d b) (Yo e g b)
   _=1+c^2*(p*(1-p)):=by simp[Zb];ring
   _<=exp (c^2*(p*(1-p))):=by linarith[Tz (c^2*(p*(1-p)))]
lemma Vg {h:ℕ} (hh:0<h) {p d:W} (q:0<=p) (s:p<=1) (h5:0<d) :∑ a:U3 h,(if d <= |Z2 a-p| then Z0 p a else 0)<=2*exp (-(h:W)*d^2/(4*(p*(1-p))+2*d)):=by
 let v:W:=p*(1-p);have hv0:0<=v:=by nlinarith
 have j:0<2*v+d:=by linarith
 let c:W:=d/(2*v+d);have k:0<c:=Bx h5 j;have l:c<=1:=(Bc j).mpr (by linarith);have hrate:(h:W)*d^2/(4*v+2*d)<=(h:W)*(c*d-c^2*v):=by
  have h1:d^2/(4*v+2*d)<=c*d-c^2*v:=by have w:0<(2*v+d)^2:=sq_pos_of_pos j;have x:0<4*v+2*d:=(by linarith);simp only[c];rw[JW x];have z:(d/(2*v+d)*d-(d/(2*v+d))^2*v)=d^2*(v+d)/(2*v+d)^2:=(by field_simp[Bk j];ring);rw[z,TR,le_div_iff₀ w];have hdiff_nn:0<=d^2*(2*v*d+d^2):=(by positivity);linarith
  have h6:(0:W)<=(h:W):=by positivity
  calc
    (h:W)*d^2/(4*v+2*d)=(h:W)*(d^2/(4*v+2*d)):=by ring
    _<=(h:W)*(c*d-c^2*v):=UF h1 h6
 have e:∀ sgn:W,|sgn| = 1->∑ a:U3 h,(if d<=sgn*(Z2 a-p) then Z0 p a else 0)<=exp (-(h:W)*(c*d-c^2*v)):=by
  intro sgn t;have y:|sgn*c| <= 1:=by rw[Bz,t,BG,B6 k];exact l
  have n:∀ a:U3 h,(if d<=sgn*(Z2 a-p) then Z0 p a else 0)<=exp (-(h:W)*c*d)*(Z0 p a*∏ i:Fin h,exp ((sgn*c)*((if a i then (1:W) else 0)-p))):=by
   intro a;have hw:=Z6 q s a
   split_ifs with hcond
   . have g :∏ i:Fin h,exp ((sgn*c)*((if a i then (1:W) else 0)-p))=exp ((h:W)*c*(sgn*(Z2 a-p))):=by
      rw[<- Real.exp_sum];congr 1;unfold Z2;have h0:(h:W)≠0:=(by positivity);rw[<- J4,UY,Gq,Gs,Gu,JH];field_simp[h0]
     rw[g];have o:1<=exp (-(h:W)*c*d)*exp ((h:W)*c*(sgn*(Z2 a-p))):=by
      rw[<- Jz];refine Real.one_le_exp ?_
      have hhlam:(0:W)<=(h:W)*c:=(by positivity);nlinarith
     calc
       Z0 p a=1*Z0 p a:=(BG _).symm
       _<=(exp (-(h:W)*c*d)*exp ((h:W)*c*(sgn*(Z2 a-p))))*Z0 p a:=Uz o hw
       _=exp (-(h:W)*c*d)*(Z0 p a*exp ((h:W)*c*(sgn*(Z2 a-p)))):=by ring
   . positivity
  calc
    ∑ a:U3 h,(if d<=sgn*(Z2 a-p) then Z0 p a else 0)
        <= ∑ a:U3 h,exp (-(h:W)*c*d)*(Z0 p a*∏ i:Fin h,exp ((sgn*c)*((if a i then (1:W) else 0)-p))):=G8 fun a _=>n a
    _=exp (-(h:W)*c*d)*∏ _i:Fin h,∑ b:Bool,Zb p b*exp ((sgn*c)*((if b then (1:W) else 0)-p)):=by rw[<- J4];congr 1;exact Y7 p (fun _ b=>exp ((sgn*c)*((if b then (1:W) else 0)-p)))
    _<=exp (-(h:W)*c*d)*∏ _i:Fin h,exp ((sgn*c)^2*v):=by
          refine UF ?_ (Bi (Jy _))
          refine Finset.prod_le_prod (fun _ _=>G9 fun b _=>B1 (Yo q s b) (Bi (Jy _))) fun _ _=>WW q s y
    _=exp (-(h:W)*(c*d-c^2*v)):=by
          rw[prod_const,Gs,Gu,<- Real.exp_nat_mul,
            <- Jz]
          congr 1;have h7:sgn^2=1:=(by rw[<- BL,t,one_pow]);rw[BC,h7,BG];ring
 have hunion :∑ a:U3 h,(if d <= |Z2 a-p| then Z0 p a else 0)<=(∑ a:U3 h,(if d<=(1:W)*(Z2 a-p) then Z0 p a else 0))+(∑ a:U3 h,(if d<=(-1:W)*(Z2 a-p) then Z0 p a else 0)):=by
  rw[<- UX];refine G8 fun a _=>?_
  have hw:=Z6 q s a
  split_ifs with h1 h2 h3 <;> try linarith
  . exfalso
    rcases Bj 0 (Z2 a-p) with hge | hle
    . rw[Js hge] at h1;linarith
    . rw[Jt hle] at h1;linarith
 have hpos:=e 1 (by norm_num);have hneg:=e (-1) (by norm_num);have hexp_mono:exp (-(h:W)*(c*d-c^2*v))<=exp (-(h:W)*d^2/(4*v+2*d)):=by
  refine GG.mpr ?_
  have:-(h:W)*d^2/(4*v+2*d)=-((h:W)*d^2/(4*v+2*d)):=(by ring);linarith
 linarith
lemma Xt {h:ℕ} (n:0<h) {p t c:W} (k:0<=p) (l:p<=1) (ht:0<t) (g:sqrt (8*p*(1-p)*t/(h:W))+4*t/(h:W)<=c) :∑ a:U3 h,(if c <= |Z2 a-p| then Z0 p a else 0)<=2*exp (-t):=by
 have d:(0:W)<(h:W):=by exact_mod_cast n
 have e:0<c:=J9 (by positivity) g;have o:sqrt (8*p*(1-p)*t/(h:W))<=c:=Bh (le_add_of_nonneg_right (by positivity)) g;have q:4*t/(h:W)<=c:=Bh (le_add_of_nonneg_left (Gk _)) g;have hv0:0<=p*(1-p):=by nlinarith
 have i:8*p*(1-p)*t/(h:W)<=c^2:=by have:=Gw (Gk _) o 2;rwa [Jw (by positivity)] at this
 have hA:4*(p*(1-p))*t<=(1/2:W)*(h:W)*c^2:=by rw[JW d] at i;linarith
 have hB:2*c*t<=(1/2:W)*(h:W)*c^2:=by rw[JW d] at q;nlinarith
 have j:0<4*(p*(1-p))+2*c:=by linarith
 have hexp:t<=(h:W)*c^2/(4*(p*(1-p))+2*c):=by rw[le_div_iff₀ j];linarith
 refine Bh (Vg n k l e) ?_
 refine UF (GG.mpr ?_) (by norm_num)
 have:-(h:W)*c^2/(4*(p*(1-p))+2*c)=-((h:W)*c^2/(4*(p*(1-p))+2*c)):=by ring
 linarith
lemma WX {h:ℕ} (hh:0<h) {p k:W} (s:0<=p) (w:p<=1) (hhp:(h:W)*p<=1) :∑ a:U3 h,(if k<=(h:W)*Z2 a then Z0 p a*Z2 a else 0)<=p*exp (3-k):=by
 have g:(0:W)<(h:W):=by exact_mod_cast hh
 let c:(U3 h)->W:=fun a=>∑ i:Fin h,(if a i then (1:W) else 0);have t:∀ a:U3 h,(h:W)*Z2 a=c a:=fun a=>by
  simp only[Z2,c];field_simp[Bk g]
 have d:∀ i:Fin h,∑ a:U3 h,(if k<=c a then Z0 p a*(if a i then (1:W) else 0) else 0)<=p*exp (3-k):=by
  intro i;have x:∀ a:U3 h,(if k<=c a then Z0 p a*(if a i then (1:W) else 0) else 0)<=exp (1-k)*(Z0 p a*(if a i then (1:W) else 0)*∏ j∈univ.erase i,exp (if a j then (1:W) else 0)):=by
   intro a;have hw:=Z6 s w a;split_ifs with hcond hia
   . have hsum_erase:c a=1+∑ j∈univ.erase i,(if a j then (1:W) else 0):=by
      simp only[c];rw[<- Finset.add_sum_erase _ _ (GP i),hia,BO rfl]
     rw[<- Real.exp_sum];have y:1<=exp (1-k)*exp (∑ j∈univ.erase i,(if a j then (1:W) else 0)):=by
      rw[<- Jz];refine Real.one_le_exp ?_
      linarith
     calc
       Z0 p a*1=1*(Z0 p a*1):=(BG _).symm
       _<=(exp (1-k)*exp (∑ j∈univ.erase i,(if a j then (1:W) else 0)))*(Z0 p a*1):=Uz y (by linarith)
       _=exp (1-k)*(Z0 p a*1*exp (∑ j∈univ.erase i,(if a j then (1:W) else 0))):=by ring
   . simp
   . positivity
   . simp
  have e :∑ a:U3 h,Z0 p a*((if a i then (1:W) else 0)*∏ j∈univ.erase i,exp (if a j then (1:W) else 0))=p*(1+(exp 1-1)*p)^(h-1):=by
   have v:∀ a:U3 h,(if a i then (1:W) else 0)*∏ j∈univ.erase i,exp (if a j then (1:W) else 0)=∏ j:Fin h,(if j=i then (if a j then (1:W) else 0) else exp (if a j then (1:W) else 0)):=by
    intro a;rw[<- mul_prod_erase univ _ (GP i)];rw[BO rfl];congr 1;refine Ga rfl fun j z=>?_
    rw[BP (T4 z)]
   simp_rw[v];rw[Y7 p (fun j b=>if j=i then (if b then (1:W) else 0) else exp (if b then (1:W) else 0))];rw[<- mul_prod_erase univ _ (GP i)];have n:∑ b:Bool,Zb p b*(if i=i then (if b then (1:W) else 0) else exp (if b then (1:W) else 0))=p:=(by simp[Zb]);rw[n];congr 1;have o:∀ j∈univ.erase i,∑ b:Bool,Zb p b*(if j=i then (if b then (1:W) else 0) else exp (if b then (1:W) else 0))=1+(exp 1-1)*p:=(by intro j z;simp only[BP (T4 z),Gt,Zb,↓reduceIte,TU,Real.exp_zero,BF];ring)
   rw[Ga rfl o,prod_const,Finset.card_erase_of_mem (GP i),Gs,Gu]
  have l:(1+(exp 1-1)*p)^(h-1)<=exp 2:=by
   have he1:exp 1<3:=lt_trans TD (by norm_num);have he0:(0:W)<=exp 1-1:=by linarith[Tz (1:W)]
   calc
     (1+(exp 1-1)*p)^(h-1)
         <= (exp ((exp 1-1)*p))^(h-1):=by
           refine Gw (by nlinarith) ?_ (h-1)
           linarith[Tz ((exp 1-1)*p)]
     _=exp (((h-1:ℕ):W)*((exp 1-1)*p)):=by rw[<- Real.exp_nat_mul]
     _<=exp 2:=by
           refine GG.mpr ?_
           have hhm1:((h-1:ℕ):W)<=(h:W):=(by exact_mod_cast Nat.sub_le h 1);have hprod1:((h-1:ℕ):W)*p<=1:=(by nlinarith);nlinarith
  calc
    ∑ a:U3 h,(if k<=c a then Z0 p a*(if a i then (1:W) else 0) else 0)
        <= ∑ a:U3 h,exp (1-k)*(Z0 p a*((if a i then (1:W) else 0)*∏ j∈univ.erase i,exp (if a j then (1:W) else 0))):=by
          refine G8 fun a _=>?_
          simpa[Be] using x a
    _=exp (1-k)*(p*(1+(exp 1-1)*p)^(h-1)):=by rw[<- J4,e]
    _<=exp (1-k)*(p*exp 2):=UF (UF l s) (Bi (Jy _))
    _=p*exp (3-k):=by rw[<- Be,Bl (exp (1-k)) p,Be,<- Jz];congr 2;ring
 have q :∑ a:U3 h,(if k<=(h:W)*Z2 a then Z0 p a*Z2 a else 0)=(h:W)⁻¹*∑ i:Fin h,∑ a:U3 h,(if k<=c a then Z0 p a*(if a i then (1:W) else 0) else 0):=by
  simp_rw[t];rw[GO,J4];refine Gp rfl fun a _=>?_
  unfold Z2;split_ifs
  . rw[<- Be,Bl (Z0 p a) (h:W)⁻¹,Be];congr 1;rw[J4]
  . simp
 rw[q]
 calc
   (h:W)⁻¹*∑ i:Fin h,∑ a:U3 h,(if k<=c a then Z0 p a*(if a i then (1:W) else 0) else 0)
       <= (h:W)⁻¹*∑ _i:Fin h,p*exp (3-k):=UF (G8 fun i _=>d i) (by positivity)
   _=p*exp (3-k):=by rw[Gq,Gs,Gu,JH];field_simp[Bk g]
def Y5 (μ:Bool×Bool->W) (b:Bool):W:=∑ b2:Bool,μ (b,b2)
def Y6 (μ:Bool×Bool->W) (b:Bool):W:=∑ b1:Bool,μ (b1,b)
def Z9 (μ:Bool×Bool->W):W:=
 let c:=Y5 μ true
 let d:=Y6 μ true
 if 0<c*(1-c)/\0<d*(1-d) then (μ (true,true)-c*d)/sqrt (c*(1-c)*(d*(1-d)))
 else 0
def YT (p:W) (b:Bool):W:=if 0<p*(1-p) then ((if b then (1:W) else 0)-p)/sqrt (p*(1-p)) else 0
lemma WH {p:W} (hp0:0<=p) (hp1:p<=1) (f:Bool->W) :(∑ b:Bool,Zb p b*f b)^2+(∑ b:Bool,Zb p b*f b*YT p b)^2=∑ b:Bool,Zb p b*(f b)^2:=by
 unfold YT
 split_ifs with h
 . simp only[Gt,Zb,↓reduceIte,TU];have i:sqrt (p*(1-p))^2=p*(1-p):=Jw (Bi h);have c:p*(1-p)≠0:=Bk h
   have d:(p*f true*((1-p)/sqrt (p*(1-p)))+(1-p)*f false*((0-p)/sqrt (p*(1-p))))^2=(p*(1-p))*(f true-f false)^2:=by have e:p*f true*((1-p)/sqrt (p*(1-p)))+(1-p)*f false*((0-p)/sqrt (p*(1-p)))=(p*(1-p)*(f true-f false))/sqrt (p*(1-p)):=(by ring);rw[e,BD,i];field_simp[c]
   rw[d];ring
 . have g:p=0\/p=1:=by
    have:p*(1-p)<=0:=le_of_not_gt h;have j:0<=p*(1-p):=(by nlinarith);have k:p*(1-p)=0:=JV this j
    rcases mul_eq_zero.mp k with hp | hp
    . left;exact hp
    . right;linarith
   rcases g with rfl | rfl <;> simp[Zb]
lemma V6 {μ:Bool×Bool->W} (i:∀ x,0<=μ x) (k:∑ x,μ x=1) (f g:Bool->W) :∑ b1:Bool,∑ b2:Bool,μ (b1,b2)*f b1*g b2=(∑ b1:Bool,Y5 μ b1*f b1)*(∑ b2:Bool,Y6 μ b2*g b2)+Z9 μ*(∑ b1:Bool,Y5 μ b1*f b1*YT (Y5 μ true) b1)*(∑ b2:Bool,Y6 μ b2*g b2*YT (Y6 μ true) b2):=by
 let c:=Y5 μ true;let d:=Y6 μ true;have n:Y5 μ false=1-c:=by
  have:Y5 μ true+Y5 μ false=1:=by simp only[Y5,Gt] at *;rw[<- k,T8];simp
  linarith
 have o:Y6 μ false=1-d:=by
  have:Y6 μ true+Y6 μ false=1:=by simp only[Y6,Gt] at *;rw[<- k,T8];simp;ring
  linarith
 have hp1_0:0<=c:=G9 fun _ _=>i _;have hp1_1:c<=1:=(by have:0<=Y5 μ false:=G9 fun _ _=>i _;linarith)
 have hp2_0:0<=d:=G9 fun _ _=>i _;have hp2_1:d<=1:=(by have:0<=Y6 μ false:=G9 fun _ _=>i _;linarith)
 have q:μ (true,false)=c-μ (true,true):=by have:c=μ (true,true)+μ (true,false):=(by simp[c,Y5]);linarith
 have s:μ (false,true)=d-μ (true,true):=by have:d=μ (true,true)+μ (false,true):=(by simp[d,Y6]);linarith
 have t:μ (false,false)=1-c-d+μ (true,true):=by have:μ (true,true)+μ (true,false)+μ (false,true)+μ (false,false)=1:=(by rw[<- k,T8];simp;ring);linarith
 have j :(∑ b1:Bool,∑ b2:Bool,μ (b1,b2)*f b1*g b2)-(∑ b1:Bool,Y5 μ b1*f b1)*(∑ b2:Bool,Y6 μ b2*g b2)=(μ (true,true)-c*d)*(f true-f false)*(g true-g false):=by simp only[Gt,n,o,q,s,t];change μ (true,true)*f true*g true+(c-μ (true,true))*f true*g false+((d-μ (true,true))*f false*g true+(1-c-d+μ (true,true))*f false*g false)-(c*f true+(1-c)*f false)*(d*g true+(1-d)*g false)=(μ (true,true)-c*d)*(f true-f false)*(g true-g false);ring
 by_cases e:0<c*(1-c)/\0<d*(1-d)
 . have hcov_eq :Z9 μ*(∑ b1:Bool,Y5 μ b1*f b1*YT c b1)*(∑ b2:Bool,Y6 μ b2*g b2*YT d b2)=(μ (true,true)-c*d)*(f true-f false)*(g true-g false):=by
    have l:Z9 μ=(μ (true,true)-c*d)/sqrt (c*(1-c)*(d*(1-d))):=by dsimp only[Z9];exact BO e
    rw[l];have h1:∑ b1:Bool,Y5 μ b1*f b1*YT c b1=c*(1-c)*(f true-f false)/sqrt (c*(1-c)):=(by simp only[YT,e.1,↓reduceIte,Gt,n,TU];change c*f true*((1-c)/sqrt (c*(1-c)))+(1-c)*f false*((0-c)/sqrt (c*(1-c)))=c*(1-c)*(f true-f false)/sqrt (c*(1-c));ring)
    have h2:∑ b2:Bool,Y6 μ b2*g b2*YT d b2=d*(1-d)*(g true-g false)/sqrt (d*(1-d)):=by simp only[YT,e.2,↓reduceIte,Gt,o,TU];change d*g true*((1-d)/sqrt (d*(1-d)))+(1-d)*g false*((0-d)/sqrt (d*(1-d)))=d*(1-d)*(g true-g false)/sqrt (d*(1-d));ring
    rw[h1,h2];have hs:sqrt (c*(1-c)*(d*(1-d)))=sqrt (c*(1-c))*sqrt (d*(1-d)):=Jo (Bi e.1) _;rw[hs];have h5:sqrt (c*(1-c))^2=c*(1-c):=Jw (Bi e.1);have h6:sqrt (d*(1-d))^2=d*(1-d):=Jw (Bi e.2);have w:sqrt (c*(1-c))≠0:=Bk (Jq.mpr e.1);have y:sqrt (d*(1-d))≠0:=Bk (Jq.mpr e.2);field_simp[w,y];rw[h5,h6];ring
   change ∑ b1:Bool,∑ b2:Bool,μ (b1,b2)*f b1*g b2=(∑ b1:Bool,Y5 μ b1*f b1)*(∑ b2:Bool,Y6 μ b2*g b2)+Z9 μ*(∑ b1:Bool,Y5 μ b1*f b1*YT c b1)*(∑ b2:Bool,Y6 μ b2*g b2*YT d b2);linarith
 . have z:Z9 μ=0:=by
    dsimp only[Z9];exact BP e
   have v:μ (true,true)-c*d=0:=by
    have h0:c*(1-c)=0\/d*(1-d)=0:=by
     rw[not_and_or,BK,BK] at e
     rcases e with h1 | h2
     . left;exact JV h1 (by nlinarith)
     . right;exact JV h2 (by nlinarith)
    have h00:=i (false,false);have h01:=i (false,true);have h10:=i (true,false);have h11:=i (true,true)
    rcases h0 with hp1 | hp2
    . rcases mul_eq_zero.mp hp1 with hp | hp
      . nlinarith
      . have h7:c=1:=(by linarith);nlinarith
    . rcases mul_eq_zero.mp hp2 with hp | hp
      . nlinarith
      . have h7:d=1:=(by linarith);nlinarith
   rw[z,Br,Br,Bp];rw[v,Br,Br] at j;linarith
lemma Y0 {μ:Bool×Bool->W} (c:∀ x,0<=μ x) (k:∑ x,μ x=1) :|Z9 μ| <= 1:=by
 dsimp only[Z9]
 split_ifs with hnd
 . have e:=c (false,false);have g:=c (false,true);have i:=c (true,false);have j:=c (true,true);have l:Y5 μ true=μ (true,true)+μ (true,false):=(by simp[Y5]);have n:Y6 μ true=μ (true,true)+μ (false,true):=(by simp[Y6]);have htot:μ (true,true)+μ (true,false)+μ (false,true)+μ (false,false)=1:=by rw[<- k,T8];simp;ring
   have d:(μ (true,true)-Y5 μ true*Y6 μ true)^2<=Y5 μ true*(1-Y5 μ true)*(Y6 μ true*(1-Y6 μ true)):=by have q:1-Y5 μ true=μ (false,true)+μ (false,false):=(by linarith);have s:1-Y6 μ true=μ (true,false)+μ (false,false):=(by linarith);have o:μ (true,true)-Y5 μ true*Y6 μ true=μ (true,true)*μ (false,false)-μ (true,false)*μ (false,true):=(by rw[l,n];nlinarith);rw[o,q,s,l,n];nlinarith[Bd (μ (true,true)*μ (false,true)-μ (true,false)*μ (false,false)),B1 e j,B1 g i,B1 e g,B1 e i,B1 j g,B1 j i]
   rw[abs_div,B6 (Jq.mpr (Bw hnd.1 hnd.2)),Bc (Jq.mpr (Bw hnd.1 hnd.2))];rw[<- Real.sqrt_sq_eq_abs];exact G1 d
 . norm_num
def Zd {N:ℕ} (c:U4 N) (f:(U3 N)->W) (S:Finset (Fin N)):W:=∑ u:U3 N,(∏ k:Fin N,Zb (c k) (u k))*f u*(∏ k∈S,YT (c k) (u k))
lemma WC {N:ℕ} (d:U4 N) (w:∀ k,0<=d k) (y:∀ k,d k<=1) (f:(U3 N)->W) :∑ S:Finset (Fin N),(Zd d f S)^2=∑ u:U3 N,(∏ k:Fin N,Zb (d k) (u k))*(f u)^2:=by
 induction N with
 | zero =>
   simp[Zd,Finset.univ_unique,Finset.eq_empty_of_isEmpty]
 | succ n ih =>
   let c:U4 n:=fun k=>d k.succ;let g:Bool->(U3 n)->W:=fun b q=>f (Fin.cons b q);have l :∑ S:Finset (Fin (n+1)),(Zd d f S)^2=∑ S':Finset (Fin n),((Zd d f (S'.map ⟨Fin.succ,TF n⟩))^2+(Zd d f (insert 0 (S'.map ⟨Fin.succ,TF n⟩)))^2):=by
     let e:Bool×Finset (Fin n) ≃ Finset (Fin (n+1)):=
       { toFun:=fun p=>if p.1 then insert 0 (p.2.map ⟨Fin.succ,TF n⟩)
           else p.2.map ⟨Fin.succ,TF n⟩
         invFun:=fun S=>(0∈S,S.preimage Fin.succ (fun a _ b _ h=>TF n h))
         left_inv:=fun ⟨b,S'⟩=>by
           cases b <;> ext <;> simp[Gv]
         right_inv:=fun S=>by
           by_cases z:0∈S
           . simp only[z];ext x;refine Fin.cases ?_ (fun j=>?_) x
             . simp[z]
             . simp[Gv];exact Finset.mem_preimage
           . simp only[z];ext x;refine Fin.cases ?_ (fun j=>?_) x
             . simp[z]
             . simp;exact Finset.mem_preimage }
     rw[<- J7 e,T8,GO]
     refine Gp rfl fun S' _=>by
       simp[e,Bm]
   rw[l];have i:∀ S':Finset (Fin n),Zd d f (S'.map ⟨Fin.succ,TF n⟩)=∑ b:Bool,Zb (d 0) b*Zd c (g b) S'/\Zd d f (insert 0 (S'.map ⟨Fin.succ,TF n⟩))=∑ b:Bool,Zb (d 0) b*Zd c (g b) S'*YT (d 0) b:=by
     intro S';let s:Bool×(U3 n) ≃ (Fin (n+1)->Bool):=
       { toFun:=fun p=>Fin.cons p.1 p.2
         invFun:=fun u=>(u 0,fun k=>u k.succ)
         left_inv:=fun ⟨b,q⟩=>by ext <;> simp
         right_inv:=fun u=>by ext x;refine Fin.cases (by simp) (fun j=>by simp) x }
     constructor
     . unfold Zd;rw[<- J7 s,T8]
       refine Gp rfl fun b _=>?_
       rw[J4];refine Gp rfl fun q _=>?_
       simp only[s,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_map,Uw,c,g];ring
     . unfold Zd;rw[<- J7 s,T8]
       refine Gp rfl fun b _=>?_
       rw[J4,J5];refine Gp rfl fun q _=>?_
       have t:(0:Fin (n+1)) ∉ S'.map ⟨Fin.succ,TF n⟩:=(by simp[Gv]);simp only[s,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_insert t,prod_map,Uw,c,g];ring
   have v :∑ S':Finset (Fin n),((Zd d f (S'.map ⟨Fin.succ,TF n⟩))^2+(Zd d f (insert 0 (S'.map ⟨Fin.succ,TF n⟩)))^2)=∑ S':Finset (Fin n),∑ b:Bool,Zb (d 0) b*(Zd c (g b) S')^2:=by
     refine Gp rfl fun S' _=>?_
     rw[(i S').1,(i S').2];exact WH (w 0) (y 0) (fun b=>Zd c (g b) S')
   rw[v,GO];have o:∀ b:Bool,∑ S':Finset (Fin n),Zb (d 0) b*(Zd c (g b) S')^2=Zb (d 0) b*∑ q:U3 n,(∏ k:Fin n,Zb (c k) (q k))*(g b q)^2:=(by intro b;rw[<- J4,ih c (fun k=>w k.succ) (fun k=>y k.succ) (g b)])
   simp_rw[o];let s:Bool×(U3 n) ≃ (Fin (n+1)->Bool):=
     { toFun:=fun p=>Fin.cons p.1 p.2
       invFun:=fun u=>(u 0,fun k=>u k.succ)
       left_inv:=fun ⟨b,q⟩=>by ext <;> simp
       right_inv:=fun u=>by ext x;refine Fin.cases (by simp) (fun j=>by simp) x }
   symm;rw[<- J7 s,T8];refine Gp rfl fun b _=>?_
   rw[J4];refine Gp rfl fun q _=>?_
   simp only[s,GQ,TG,Fin.cons_zero,Fin.cons_succ,c,g];ring
lemma WY {N:ℕ} (c:Fin N->Bool×Bool->W) (hb:∀ k x,0<=c k x) (h3:∀ k,∑ x,c k x=1) (f g:(U3 N)->W) :∑ u:U3 N,∑ v:U3 N,(∏ k:Fin N,c k (u k,v k))*f u*g v=∑ S:Finset (Fin N),(∏ k∈S,Z9 (c k))*Zd (fun k=>Y5 (c k) true) f S*Zd (fun k=>Y6 (c k) true) g S:=by
 induction N with
 | zero =>
   simp[Zd,Finset.univ_unique,Finset.eq_empty_of_isEmpty]
 | succ n ih =>
   let d:Fin n->Bool×Bool->W:=fun k=>c k.succ;let o:Fin (n+1)->W:=fun k=>Y5 (c k) true;let q:Fin (n+1)->W:=fun k=>Y6 (c k) true;let i:U4 n:=fun k=>Y5 (d k) true;let l:U4 n:=fun k=>Y6 (d k) true;let y:Bool->(U3 n)->W:=fun b u'=>f (Fin.cons b u');let z:Bool->(U3 n)->W:=fun b v'=>g (Fin.cons b v');let ec:Bool×(U3 n) ≃ (Fin (n+1)->Bool):=
     { toFun:=fun p=>Fin.cons p.1 p.2
       invFun:=fun u=>(u 0,fun k=>u k.succ)
       left_inv:=fun ⟨b,u'⟩=>by ext <;> simp
       right_inv:=fun u=>by ext x;refine Fin.cases (by simp) (fun j=>by simp) x }
   have hL :∑ u:Fin (n+1)->Bool,∑ v:Fin (n+1)->Bool,(∏ k:Fin (n+1),c k (u k,v k))*f u*g v=∑ b1:Bool,∑ b2:Bool,c 0 (b1,b2)*(∑ u':U3 n,∑ v':U3 n,(∏ k:Fin n,d k (u' k,v' k))*y b1 u'*z b2 v'):=by
     rw[<- J7 ec,T8];refine Gp rfl fun b1 _=>?_
     have h1:∀ u':U3 n,∑ v:Fin (n+1)->Bool,(∏ k:Fin (n+1),c k ((ec (b1,u')) k,v k))*f (ec (b1,u'))*g v=∑ b2:Bool,c 0 (b1,b2)*∑ v':U3 n,(∏ k:Fin n,d k (u' k,v' k))*y b1 u'*z b2 v':=by
       intro u';rw[<- J7 ec,T8];refine Gp rfl fun b2 _=>?_
       rw[J4];refine Gp rfl fun v' _=>?_
       simp only[ec,GQ,TG,Fin.cons_zero,Fin.cons_succ,d,y,z];ring
     simp_rw[h1];rw[GO];refine Gp rfl fun b2 _=>by rw[<- J4]
   rw[hL];have h7:∀ b1 b2:Bool,∑ u':U3 n,∑ v':U3 n,(∏ k:Fin n,d k (u' k,v' k))*y b1 u'*z b2 v'=∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*Zd i (y b1) S'*Zd l (z b2) S':=fun b1 b2=>ih d (fun k=>hb k.succ) (fun k=>h3 k.succ) (y b1) (z b2);simp_rw[h7];have ha :∑ b1:Bool,∑ b2:Bool,c 0 (b1,b2)*∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*Zd i (y b1) S'*Zd l (z b2) S'=∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*∑ b1:Bool,∑ b2:Bool,c 0 (b1,b2)*Zd i (y b1) S'*Zd l (z b2) S':=by
     have h1:∀ b1,∑ b2:Bool,c 0 (b1,b2)*∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*Zd i (y b1) S'*Zd l (z b2) S'=∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*∑ b2:Bool,c 0 (b1,b2)*Zd i (y b1) S'*Zd l (z b2) S':=by
       intro b1
       trans ∑ b2:Bool,∑ S':Finset (Fin n),(∏ k∈S',Z9 (d k))*(c 0 (b1,b2)*Zd i (y b1) S'*Zd l (z b2) S')
       . refine Gp rfl fun b2 _=>?_
         rw[J4];refine Gp rfl fun S' _=>by ring
       . rw[GO];refine Gp rfl fun S' _=>by rw[<- J4]
     simp_rw[h1];rw[GO];refine Gp rfl fun S' _=>by rw[<- J4]
   rw[ha];have h8:∀ b,Y5 (c 0) b=Zb (o 0) b:=by
     intro b
     cases b
     . have:Y5 (c 0) true+Y5 (c 0) false=1:=by
         simp only[Y5,Gt] at *;rw[<- h3 0,T8];simp
       simp[Zb,o];linarith
     . simp[Zb,o]
   have h9:∀ b,Y6 (c 0) b=Zb (q 0) b:=by
     intro b
     cases b
     . have:Y6 (c 0) true+Y6 (c 0) false=1:=by
         simp only[Y6,Gt] at *;rw[<- h3 0,T8];simp;ring
       simp[Zb,q];linarith
     . simp[Zb,q]
   have t:∀ S':Finset (Fin n),Zd o f (S'.map ⟨Fin.succ,TF n⟩)=∑ b:Bool,Y5 (c 0) b*Zd i (y b) S'/\Zd o f (insert 0 (S'.map ⟨Fin.succ,TF n⟩))=∑ b:Bool,Y5 (c 0) b*Zd i (y b) S'*YT (o 0) b:=by
     intro S';simp_rw[h8];constructor
     . unfold Zd;rw[<- J7 ec,T8]
       refine Gp rfl fun b _=>?_
       rw[J4];refine Gp rfl fun u' _=>?_
       simp only[ec,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_map,Uw,o,i,d,y];ring
     . unfold Zd;rw[<- J7 ec,T8]
       refine Gp rfl fun b _=>?_
       rw[J4,J5];refine Gp rfl fun u' _=>?_
       have s:(0:Fin (n+1)) ∉ S'.map ⟨Fin.succ,TF n⟩:=(by simp[Gv]);simp only[ec,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_insert s,prod_map,Uw,o,i,d,y];ring
   have w:∀ S':Finset (Fin n),Zd q g (S'.map ⟨Fin.succ,TF n⟩)=∑ b:Bool,Y6 (c 0) b*Zd l (z b) S'/\Zd q g (insert 0 (S'.map ⟨Fin.succ,TF n⟩))=∑ b:Bool,Y6 (c 0) b*Zd l (z b) S'*YT (q 0) b:=by
     intro S';simp_rw[h9];constructor
     . unfold Zd;rw[<- J7 ec,T8]
       refine Gp rfl fun b _=>?_
       rw[J4];refine Gp rfl fun v' _=>?_
       simp only[ec,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_map,Uw,q,l,d,z];ring
     . unfold Zd;rw[<- J7 ec,T8]
       refine Gp rfl fun b _=>?_
       rw[J4,J5];refine Gp rfl fun v' _=>?_
       have s:(0:Fin (n+1)) ∉ S'.map ⟨Fin.succ,TF n⟩:=(by simp[Gv]);simp only[ec,GQ,TG,Fin.cons_zero,Fin.cons_succ,prod_insert s,prod_map,Uw,q,l,d,z];ring
   have h5 :∑ S:Finset (Fin (n+1)),(∏ k∈S,Z9 (c k))*Zd o f S*Zd q g S=∑ S':Finset (Fin n),((∏ k∈S'.map ⟨Fin.succ,TF n⟩,Z9 (c k))*Zd o f (S'.map ⟨Fin.succ,TF n⟩)*Zd q g (S'.map ⟨Fin.succ,TF n⟩)+(∏ k∈insert 0 (S'.map ⟨Fin.succ,TF n⟩),Z9 (c k))*Zd o f (insert 0 (S'.map ⟨Fin.succ,TF n⟩))*Zd q g (insert 0 (S'.map ⟨Fin.succ,TF n⟩))):=by
     let e:Bool×Finset (Fin n) ≃ Finset (Fin (n+1)):=
       { toFun:=fun p=>if p.1 then insert 0 (p.2.map ⟨Fin.succ,TF n⟩)
           else p.2.map ⟨Fin.succ,TF n⟩
         invFun:=fun S=>(0∈S,S.preimage Fin.succ (fun a _ b _ h=>TF n h))
         left_inv:=fun ⟨b,S'⟩=>by
           cases b <;> ext <;> simp[Gv]
         right_inv:=fun S=>by
           by_cases h0:0∈S
           . simp only[h0];ext x;refine Fin.cases (by simp[h0]) (fun j=>by simp[Gv];exact Finset.mem_preimage) x
           . simp only[h0]
             ext x;refine Fin.cases (by simp[h0]) (fun j=>by simp;exact Finset.mem_preimage) x }
     rw[<- J7 e,T8,GO];refine Gp rfl fun S' _=>by simp[e,Bm]
   rw[h5];refine Gp rfl fun S' _=>?_
   rw[V6 (hb 0) (h3 0) (fun b1=>Zd i (y b1) S') (fun b2=>Zd l (z b2) S')];have s:(0:Fin (n+1)) ∉ S'.map ⟨Fin.succ,TF n⟩:=(by simp[Gv]);rw[prod_insert s,prod_map,(t S').1,(t S').2,(w S').1,(w S').2];simp only[Uw,d,o,q];ring
theorem Ww {N:ℕ} (d:Fin N->Bool×Bool->W) (w:∀ k x,0<=d k x) (y:∀ k,∑ x,d k x=1) {ρ:W} (ha:0<=ρ) (hc:ρ<=1) (he:∀ k,|Z9 (d k)| <= ρ) (f g:(U3 N)->W) :
 let p1s:=fun k=>Y5 (d k) true
 let c:=fun k=>Y6 (d k) true
 let n:=fun u:U3 N=>∏ k:Fin N,Zb (p1s k) (u k)
 let o:=fun v:U3 N=>∏ k:Fin N,Zb (c k) (v k)
 let q:=∑ u,n u*f u
 let s:=∑ v,o v*g v
 |∑ u:U3 N,∑ v:U3 N,(∏ k:Fin N,d k (u k,v k))*(f u-q)*(g v-s)| <=ρ*sqrt (∑ u,n u*(f u-q)^2)*sqrt (∑ v,o v*(g v-s)^2):=by
 intro p1s c n o q s;have z:∀ k,0<=p1s k:=fun k=>G9 fun _ _=>w k _;have h0:∀ k,p1s k<=1:=fun k=>by
  have h1:Y5 (d k) true+Y5 (d k) false=1:=by simp only[Y5,Gt] at *;rw[<- y k,T8];simp
  have h2:0<=Y5 (d k) false:=G9 fun _ _=>w k _;linarith
 have h3:∀ k,0<=c k:=fun k=>G9 fun _ _=>w k _;have h4:∀ k,c k<=1:=fun k=>by
  have h1:Y6 (d k) true+Y6 (d k) false=1:=by simp only[Y6,Gt] at *;rw[<- y k,T8];simp;ring
  have h2:0<=Y6 (d k) false:=G9 fun _ _=>w k _;linarith
 have h5:∑ u:U3 N,n u=1:=by have h:∑ u:U3 N,∏ k:Fin N,Zb (p1s k) (u k)=∏ k:Fin N,∑ b:Bool,Zb (p1s k) b:=(GB fun k b=>Zb (p1s k) b).symm;simpa[n,Zb] using h
 have h6:∑ v:U3 N,o v=1:=by have h:∑ v:U3 N,∏ k:Fin N,Zb (c k) (v k)=∏ k:Fin N,∑ b:Bool,Zb (c k) b:=(GB fun k b=>Zb (c k) b).symm;simpa[o,Zb] using h
 let e:(U3 N)->W:=fun u=>f u-q;let i:(U3 N)->W:=fun v=>g v-s;have j:Zd p1s e ∅=0:=(by simp only[Zd,Finset.prod_empty,BF,e];simp_rw[mul_sub,UY,<- J5];change q-(∑ u,n u)*q=0;rw[h5,BG,Bn])
 have hg0_empty:Zd c i ∅=0:=by simp only[Zd,Finset.prod_empty,BF,i];simp_rw[mul_sub,UY,<- J5];change s-(∑ v,o v)*s=0;rw[h6,BG,Bn]
 have h7:=WY d w y e i;have hg:=WC p1s z h0 e;have hh:=WC c h3 h4 i;rw[h7];have l :∑ S:Finset (Fin N),(∏ k∈S,Z9 (d k))*Zd p1s e S*Zd c i S=∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,(∏ k∈S,Z9 (d k))*Zd p1s e S*Zd c i S:=(by rw[<- Finset.add_sum_erase _ _ (GP ∅),j];ring)
 rw[l];have t:∀ S∈(univ:Finset (Finset (Fin N))).erase ∅,|∏ k∈S,Z9 (d k)| <= ρ:=by
  intro S hS;have hi:S.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (T4 hS);rw[Finset.abs_prod]
  calc
    ∏ k∈S,|Z9 (d k)| <= ∏ _k∈S,ρ:=Finset.prod_le_prod (fun k _=>B5 _) (fun k _=>he k)
    _=ρ^S.card:=prod_const ρ
    _<=ρ^1:=pow_le_pow_of_le_one ha hc (Finset.Nonempty.card_pos hi)
    _=ρ:=pow_one ρ
 have hj :(∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd p1s e S| * |Zd c i S|)<=sqrt (∑ u,n u*(e u)^2)*sqrt (∑ v,o v*(i v)^2):=by
  have h1:=sum_mul_sq_le_sq_mul_sq ((univ:Finset (Finset (Fin N))).erase ∅) (fun S=>|Zd p1s e S|) (fun S=>|Zd c i S|);have h8:∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd p1s e S| ^ 2<=∑ u,n u*(e u)^2:=(by simp_rw[BL];rw[<- hg];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>Bd _))
  have h9:∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd c i S| ^ 2<=∑ v,o v*(i v)^2:=by simp_rw[BL];rw[<- hh];exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _=>Bd _)
  have hb:0<=∑ u,n u*(e u)^2:=G9 fun u _=>B1 (TS fun k _=>Yo (z k) (h0 k) (u k)) (Bd _);have hd:0<=∑ v,o v*(i v)^2:=G9 fun v _=>B1 (TS fun k _=>Yo (h3 k) (h4 k) (v k)) (Bd _);have hsq:(∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd p1s e S| * |Zd c i S|)^2<=(sqrt (∑ u,n u*(e u)^2)*sqrt (∑ v,o v*(i v)^2))^2:=(by rw[BC,Jw hb,Jw hd];exact Bh h1 (Bb h8 h9 (G9 fun _ _=>Bd _) hb))
  have hLnn:0<=∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd p1s e S| * |Zd c i S|:=G9 fun _ _=>B1 (B5 _) (B5 _);have hRnn:0<=sqrt (∑ u,n u*(e u)^2)*sqrt (∑ v,o v*(i v)^2):=B1 (Gk _) (Gk _);nlinarith
 calc
   |∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,(∏ k∈S,Z9 (d k))*Zd p1s e S*Zd c i S|
       <= ∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|(∏ k∈S,Z9 (d k))*Zd p1s e S*Zd c i S|:=UH _ _
   _<=∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,ρ*(|Zd p1s e S| * |Zd c i S|):=by
         refine G8 fun S hS=>?_
         rw[Bz,Bz,Be];exact Uz (t S hS) (B1 (B5 _) (B5 _))
   _=ρ*∑ S∈(univ:Finset (Finset (Fin N))).erase ∅,|Zd p1s e S| * |Zd c i S|:=by rw[<- J4]
   _<=ρ*(sqrt (∑ u,n u*(e u)^2)*sqrt (∑ v,o v*(i v)^2)):=UF hj ha
   _=ρ*sqrt (∑ u,n u*(e u)^2)*sqrt (∑ v,o v*(i v)^2):=by ring
def Za (p1 p2:W):Bool×Bool->W
 | (true,true) => min p1 p2
 | (true,false) => p1-min p1 p2
 | (false,true) => p2-min p1 p2
 | (false,false) => 1-max p1 p2
lemma ZU {c d:W} (e:0<=c) (g:c<=1) (i:0<=d) (j:d<=1) (x:Bool×Bool):0<=Za c d x:=by
 rcases x with ⟨_ | _,_ | _⟩ <;> simp only[Za]
 . linarith[BN g j]
 . linarith[JB c d]
 . linarith[JO c d]
 . exact BM e i
lemma Yb (c d:W):∑ x:Bool×Bool,Za c d x=1:=by rw[T8];simp only[Gt,Za];have h:=min_add_max c d;linarith
lemma ZR (c d:W):Y5 (Za c d) true=c:=by simp[Y5,Za]
lemma ZL (d c:W):Y6 (Za d c) true=c:=by simp[Y6,Za]
lemma XZ {d c:W} (h10:0<=d) (h11:d<=1) (h20:0<=c) (h21:c<=1) :|Z9 (Za d c)| * sqrt (1-d)*sqrt (1-c)<=min (1-d) (1-c):=by
 dsimp only[Z9];rw[ZR,ZL]
 split_ifs with hnd
 . simp only[Za]
   have k:0<=min d c-d*c:=by
    rcases Bj d c with h | h
    . rw[JR h];nlinarith
    . rw[JE h];nlinarith
   have j:0<sqrt (d*(1-d)*(c*(1-c))):=Jq.mpr (Bw hnd.1 hnd.2);rw[abs_div,Js k,B6 j];have e:0<d:=(by nlinarith);have g:0<c:=(by nlinarith);have i:0<1-d:=(by nlinarith);have l:0<1-c:=by nlinarith
   have o:sqrt (d*(1-d)*(c*(1-c)))=sqrt (d*c)*(sqrt (1-d)*sqrt (1-c)):=by have s:d*(1-d)*(c*(1-c))=(d*c)*((1-d)*(1-c)):=(by ring);rw[s,Jo (by positivity:0<=d*c) ((1-d)*(1-c)),Jo (Bi i) (1-c)]
   rw[o];have q:sqrt (1-d)*sqrt (1-c)≠0:=mul_ne_zero (Bk (Jq.mpr i)) (Bk (Jq.mpr l));have n :(min d c-d*c)/(sqrt (d*c)*(sqrt (1-d)*sqrt (1-c)))*sqrt (1-d)*sqrt (1-c)=(min d c-d*c)/sqrt (d*c):=(by field_simp[q]);rw[n,JW (Jq.mpr (Bw e g))]
   rcases Bj d c with h | h
   . rw[JR h,JE (by linarith)]
     have t:d<=sqrt (d*c):=by
      calc
        d=sqrt (d^2):=(Jx (Bi e)).symm
        _<=sqrt (d*c):=G1 (by nlinarith)
     nlinarith
   . rw[JE h,JR (by linarith)]
     have t:c<=sqrt (d*c):=by
      calc
        c=sqrt (c^2):=(Jx (Bi g)).symm
        _<=sqrt (d*c):=G1 (by nlinarith)
     nlinarith
 . simp only[Bg,Br];exact BM (by linarith) (by linarith)
lemma W2 {d c:W} (s:0<=d) (h11:d<=1) (t:0<=c) (h21:c<=1) :|Z9 (Za d c)| * sqrt d*sqrt c<=min d c:=by
 dsimp only[Z9];rw[ZR,ZL]
 split_ifs with hnd
 . simp only[Za]
   have k:0<=min d c-d*c:=by
    rcases Bj d c with h | h
    . rw[JR h];nlinarith
    . rw[JE h];nlinarith
   have j:0<sqrt (d*(1-d)*(c*(1-c))):=Jq.mpr (Bw hnd.1 hnd.2);rw[abs_div,Js k,B6 j];have e:0<d:=(by nlinarith);have l:0<c:=(by nlinarith);have g:0<1-d:=(by nlinarith);have i:0<1-c:=by nlinarith
   have o:sqrt (d*(1-d)*(c*(1-c)))=sqrt ((1-d)*(1-c))*(sqrt d*sqrt c):=by have v:d*(1-d)*(c*(1-c))=((1-d)*(1-c))*(d*c):=(by ring);rw[v,Jo (by positivity:0<=(1-d)*(1-c)) (d*c),Jo (Bi e) c]
   rw[o];have q:sqrt d*sqrt c≠0:=mul_ne_zero (Bk (Jq.mpr e)) (Bk (Jq.mpr l));have n :(min d c-d*c)/(sqrt ((1-d)*(1-c))*(sqrt d*sqrt c))*sqrt d*sqrt c=(min d c-d*c)/sqrt ((1-d)*(1-c)):=(by field_simp[q]);rw[n,JW (Jq.mpr (Bw g i))]
   rcases Bj d c with h | h
   . rw[JR h]
     have w:1-c<=sqrt ((1-d)*(1-c)):=by
      calc
        1-c=sqrt ((1-c)^2):=(Jx (Bi i)).symm
        _<=sqrt ((1-d)*(1-c)):=G1 (by nlinarith)
     nlinarith
   . rw[JE h]
     have w:1-d<=sqrt ((1-d)*(1-c)):=by
      calc
        1-d=sqrt ((1-d)^2):=(Jx (Bi g)).symm
        _<=sqrt ((1-d)*(1-c)):=G1 (by nlinarith)
     nlinarith
 . simp only[Bg,Br];exact BM s t
lemma Wx {h q:W} (i:0<h) (j:0<=q) :min 1 (h*q)*sqrt q<=sqrt h*q:=by
 rcases Bj (h*q) 1 with hle | hge
 . rw[JE hle];have d:sqrt (h*q)<=1:=by rw[<- Real.sqrt_one];exact G1 hle
   have e:h*q*sqrt q=sqrt h*q*sqrt (h*q):=by
    rw[Jo (Bi i)];have k:sqrt h*sqrt h=h:=TC (Bi i);have g:sqrt q*sqrt q=q:=TC j
    calc
      h*q*sqrt q=(sqrt h*sqrt h)*(sqrt q*sqrt q)*sqrt q:=by rw[k,g]
      _=sqrt h*(sqrt q*sqrt q)*(sqrt h*sqrt q):=by ring
      _=sqrt h*q*(sqrt h*sqrt q):=by rw[g]
   rw[e];nlinarith[B1 (Gk h) j]
 . rw[JR hge,BG];have d:1<=sqrt (h*q):=(by rw[<- Real.sqrt_one];exact G1 hge);rw[Jo (Bi i)] at d;have c:=Uz d (Gk q);rw[BG,Be,TC j] at c;exact c
lemma Yz {d c:W} (e:0<=d) (g:d<=1) (i:0<=c) (j:c<=1) :|Z9 (Za d c)| * sqrt (1-d)<=sqrt (1-c):=by
 rcases Ja (show 0<=1-c by linarith) with h0 | hpos
 . have k:c=1:=(by linarith);subst k;have l:Z9 (Za d 1)=0:=(by simp[Z9,ZL]);rw[l,Bg,Br];exact Gk _
 . have n:0<sqrt (1-c):=Jq.mpr hpos;have h:=Bh (XZ e g i j) (JB (1-d) (1-c));have o:|Z9 (Za d c)| * sqrt (1-d)*sqrt (1-c)<=sqrt (1-c)*sqrt (1-c):=(by rwa [TC (Bi hpos)]);exact le_of_mul_le_mul_right o n
lemma YF {d c:W} (g:0<=d) (i:d<=1) (e:0<=c) (j:c<=1) :|Z9 (Za d c)| * sqrt d<=sqrt c:=by
 rcases Ja e with rfl | hpos
 . have k:Z9 (Za d 0)=0:=by
    simp[Z9,ZL]
   rw[k,Bg,Br];exact Gk _
 . have l:0<sqrt c:=Jq.mpr hpos;have h:=Bh (W2 g i e j) (JB d c);have n:|Z9 (Za d c)| * sqrt d*sqrt c<=sqrt c*sqrt c:=(by rwa [TC (Bi hpos)]);exact le_of_mul_le_mul_right n l
lemma XE {h L C2 r1 r2 q2 ρ:W} (t:0<h) (hL:1<=L) (hC2:1<=C2) (hc:0<=r1) (h3:0<=r2) (v:0<=q2) (h4:0<=ρ) (o:ρ<=1) (q:ρ*sqrt r1<=sqrt r2) (s:r2<=2*q2+C2*(L/h)) :min 1 (h*q2)*ρ*(sqrt (r1*L/h)+L/h)*(sqrt (r2*L/h)+L/h)<=(3*C2+7)*(L^2/h)*q2:=by
 have w:0<L:=by linarith
 have c:0<L/h:=Bx w t;have x:min 1 (h*q2)<=1:=JO _ _;have g:min 1 (h*q2)<=h*q2:=JB _ _;have d:0<=min 1 (h*q2):=BM JM (by positivity);have k:L<=L^2:=by nlinarith
 have i:sqrt L<=L:=by have:sqrt L^2=L:=Jw (Bi w);nlinarith[Gk L]
 have hd:sqrt (r1*L/h)=sqrt r1*sqrt (L/h):=by rw[Ju,Jo hc]
 have he:sqrt (r2*L/h)=sqrt r2*sqrt (L/h):=by rw[Ju,Jo h3]
 have y:sqrt r2<=2*sqrt q2+C2*sqrt (L/h):=by
  have l:2*q2+C2*(L/h)<=(2*sqrt q2+C2*sqrt (L/h))^2:=by
   have hC2_sq:C2<=C2^2:=(by nlinarith);have h5:sqrt q2^2=q2:=Jw v;have h6:sqrt (L/h)^2=L/h:=Jw (Bi c);have hcross:0<=4*C2*sqrt q2*sqrt (L/h):=by positivity
   calc
     2*q2+C2*(L/h)<=4*q2+C2^2*(L/h)+4*C2*sqrt q2*sqrt (L/h):=by nlinarith
     _=(2*sqrt q2)^2+4*C2*sqrt q2*sqrt (L/h)+(C2*sqrt (L/h))^2:=by rw[BC,BC,h5,h6];ring
     _=(2*sqrt q2+C2*sqrt (L/h))^2:=by ring
  calc
    sqrt r2<=sqrt ((2*sqrt q2+C2*sqrt (L/h))^2):=G1 (Bh s l)
    _=2*sqrt q2+C2*sqrt (L/h):=Jx (by positivity)
 have h7:min 1 (h*q2)*sqrt r2*sqrt (L/h)*(L/h)<=(C2+2)*(L^2/h)*q2:=by
  have z:min 1 (h*q2)*sqrt r2*sqrt (L/h)*(L/h)<=2*(min 1 (h*q2)*sqrt q2)*sqrt (L/h)*(L/h)+C2*min 1 (h*q2)*(sqrt (L/h)^2)*(L/h):=by have hm:=UF y d;have hm2:=Uz hm (B1 (Gk (L/h)) (Bi c));linarith
  have hA:2*(min 1 (h*q2)*sqrt q2)*sqrt (L/h)*(L/h)<=2*(L^2/h)*q2:=by
   have n:=Wx t v;have j:sqrt h*sqrt (L/h)=sqrt L:=by rw[Jp (Bi w),mul_div_cancel₀ _ (Bk (Jq.mpr t))]
   calc
     2*(min 1 (h*q2)*sqrt q2)*sqrt (L/h)*(L/h)
         <= 2*(sqrt h*q2)*sqrt (L/h)*(L/h):=by have e:0<=2*(sqrt (L/h)*(L/h)):=(by positivity);have:=Uz n e;linarith
     _=2*(sqrt h*sqrt (L/h))*(L/h)*q2:=by ring
     _=2*sqrt L*(L/h)*q2:=by rw[j]
     _<=2*L*(L/h)*q2:=by have:=Uz i (show 0<=(L/h)*q2 by positivity);linarith
     _=2*(L^2/h)*q2:=by ring
  have hB:C2*min 1 (h*q2)*(sqrt (L/h)^2)*(L/h)<=C2*(L^2/h)*q2:=by
   rw[Jw (Bi c)];have hstep:C2*min 1 (h*q2)*(L/h)*(L/h)<=C2*(h*q2)*(L/h)*(L/h):=(by have e:0<=C2*((L/h)*(L/h)):=(by positivity);have:=Uz g e;linarith)
   have heq:C2*(h*q2)*(L/h)*(L/h)=C2*(L^2/h)*q2:=(by field_simp[Bk t]);linarith
  linarith
 have hT1:min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(sqrt r2*sqrt (L/h))<=(C2+2)*(L^2/h)*q2:=by
  have z:min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(sqrt r2*sqrt (L/h))=min 1 (h*q2)*(ρ*sqrt r1)*sqrt r2*(sqrt (L/h)^2):=(by ring);rw[z,Jw (Bi c)]
  calc
    min 1 (h*q2)*(ρ*sqrt r1)*sqrt r2*(L/h)
        <= min 1 (h*q2)*sqrt r2*sqrt r2*(L/h):=by have h0:=UF q d;exact Uz (Uz h0 (Gk _)) (Bi c)
    _=min 1 (h*q2)*r2*(L/h):=by rw[Be (min 1 (h*q2)),TC h3]
    _<=min 1 (h*q2)*(2*q2+C2*(L/h))*(L/h):=by have:=UF s d;exact Uz this (Bi c)
    _=2*min 1 (h*q2)*(L/h)*q2+C2*min 1 (h*q2)*(L/h)^2:=by ring
    _<=2*1*(L/h)*q2+C2*(h*q2)*(L/h)^2:=by
          have ha:2*min 1 (h*q2)*(L/h)*q2<=2*1*(L/h)*q2:=by have e:0<=2*((L/h)*q2):=(by positivity);have:=Uz x e;linarith
          have hb:C2*min 1 (h*q2)*(L/h)^2<=C2*(h*q2)*(L/h)^2:=by have e:0<=C2*(L/h)^2:=(by positivity);have:=Uz g e;linarith
          linarith
    _<=2*(L^2/h)*q2+C2*(L^2/h)*q2:=by
          have ha:2*1*(L/h)*q2<=2*(L^2/h)*q2:=by have:=UA k (Bi t);have h2:=Uz this v;linarith
          have hb:C2*(h*q2)*(L/h)^2=C2*(L^2/h)*q2:=(by field_simp[Bk t]);linarith
    _=(C2+2)*(L^2/h)*q2:=by ring
 have hT2:min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(L/h)<=(C2+2)*(L^2/h)*q2:=by
  have z:min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(L/h)<=min 1 (h*q2)*sqrt r2*sqrt (L/h)*(L/h):=by have h0:=UF q d;have h2:=Uz h0 (B1 (Gk (L/h)) (Bi c));linarith
  exact Bh z h7
 have hT3:min 1 (h*q2)*ρ*(L/h)*(sqrt r2*sqrt (L/h))<=(C2+2)*(L^2/h)*q2:=by
  have z:min 1 (h*q2)*ρ*(L/h)*(sqrt r2*sqrt (L/h))<=min 1 (h*q2)*1*(L/h)*(sqrt r2*sqrt (L/h)):=by have e:0<=min 1 (h*q2)*((L/h)*(sqrt r2*sqrt (L/h))):=(by positivity);have:=Uz o e;linarith
  have h2:min 1 (h*q2)*1*(L/h)*(sqrt r2*sqrt (L/h))=min 1 (h*q2)*sqrt r2*sqrt (L/h)*(L/h):=(by ring);linarith
 have hT4:min 1 (h*q2)*ρ*(L/h)*(L/h)<=(L^2/h)*q2:=by
  have z:min 1 (h*q2)*ρ*(L/h)*(L/h)<=(h*q2)*1*(L/h)*(L/h):=by have hm:min 1 (h*q2)*ρ<=(h*q2)*1:=Bb g o h4 (by positivity);have h2:=Uz hm (B1 (Bi c) (Bi c));linarith
  have h2:(h*q2)*1*(L/h)*(L/h)=(L^2/h)*q2:=(by field_simp[Bk t]);linarith
 rw[hd,he];have h8 :min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h)+L/h)*(sqrt r2*sqrt (L/h)+L/h)=min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(sqrt r2*sqrt (L/h))+min 1 (h*q2)*ρ*(sqrt r1*sqrt (L/h))*(L/h)+min 1 (h*q2)*ρ*(L/h)*(sqrt r2*sqrt (L/h))+min 1 (h*q2)*ρ*(L/h)*(L/h):=by ring
 rw[h8];linarith
def Z3 (P:Bv W) (t:W):W:=(P (Iic t)).toReal
def ZV (P:Bv W) (t:W):W:=(P (Ioi t)).toReal
def Zn (P:Bv W) (u:W):W:=sInf {x:W | u<=Z3 P x}
def Z5 (p:W) (P:Bv W):W:=((∫⁻ x,(ofReal |x|)^(2*p) ∂P)^(1/2:W)).toReal
section
open Set (Iic Ioi Ioo Ioc Ico Iio indicator indicator_of_mem indicator_of_notMem EqOn Ioo_subset_Ioo Ioi_subset_Ioi Ioc_subset_Ioi_self Ioc_union_Ioi_eq_Ioi Ioc_disjoint_Ioi_same Ico_union_Ico_eq_Ico Iic_subset_Iic Ioi_subset_Ici_self compl_Iic)
open Filter (Eventually)
open ENNReal (ofReal ofReal_mul ofReal_add ofReal_sub ofReal_le_ofReal ofReal_rpow_of_nonneg ofReal_zero ofReal_one ofReal_toReal ofReal_ne_top ofReal_pos ofReal_eq_zero ofReal_lt_top toReal_nonneg toReal_ofReal toReal_mul toReal_inv toReal_rpow toReal_mono toReal_one toReal_sub_of_le one_ne_top mul_lt_top add_lt_top one_lt_top inv_lt_top inv_mul_cancel)
open Real (rpow_nonneg rpow_le_rpow rpow_pos_of_pos rpow_mul rpow_add rpow_add_one rpow_one rpow_natCast rpow_neg one_rpow zero_rpow mul_rpow div_rpow rpow_le_rpow_of_exponent_le one_lt_rpow rpow_lt_rpow sqrt log sqrt_pos sqrt_nonneg sqrt_le_one sqrt_le_sqrt sq_sqrt mul_self_sqrt sqrt_eq_rpow log_le_log log_rpow volume_Ioo volume_Ioc volume_Ico enorm_eq_ofReal)
open intervalIntegral (integral_of_le intervalIntegrable_rpow')
abbrev VO:Set (W×W):={z | z.1<z.2}
abbrev WZ (x y:W):Set (W×W):={w | w.1<w.2/\x<=w.1/\w.2<y}
abbrev WI (s t:W):Set (W×W):={z | z.1<=s/\t<z.2}
abbrev k2 (p:W) (w:W×W):W:=p*(p-1)*(w.2-w.1)^(p-2)
abbrev K2 (p:W) (w:W×W):Z:=ofReal (k2 p w)
lemma V0:Ji VO:=Gn J0 J1
lemma VG (s t:W):Ji (WI s t):=(Go J0 Gm).inter (Gn Gm J1)
lemma VY (x y:W):Ji (WZ x y):=V0.inter ((Go Gm J0).inter (Gn J1 Gm))
lemma U2 (p:W):B0 (K2 p):=(Gm.mul ((J1.sub J0).pow_const _)).ennreal_ofReal
lemma VQ (P:Bv W) [Tj P] (t:W):Z3 P t=ProbabilityTheory.cdf P t:=by rw[ProbabilityTheory.cdf_eq_real,measureReal_def,Z3]
lemma Zf (P:Bv W) (t:W):0<=Z3 P t:=toReal_nonneg
lemma Zj (P:Bv W) [Tj P] (t:W):Z3 P t<=1:=by rw[VQ];exact ProbabilityTheory.cdf_le_one P t
lemma VH (P:Bv W) [Tj P] (t:W):ofReal (Z3 P t)=P (Iic t):=by rw[Z3,Te (Je P _)]
lemma ZP (P:Bv W) [Tj P] (t:W):ZV P t=1-Z3 P t:=by unfold ZV Z3;rw[compl_Iic.symm,measure_compl G6 (Je P _),JI,toReal_sub_of_le (by simpa using prob_le_one) one_ne_top,toReal_one]
lemma Ye (P:Bv W) (t:W):0<=ZV P t:=toReal_nonneg
lemma WP (P:Bv W) [Tj P] (t:W):ZV P t<=1:=by rw[ZP];linarith[Zf P t]
lemma VZ (P:Bv W) [Tj P] (t:W):ofReal (ZV P t)=P (Ioi t):=by rw[ZV,Te (Je P _)]
lemma V1 (P:Bv W) [Tj P]:Monotone (Z3 P):=fun _ _ h=>toReal_mono (Je P _) (measure_mono (Iic_subset_Iic.mpr h))
lemma Z7 (P:Bv W) [Tj P]:B0 (Z3 P):=(V1 P).measurable
lemma Yd (P:Bv W) [Tj P]:B0 (ZV P):=(show Antitone (ZV P) from fun _ _ h=>by
 rw[ZP,ZP];linarith[V1 P h]).measurable
lemma U0 (P:Bv W) [Tj P] {u:W} (c:u<1):{x:W | u<=Z3 P x}.Nonempty:=by
 rcases ((ProbabilityTheory.tendsto_cdf_atTop P).eventually (Ioi_mem_nhds c)).exists with ⟨x,hx⟩
 exact⟨x,by change u<=Z3 P x;rw[VQ];exact hx.le⟩
lemma VW (P:Bv W) [Tj P] {u:W} (d:0<u):BddBelow {x:W | u<=Z3 P x}:=by
 rcases Filter.eventually_atBot.mp ((ProbabilityTheory.tendsto_cdf_atBot P).eventually (Iio_mem_nhds d)) with ⟨M,hM⟩
 refine⟨M,fun x e=>?_⟩
 by_contra h;push Not at h;have c:=hM x h.le;rw[<- VQ] at c;exact not_lt_of_ge e c
theorem ZM (P:Bv W) [Tj P] {u:W} (i:u∈Ioo (0:W) 1) (t:W):Zn P u<=t ↔ u<=Z3 P t:=by
 have d:=U0 P i.2;have c:=VW P i.1;refine⟨fun g=>?_,fun h=>csInf_le c h⟩
 have e:Filter.Tendsto (Z3 P) (nhdsWithin t (Ioi t)) (nhds (Z3 P t)):=by rw[VQ];exact (((ProbabilityTheory.cdf P).right_continuous t).mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)).congr fun x=>(VQ P x).symm
 refine ge_of_tendsto e ?_
 filter_upwards [self_mem_nhdsWithin] with y hy
 rcases (csInf_lt_iff c d).mp (g.trans_lt hy) with ⟨x,hx,hxy⟩
 exact hx.trans (V1 P hxy.le)
theorem YA (P:Bv W) [Tj P]:MonotoneOn (Zn P) (Ioo (0:W) 1):=fun _ hu _ hv h=>csInf_le_csInf (VW P hu.1) (U0 P hv.2) fun _ c=>h.trans c
theorem Zx (P:Bv W) [Tj P]:B0 (Zn P):=by
 refine measurable_of_Iic fun t=>?_
 have e:∀ (s:Set W) (c:W),Ji s->(∀ u∈s,Zn P u=c)->Ji ((Zn P) ⁻¹' Iic t ∩ s):=fun s c hs h=>by
  by_cases j:c<=t
  . convert hs;ext u;by_cases d:u∈s <;> simp[d,h,j]
  . convert MeasurableSet.empty;ext u;by_cases d:u∈s <;> simp[d,h,j]
 have g:∀ u∈Iic (0:W),Zn P u=0:=fun u d=>by
  have:{x:W | u<=Z3 P x}=Set.univ:=Set.eq_univ_iff_forall.mpr fun x=>d.trans (Zf P x);rw[Zn,this,Real.sInf_univ]
 have i:∀ u∈Ioi (1:W),Zn P u=0:=fun u d=>by
  have:{x:W | u<=Z3 P x}=∅:=Set.eq_empty_iff_forall_notMem.mpr fun x l=>not_le_of_gt ((Zj P x).trans_lt d) l;rw[Zn,this,Real.sInf_empty]
 have k:Iic (0:W) ∪ Ioo (0:W) 1 ∪ {1} ∪ Ioi 1=Set.univ:=by
  ext u;simp only[Set.mem_union,JX,JT,Tg,JU,Set.mem_univ,iff_true]
  rcases le_or_gt u 0 with h | h;exact Or.inl (Or.inl (Or.inl h))
  rcases lt_trichotomy u 1 with h1 | h1 | h1
  . exact Or.inl (Or.inl (Or.inr ⟨h,h1⟩))
  . exact Or.inl (Or.inr h1)
  . exact Or.inr h1
 rw[show (Zn P) ⁻¹' Iic t=((Zn P) ⁻¹' Iic t ∩ Iic 0) ∪ ((Zn P) ⁻¹' Iic t ∩ Ioo (0:W) 1) ∪ ((Zn P) ⁻¹' Iic t ∩ {1}) ∪ ((Zn P) ⁻¹' Iic t ∩ Ioi 1) by
  rw[<- Ut,<- Ut,<- Ut,k,Set.inter_univ]]
 refine (((e _ 0 G6 g).union ?_).union (e _ (Zn P 1) (UR 1) fun _ d=>by rw[Tg.mp d])).union (e _ 0 G5 i)
 have:(Zn P) ⁻¹' Iic t ∩ Ioo (0:W) 1=Iic (Z3 P t) ∩ Ioo (0:W) 1:=by ext u;simp only[Set.mem_inter_iff,Gz,JX];exact and_congr_left fun d=>ZM P d t
 rw[this];exact G6.inter G4
lemma Vo (x:W):ofReal (max x 0)=ofReal x:=by
 rcases Bj x 0 with h | h
 . rw[JD h,ofReal_zero,ofReal_eq_zero.mpr h]
 . rw[JQ h]
lemma VI {a b:W} (d:0<=a) (e:b<=1) :volume (Ioo (0:W) 1 ∩ {u:W | a<u/\u<=b})=ofReal (max (b-a) 0):=by
 have c:Ioc a b \ {(1:W)} ⊆ Ioo (0:W) 1 ∩ Ioc a b:=fun u ⟨⟨h1,h2⟩,hne⟩=>⟨⟨d.trans_lt h1,lt_of_le_of_ne (h2.trans e) (mt Tg.mpr hne)⟩,h1,h2⟩;have h1:volume (Ioo (0:W) 1 ∩ Ioc a b)=volume (Ioc a b):=JV (measure_mono Set.inter_subset_right) ((measure_sdiff_null T5).symm.le.trans (measure_mono c));change volume (Ioo (0:W) 1 ∩ Ioc a b)=_;rw[h1,volume_Ioc,Vo]
theorem Wa (P:Bv W) [Tj P] :(volume.restrict (Ioo (0:W) 1)).map (Zn P)=P:=by
 have:Tj (volume.restrict (Ioo (0:W) 1)):=⟨by rw[Measure.restrict_apply_univ,volume_Ioo,Bo,ofReal_one]⟩;have:Tj ((volume.restrict (Ioo (0:W) 1)).map (Zn P)):=Ui (Zx P).aemeasurable;refine Measure.ext_of_Iic _ P fun t=>?_
 rw[Gf (Zx P) G6,Measure.restrict_apply ((Zx P) G6),Set.inter_comm]
 have:Ioo (0:W) 1 ∩ (Zn P) ⁻¹' Iic t=Ioo (0:W) 1 ∩ {u:W | 0<u/\u<=Z3 P t}:=by ext u;simp only[Set.mem_inter_iff,JT,Gz,JX,Gg];exact⟨fun ⟨hu,hl⟩=>⟨hu,hu.1,(ZM P hu t).mp hl⟩,fun ⟨hu,_,hl⟩=>⟨hu,(ZM P hu t).mpr hl⟩⟩
 rw[this,VI BI (Zj P t),Bo,Vo,VH]
def V2 (P Q:Bv W):Bv (W×W):=(volume.restrict (Ioo (0:W) 1)).map (fun u=>(Zn P u,Zn Q u))
lemma WQ (P Q:Bv W) [Tj P] [Tj Q]:(V2 P Q).fst=P:=by unfold V2 Measure.fst;rw[GV J0 ((Zx P).prodMk (Zx Q))];exact Wa P
lemma Vu (P Q:Bv W) [Tj P] [Tj Q]:(V2 P Q).snd=Q:=by unfold V2 Measure.snd;rw[GV J1 ((Zx P).prodMk (Zx Q))];exact Wa Q
lemma Vj (P Q:Bv W) [Tj P] [Tj Q]:(V2 P Q).map Prod.swap=V2 Q P:=by unfold V2;rw[GV GM ((Zx P).prodMk (Zx Q))];rfl
lemma VR (P Q:Bv W) [Tj P] [Tj Q] (s t:W) :V2 P Q (WI s t)=ofReal (max (Z3 P s-Z3 Q t) 0):=by
 have c:=(Zx P).prodMk (Zx Q);rw[V2,Gf c (VG s t),Measure.restrict_apply (c (VG s t)),Set.inter_comm]
 have:Ioo (0:W) 1 ∩ (fun u=>(Zn P u,Zn Q u)) ⁻¹' WI s t=Ioo (0:W) 1 ∩ {u:W | Z3 Q t<u/\u<=Z3 P s}:=by
  ext u;simp only[Set.mem_inter_iff,Gz,Gg];refine and_congr_right fun d=>?_
  have h1:=ZM P d s;have h2:t<Zn Q u ↔ Z3 Q t<u:=by rw[<- BJ,<- BJ,ZM Q d t]
  tauto
 rw[this,VI (Zf Q t) (Zj P s)]
lemma VJ {P:Bv W} [Tj P] {d:Bv (W×W)} (c:d.fst=P):Tj d:=⟨by
 have e:d.fst Set.univ=P Set.univ:=by rw[c]
 rw[Measure.fst_apply MeasurableSet.univ,Set.preimage_univ] at e;rw[e,JI]⟩
lemma Vv {c:Bv (W×W)} {Q:Bv W} (h:c.snd=Q):(c.map Prod.swap).fst=Q:=by rw[Measure.fst,GV J0 GM];exact h
lemma Vw {c:Bv (W×W)} {P:Bv W} (h:c.fst=P):(c.map Prod.swap).snd=P:=by rw[Measure.snd,GV J1 GM];exact h
lemma VK {P Q:Bv W} [Tj P] [Tj Q] {c:Bv (W×W)} (d:c.fst=P) (e:c.snd=Q) (s t:W) :ofReal (max (Z3 P s-Z3 Q t) 0)<=c (WI s t):=by
 rcases le_or_gt (Z3 P s) (Z3 Q t) with h | h
 . rw[JD (sub_nonpos.mpr h),ofReal_zero];exact zero_le
 . rw[JQ (B9.mpr h.le),ofReal_sub _ (Zf Q t),VH,VH,tsub_le_iff_right]
   calc P (Iic s)=c (Prod.fst ⁻¹' Iic s):=by rw[<- d,Measure.fst_apply G6]
     _<=c (WI s t ∪ Prod.snd ⁻¹' Iic t):=measure_mono fun z g=>(le_or_gt z.2 t).elim Or.inr fun i=>Or.inl ⟨g,i⟩
     _<=c (WI s t)+c (Prod.snd ⁻¹' Iic t):=measure_union_le _ _
     _=c (WI s t)+Q (Iic t):=by rw[<- e,Measure.snd_apply G6]
lemma Ws (a b:W):|a-b| = max (a-b) 0+max (b-a) 0:=by
 rcases Bj a b with h | h
 . rw[JD (sub_nonpos.mpr h),JQ (B9.mpr h),Bq,JK,Js (B9.mpr h)]
 . rw[JQ (B9.mpr h),JD (sub_nonpos.mpr h),Bp,Js (B9.mpr h)]
lemma Vk {c:Bv (W×W)} [Tj c] :∫⁻ z,ofReal (max (z.2-z.1) 0) ∂c=∫⁻ t:W,c (WI t t):=by
 have d:∀ z:W×W,ofReal (max (z.2-z.1) 0)=∫⁻ t:W,indicator (Ico z.1 z.2) (1:W->Z) t:=fun z=>by
  rw[lintegral_indicator_one G3,volume_Ico,Vo]
 simp_rw[d]
 have e:Ji {p:(W×W)×W | p.1.1<=p.2/\p.2<p.1.2}:=(Go (J0.comp J0) J1).inter (Gn J1 (J1.comp J0));have g:B0 (fun p:(W×W)×W=>indicator (Ico p.1.1 p.1.2) (1:W->Z) p.2):=by
  rw[show (fun p:(W×W)×W=>indicator (Ico p.1.1 p.1.2) (1:W->Z) p.2)=indicator {p:(W×W)×W | p.1.1<=p.2/\p.2<p.1.2} 1 by ext ⟨z,t⟩;simp[indicator]];exact measurable_one.indicator e
 rw[UM g.aemeasurable];congr 1;ext t;rw[show (fun z:W×W=>indicator (Ico z.1 z.2) (1:W->Z) t)=indicator (WI t t) 1 by ext z;simp[indicator],lintegral_indicator_one (VG t t)]
lemma Vx {c:Bv (W×W)} [Tj c] :∫⁻ z,(ofReal |z.1-z.2|)^(1:W) ∂c=(∫⁻ t:W,c (WI t t))+∫⁻ t:W,(c.map Prod.swap) (WI t t):=by
 have d:B0 (fun z:W×W=>ofReal (max (z.2-z.1) 0)):=((J1.sub J0).max Gm).ennreal_ofReal;have:Tj (c.map Prod.swap):=Ui GM.aemeasurable
 calc ∫⁻ z,(ofReal |z.1-z.2|)^(1:W) ∂c
     = ∫⁻ z,(ofReal (max (z.2-z.1) 0)+ofReal (max (z.1-z.2) 0)) ∂c:=GR fun z=>by
         rw[ENNReal.rpow_one,JK,Ws,TI (JC _ _) (JC _ _)]
   _=(∫⁻ z,ofReal (max (z.2-z.1) 0) ∂c)+∫⁻ z,ofReal (max (z.2-z.1) 0) ∂(c.map Prod.swap):=by rw[TJ d,lintegral_map d GM];rfl
   _=_:=by rw[Vk,Vk]
theorem Yn (P Q:Bv W) [Tj P] [Tj Q] :transportPower 1 P Q=∫⁻ t:W,ofReal |Z3 P t-Z3 Q t|:=by
 have d:B0 (fun t:W=>ofReal (max (Z3 P t-Z3 Q t) 0)):=(((Z7 P).sub (Z7 Q)).max Gm).ennreal_ofReal;have c:∫⁻ t:W,ofReal |Z3 P t-Z3 Q t| =(∫⁻ t:W,ofReal (max (Z3 P t-Z3 Q t) 0))+∫⁻ t:W,ofReal (max (Z3 Q t-Z3 P t) 0):=(by rw[<- TJ d];exact GR fun t=>by rw[Ws,TI (JC _ _) (JC _ _)])
 rw[c];refine JV ?_ (le_iInf fun ⟨γ,hfst,hsnd⟩=>?_)
 . refine iInf_le_of_le ⟨V2 P Q,WQ P Q,Vu P Q⟩ ?_
   have:Tj (V2 P Q):=VJ (WQ P Q)
   rw[Vx,Vj];exact le_of_eq (by congr 1 <;> exact GR fun t=>VR _ _ t t)
 . have:Tj γ:=VJ hfst;rw[Vx];exact Ba (Jb fun t=>VK hfst hsnd t t) (Jb fun t=>VK (Vv hsnd) (Vw hfst) t t)
lemma VE {r a b:W} (d:-1<r) (c:a<=b) :∫⁻ t in Ioo a b,ofReal ((t-a)^r)=ofReal ((b-a)^(r+1)/(r+1)):=by
 have e:IntegrableOn (fun t:W=>(t-a)^r) (Ioc a b):=(U8 c).mp (by simpa[Bn] using (intervalIntegrable_rpow' (a:=0) (b:=b-a) d).comp_sub_right a);rw[UB Ioo_ae_eq_Ioc,<- Ue e]
 . rw[<- integral_of_le c,Ua (f:=fun u:W=>u^r) a,Bn,integral_rpow (Or.inl d),zero_rpow (by linarith),Bo]
 . filter_upwards [GN G7] with t ht;exact Gj (B9.mpr ht.1.le) _
lemma Vc {r a b:W} (d:-1<r) (c:a<=b) :∫⁻ s in Ico a b,ofReal ((b-s)^r)=ofReal ((b-a)^(r+1)/(r+1)):=by
 have e:IntegrableOn (fun s:W=>(b-s)^r) (Ioc a b):=(U8 c).mp (by simpa[Bn] using ((intervalIntegrable_rpow' (a:=0) (b:=b-a) d).symm).comp_sub_left b);rw[UB Ico_ae_eq_Ioc,<- Ue e]
 . rw[<- integral_of_le c,intervalIntegral.integral_comp_sub_left (f:=fun u:W=>u^r) b,Bn,integral_rpow (Or.inl d),zero_rpow (by linarith),Bo]
 . filter_upwards [GN G7] with s hs;exact Gj (B9.mpr hs.2) _
lemma Vy {p:W} (n:1<p) (x y:W) :∫⁻ w:W×W,indicator (WZ x y) (K2 p) w ∂(volume.prod volume)=ofReal ((max (y-x) 0)^p):=by
 have c:0<p:=zero_lt_one.trans n;have e:0<p-1:=BB.mpr n;rw[Jc _ ((U2 p).indicator (VY x y)).aemeasurable]
 by_cases d:x<y
 . rw[JQ (B9.mpr d.le)]
   have j:∀ s:W,∫⁻ t:W,indicator (WZ x y) (K2 p) (s,t)=indicator (Ico x y) (fun s=>ofReal (p*(y-s)^(p-1))) s:=fun s=>by
    by_cases hs:s∈Ico x y
    . rw[Tq hs]
      have k:(fun t:W=>indicator (WZ x y) (K2 p) (s,t))=indicator (Ioo s y) (fun t=>ofReal (p*(p-1))*ofReal ((t-s)^(p-2))):=by
       ext t;by_cases g:t∈Ioo s y
       . rw[Tq g,Tq (show (s,t)∈WZ x y from ⟨g.1,hs.1,g.2⟩),K2,k2,TH (B1 c.le e.le)]
       . rw[UU g,UU (show (s,t) ∉ WZ x y from fun h=>g ⟨h.1,h.2.2⟩)]
      rw[k,Tw G4,To _ _ T9,VE (by linarith) hs.2.le,<- TH (B1 c.le e.le)];congr 1;rw[show p-2+1=p-1 by ring];field_simp[e.ne']
    . rw[UU hs];have l:∀ t:W,indicator (WZ x y) (K2 p) (s,t)=0:=fun t=>UU (show (s,t) ∉ WZ x y from fun h=>hs ⟨h.2.1,h.1.trans h.2.2⟩) _;simp[l]
   simp_rw[j];rw[Tw G3];have i:∫⁻ s in Ico x y,ofReal (p*(y-s)^(p-1))=ofReal p*∫⁻ s in Ico x y,ofReal ((y-s)^(p-1)):=(by rw[<- To _ _ T9];exact T1 G3 fun _ _=>TH c.le)
   rw[i,Vc (by linarith) d.le,<- TH c.le];congr 1;rw[show p-1+1=p by ring];field_simp[c.ne']
 . rw[JD (sub_nonpos.mpr (BK.mp d)),zero_rpow c.ne',ofReal_zero];have l:∀ s t:W,indicator (WZ x y) (K2 p) (s,t)=0:=fun s t=>UU (show (s,t) ∉ WZ x y from fun h=>d (h.2.1.trans_lt (h.1.trans h.2.2))) _;simp[l]
lemma Vl {p:W} (e:1<p) {d:Bv (W×W)} [Tj d] :∫⁻ z,ofReal ((max (z.2-z.1) 0)^p) ∂d=∫⁻ w in VO,K2 p w*d (WI w.1 w.2) ∂(volume.prod volume):=by
 simp_rw[<- Vy e]
 have g:Ji {q:(W×W)×(W×W) | q.2.1<q.2.2/\q.1.1<=q.2.1/\q.2.2<q.1.2}:=(Gn (J0.comp J1) (J1.comp J1)).inter ((Go (J0.comp J0) (J0.comp J1)).inter (Gn (J1.comp J1) (J1.comp J0)));have i:B0 (fun q:(W×W)×(W×W)=>indicator (WZ q.1.1 q.1.2) (K2 p) q.2):=by
  rw[show (fun q:(W×W)×(W×W)=>indicator (WZ q.1.1 q.1.2) (K2 p) q.2)=indicator {q:(W×W)×(W×W) | q.2.1<q.2.2/\q.1.1<=q.2.1/\q.2.2<q.1.2} (fun q=>K2 p q.2) by
   ext ⟨z,w⟩;simp[indicator]]
  exact ((U2 p).comp J1).indicator g
 rw[UM i.aemeasurable,<- Tw V0];refine GR fun w=>?_
 by_cases c:w.1<w.2
 . rw[Tq (show w∈VO from c),show (fun z:W×W=>indicator (WZ z.1 z.2) (K2 p) w)=indicator (WI w.1 w.2) (fun _=>K2 p w) by
    ext z;simp[indicator,c],lintegral_indicator_const (VG w.1 w.2)]
 . rw[UU (show w ∉ VO from c)];simp[indicator,c]
lemma Vz {p:W} (e:1<p) {d:Bv (W×W)} [Tj d] :∫⁻ z,(ofReal |z.1-z.2|)^p ∂d=(∫⁻ w in VO,K2 p w*d (WI w.1 w.2) ∂(volume.prod volume))+∫⁻ w in VO,K2 p w*(d.map Prod.swap) (WI w.1 w.2) ∂(volume.prod volume):=by
 have c:0<p:=zero_lt_one.trans e;have i:B0 (fun z:W×W=>ofReal ((max (z.2-z.1) 0)^p)):=(((J1.sub J0).max Gm).pow_const _).ennreal_ofReal;have:Tj (d.map Prod.swap):=Ui GM.aemeasurable;have g:∀ z:W×W,(ofReal |z.1-z.2|)^p=ofReal ((max (z.2-z.1) 0)^p)+ofReal ((max (z.1-z.2) 0)^p):=by
  rintro ⟨x,y⟩;rcases lt_trichotomy x y with h | rfl | h
  . rw[JQ (B9.mpr h.le),JD (sub_nonpos.mpr h.le),zero_rpow c.ne',ofReal_zero,Bp,Uq (B5 _) c.le,JK,Js (B9.mpr h.le)]
  . rw[Bn,Bg,max_self,zero_rpow c.ne',ofReal_zero,UO c,Bp]
  . rw[JD (sub_nonpos.mpr h.le),JQ (B9.mpr h.le),zero_rpow c.ne',ofReal_zero,Bq,Uq (B5 _) c.le,Js (B9.mpr h.le)]
 calc ∫⁻ z,(ofReal |z.1-z.2|)^p ∂d
     = (∫⁻ z,ofReal ((max (z.2-z.1) 0)^p) ∂d)+∫⁻ z,ofReal ((max (z.2-z.1) 0)^p) ∂(d.map Prod.swap):=by simp_rw[g];rw[TJ i,lintegral_map i GM];rfl
   _=_:=by rw[Vl e,Vl e]
lemma VF (P Q:Bv W) [Tj P] [Tj Q] {p:W} (c:1<p) :transportPower p P Q=∫⁻ w in VO,ofReal (k2 p w*(max (Z3 P w.1-Z3 Q w.2) 0+max (Z3 Q w.1-Z3 P w.2) 0)):=by
 rw[T3 W W];have d:B0 (fun w:W×W=>K2 p w*ofReal (max (Z3 P w.1-Z3 Q w.2) 0)):=(U2 p).mul ((((Z7 P).comp J0).sub ((Z7 Q).comp J1)).max Gm).ennreal_ofReal;have e:∫⁻ w in VO,ofReal (k2 p w*(max (Z3 P w.1-Z3 Q w.2) 0+max (Z3 Q w.1-Z3 P w.2) 0)) ∂(volume.prod volume)=(∫⁻ w in VO,K2 p w*ofReal (max (Z3 P w.1-Z3 Q w.2) 0) ∂(volume.prod volume))+∫⁻ w in VO,K2 p w*ofReal (max (Z3 Q w.1-Z3 P w.2) 0) ∂(volume.prod volume):=by
  rw[<- TJ d];refine T1 V0 fun w g=>?_
  rw[TH (B1 (B1 (zero_lt_one.trans c).le (BB.mpr c).le) (Gj (B9.mpr g.le) _)),TI (JC _ _) (JC _ _),mul_add]
 rw[e];refine JV ?_ (le_iInf fun ⟨γ,hfst,hsnd⟩=>?_)
 . refine iInf_le_of_le ⟨V2 P Q,WQ P Q,Vu P Q⟩ ?_
   have:Tj (V2 P Q):=VJ (WQ P Q);rw[Vz c,Vj]
   exact le_of_eq (by congr 1 <;> exact T1 V0 fun w _=>by rw[VR])
 . have:Tj γ:=VJ hfst;rw[Vz c];refine Ba (Td V0 (Uv fun w _=>by gcongr;exact VK hfst hsnd w.1 w.2)) (Td V0 (Uv fun w _=>by gcongr;exact VK (Vv hsnd) (Vw hfst) w.1 w.2))
theorem Xu (P Q:Bv W) [Tj P] [Tj Q] {p:W} (c:1<p) :transportPower p P Q=∫⁻ s:W,∫⁻ t in Ioi s,ofReal (p*(p-1)*(t-s)^(p-2)*(max (Z3 P s-Z3 Q t) 0+max (Z3 Q s-Z3 P t) 0)):=by rw[VF P Q c,T3 W W];have d:B0 (fun w:W×W=>ofReal (k2 p w*(max (Z3 P w.1-Z3 Q w.2) 0+max (Z3 Q w.1-Z3 P w.2) 0))):=((Gm.mul ((J1.sub J0).pow_const _)).mul ((((Z7 P).comp J0).sub ((Z7 Q).comp J1)).max Gm |>.add ((((Z7 Q).comp J0).sub ((Z7 P).comp J1)).max Gm))).ennreal_ofReal;rw[<- Tw V0,Jc _ (d.indicator V0).aemeasurable];congr 1;ext s;rw[<- Tw G5];rfl
theorem Xe (P Q:Bv W) [Tj P] [Tj Q] {p:W} (l:1<=p) (n:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (o:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :transportPower p P Q<⊤:=by
 have c:0<p:=zero_lt_one.trans_le l;refine J8 (iInf_le_of_le ⟨P.prod Q,Measure.fst_prod,Measure.snd_prod⟩ BI) ?_
 have d:∀ a:W,0<=a->(ofReal a)^p<=1+(ofReal a)^(2*p):=fun a i=>by
  rw[Uq i c.le,Uq i (by linarith),
   <- ofReal_one,<- TI JM (Gj i _)]
  exact UL <| (Bj a 1).elim (fun h=>((TZ i h c.le).trans_eq (one_rpow p)).trans (le_add_of_nonneg_right (Gj i _))) (fun h=>(rpow_le_rpow_of_exponent_le h (by linarith)).trans (le_add_of_nonneg_left JM))
 have j:∀ z:W×W,(ofReal |z.1-z.2|)^p<=ofReal (2^p)*(((1:Z)+(ofReal |z.1|)^(2*p))+((1:Z)+(ofReal |z.2|)^(2*p))):=by
  rintro ⟨x,y⟩
  have h1:|x-y| <= |x| + |y|:=By x y;have e:|x-y| ^ p<=2^p*(|x| ^ p + |y| ^ p):=(TZ (B5 _) (by linarith[JP |x| |y|,JC |x| |y|]:|x-y| <= 2*max |x| |y|) c.le).trans <| by
   rw[mul_rpow JN (Gi (B5 _))];gcongr
   rcases Bj |x| |y| with h | h
   . rw[JD h];exact le_add_of_nonneg_left (Gj (B5 _) _)
   . rw[JQ h];exact le_add_of_nonneg_right (Gj (B5 _) _)
  calc (ofReal |x-y|)^p=ofReal (|x-y| ^ p):=Uq (B5 _) c.le
    _<=ofReal (2^p*(|x| ^ p + |y| ^ p)):=UL e
    _=ofReal (2^p)*((ofReal |x|)^p+(ofReal |y|)^p):=by
          rw[TH (Gj JN _),TI (Gj (B5 _) _) (Gj (B5 _) _),
            <- Uq (B5 _) c.le,<- Uq (B5 _) c.le]
    _<=_:=by gcongr;exact d |x| (B5 x);exact d |y| (B5 y)
 have g:B0 (fun z:W×W=>(1:Z)+(ofReal |z.1|)^(2*p)):=Gm.add (((UE.comp J0).ennreal_ofReal).pow_const _);have k:B0 (fun z:W×W=>(1:Z)+(ofReal |z.2|)^(2*p)):=Gm.add (((UE.comp J1).ennreal_ofReal).pow_const _);refine J8 (Jb j) ?_;dsimp only
 rw[To _ _ T9,TJ g,Jc _ g.aemeasurable,Jc _ k.aemeasurable];simp only[GS,JI,BF,TJ Gm];exact mul_lt_top ofReal_lt_top (add_lt_top.mpr ⟨add_lt_top.mpr ⟨one_lt_top,n⟩,add_lt_top.mpr ⟨one_lt_top,o⟩⟩)
theorem YB (P Q:Bv W) [Tj P] [Tj Q] (d:∫⁻ x,(ofReal |x|)^(2*(1:W)) ∂P<⊤) (e:∫⁻ y,(ofReal |y|)^(2*(1:W)) ∂Q<⊤) :Integrable (fun t:W=>max (Z3 P t-Z3 Q t) 0):=by
 have c:∫⁻ t:W,ofReal |Z3 P t-Z3 Q t| < ⊤:=by rw[<- Yn P Q];exact Xe P Q BI d e
 refine⟨(((Z7 P).sub (Z7 Q)).max Gm).aestronglyMeasurable,?_⟩
 rw[Ux]
 exact J8 (Jb fun t=>by
  rw[enorm_eq_ofReal (JC _ _)];exact UL (BN (JL _) (B5 _))) c
theorem Xv (P Q:Bv W) [Tj P] [Tj Q] (g:∫⁻ x,(ofReal |x|)^(2*(1:W)) ∂P<⊤) (i:∫⁻ y,(ofReal |y|)^(2*(1:W)) ∂Q<⊤) :(transportPower 1 P Q).toReal=(∫ t:W,max (Z3 P t-Z3 Q t) 0)+(∫ t:W,max (Z3 Q t-Z3 P t) 0):=by have c:=YB P Q g i;have d:=YB Q P i g;have e:Integrable (fun t:W=>max (Z3 P t-Z3 Q t) 0+max (Z3 Q t-Z3 P t) 0):=c.add d;rw[Yn P Q];simp_rw[Ws];rw[<- Ue e (Uv fun _=>B2 (JC _ _) (JC _ _)),Tc (integral_nonneg fun _=>B2 (JC _ _) (JC _ _)),JF c d]
theorem Yg (P Q:Bv W) [Tj P] [Tj Q] {p:W} (e:1<p) (g:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (i:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :IntegrableOn (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)*max (Z3 P z.1-Z3 Q z.2) 0) {z:W×W | z.1<z.2}:=by
 have c:∫⁻ w in VO,ofReal (k2 p w*(max (Z3 P w.1-Z3 Q w.2) 0+max (Z3 Q w.1-Z3 P w.2) 0))<⊤:=by rw[<- VF P Q e];exact Xe P Q e.le g i
 refine⟨((Gm.mul ((J1.sub J0).pow_const _)).mul ((((Z7 P).comp J0).sub ((Z7 Q).comp J1)).max Gm)).aestronglyMeasurable,?_⟩
 rw[Ux];refine J8 (Td V0 (Uv fun z j=>?_)) c
 have d:0<=k2 p z:=B1 (B1 (zero_lt_one.trans e).le (BB.mpr e).le) (Gj (B9.mpr j.le) _);rw[enorm_eq_ofReal (B1 d (JC _ _))];exact UL (UF (le_add_of_nonneg_right (JC _ _)) d)
theorem Xc (P Q:Bv W) [Tj P] [Tj Q] {p:W} (c:1<p) (j:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (k:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :(transportPower p P Q).toReal=(∫ z in {z:W×W | z.1<z.2},p*(p-1)*(z.2-z.1)^(p-2)*max (Z3 P z.1-Z3 Q z.2) 0)+(∫ z in {z:W×W | z.1<z.2},p*(p-1)*(z.2-z.1)^(p-2)*max (Z3 Q z.1-Z3 P z.2) 0):=by
 have d:=Yg P Q c j k;have e:=Yg Q P c k j;have g:(fun z:W×W=>k2 p z*(max (Z3 P z.1-Z3 Q z.2) 0+max (Z3 Q z.1-Z3 P z.2) 0))=fun z:W×W=>k2 p z*max (Z3 P z.1-Z3 Q z.2) 0+k2 p z*max (Z3 Q z.1-Z3 P z.2) 0:=by ext z;ring
 have i:∀ᵐ z ∂((volume:Bv (W×W)).restrict VO),0<=k2 p z*(max (Z3 P z.1-Z3 Q z.2) 0+max (Z3 Q z.1-Z3 P z.2) 0):=by
  filter_upwards [GN V0] with z hz
  exact B1 (B1 (B1 (zero_lt_one.trans c).le (BB.mpr c).le) (Gj (B9.mpr hz.le) _)) (B2 (JC _ _) (JC _ _))
 rw[VF P Q c,<- Ue (by rw[g];exact d.add e) i,Tc (Tf i),g,JF d e]
lemma Zp (p:W) (P:Bv W):0<=Z5 p P:=toReal_nonneg
theorem XF {p:W} (P:Bv W) (_hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :(∫⁻ x,(ofReal |x|)^(2*p) ∂P).toReal=Z5 p P^2:=by unfold Z5;rw[<- toReal_rpow,sq,<- Real.rpow_add' toReal_nonneg (by norm_num)];norm_num
theorem YC {p:W} (hp:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :IntegrableOn (fun u=>|Zn P u| ^ (2*p)) (Ioo (0:W) 1)/\∫ u in Ioo (0:W) 1,|Zn P u| ^ (2*p)=Z5 p P^2:=by
 have c:0<=2*p:=by linarith
 have e:∫⁻ u in Ioo (0:W) 1,ofReal (|Zn P u| ^ (2*p))=∫⁻ x,(ofReal |x|)^(2*p) ∂P:=by
  calc _=∫⁻ u in Ioo (0:W) 1,(ofReal |Zn P u|)^(2*p):=
          GR fun _=>(Uq (B5 _) c).symm
    _=∫⁻ x,(ofReal |x|)^(2*p) ∂((volume.restrict (Ioo (0:W) 1)).map (Zn P)):=(lintegral_map ((UE.ennreal_ofReal).pow_const _) (Zx P)).symm
    _=_:=by rw[Wa P]
 have g:IntegrableOn (fun u=>|Zn P u| ^ (2*p)) (Ioo (0:W) 1):=⟨((UE.comp (Zx P)).pow_const _).aestronglyMeasurable,by
  rw[Ux];simp_rw[enorm_eq_ofReal (Gj (B5 _) _)];rw[e];exact d⟩
 exact⟨g,by
  rw[<- XF P d,<- e,
   <- Ue g (Uv fun _=>Gj (B5 _) _),
   Tc (integral_nonneg fun _=>Gj (B5 _) _)]⟩
theorem XG {p:W} (n:1<=p) (P:Bv W) [Tj P] (o:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :|Zn P (1/2)| ^ (2*p)<=2*Z5 p P^2:=by
 have g:0<=2*p:=by linarith
 obtain⟨l,i⟩:=YC n P o
 have j:(1/2:W)∈Ioo (0:W) 1:=by constructor <;> norm_num
 have c:∀ a b:W,b-a=1/2->Ioo a b ⊆ Ioo (0:W) 1->(∀ u∈Ioo a b,|Zn P (1/2)| <= |Zn P u|)-> |Zn P (1/2)| ^ (2*p)<=2*Z5 p P^2:=fun a b hlen hsub hdom=>by
  have k:=Tx (TN (hs:=TO.ne)) (l.mono_set hsub) G4
   fun u e=>TZ (B5 _) (hdom u e) g
  have q:=setIntegral_mono_set l (Uv fun _=>Gj (B5 _) _) (Uv hsub);rw[Gd,JS,Measure.real,volume_Ioo,hlen,Tc (by norm_num)] at k;linarith[k.trans (q.trans_eq i)]
 rcases Bj 0 (Zn P (1/2)) with hm | hm
 . exact c (1/2) 1 (by norm_num) (Ioo_subset_Ioo (by norm_num) BI) fun u e=>by
    have d:=YA P j (Ioo_subset_Ioo (by norm_num) BI e) e.1.le;rwa [Js hm,Js (hm.trans d)]
 . exact c 0 (1/2) (by norm_num) (Ioo_subset_Ioo BI (by norm_num)) fun u e=>by
    have d:=YA P (Ioo_subset_Ioo BI (by norm_num) e) j e.2.le;rw[Jt hm,Jt (d.trans hm)];linarith
lemma VL {p:W} (hp:1<=p) (P:Bv W) [Tj P] (i:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {t:W} (j:0<t) {A:Set W} (k:Ji A) (c:∀ x∈A,t <= |x|) :(P A).toReal<=Z5 p P^2/t^(2*p):=by
 have d:0<=2*p:=by linarith
 have e:=GU j (2*p);rw[le_div_iff₀ e,<- XF P i];have g:ofReal ((P A).toReal*t^(2*p))<=∫⁻ x,(ofReal |x|)^(2*p) ∂P:=by
  rw[TH toReal_nonneg,Te (Je P _),Bl,
   <- Uq j.le d,<- TK]
  exact (Td k (Uv fun x l=>Tr (UL (c x l)) d)).trans (setLIntegral_le_lintegral _ _)
 have:=toReal_mono i.ne g;rwa [Tc (B1 toReal_nonneg e.le)] at this
lemma VS {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {t:W} (e:0<t):ZV P t<=Z5 p P^2/t^(2*p):=VL c P d e G5 fun x g=>(Bi g).trans (JL x)
lemma VT {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {t:W} (e:0<t):Z3 P (-t)<=Z5 p P^2/t^(2*p):=VL c P d e G6 fun x g=>by have:x<=-t:=g;rw[Jt (by linarith)];linarith
lemma VM {p:W} (hp:1<=p) (P:Bv W) (s:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {S g:W->W} {A:W->Set W} (l:B0 S) (e:∀ t,0<=S t) (v:∀ x,0<=g x/\g x <= |x|) (y:∀ t,0<t->ofReal (S t)=P (A t)) (n:∫⁻ x,ofReal (g x^(2*p)) ∂P=ofReal (2*p)*∫⁻ t in Ioi (0:W),P (A t)*ofReal (t^(2*p-1))) :IntegrableOn (fun t=>t^(2*p-1)*S t) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(2*p-1)*S t<=Z5 p P^2/(2*p):=by
 have c:0<2*p:=by linarith
 have i:∫⁻ t in Ioi (0:W),ofReal (t^(2*p-1)*S t)<=(ofReal (2*p))⁻¹*∫⁻ x,(ofReal |x|)^(2*p) ∂P:=by
  have o:∫⁻ t in Ioi (0:W),ofReal (t^(2*p-1)*S t)=∫⁻ t in Ioi (0:W),P (A t)*ofReal (t^(2*p-1)):=T1 G5 fun t d=>by rw[TH (Gj d.le _),y t d,Bl]
  rw[o,<- BG (∫⁻ t in Ioi 0,_),<- inv_mul_cancel (ofReal_pos.mpr c).ne' T9,Be,<- n]
  gcongr with x;rw[Uq (B5 x) c.le]
  exact UL (TZ (v x).1 (v x).2 c.le)
 have j:(ofReal (2*p))⁻¹*∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤:=mul_lt_top (inv_lt_top.mpr (ofReal_pos.mpr c)) s;have k:∀ᵐ t ∂(volume.restrict (Ioi (0:W))),0<=t^(2*p-1)*S t:=by
  filter_upwards [GN G5] with t d;exact B1 (Gj d.le _) (e t)
 have w:IntegrableOn (fun t=>t^(2*p-1)*S t) (Ioi (0:W)):=⟨((Jr.pow_const _).mul l).aestronglyMeasurable,by
  rw[Ux]
  exact J8 (Td G5 (Uv fun t d=>by
   rw[enorm_eq_ofReal (B1 (Gj d.le _) (e t))])) (i.trans_lt j)⟩
 refine⟨w,?_⟩
 have q:=toReal_mono j.ne i;rwa [<- Ue w k,Tc (Tf k),toReal_mul,toReal_inv,Tc c.le,XF P s,inv_mul_eq_div] at q
theorem Yi {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :IntegrableOn (fun t=>t^(2*p-1)*ZV P t) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(2*p-1)*ZV P t<=Z5 p P^2/(2*p):=VM c P d (Yd P) (Ye P) (fun x=>⟨JC x 0,BN (JL x) (B5 x)⟩) (fun t e=>by
 rw[VZ];congr 1;ext a;simp only[JU,Gg,lt_max_iff]
 exact⟨Or.inl,fun h=>h.resolve_right (BK.mpr e.le)⟩)
 (lintegral_rpow_eq_lintegral_meas_lt_mul P (Uv fun x=>JC x 0) (Jr.max Gm).aemeasurable (by linarith))
theorem Y1 {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :IntegrableOn (fun t=>t^(2*p-1)*Z3 P (-t)) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(2*p-1)*Z3 P (-t)<=Z5 p P^2/(2*p):=VM c P d ((Z7 P).comp J2) (fun t=>Zf P (-t)) (fun x=>⟨JC (-x) 0,BN (B8 x) (B5 x)⟩) (fun t e=>by
 rw[VH];congr 1;ext a;simp only[JX,Gg,le_max_iff]
 exact⟨fun h=>Or.inl (by linarith),fun h=>by linarith[h.resolve_right (BJ.mpr e)]⟩)
 (lintegral_rpow_eq_lintegral_meas_le_mul P (Uv fun x=>JC (-x) 0) (J2.max Gm).aemeasurable (by linarith))
lemma Vd {p R:W} (g:1<=p) (d:0<=R) :IntegrableOn (fun t:W=>t^(p-1)) (Ioc 0 R)/\∫ t in Ioc (0:W) R,t^(p-1)=R^p/p:=by
 have c:0<p:=zero_lt_one.trans_le g;have e:-1<p-1:=by linarith
 refine⟨(U8 d).mp (intervalIntegrable_rpow' e),?_⟩
 rw[<- integral_of_le d,integral_rpow (Or.inl e),show p-1+1=p by ring,zero_rpow c.ne',Bo]
lemma WR {f:W->W} (s:Set W) (hs:Ji s) (c:EqOn f (fun _=>0) s) :IntegrableOn f s/\∫ t in s,f t=0:=⟨(integrableOn_zero (μ:=volume)).congr_fun c.symm hs,by rw[setIntegral_congr_fun hs c,integral_zero]⟩
lemma V3 {f g:W->W} {s:Set W} (c:W) (hs:Ji s) (e:B0 f) (i:IntegrableOn g s) (k:∀ t∈s,0<=f t) (d:∀ t∈s,f t<=g t) (l:∫ t in s,g t<=c) :IntegrableOn f s/\∫ t in s,f t<=c:=by
 have j:IntegrableOn f s:=i.mono' e.aestronglyMeasurable <| by
  filter_upwards [GN hs] with t ht;rw[Gl,Js (k t ht)];exact d t ht
 exact⟨j,(Tx j i hs d).trans l⟩
lemma VN {f:W->W} {a b u v:W} (c:a<=b) (d:IntegrableOn f (Ioc a b)/\∫ t in Ioc a b,f t<=u) (e:IntegrableOn f (Ioi b)/\∫ t in Ioi b,f t<=v) :IntegrableOn f (Ioi a)/\∫ t in Ioi a,f t<=u+v:=by rw[<- Ioc_union_Ioi_eq_Ioi c];exact⟨d.1.union e.1,by rw[setIntegral_union Ioc_disjoint_Ioi_same G5 d.1 e.1];exact Ba d.2 e.2⟩
lemma VU {p B:W} {S:W->W} {s:Set W} (c:s ⊆ Ioi (0:W)) (d:∀ t,0<t->0<=S t) (e:IntegrableOn (fun t=>t^(2*p-1)*S t) (Ioi 0)) (g:∫ t in Ioi (0:W),t^(2*p-1)*S t<=B^2/(2*p)) :∫ t in s,t^(2*p-1)*S t<=B^2/(2*p):=(setIntegral_mono_set e (by
 filter_upwards [GN G5] with t ht
 exact B1 (Gj ht.le _) (d t ht)) (Uv c)).trans g
lemma VX {p B:W} (hp:1<=p) (hB:0<=B) {S:W->W} (o:B0 S) (g:∀ t,0<t->0<=S t) (q:∀ t,0<t->S t<=B^2/t^(2*p)) (k:IntegrableOn (fun t=>t^(2*p-1)*S t) (Ioi (0:W))) (s:∫ t in Ioi (0:W),t^(2*p-1)*S t<=B^2/(2*p)) {h:ℕ} (hh:2<=h) :IntegrableOn (fun t=>t^(p-1)*min (S t) (1/(h:W))) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*min (S t) (1/(h:W))<=2*B/(p*sqrt h):=by
 have j:0<p:=zero_lt_one.trans_le hp;have i:(0:W)<(h:W):=by positivity
 set f:W->W:=fun t=>t^(p-1)*min (S t) (1/(h:W));have l:B0 f:=(Jr.pow_const _).mul (o.min Gm);have n:∀ t,0<t->0<=f t:=fun t d=>B1 (Gj d.le _) (BM (g t d) (by positivity))
 rcases Ja hB with rfl | hBp
 . obtain⟨y,hz⟩:=WR (Ioi (0:W)) G5 (f:=f) fun t d=>by
    have:S t=0:=JV (by simpa using q t d) (g t d);simp[f,this]
   exact⟨y,by simp[hz]⟩
 . set R:W:=(B*sqrt h)^(1/p);have c:0<R:=GU (Bw hBp (sqrt_pos.mpr i)) _;have v:R^p=B*sqrt h:=(by dsimp only[R];rw[<- rpow_mul (by positivity),one_div_mul_cancel j.ne',rpow_one]);obtain⟨z,h0⟩:=Vd hp c.le;have p1:=V3 ((1/(h:W))*(R^p/p)) G7 l (z.const_mul (1/(h:W))) (fun t d=>n t d.1) (fun t d=>(UF (JB _ _) (Gj d.1.le _)).trans_eq (Bl _ _)) (by rw[TL,h0])
   have p2:=V3 ((1/R^p)*(B^2/(2*p))) G5 l ((k.mono_set (Ioi_subset_Ioi c.le)).const_mul (1/R^p)) (fun t d=>n t (c.trans d)) (fun t d=>by
    have e:=c.trans d;have w:t^(2*p-1)=t^p*t^(p-1):=by rw[<- rpow_add e];congr 1;ring
    calc f t<=t^(p-1)*S t:=UF (JO _ _) (Gj e.le _)
      _=(1/t^p)*(t^(2*p-1)*S t):=by rw[w];field_simp[(GU e p).ne']
      _<=_:=Uz (one_div_le_one_div_of_le (GU c p) (TZ c.le d.le j.le)) (B1 (Gj e.le _) (g t e)))
    (by rw[TL];exact UF (VU (Ioi_subset_Ioi c.le) g k s) (by positivity))
   obtain⟨y,h1⟩:=VN c.le p1 p2;refine⟨y,h1.trans ?_⟩
   have hc:(1/(h:W))*(R^p/p)+(1/R^p)*(B^2/(2*p))=(3/2:W)*(B/(p*sqrt h)):=(by rw[v];have x:=mul_self_sqrt i.le;field_simp[i.ne',j.ne',hBp.ne',(sqrt_pos.mpr i).ne'];nlinarith[x]);have h0b:0<=B/(p*sqrt h):=(by positivity);rw[hc,Ju];linarith
theorem XR {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>t^(p-1)*min (ZV P t) (1/(h:W))) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*min (ZV P t) (1/(h:W))<=2*Z5 p P/(p*sqrt h):=VX c (Zp p P) (Yd P) (fun t _=>Ye P t) (fun _ g=>VS c P d g) (Yi c P d).1 (Yi c P d).2 e
theorem Xw {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>t^(p-1)*min (Z3 P (-t)) (1/(h:W))) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*min (Z3 P (-t)) (1/(h:W))<=2*Z5 p P/(p*sqrt h):=VX c (Zp p P) ((Z7 P).comp J2) (fun t _=>Zf P (-t)) (fun _ g=>VT c P d g) (Y1 c P d).1 (Y1 c P d).2 e
lemma VV {p B:W} (hp:1<=p) (hB:0<=B) {S:W->W} (z:B0 S) (q:∀ t,0<t->0<=S t) (h8:∀ t,0<t->S t<=1) (h0:∀ t,0<t->S t<=B^2/t^(2*p)) (s:IntegrableOn (fun t=>t^(2*p-1)*S t) (Ioi (0:W))) (h9:∫ t in Ioi (0:W),t^(2*p-1)*S t<=B^2/(2*p)) {h:ℕ} (hh:2<=h) :IntegrableOn (fun t=>if (1/(h:W))<=S t then t^(p-1)*sqrt (S t) else 0) (Ioi (0:W))/\∫ t in Ioi (0:W),(if (1/(h:W))<=S t then t^(p-1)*sqrt (S t) else 0)<=2*B*sqrt (log h):=by
 have j:0<p:=zero_lt_one.trans_le hp;have hh2:(2:W)<=(h:W):=by exact_mod_cast hh
 have k:(0:W)<(h:W):=by linarith
 have ha:(4/9:W)<=log h:=(by linarith[Real.log_two_gt_d9]:(4/9:W)<=log 2).trans (log_le_log zero_lt_two hh2);have v:0<log h:=by linarith
 set f:W->W:=fun t=>if (1/(h:W))<=S t then t^(p-1)*sqrt (S t) else 0;have h3:B0 f:=J3 (Go Gm z) ((Jr.pow_const _).mul (Uk.comp z)) Gm;have h4:∀ t,0<t->0<=f t:=fun t e=>by
  dsimp only[f];split_ifs;exact B1 (Gj e.le _) (sqrt_nonneg _);exact BI
 rcases Ja hB with rfl | hBp
 . obtain⟨hi,hz⟩:=WR (Ioi (0:W)) G5 (f:=f) fun t e=>by
    have:S t=0:=JV (by simpa using h0 t e) (q t e);dsimp only[f];rw[BP (by rw[this];exact BJ.mpr (by positivity))]
   exact⟨hi,by simp[hz]⟩
 . set l:W:=B^(1/p);set n:W:=l*(h:W)^(1/(2*p));have c:0<l:=GU hBp _;have o:l^p=B:=(by dsimp only[l];rw[<- rpow_mul hBp.le,one_div_mul_cancel j.ne',rpow_one]);have i:l<n:=lt_mul_of_one_lt_right c (one_lt_rpow (by linarith) (by positivity));have w:0<n:=c.trans i;have h5:n^(2*p)=(h:W)*B^2:=(by dsimp only[n];rw[mul_rpow c.le (Gj k.le _),<- rpow_mul k.le,one_div_mul_cancel (by positivity:2*p≠0),rpow_one,show (2:W)*p=p*(2:ℕ) by push_cast;ring,rpow_mul c.le,o,rpow_natCast,Bl]);obtain⟨hk,hl⟩:=Vd hp c.le
   have p1:=V3 (B/p) G7 h3 hk (fun t e=>h4 t e.1) (fun t e=>by
    dsimp only[f];split_ifs
    . exact (UF (sqrt_le_one.mpr (h8 t e.1)) (Gj e.1.le _)).trans_eq (BF _)
    . exact Gj e.1.le _)
    (by rw[hl,o])
   set g:W:=B/sqrt (log h);have hb:0<g:=Bx hBp (sqrt_pos.mpr v);have h6:IntegrableOn (fun t:W=>t⁻¹) (Ioc l n):=(U8 i.le).mp (intervalIntegral.intervalIntegrable_inv (fun x hx=>Bk (c.trans_le (by rw[Set.uIcc_of_le i.le] at hx;exact hx.1))) continuousOn_id);have hc:IntegrableOn (fun t:W=>(1/(2*g))*(t^(2*p-1)*S t)+(g/2)*t⁻¹) (Ioc l n):=((s.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi c.le))).const_mul _).add (h6.const_mul _);have p2:=V3 (B*sqrt (log h)/(2*p)) G7 h3 hc (fun t e=>h4 t (c.trans e.1)) (fun t e=>by
    have d:=c.trans e.1;have hd:=q t d;dsimp only[f];split_ifs
    . have h1:t^(p-1)*t=t^p:=(by rw[<- rpow_add_one d.ne'];congr 1;ring);have h2:t^(2*p-1)*t=(t^p)^2:=(by rw[<- rpow_add_one d.ne',show 2*p-1+1=p*(2:ℕ) by push_cast;ring,rpow_mul d.le,rpow_natCast]);have y:=Bd (t^p*sqrt (S t)-g);rw[sub_sq,BC,sq_sqrt hd] at y;rw[show (1/(2*g))*(t^(2*p-1)*S t)+(g/2)*t⁻¹=(t^(2*p-1)*t*S t+g^2)/(2*g*t) by field_simp[hb.ne',d.ne'],le_div_iff₀' (by positivity),h2,show 2*g*t*(t^(p-1)*sqrt (S t))=2*g*(t^(p-1)*t)*sqrt (S t) by ring,h1];linarith
    . positivity)
    (by
     have he:∫ t in Ioc l n,t⁻¹=log h/(2*p):=(by rw[<- integral_of_le i.le,integral_inv_of_pos c w,show n/l=(h:W)^(1/(2*p)) from mul_div_cancel_left₀ _ c.ne',log_rpow k,one_div_mul_eq_div]);have hf:(1/(2*g))*(B^2/(2*p))+(g/2)*(log h/(2*p))=B*sqrt (log h)/(2*p):=(by dsimp only[g];have y:=mul_self_sqrt v.le;field_simp[hBp.ne',j.ne',(sqrt_pos.mpr v).ne'];nlinarith[y]);rw[JF ((s.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi c.le))).const_mul _) (h6.const_mul _),TL,TL,he,<- hf]
     gcongr;exact VU (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi c.le)) q s h9)
   have p3:=WR (Ioi n) G5 (f:=f) fun t e=>by
    have d:=w.trans e;have hpl:(h:W)*B^2<t^(2*p):=(by rw[<- h5];exact rpow_lt_rpow w.le e (by positivity));have hg:S t<1/(h:W):=(h0 t d).trans_lt (by rw[div_lt_div_iff₀ (GU d _) k];linarith);dsimp only[f];rw[BP (BJ.mpr hg)]
   obtain⟨hi,hm⟩:=VN c.le p1 (VN i.le p2 ⟨p3.1,p3.2.le⟩);refine⟨hi,hm.trans ?_⟩
   have hsg:(2/3:W)<=sqrt (log h):=by have:sqrt (4/9:W)=2/3:=(by rw[Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num);linarith[sqrt_le_sqrt ha]
   rw[Bp];exact ((show B/p+B*sqrt (log h)/(2*p)=(B+B*sqrt (log h)/2)/p by field_simp[j.ne']).le.trans (UA (by nlinarith) j.le)).trans (div_le_self (by positivity) hp)
theorem XH {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>if (1/(h:W))<=ZV P t then t^(p-1)*sqrt (ZV P t) else 0) (Ioi (0:W))/\∫ t in Ioi (0:W),(if (1/(h:W))<=ZV P t then t^(p-1)*sqrt (ZV P t) else 0)<=2*Z5 p P*sqrt (log h):=VV c (Zp p P) (Yd P) (fun t _=>Ye P t) (fun t _=>WP P t) (fun _ g=>VS c P d g) (Yi c P d).1 (Yi c P d).2 e
theorem Xo {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>if (1/(h:W))<=Z3 P (-t) then t^(p-1)*sqrt (Z3 P (-t)) else 0) (Ioi (0:W))/\∫ t in Ioi (0:W),(if (1/(h:W))<=Z3 P (-t) then t^(p-1)*sqrt (Z3 P (-t)) else 0)<=2*Z5 p P*sqrt (log h):=VV c (Zp p P) ((Z7 P).comp J2) (fun t _=>Zf P (-t)) (fun t _=>Zj P (-t)) (fun _ g=>VT c P d g) (Y1 c P d).1 (Y1 c P d).2 e
lemma U1 {p B:W} (hp:1<=p) (hB:0<=B) {S:W->W} (s:B0 S) (i:∀ t,0<t->0<=S t) (j:∀ t,0<t->S t<=B^2/t^(2*p)) {h:ℕ} (hh:2<=h) :IntegrableOn (fun t=>t^(p-1)*(min 1 ((h:W)*S t))^((2:W)/3)) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*(min 1 ((h:W)*S t))^((2:W)/3)<=4*B*sqrt h/p:=by
 have k:0<p:=zero_lt_one.trans_le hp;have c:(0:W)<(h:W):=by positivity
 set f:W->W:=fun t=>t^(p-1)*(min 1 ((h:W)*S t))^((2:W)/3);have l:B0 f:=(Jr.pow_const _).mul ((Gm.min (Gm.mul s)).pow_const _);have n:∀ t,0<t->0<=f t:=fun t g=>B1 (Gj g.le _) (Gj (BM JM (B1 c.le (i t g))) _)
 rcases Ja hB with rfl | hBp
 . obtain⟨x,hz⟩:=WR (Ioi (0:W)) G5 (f:=f) fun t g=>by
    have:S t=0:=JV (by simpa using j t g) (i t g);dsimp only[f];rw[this,Bs,JE JM,zero_rpow (by norm_num),Bs]
   exact⟨x,by simp[hz]⟩
 . set R:W:=(B*sqrt h)^(1/p);have d:0<R:=GU (Bw hBp (sqrt_pos.mpr c)) _;have o:R^p=B*sqrt h:=(by dsimp only[R];rw[<- rpow_mul (by positivity),one_div_mul_cancel k.ne',rpow_one]);obtain⟨y,z⟩:=Vd hp d.le;have p1:=V3 (B*sqrt h/p) G7 l y (fun t g=>n t g.1) (fun t g=>(UF (TZ (BM JM (B1 c.le (i t g.1))) (JO _ _) (by norm_num)) (Gj g.1.le _)).trans_eq (by rw[one_rpow,BF])) (by rw[z,o]);have q:-p/3-1 < -1:=by linarith
   have p2:=V3 (3*B*sqrt h/p) G5 l ((integrableOn_Ioi_rpow_of_lt q d).const_mul (((h:W)*B^2)^((2:W)/3))) (fun t g=>n t (d.trans g)) (fun t g=>by
    have e:=d.trans g;have h1:min 1 ((h:W)*S t)<=(h:W)*B^2/t^(2*p):=(JB _ _).trans ((UF (j t e) c.le).trans_eq (by ring));have h2:(min 1 ((h:W)*S t))^((2:W)/3)<=((h:W)*B^2)^((2:W)/3)*t^(-(4*p/3)):=(TZ (BM JM (B1 c.le (i t e))) h1 (by norm_num)).trans_eq <| by
     rw[div_rpow (by positivity) (Gj e.le _),<- rpow_mul e.le,div_eq_mul_inv,<- rpow_neg e.le];congr 2;ring
    calc f t<=t^(p-1)*(((h:W)*B^2)^((2:W)/3)*t^(-(4*p/3))):=UF h2 (Gj e.le _)
      _=((h:W)*B^2)^((2:W)/3)*(t^(p-1)*t^(-(4*p/3))):=by ring
      _=_:=by rw[<- rpow_add e];congr 2;ring)
    (le_of_eq <| by
     rw[TL,integral_Ioi_rpow_of_lt q d,show -p/3-1+1=-(p/3) by ring,neg_div_neg_eq,show R^(-(p/3))=(B*sqrt h)^(-(1/3:W)) by
      rw[show -(p/3)=p*(-(1/3:W)) by ring,rpow_mul d.le,o],
      mul_rpow c.le (Bd B),mul_rpow hBp.le (sqrt_nonneg _),sqrt_eq_rpow,
      <- rpow_natCast B 2,<- rpow_mul hBp.le,<- rpow_mul c.le]
     have v:B^((2:ℕ)*((2:W)/3))*B^(-(1/3:W))=B:=(by rw[<- rpow_add hBp];norm_num);have w:(h:W)^((2:W)/3)*(h:W)^((1/2:W)*-(1/3:W))=(h:W)^(1/2:W):=by rw[<- rpow_add c];norm_num
     calc _=3*(B^((2:ℕ)*((2:W)/3))*B^(-(1/3:W))) *
           ((h:W)^((2:W)/3)*(h:W)^((1/2:W)*-(1/3:W)))/p:=by field_simp[k.ne']
       _=_:=by rw[v,w])
   obtain⟨x,h0⟩:=VN d.le p1 p2;exact⟨x,h0.trans_eq (by ring)⟩
theorem X5 {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>t^(p-1)*(min 1 ((h:W)*ZV P t))^((2:W)/3)) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*(min 1 ((h:W)*ZV P t))^((2:W)/3)<=4*Z5 p P*sqrt h/p:=U1 c (Zp p P) (Yd P) (fun t _=>Ye P t) (fun _ g=>VS c P d g) e
theorem YV {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) :IntegrableOn (fun t=>t^(p-1)*(min 1 ((h:W)*Z3 P (-t)))^((2:W)/3)) (Ioi (0:W))/\∫ t in Ioi (0:W),t^(p-1)*(min 1 ((h:W)*Z3 P (-t)))^((2:W)/3)<=4*Z5 p P*sqrt h/p:=U1 c (Zp p P) ((Z7 P).comp J2) (fun t _=>Zf P (-t)) (fun _ g=>VT c P d g) e
lemma VA {p:W} (n:1<p) {g:W->W} (o:B0 g) :∫⁻ z in {z:W×W | -z.2<=z.1/\z.1<z.2},ofReal ((z.2-z.1)^(p-2)*g z.2) ∂(volume.prod volume)<=ofReal (1/(p-1)+2^p)*∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*g t):=by
 have i:0<p-1:=BB.mpr n
 set H:Set (W×W):={z | -z.2<=z.1/\z.1<z.2};have e:Ji H:=(Go J1.neg J0).inter V0;have q:B0 (indicator H fun z:W×W=>ofReal ((z.2-z.1)^(p-2)*g z.2)):=(((J1.sub J0).pow_const _).mul (o.comp J1)).ennreal_ofReal.indicator e
 rw[<- Tw e,lintegral_prod_symm _ q.aemeasurable,
  <- To _ _ T9,<- Tw G5]
 refine Jb fun t=>?_
 by_cases c:0<t
 . rw[Tq (JU.mpr c)]
   have j:(fun s:W=>indicator H (fun z=>ofReal ((z.2-z.1)^(p-2)*g z.2)) (s,t))=indicator (Ico (-t) t) (fun s=>ofReal ((t-s)^(p-2))*ofReal (g t)):=by
    ext s;by_cases hs:s∈Ico (-t) t
    . rw[Tq hs,Tq (show (s,t)∈H from hs),TH (Gj (B9.mpr hs.2.le) _)]
    . rw[UU hs,UU (show (s,t) ∉ H from hs)]
   rw[j,Tw G3,Tp _ _ T9];have hsp:∫⁻ s in Ico (-t) t,ofReal ((t-s)^(p-2))<=ofReal ((1/(p-1)+2^p)*t^(p-1)):=by
    rw[<- Ico_union_Ico_eq_Ico (neg_nonpos.mpr c.le) c.le];refine (lintegral_union_le _ _ _).trans ?_
    have v:∫⁻ s in Ico (-t) 0,ofReal ((t-s)^(p-2))<=ofReal (2^p*t^(p-1)):=by
     have k:∀ s∈Ico (-t) 0,ofReal ((t-s)^(p-2))<=ofReal (2^p*t^(p-2)):=fun s hs=>UL <| (le_or_gt p 2).elim (fun d=>by
      have l:=Real.rpow_le_rpow_of_nonpos c (by linarith[hs.2]:t<=t-s) (sub_nonpos.mpr d);have h2:=Real.one_le_rpow one_le_two (zero_lt_one.trans n).le
      nlinarith[Gj c.le (p-2)])
      (fun d=>by
       have l:=TZ (by linarith[hs.2]) (by linarith[hs.1]:t-s<=2*t) (B9.mpr d.le);rw[mul_rpow JN c.le] at l
       exact l.trans (Uz (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (Gj c.le _)))
     refine (Td G3 (Uv k)).trans ?_
     rw[TK,volume_Ico,zero_sub,neg_neg,
      <- TH (B1 (Gj JN _) (Gj c.le _))]
     refine le_of_eq (congrArg ofReal ?_)
     rw[Be,<- rpow_add_one c.ne'];congr 2;ring
    have w:∫⁻ s in Ico 0 t,ofReal ((t-s)^(p-2))=ofReal (t^(p-1)/(p-1)):=by rw[Vc (by linarith) c.le,Bo,show p-2+1=p-1 by ring]
    rw[w];refine (Ba v BI).trans_eq ?_
    rw[<- TI (B1 (Gj JN _) (Gj c.le _)) (B3 (Gj c.le _) i.le)];congr 1;ring
   calc (∫⁻ s in Ico (-t) t,ofReal ((t-s)^(p-2)))*ofReal (g t)
       <= ofReal ((1/(p-1)+2^p)*t^(p-1))*ofReal (g t):=by gcongr
     _=ofReal (1/(p-1)+2^p)*ofReal (t^(p-1)*g t):=by
         rw[<- TH (B1 (B2 (by positivity) (Gj JN _)) (Gj c.le _)),
           <- TH (B2 (by positivity) (Gj JN _))];congr 1;ring
 . rw[UU (show t ∉ Ioi (0:W) from c)];have x:∀ s:W,indicator H (fun z=>ofReal ((z.2-z.1)^(p-2)*g z.2)) (s,t)=0:=fun s=>UU (show (s,t) ∉ H from fun h=>c (by linarith[h.1,h.2])) _;simp[x]
theorem XS {p:W} (o:1<p) {f g:W->W} (q:B0 f) (s:B0 g) (_hf0:∀ x,0<=f x) (_hg0:∀ x,0<=g x) :∫⁻ z in {z:W×W | z.1<z.2},ofReal ((z.2-z.1)^(p-2)*min (f z.1) (g z.2))<=ofReal (1/(p-1)+2^p)*((∫⁻ u in Ioi (0:W),ofReal (u^(p-1)*f (-u)))+(∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*g t))):=by
 rw[T3 W W];set c:Bv (W×W):=volume.prod volume;set F:W×W->Z:=fun z=>ofReal ((z.2-z.1)^(p-2)*min (f z.1) (g z.2))
 set k:Set (W×W):={z | -z.2<=z.1/\z.1<z.2}
 set j:Set (W×W):={z | z.1 < -z.2/\z.1<z.2};have d:Ji k:=(Go J1.neg J0).inter V0;have i:Ji j:=(Gn J0 J1.neg).inter V0;have v:∫⁻ z in k,F z ∂c<=ofReal (1/(p-1)+2^p)*∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*g t):=(Td d (Uv fun z l=>UL (UF (JB _ _) (Gj (B9.mpr l.2.le) _)))).trans (VA o s);have y:∫⁻ z in j,F z ∂c<=ofReal (1/(p-1)+2^p)*∫⁻ u in Ioi (0:W),ofReal (u^(p-1)*f (-u)):=by
  let e:W×W ≃ᵐ W×W:=(MeasurableEquiv.prodComm).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.neg W) (MeasurableEquiv.neg W));have n:TY e c c:=((Ur (volume:Bv W)).prod (Ur (volume:Bv W))).comp Un;refine (Td i (Uv fun z l=>UL (UF (JO _ _) (Gj (B9.mpr l.2.le) _)))).trans ((?_: ∫⁻ z in j,ofReal ((z.2-z.1)^(p-2)*f z.1) ∂c<=∫⁻ w in k,ofReal ((w.2-w.1)^(p-2)*f (-w.2)) ∂c).trans (VA o (q.comp J2)))
  rw[<- Tw i,<- n.lintegral_comp_emb e.measurableEmbedding,<- Tw d];refine Jb fun ⟨a,b⟩=>?_
  change indicator j (fun z=>ofReal ((z.2-z.1)^(p-2)*f z.1)) (-b,-a)<=_
  by_cases h:(-b,-a)∈j
  . rw[Tq h,Tq (show (a,b)∈k from ⟨by linarith[h.1],by linarith[h.2]⟩),show -a - -b=b-a by ring]
  . rw[UU h];exact zero_le
 calc ∫⁻ z in VO,F z ∂c
     <= ∫⁻ z in k ∪ j,F z ∂c:=lintegral_mono_set fun z l=>(le_or_gt (-z.2) z.1).elim (fun h=>Or.inl ⟨h,l⟩) fun h=>Or.inr ⟨h,l⟩
   _<=(∫⁻ z in k,F z ∂c)+∫⁻ z in j,F z ∂c:=lintegral_union_le _ _ _
   _<=_:=(Ba v y).trans_eq (by rw[<- mul_add,Bm (∫⁻ t in Ioi 0,_)])
theorem Yk {d:ℕ} (c:0<d) :Tj (directionLaw d):=by
 have:Nontrivial (Point d):=⟨⟨0,(WithLp.equiv 2 (U4 d)).symm (fun _=>1),fun h=>by
  have e:=congrFun (congrArg (WithLp.equiv 2 (U4 d)) h) ⟨0,c⟩;simp at e⟩⟩
 refine⟨?_⟩
 unfold directionLaw;set s:=(volume:Bv (Point d)).toSphere;have g:s Set.univ≠0:=fun h=>Measure.toSphere_ne_zero (μ:=(volume:Bv (Point d))) (Measure.measure_univ_eq_zero.mp h);simp only[Measure.smul_apply,JS];exact inv_mul_cancel g (Je s Set.univ)
end
section U4a
def Z1 {h:ℕ} (s:W) (x:U4 h):U3 h:=fun i=>decide (x i<=s)
lemma XI (s:W):B0 (fun r:W=>decide (r<=s)):=by
 refine measurable_to_countable' fun b=>?_
 cases b
 . have:(fun r:W=>decide (r<=s)) ⁻¹' {false}=Ioi s:=by
    ext r;simp[BJ]
   rw[this];exact G5
 . have:(fun r:W=>decide (r<=s)) ⁻¹' {true}=Iic s:=by
    ext r;simp
   rw[this];exact G6
lemma Zz {h:ℕ} (s:W):B0 (Z1 (h:=h) s):=Tl _ fun i=>(XI s).comp (Tv i)
lemma Z4 {h:ℕ} :B0 (fun xs:(U4 h)×W=>Z1 xs.2 xs.1):=by
 refine Tl _ fun i=>?_
 refine measurable_to_countable' fun b=>?_
 have c:Ji {xs:(U4 h)×W | xs.1 i<=xs.2}:=Go ((Tv i).comp J0) J1
 cases b
 . have:(fun xs:(U4 h)×W=>Z1 xs.2 xs.1 i) ⁻¹' {false}={xs:(U4 h)×W | xs.1 i<=xs.2}ᶜ:=by
    ext xs;simp[Z1]
   rw[this];exact c.compl
 . have:(fun xs:(U4 h)×W=>Z1 xs.2 xs.1 i) ⁻¹' {true}={xs:(U4 h)×W | xs.1 i<=xs.2}:=by
    ext xs;simp[Z1]
   rw[this];exact c
lemma XJ {h:ℕ} (P:Bv W) [Tj P] (s:W) (a:U3 h) :((U6 h P) (Z1 s ⁻¹' {a})).toReal=Z0 (P (Iic s)).toReal a:=by
 have d:Z1 s ⁻¹' {a}=Set.univ.pi (fun i:Fin h=>if a i then Iic s else Ioi s):=by
  ext x;simp only[Gz,Tg,GX,funext_iff,Z1];refine forall_congr' fun i=>?_
  cases h:a i <;> simp[BJ]
 rw[d,Measure.pi_pi,ENNReal.toReal_prod];unfold Z0;refine Ga rfl fun i _=>?_
 cases a i
 . simp only[TU,↓reduceIte,Zb];have c:Ioi s=(Iic s)ᶜ:=Set.compl_Iic.symm;rw[c,prob_compl_eq_one_sub G6,UP (prob_le_one) (by simp),ENNReal.toReal_one]
 . simp[Zb]
lemma X6 {h:ℕ} (P:Bv W) [Tj P] (s:W) (F:(U3 h)->W) :∫ x:U4 h,F (Z1 s x) ∂(U6 h P)=∑ a:U3 h,Z0 (P (Iic s)).toReal a*F a:=by
 let μ:=U6 h P
 have c:∀ x:U4 h,F (Z1 s x)=∑ a:U3 h,(Z1 s ⁻¹' {a}).indicator (fun _=>F a) x:=by
  intro x;rw[sum_eq_single (Z1 s x)]
  . simp[indicator]
  . intro a _ e;simp[indicator,Ne.symm e]
  . intro h;exact absurd (GP _) h
 simp_rw[c];rw[TT]
 . refine Gp rfl fun a _=>?_
   have d:Ji (Z1 s ⁻¹' {a}):=(Zz s) (UW a);rw[integral_indicator_const _ d,JS,Gy,XJ P s a]
 . intro a _
   have d:Ji (Z1 s ⁻¹' {a}):=(Zz s) (UW a);exact (Gx (F a)).indicator d
lemma Zq {h:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (s t:W) (F:(U3 h)->(U3 h)->W) :∫ xy:U5 h,F (Z1 s xy.1) (Z1 t xy.2)
 ∂(U7 h P Q) =
 ∑ a:U3 h,∑ b:U3 h,Z0 (P (Iic s)).toReal a*Z0 (Q (Iic t)).toReal b*F a b:=by
 have d:Integrable (fun xy:U5 h=>F (Z1 s xy.1) (Z1 t xy.2)) (U7 h P Q):=by
  let B:W:=∑ a:U3 h,∑ b:U3 h,|F a b|;refine Ty ?_ B (Uv fun xy=>?_)
  . exact ((UQ (fun p:(U3 h)×(U3 h)=>F p.1 p.2)).comp (((Zz s).comp J0).prodMk ((Zz t).comp J1))).aestronglyMeasurable
  . rw[Gl]
    refine Bh (Tn (f:=fun b=>|F (Z1 s xy.1) b|) (fun _ _=>B5 _) (GP (Z1 t xy.2))) ?_
    exact Tn (f:=fun a=>∑ b:U3 h,|F a b|) (fun _ _=>G9 fun _ _=>B5 _) (GP (Z1 s xy.1))
 rw[integral_prod _ d];have c:∀ x:U4 h,∫ y:U4 h,F (Z1 s x) (Z1 t y) ∂(U6 h Q)=∑ b:U3 h,Z0 (Q (Iic t)).toReal b*F (Z1 s x) b:=fun x=>X6 Q t (fun b=>F (Z1 s x) b);simp_rw[c];rw[X6 P s (fun a=>∑ b:U3 h,Z0 (Q (Iic t)).toReal b*F a b)];refine Gp rfl fun a _=>?_
 rw[J4];refine Gp rfl fun b _=>by ring
lemma Wy (P:Bv W) [Tj P] (c d:W) (j k:Bool) :(P {x:W | decide (x<=c)=j/\decide (x<=d)=k}).toReal=Za (P (Iic c)).toReal (P (Iic d)).toReal (j,k):=by
 have i:∀ u v:W,u<=v->(P (Iic u)).toReal<=(P (Iic v)).toReal:=fun u v huv=>ENNReal.toReal_mono (Je P _) (measure_mono (TV.mpr huv))
 cases j <;> cases k
 . have e:{x:W | decide (x<=c)=false/\decide (x<=d)=false}=(Iic (max c d))ᶜ:=by
    ext x;simp[BJ]
   rw[e,prob_compl_eq_one_sub G6,UP prob_le_one (by simp),ENNReal.toReal_one];simp only[Za]
   rcases Bj c d with h | h
   . rw[JD h,JD (i c d h)]
   . rw[JQ h,JQ (i d c h)]
 . have e:{x:W | decide (x<=c)=false/\decide (x<=d)=true}=Iic d \ Iic c:=by
    ext x;simp[Bt]
   rw[e];simp only[Za]
   rcases Bj c d with h | h
   . rw[measure_sdiff (TV.mpr h) G6.nullMeasurableSet (Je P _),UP (measure_mono (TV.mpr h)) (Je P _),JR (i c d h)]
   . have g:Iic d \ Iic c=∅:=Set.sdiff_eq_empty.mpr (TV.mpr h);rw[g,measure_empty,ENNReal.toReal_zero,JE (i d c h),Bn]
 . have e:{x:W | decide (x<=c)=true/\decide (x<=d)=false}=Iic c \ Iic d:=by
    ext x;simp[Bt]
   rw[e];simp only[Za]
   rcases Bj c d with h | h
   . have g:Iic c \ Iic d=∅:=Set.sdiff_eq_empty.mpr (TV.mpr h);rw[g,measure_empty,ENNReal.toReal_zero,JR (i c d h),Bn]
   . rw[measure_sdiff (TV.mpr h) G6.nullMeasurableSet (Je P _),UP (measure_mono (TV.mpr h)) (Je P _),JE (i d c h)]
 . have e:{x:W | decide (x<=c)=true/\decide (x<=d)=true}=Iic (min c d):=by
    ext x;simp
   rw[e];simp only[Za]
   rcases Bj c d with h | h
   . rw[JR h,JR (i c d h)]
   . rw[JE h,JE (i d c h)]
lemma Yl {h:ℕ} (P:Bv W) [Tj P] (d e:W) (F:(U3 h)->(U3 h)->W) :∫ x:U4 h,F (Z1 d x) (Z1 e x) ∂(U6 h P)=∑ a1:U3 h,∑ a2:U3 h,(∏ i:Fin h,Za (P (Iic d)).toReal (P (Iic e)).toReal (a1 i,a2 i))*F a1 a2:=by
 let g:(U4 h)->(U3 h)×(U3 h):=fun x=>(Z1 d x,Z1 e x);have j:B0 g:=(Zz d).prodMk (Zz e)
 have c:∀ x:U4 h,F (Z1 d x) (Z1 e x)=∑ p:(U3 h)×(U3 h),(g ⁻¹' {p}).indicator (fun _=>F p.1 p.2) x:=by
  intro x;rw[sum_eq_single (g x)]
  . simp[indicator,g]
  . intro p _ n;simp[indicator,Ne.symm n]
  . intro h;exact absurd (GP _) h
 simp_rw[c];rw[TT]
 . rw[T8]
   refine Gp rfl fun a1 _=>Gp rfl fun a2 _=>?_
   have l:Ji (g ⁻¹' {(a1,a2)}):=j (UW (a1,a2));rw[integral_indicator_const _ l,JS,Gy];congr 1
   have k:g ⁻¹' {(a1,a2)}=Set.univ.pi (fun i:Fin h=>{r:W | decide (r<=d)=a1 i/\decide (r<=e)=a2 i}):=by
    ext x;simp only[Gz,Tg,GX,Gg,g,Prod.mk.injEq,funext_iff,Z1];constructor
    . intro ⟨h1,h2⟩ i;exact⟨h1 i,h2 i⟩
    . intro h;exact⟨fun i=>(h i).1,fun i=>(h i).2⟩
   rw[k,Measure.pi_pi,ENNReal.toReal_prod];refine Ga rfl fun i _=>Wy P d e (a1 i) (a2 i)
 . intro p _;exact (Gx (F p.1 p.2)).indicator (j (UW p))
theorem W3 {h:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (s1 t1 s2 t2:W) (z F2:(U3 h)->(U3 h)->W) :
 let μPQ:=U7 h P Q
 let p1:=(P (Iic s1)).toReal
 let p2:=(P (Iic s2)).toReal
 let q1:=(Q (Iic t1)).toReal
 let q2:=(Q (Iic t2)).toReal
 let s:=∫ xy,z (Z1 s1 xy.1) (Z1 t1 xy.2) ∂μPQ
 let t:=∫ xy,F2 (Z1 s2 xy.1) (Z1 t2 xy.2) ∂μPQ
 |∫ xy,(z (Z1 s1 xy.1) (Z1 t1 xy.2)-s)*(F2 (Z1 s2 xy.1) (Z1 t2 xy.2)-t) ∂μPQ| <=max |Z9 (Za p1 p2)| |Z9 (Za q1 q2)| *sqrt (∫ xy,(z (Z1 s1 xy.1) (Z1 t1 xy.2)-s)^2 ∂μPQ)*sqrt (∫ xy,(F2 (Z1 s2 xy.1) (Z1 t2 xy.2)-t)^2 ∂μPQ):=by
 intro μPQ p1 p2 q1 q2 s t;have hd:0<=p1:=Tb;have he:p1<=1:=Uo JM (by simpa using prob_le_one);have hf:0<=p2:=Tb;have hg:p2<=1:=Uo JM (by simpa using prob_le_one);have hh:0<=q1:=Tb;have hi:q1<=1:=Uo JM (by simpa using prob_le_one);have hj:0<=q2:=Tb;have hl:q2<=1:=Uo JM (by simpa using prob_le_one);let h9:=Za p1 p2;let w:=Za q1 q2;let n:Fin (h+h)->Bool×Bool->W:=fun k=>if k.val<h then h9 else w;have o:∀ i:Fin h,n (Fin.castAdd h i)=h9:=fun i=>by
  simp[n,i.isLt]
 have l:∀ j:Fin h,n (Fin.natAdd h j)=w:=fun j=>by
  simp[n]
 have hμs_addNat:∀ j:Fin h,n (Fin.addNat j h)=w:=fun j=>by
  simp[n]
 have hz:∀ k x,0<=n k x:=fun k x=>by
  dsimp only[n];split_ifs
  . exact ZU hd he hf hg x
  . exact ZU hh hi hj hl x
 have hv:∀ k,∑ x,n k x=1:=fun k=>by
  dsimp only[n];split_ifs
  . exact Yb p1 p2
  . exact Yb q1 q2
 let ρ:=max |Z9 h9| |Z9 w|;have hw:0<=ρ:=Bh (B5 _) (JP _ _);have hx:ρ<=1:=BN (Y0 (ZU hd he hf hg) (Yb p1 p2)) (Y0 (ZU hh hi hj hl) (Yb q1 q2));have j0:∀ k,|Z9 (n k)| <= ρ:=fun k=>by
  dsimp only[n];split_ifs
  . exact JP _ _
  . exact JC _ _
 let c:(U3 h)×(U3 h) ≃ (Fin (h+h)->Bool):=
  { toFun:=fun ab k=>if hk:k.val<h then ab.1 ⟨k.val,hk⟩ else ab.2 ⟨k.val-h,by omega⟩
    invFun:=fun u=>(fun i=>u (Fin.castAdd h i),fun j=>u (Fin.natAdd h j))
    left_inv:=fun ⟨a,b⟩=>by
      ext i
      . simp[i.isLt]
      . simp
    right_inv:=fun u=>by
      ext k
      by_cases hk:k.val<h
      . simp[hk]
      . simp[hk];congr 1;ext;dsimp;omega }
 have e:∀ ab (i:Fin h),c ab (Fin.castAdd h i)=ab.1 i:=fun ab i=>by
  simp[c,i.isLt]
 have d:∀ ab (j:Fin h),c ab (Fin.natAdd h j)=ab.2 j:=fun ab j=>by
  simp[c]
 have hepack_addNat:∀ ab (j:Fin h),c ab (Fin.addNat j h)=ab.2 j:=fun ab j=>by
  simp[c]
 let f:(Fin (h+h)->Bool)->W:=fun u=>z (c.symm u).1 (c.symm u).2;let g:(Fin (h+h)->Bool)->W:=fun v=>F2 (c.symm v).1 (c.symm v).2;have hu:=Ww n hz hv hw hx j0 f g;have hn:s=∑ u:Fin (h+h)->Bool,(∏ k:Fin (h+h),Zb (Y5 (n k) true) (u k))*f u:=by
  simp only[s,μPQ];rw[Zq P Q s1 t1 z];symm;rw[<- J7 c,T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  simp only[f,Equiv.symm_apply_apply];congr 1;rw[Fin.prod_univ_add];congr 1
  . refine Ga rfl fun i _=>?_
    rw[o i,e (a,b) i,ZR]
  . refine Ga rfl fun j _=>?_
    rw[l j,d (a,b) j,ZR]
 have ho:t=∑ v:Fin (h+h)->Bool,(∏ k:Fin (h+h),Zb (Y6 (n k) true) (v k))*g v:=by
  simp only[t,μPQ];rw[Zq P Q s2 t2 F2];symm;rw[<- J7 c,T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  simp only[g,Equiv.symm_apply_apply];congr 1;rw[Fin.prod_univ_add];congr 1
  . refine Ga rfl fun i _=>?_
    rw[o i,e (a,b) i,ZL]
  . refine Ga rfl fun j _=>?_
    rw[l j,d (a,b) j,ZL]
 have ha:(∫ xy,(z (Z1 s1 xy.1) (Z1 t1 xy.2)-s)^2 ∂μPQ)=∑ u:Fin (h+h)->Bool,(∏ k:Fin (h+h),Zb (Y5 (n k) true) (u k))*(f u-s)^2:=by
  simp only[μPQ];rw[Zq P Q s1 t1 (fun a b=>(z a b-s)^2)];symm;rw[<- J7 c,T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  simp only[f,Equiv.symm_apply_apply];congr 1;rw[Fin.prod_univ_add];congr 1
  . refine Ga rfl fun i _=>?_
    rw[o i,e (a,b) i,ZR]
  . refine Ga rfl fun j _=>?_
    rw[l j,d (a,b) j,ZR]
 have hb:(∫ xy,(F2 (Z1 s2 xy.1) (Z1 t2 xy.2)-t)^2 ∂μPQ)=∑ v:Fin (h+h)->Bool,(∏ k:Fin (h+h),Zb (Y6 (n k) true) (v k))*(g v-t)^2:=by
  simp only[μPQ];rw[Zq P Q s2 t2 (fun a b=>(F2 a b-t)^2)];symm;rw[<- J7 c,T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
  simp only[g,Equiv.symm_apply_apply];congr 1;rw[Fin.prod_univ_add];congr 1
  . refine Ga rfl fun i _=>?_
    rw[o i,e (a,b) i,ZL]
  . refine Ga rfl fun j _=>?_
    rw[l j,d (a,b) j,ZL]
 have hm :(∫ xy,(z (Z1 s1 xy.1) (Z1 t1 xy.2)-s)*(F2 (Z1 s2 xy.1) (Z1 t2 xy.2)-t) ∂μPQ)=∑ u:Fin (h+h)->Bool,∑ v:Fin (h+h)->Bool,(∏ k:Fin (h+h),n k (u k,v k))*(f u-s)*(g v-t):=by
  have hy:Integrable (fun xy:U5 h=>(z (Z1 s1 xy.1) (Z1 t1 xy.2)-s)*(F2 (Z1 s2 xy.1) (Z1 t2 xy.2)-t)) μPQ:=by
   let H:((U3 h)×(U3 h))×((U3 h)×(U3 h))->W:=fun q=>(z q.1.1 q.2.1-s)*(F2 q.1.2 q.2.2-t);let B:W:=∑ q,|H q|;refine Ty ?_ B (Uv fun xy=>?_)
   . exact ((UQ H).comp ((((Zz s1).comp J0).prodMk ((Zz s2).comp J0)).prodMk (((Zz t1).comp J1).prodMk ((Zz t2).comp J1)))).aestronglyMeasurable
   . rw[Gl];exact Tn (f:=fun q=>|H q|) (fun _ _=>B5 _) (GP ((Z1 s1 xy.1,Z1 s2 xy.1),(Z1 t1 xy.2,Z1 t2 xy.2)))
  rw[integral_prod _ hy];have hp:∀ x:U4 h,∫ y:U4 h,(z (Z1 s1 x) (Z1 t1 y)-s)*(F2 (Z1 s2 x) (Z1 t2 y)-t) ∂(U6 h Q)=∑ b1:U3 h,∑ b2:U3 h,(∏ j:Fin h,w (b1 j,b2 j))*((z (Z1 s1 x) b1-s)*(F2 (Z1 s2 x) b2-t)):=fun x=>Yl Q t1 t2 (fun b1 b2=>(z (Z1 s1 x) b1-s)*(F2 (Z1 s2 x) b2-t));simp_rw[hp];rw[Yl P s1 s2 (fun a1 a2=>∑ b1:U3 h,∑ b2:U3 h,(∏ j:Fin h,w (b1 j,b2 j))*((z a1 b1-s)*(F2 a2 b2-t)))];symm;rw[<- J7 c];have hR:∀ u:(U3 h)×(U3 h),∑ v:Fin (h+h)->Bool,(∏ k:Fin (h+h),n k (c u k,v k))*(f (c u)-s)*(g v-t)=∑ v:(U3 h)×(U3 h),(∏ k:Fin (h+h),n k (c u k,c v k))*(z u.1 u.2-s)*(F2 v.1 v.2-t):=(by intro u;rw[<- J7 c];refine Gp rfl fun v _=>by simp[f,g])
  simp_rw[hR];rw[T8];have j1:∀ a1:U3 h,∑ b1:U3 h,∑ v:(U3 h)×(U3 h),(∏ k:Fin (h+h),n k (c (a1,b1) k,c v k))*(z a1 b1-s)*(F2 v.1 v.2-t)=∑ a2:U3 h,(∏ i:Fin h,h9 (a1 i,a2 i))*∑ b1:U3 h,∑ b2:U3 h,(∏ j:Fin h,w (b1 j,b2 j))*((z a1 b1-s)*(F2 a2 b2-t)):=by
   intro a1
   trans ∑ b1:U3 h,∑ a2:U3 h,∑ b2:U3 h,(∏ i:Fin h,h9 (a1 i,a2 i))*(∏ j:Fin h,w (b1 j,b2 j))*((z a1 b1-s)*(F2 a2 b2-t))
   . refine Gp rfl fun b1 _=>?_
     rw[T8];refine Gp rfl fun a2 _=>Gp rfl fun b2 _=>?_
     rw[Fin.prod_univ_add];have h1:∏ i:Fin h,n (Fin.castAdd h i) (c (a1,b1) (Fin.castAdd h i),c (a2,b2) (Fin.castAdd h i))=∏ i:Fin h,h9 (a1 i,a2 i):=Ga rfl fun i _=>by rw[o i,e,e]
     have h2:∏ j:Fin h,n (Fin.natAdd h j) (c (a1,b1) (Fin.natAdd h j),c (a2,b2) (Fin.natAdd h j))=∏ j:Fin h,w (b1 j,b2 j):=Ga rfl fun j _=>by rw[l j,d,d]
     rw[h1,h2];ring
   . rw[GO]
     refine Gp rfl fun a2 _=>?_
     rw[J4];refine Gp rfl fun b1 _=>?_
     rw[J4];refine Gp rfl fun b2 _=>by ring
  refine Gp rfl fun a1 _=>j1 a1
 rw[hm,ha,hb];simpa only[<- hn,<- ho] using hu
lemma Xp {h:ℕ} (p:W) :∑ a:U3 h,(if ¬ ∃ i,a i=true then Z0 p a else 0)=(1-p)^h:=by
 rw[sum_eq_single (fun _:Fin h=>false)]
 . simp[Z0,Zb]
 . intro a _ d
   have c:∃ i,a i=true:=by
    by_contra hno;push Not at hno
    apply d;ext i;cases hi:a i
    . rfl
    . exact absurd hi (hno i)
   simp[c]
 . intro h;exact absurd (GP _) h
lemma Xf {h:ℕ} (p:W) :∑ b:U3 h,(if ¬ ∃ j,b j=false then Z0 p b else 0)=p^h:=by
 rw[sum_eq_single (fun _:Fin h=>true)]
 . simp[Z0,Zb]
 . intro b _ d
   have c:∃ j,b j=false:=by
    by_contra hno;push Not at hno
    apply d;ext j;cases hj:b j
    . exact absurd hj (hno j)
    . rfl
   simp[c]
 . intro h;exact absurd (GP _) h
lemma XK (h:ℕ) {p:W} (hp0:0<=p) (hp1:p<=1) :1-(1-p)^h<=(h:W)*p:=by
 induction h with
 | zero => simp
 | succ n ih =>
   rw[pow_succ]
   push_cast
   have hpow0:0<=(1-p)^n:=B4 (by linarith) n;have hpow1:(1-p)^n<=1:=JY (by linarith) (by linarith);nlinarith
lemma Yt {h:ℕ} {p:W} (e:0<=p) (g:p<=1) :∑ a:U3 h,(if ∃ i,a i=true then Z0 p a else 0)<=min 1 ((h:W)*p):=by
 have c:(∑ a:U3 h,(if ∃ i,a i=true then Z0 p a else 0))+(∑ a:U3 h,(if ¬ ∃ i,a i=true then Z0 p a else 0))=1:=by
  rw[<- UX]
  have:∀ a:U3 h,(if ∃ i,a i=true then Z0 p a else 0)+(if ¬ ∃ i,a i=true then Z0 p a else 0)=Z0 p a:=by intro a;split_ifs <;> ring
  simp_rw[this];exact Zi p
 rw[Xp] at c;have d:∑ a:U3 h,(if ∃ i,a i=true then Z0 p a else 0)=1-(1-p)^h:=by linarith
 rw[d];refine BM ?_ (XK h e g)
 have:0<=(1-p)^h:=B4 (by linarith) h;linarith
lemma YK {h:ℕ} {q:W} (e:0<=q) (hq1:q<=1) :∑ b:U3 h,(if ∃ j,b j=false then Z0 q b else 0)<=min 1 ((h:W)*(1-q)):=by
 have c:(∑ b:U3 h,(if ∃ j,b j=false then Z0 q b else 0))+(∑ b:U3 h,(if ¬ ∃ j,b j=false then Z0 q b else 0))=1:=by
  rw[<- UX]
  have:∀ b:U3 h,(if ∃ j,b j=false then Z0 q b else 0)+(if ¬ ∃ j,b j=false then Z0 q b else 0)=Z0 q b:=by intro b;split_ifs <;> ring
  simp_rw[this];exact Zi q
 rw[Xf] at c;have d:∑ b:U3 h,(if ∃ j,b j=false then Z0 q b else 0)=1-q^h:=by linarith
 rw[d];refine BM ?_ ?_
 . have:0<=q^h:=B4 e h;linarith
 . simpa[sub_sub_cancel] using XK h (show 0<=1-q by linarith) (by linarith)
def Z8 (N:ℕ):ℕ:=N/2
def Zc (N:ℕ):W:=log (log (N:W))
def YZ (N:ℕ):ℕ:=Nat.floor (Zc N/20)
def Zr (c d:W):W:=c*(1-c)+d*(1-d)
def Zv (N:ℕ) (c d:W):W:=160*sqrt (Zr c d*Zc N/(Z8 N:W))+8000*Zc N/(Z8 N:W)
def Vm (N:ℕ) (c d:W):W:=min 1 (log (N:W)*Zv N c d)
def Ze (N:ℕ) (k l n o:U3 (Z8 N)):W:=
 let h:=Z8 N
 let d:=Z2 k
 let e:=Z2 l
 let q:=d-e
 let g:=Z2 n-Z2 o
 if (∃ i,k i=true)/\(∃ j,l j=false) then
  let M:=Zv N d e
  if M/2<q then g
  else if q < -(M/2) then 0
  else
   let K:=YZ N
   let c:=ZK (2*K) h (fun m=>(Zw K).coeff m) M n o
   Y4 (Vm N d e) ((g+c)/2)
 else max g 0
lemma Zh {h:ℕ} (a:U3 h):0<=Z2 a:=by
 unfold Z2
 refine B1 (by positivity) (G9 fun i _=>by split_ifs <;> norm_num)
lemma Zm {h:ℕ} (a:U3 h):Z2 a<=1:=by
 rcases Nat.eq_zero_or_pos h with rfl | hh
 . simp[Z2]
 . unfold Z2;have c:(0:W)<(h:W):=by exact_mod_cast hh
   have d:∑ i:Fin h,(if a i then (1:W) else 0)<=(h:W):=by
    calc
      ∑ i:Fin h,(if a i then (1:W) else 0)<=∑ _i:Fin h,(1:W):=G8 fun i _=>by split_ifs <;> norm_num
      _=(h:W):=by simp
   rw[inv_mul_le_iff₀ c,BF];exact d
lemma ZF {N:ℕ} (v:3<=N) (g i d e:U3 (Z8 N)) :|Ze N g i d e| <= 1:=by
 have c:1<log (N:W):=by
  have w:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast v);linarith[TD]
  have:=GH (Jy 1) w;rwa [JA] at this
 have hL0:0<=Zc N:=GF (Bi c);have j:0<=Zv N (Z2 g) (Z2 i):=by unfold Zv;positivity
 have k:0<=Vm N (Z2 g) (Z2 i):=BM JM (B1 (by linarith) j);have l:Vm N (Z2 g) (Z2 i)<=1:=JO _ _;have n:|Z2 d-Z2 e| <= 1:=by
  rw[BH];have o:=Zh d;have q:=Zm d;have s:=Zh e;have t:=Zm e
  constructor <;> linarith
 dsimp only[Ze];split_ifs
 . exact n
 . simp
 . exact Bh (Wr k _) l
 . rw[BH];have o:=Zh d;have q:=Zm d;have s:=Zh e;have t:=Zm e;constructor
   . linarith[JC (Z2 d-Z2 e) 0]
   . exact BN (by linarith) (by norm_num)
lemma X7 {N:ℕ} (c k d e:U3 (Z8 N)) (l:∀ i,c i=false) (n:∀ i,d i=false) :Ze N c k d e=0:=by
 have g:¬ ∃ i,c i=true:=by rintro ⟨i,hi⟩;simp[l i] at hi
 have j:Z2 d=0:=by simp[Z2,n]
 have hb2:0<=Z2 e:=Zh e;unfold Ze;rw[BP (fun h=>g h.1),j];exact JD (by linarith)
lemma Xd {N:ℕ} (l d e g:U3 (Z8 N)) (n:∀ j,d j=true) (o:∀ j,g j=true) (q:0<Z8 N) :Ze N l d e g=0:=by
 have i:¬ ∃ j,d j=false:=by rintro ⟨j,hj⟩;simp[n j] at hj
 have k:Z2 g=1:=by unfold Z2;have c:(0:W)<(Z8 N:W):=(by exact_mod_cast q);simp[o,GD (Bk c)]
 have ha2:Z2 e<=1:=Zm e;unfold Ze;rw[BP (fun h=>i h.2),k];exact JD (by linarith)
def ZA {N:ℕ} (x:U4 N):U4 (Z8 N):=fun i=>x ⟨i.val,by have:=i.isLt;unfold Z8 at this;omega⟩
def Zu {N:ℕ} (x:U4 N):U4 (Z8 N):=fun i=>x ⟨Z8 N+i.val,by have:=i.isLt;unfold Z8 at this ⊢;omega⟩
def ZS (p:W) (N:ℕ) (x y:U4 N):W:=
 let c:=ZA x
 let d:=Zu x
 let e:=ZA y
 let g:=Zu y
 if p=1 then ∫ t:W,Ze N (Z1 t c) (Z1 t e) (Z1 t d) (Z1 t g)
 else ∫ z in {z:W×W | z.1<z.2},p*(p-1)*(z.2-z.1)^(p-2)*Ze N (Z1 z.1 c) (Z1 z.2 e) (Z1 z.1 d) (Z1 z.2 g)
def W4 (p:W) (N:ℕ) (x y:U4 N):W:=ZS p N x y+ZS p N y x
lemma Xq {N:ℕ}:B0 (ZA (N:=N)):=Tl _ fun _=>Tv _
lemma Xg {N:ℕ}:B0 (Zu (N:=N)):=Tl _ fun _=>Tv _
lemma ZE (p:W) (N:ℕ) :B0 (fun xy:U5 N=>ZS p N xy.1 xy.2):=by
 have c:B0 (fun q:(U5 N)×(W×W)=>Ze N (Z1 q.2.1 (ZA q.1.1)) (Z1 q.2.2 (ZA q.1.2)) (Z1 q.2.1 (Zu q.1.1)) (Z1 q.2.2 (Zu q.1.2))):=by let d:(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))))->W:=fun u=>Ze N u.1.1 u.1.2 u.2.1 u.2.2;have e:B0 (fun q:(U5 N)×(W×W)=>Z1 q.2.1 (ZA q.1.1)):=Z4.comp ((Xq.comp (J0.comp J0)).prodMk (J0.comp J1));have g:B0 (fun q:(U5 N)×(W×W)=>Z1 q.2.2 (ZA q.1.2)):=Z4.comp ((Xq.comp (J1.comp J0)).prodMk (J1.comp J1));have i:B0 (fun q:(U5 N)×(W×W)=>Z1 q.2.1 (Zu q.1.1)):=Z4.comp ((Xg.comp (J0.comp J0)).prodMk (J0.comp J1));have j:B0 (fun q:(U5 N)×(W×W)=>Z1 q.2.2 (Zu q.1.2)):=Z4.comp ((Xg.comp (J1.comp J0)).prodMk (J1.comp J1));exact (UQ d).comp ((e.prodMk g).prodMk (i.prodMk j))
 unfold ZS;split_ifs
 . have e:B0 (fun q:(U5 N)×W=>Ze N (Z1 q.2 (ZA q.1.1)) (Z1 q.2 (ZA q.1.2)) (Z1 q.2 (Zu q.1.1)) (Z1 q.2 (Zu q.1.2))):=c.comp (J0.prodMk (J1.prodMk J1));exact e.stronglyMeasurable.integral_prod_right.measurable
 . have k:B0 (fun q:(U5 N)×(W×W)=>p*(p-1)*(q.2.2-q.2.1)^(p-2)*Ze N (Z1 q.2.1 (ZA q.1.1)) (Z1 q.2.2 (ZA q.1.2)) (Z1 q.2.1 (Zu q.1.1)) (Z1 q.2.2 (Zu q.1.2))):=by
    refine Measurable.mul ?_ c
    refine Measurable.mul Gm ?_
    exact ((J1.comp J1).sub (J0.comp J1)).pow_const _
   exact k.stronglyMeasurable.integral_prod_right.measurable
def Zl {N:ℕ} (x y:U4 N):W:=(∑ i:Fin N,|x i|)+(∑ j:Fin N,|y j|)+1
lemma ZW {N:ℕ} (x y:U4 N):0<Zl x y:=by unfold Zl;have hx:0<=∑ i:Fin N,|x i|:=G9 fun _ _=>B5 _;have hy:0<=∑ j:Fin N,|y j|:=G9 fun _ _=>B5 _;linarith
lemma Y3 {N:ℕ} (x y:U4 N) (i:Fin N) :|x i| < Zl x y:=by unfold Zl;have h1:|x i| <= ∑ k:Fin N,|x k|:=Tn (f:=fun k=>|x k|) (fun _ _=>B5 _) (GP i);have h2:0<=∑ j:Fin N,|y j|:=G9 fun _ _=>B5 _;linarith
lemma ZX {N:ℕ} (x y:U4 N) (j:Fin N) :|y j| < Zl x y:=by unfold Zl;have h1:0<=∑ i:Fin N,|x i|:=G9 fun _ _=>B5 _;have h2:|y j| <= ∑ k:Fin N,|y k|:=Tn (f:=fun k=>|y k|) (fun _ _=>B5 _) (GP j);linarith
lemma Ys {N:ℕ} (hN:3<=N) (x y:U4 N) (s t:W) (d:s < -Zl x y\/Zl x y<=t) :Ze N (Z1 s (ZA x)) (Z1 t (ZA y)) (Z1 s (Zu x)) (Z1 t (Zu y))=0:=by
 rcases d with hs | ht
 . refine X7 _ _ _ _ ?_ ?_
   . intro i;dsimp only[Z1];rw[decide_eq_false_iff_not,BJ];dsimp only[ZA];have c:=Y3 x y ⟨i.val,by have:=i.isLt;unfold Z8 at this;omega⟩;linarith[(abs_lt.mp c).1]
   . intro i;dsimp only[Z1];rw[decide_eq_false_iff_not,BJ];dsimp only[Zu];have c:=Y3 x y ⟨Z8 N+i.val,by have:=i.isLt;unfold Z8 at this ⊢;omega⟩;linarith[(abs_lt.mp c).1]
 . refine Xd _ _ _ _ ?_ ?_ (by unfold Z8;omega)
   . intro j;dsimp only[Z1];rw[Gb];dsimp only[ZA];have c:=ZX x y ⟨j.val,by have:=j.isLt;unfold Z8 at this;omega⟩;linarith[(abs_lt.mp c).2]
   . intro j;dsimp only[Z1];rw[Gb];dsimp only[Zu];have c:=ZX x y ⟨Z8 N+j.val,by have:=j.isLt;unfold Z8 at this ⊢;omega⟩;linarith[(abs_lt.mp c).2]
lemma ZG {p A:W} (hp:1<p) (hA:0<A) :IntegrableOn (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)) {z:W×W | -A<=z.1/\z.1<z.2/\z.2<A}/\∫ z in {z:W×W | -A<=z.1/\z.1<z.2/\z.2<A},p*(p-1)*(z.2-z.1)^(p-2)=(2*A)^p:=by
 let S:Set (W×W):={z:W×W | -A<=z.1/\z.1<z.2/\z.2<A};have c:Ji S:=by
  refine MeasurableSet.inter (Go Gm J0) ?_
  exact MeasurableSet.inter (Gn J0 J1) (Gn J1 Gm)
 have g:B0 (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)):=(Gm.mul ((J1.sub J0).pow_const _));have x:∀ z∈S,0<=p*(p-1)*(z.2-z.1)^(p-2):=fun z hz=>by
  have h1:0<z.2-z.1:=BB.mpr hz.2.1;exact B1 (B1 (by linarith) (by linarith)) (Gj (Bi h1) _)
 have j:∫⁻ z in S,ofReal (p*(p-1)*(z.2-z.1)^(p-2))=ofReal ((2*A)^p):=by
  rw[<- Tw c];have h3:=MeasureTheory.lintegral_prod (μ:=(volume:Bv W)) (ν:=(volume:Bv W)) (fun z:W×W=>S.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) z) (by exact (ENNReal.measurable_ofReal.comp g).indicator c |>.aemeasurable);rw[T3];rw[h3];have o:∀ s:W,∫⁻ t:W,S.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) (s,t)=if s∈Ico (-A) A then ofReal (p*(A-s)^(p-1)) else 0:=by
   intro s
   by_cases hs:s∈Ico (-A) A
   . rw[BO hs]
     have q:(fun t:W=>S.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) (s,t))=(Ioo s A).indicator (fun t=>ofReal (p*(p-1)*(t-s)^(p-2))):=by
      ext t;simp only[indicator,S,Gg,JT]
      by_cases y:s<t/\t<A
      . rw[BO ⟨hs.1,y.1,y.2⟩,BO y]
      . rw[BP (fun h=>y h.2),BP y]
     rw[q,Tw G4,UB Ioo_ae_eq_Ioc,
      <- Ue]
     . congr 1;rw[<- Um (Bi hs.2)];have d:=Ua (fun u:W=>p*(p-1)*u^(p-2)) s (a:=s) (b:=A);rw[Bn] at d;rw[d,Uf,integral_rpow (Or.inl (by linarith:(-1:W)<p-2))];have h6:p-2+1=p-1:=(by ring);have i:p-1≠0:=(by linarith);rw[h6,GZ i,Bo];field_simp[i]
     . have e:IntervalIntegrable (fun t:W=>p*(p-1)*(t-s)^(p-2)) volume s A:=by
        have:=(U9 (r:=p-2) (by linarith:(-1:W)<p-2)
          (a:=0) (b:=A-s)).comp_sub_right s
        simpa[Bn] using this.const_mul (p*(p-1))
       exact (U8 (Bi hs.2)).mp e
     . filter_upwards [GN G7] with t y
       exact B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[y.1]) _)
   . rw[BP hs]
     have h0:∀ t:W,S.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) (s,t)=0:=by
      intro t;refine UU ?_ _
      intro n;exact hs ⟨n.1,lt_trans n.2.1 n.2.2⟩
     simp_rw[h0,Jd]
  simp_rw[o];have v:(fun s:W=>if s∈Ico (-A) A then ofReal (p*(A-s)^(p-1)) else 0)=(Ico (-A) A).indicator (fun s=>ofReal (p*(A-s)^(p-1))):=by ext s;simp[indicator]
  rw[v,Tw G3,UB Ico_ae_eq_Ioc,
   <- Ue]
  . congr 1;rw[<- Um (by linarith:-A<=A)];have d:=intervalIntegral.integral_comp_sub_left (fun u:W=>p*u^(p-1)) A (a:=-A) (b:=A);rw[Bn,sub_neg_eq_add,<- two_mul] at d;rw[d,Uf,integral_rpow (Or.inl (by linarith:(-1:W)<p-1))];have h7:p-1+1=p:=(by ring);have k:p≠0:=(by linarith);rw[h7,GZ k,Bo];field_simp[k]
  . have e:IntervalIntegrable (fun s:W=>p*(A-s)^(p-1)) volume (-A) A:=by
     have:=(U9 (r:=p-1) (by linarith:(-1:W)<p-1)
       (a:=0) (b:=2*A)).comp_sub_left A
     simpa[Bn,sub_neg_eq_add,two_mul] using (this.const_mul p).symm
    exact (U8 (by linarith)).mp e
  . filter_upwards [GN G7] with s hs
    exact B1 (by linarith) (Gj (by linarith[hs.2]) _)
 have l:IntegrableOn (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)) S:=by
  refine⟨g.aestronglyMeasurable,?_⟩
  rw[HasFiniteIntegral];have h2:∀ z∈S,‖p*(p-1)*(z.2-z.1)^(p-2)‖ₑ=ofReal (p*(p-1)*(z.2-z.1)^(p-2)):=fun z hz=>by
   rw[Ts (x z hz)]
  rw[T1 c h2,j];exact Ta
 refine⟨l,?_⟩
 have h4:0<=(2*A)^p:=Gj (by linarith) p;have h1:ofReal (∫ z in S,p*(p-1)*(z.2-z.1)^(p-2))=ofReal ((2*A)^p):=(by rw[<- j];exact Ue l (ae_restrict_of_forall_mem c x))
 exact (ENNReal.ofReal_eq_ofReal_iff (Tf (ae_restrict_of_forall_mem c x)) h4).mp h1
lemma We {p:W} (hp:1<=p) {N:ℕ} (hN:3<=N) (x y:U4 N) :|ZS p N x y| <= (2*Zl x y)^p:=by
 let A:=Zl x y;have hA:0<A:=ZW x y;unfold ZS
 split_ifs with hp1
 . subst hp1;rw[Jl];let f:W->W:=fun t=>Ze N (Z1 t (ZA x)) (Z1 t (ZA y)) (Z1 t (Zu x)) (Z1 t (Zu y))
   have g:∀ t,t ∉ Ico (-A) A->f t=0:=fun t ht=>by
    apply Ys hN x y t t
    simp only[Set.mem_Ico,not_and,BK] at ht
    by_cases n:-A<=t
    . right;exact ht n
    . left;exact BJ.mp n
   have c:∀ t,|f t| <= (Ico (-A) A).indicator (fun _=>(1:W)) t:=fun t=>by
    by_cases ht:t∈Ico (-A) A
    . rw[Tq ht];exact ZF hN _ _ _ _
    . rw[UU ht,g t ht,Bg]
   have i:Integrable ((Ico (-A) A).indicator (fun _=>(1:W))):=by rw[integrable_indicator_iff G3];exact TN (by rw[GJ];exact T9)
   have o:Integrable f:=by
    refine i.mono' ?_ (Uv fun t=>?_)
    . let j:(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))))->W:=fun u=>Ze N u.1.1 u.1.2 u.2.1 u.2.2;have n:B0 (fun t:W=>Z1 t (ZA x)):=Z4.comp (Gm.prodMk Jr);have h2:B0 (fun t:W=>Z1 t (ZA y)):=Z4.comp (Gm.prodMk Jr);have h3:B0 (fun t:W=>Z1 t (Zu x)):=Z4.comp (Gm.prodMk Jr);have h4:B0 (fun t:W=>Z1 t (Zu y)):=Z4.comp (Gm.prodMk Jr);exact ((UQ j).comp ((n.prodMk h2).prodMk (h3.prodMk h4))).aestronglyMeasurable
    . rw[Gl];exact c t
   calc
     |∫ t:W,f t| <= ∫ t:W,|f t|:=Us
     _<=∫ t:W,(Ico (-A) A).indicator (fun _=>(1:W)) t:=integral_mono o.abs i c
     _=2*A:=by rw[integral_indicator_const _ G3,JS,BF,Gy,GJ,Tc (by linarith)];ring
 . have h5:1<p:=lt_of_le_of_ne hp (Ne.symm hp1)
   let T:Set (W×W):={z:W×W | z.1<z.2}
   let S:Set (W×W):={z:W×W | -A<=z.1/\z.1<z.2/\z.2<A};let w:W×W->W:=fun z=>p*(p-1)*(z.2-z.1)^(p-2);let k:W×W->W:=fun z=>Ze N (Z1 z.1 (ZA x)) (Z1 z.2 (ZA y)) (Z1 z.1 (Zu x)) (Z1 z.2 (Zu y));have h6:S ⊆ T:=fun _ s=>s.2.1;have d:Ji S:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have q:=ZG h5 hA;have g:∀ z∈T,z ∉ S->w z*k z=0:=fun z s hnotS=>by
    have h7:z.1 < -A\/A<=z.2:=by
     simp only[S,Gg,not_and,BK] at hnotS
     by_cases n:-A<=z.1
     . right;exact hnotS n s
     . left;exact BJ.mp n
    dsimp only[w,k];rw[Ys hN x y z.1 z.2 h7,Bs]
   have c:∀ z∈T,|w z*k z| <= S.indicator w z:=fun z s=>by
    by_cases v:z∈S
    . rw[Tq v,Bz];have h8:0<=w z:=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr (Bi s)) _);rw[Js h8]
      calc
        w z * |k z| <= w z*1:=UF (ZF hN _ _ _ _) h8
        _=w z:=BF _
    . rw[UU v,g z s v,Bg]
   have e:IntegrableOn (S.indicator w) T:=by rw[IntegrableOn,integrable_indicator_iff d,IntegrableOn,UI d,Set.inter_eq_left.mpr h6];exact q.1
   have l:IntegrableOn (fun z=>w z*k z) T:=by
    refine e.mono' ?_ (ae_restrict_of_forall_mem (Gn J0 J1) fun z s=>?_)
    . let j:(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))))->W:=fun u=>Ze N u.1.1 u.1.2 u.2.1 u.2.2;have n:B0 (fun z:W×W=>Z1 z.1 (ZA x)):=Z4.comp (Gm.prodMk J0);have h2:B0 (fun z:W×W=>Z1 z.2 (ZA y)):=Z4.comp (Gm.prodMk J1);have h3:B0 (fun z:W×W=>Z1 z.1 (Zu x)):=Z4.comp (Gm.prodMk J0);have h4:B0 (fun z:W×W=>Z1 z.2 (Zu y)):=Z4.comp (Gm.prodMk J1);have hd:B0 w:=Gm.mul ((J1.sub J0).pow_const _);exact (hd.mul ((UQ j).comp ((n.prodMk h2).prodMk (h3.prodMk h4)))).aestronglyMeasurable
    . rw[Gl];exact c z s
   calc
     |∫ z in T,w z*k z| <= ∫ z in T,|w z*k z|:=Us
     _<=∫ z in T,S.indicator w z:=integral_mono_ae l.abs e (ae_restrict_of_forall_mem (Gn J0 J1) c)
     _=∫ z in S,w z:=by rw[TM d,UI d,Set.inter_eq_left.mpr h6]
     _=(2*A)^p:=q.2
def YU (N:ℕ) (u:W):W:=10*sqrt (u*(1-u)*Zc N/(Z8 N:W))+48*Zc N/(Z8 N:W)
def ZC (N:ℕ) (p:W) (a:U3 (Z8 N)):Prop:=|Z2 a-p| < YU N p
def Zo (N:ℕ) (p q:W) (a b:U3 (Z8 N)):Prop:=ZC N p a/\ZC N q b
lemma WD {c d p q:W} (e:0<=c) (g:c<=1) (i:0<=d) (j:d<=1) (l:0<=p) (n:p<=1) (o:0<=q) (s:q<=1) :|Zr c d-Zr p q| <= |c-p| + |d-q|:=by
 have v:∀ a b:W,0<=a->a<=1->0<=b->b<=1-> |a*(1-a)-b*(1-b)| <= |a-b|:=by
  intro a b ha0 ha1 hb0 hb1;have k:a*(1-a)-b*(1-b)=(a-b)*(1-a-b):=(by ring);rw[k,Bz]
  have h1ab:|1-a-b| <= 1:=by rw[BH];constructor <;> linarith
  nlinarith[B5 (a-b)]
 unfold Zr;have t:c*(1-c)+d*(1-d)-(p*(1-p)+q*(1-q))=(c*(1-c)-p*(1-p))+(d*(1-d)-q*(1-q)):=by ring
 rw[t];exact Bh (B7 _ _) (Ba (v c p e g l n) (v d q i j o s))
lemma V4 {a b:W} (g:0<=a) (i:0<=b) :sqrt a+sqrt b<=2*sqrt (a+b):=by
 have hsq:(sqrt a+sqrt b)^2<=(2*sqrt (a+b))^2:=by
  have c:sqrt a^2=a:=Jw g;have d:sqrt b^2=b:=Jw i;have e:sqrt (a+b)^2=a+b:=Jw (by linarith)
  calc
    (sqrt a+sqrt b)^2=a+b+2*sqrt a*sqrt b:=by ring_nf;rw[c,d]
    _<=a+b+(a+b):=by nlinarith[Bd (sqrt a-sqrt b),c,d]
    _<=4*(a+b):=by linarith
    _=(2*sqrt (a+b))^2:=by rw[BC,e];ring
 nlinarith[Gk a,Gk b,Gk (a+b)]
lemma Zs {N:ℕ} (hN:3<=N):(0:W)<(Z8 N:W):=by
 have:0<Z8 N:=by unfold Z8;omega
 exact_mod_cast this
lemma YH {N:ℕ} (hN:3<=N) {p q:W} (hd:0<=p) (he:p<=1) (hf:0<=q) (hg:q<=1) {d e:U3 (Z8 N)} (s:Zo N p q d e) :
 let v:=Zr p q
 let L:=Zc N
 let h:W:=(Z8 N:W)
 let M:=Zv N (Z2 d) (Z2 e)
 |(Z2 d-Z2 e)-(p-q)| <= M/4 /\
 M<=320*sqrt (v*L/h)+10400*L/h /\
 4*((2*YZ N:ℕ):W)*v<=h*M^2:=by
 intro v L h M;have n:1<log (N:W):=by
  have h3:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast hN);linarith[TD]
  have:=GH (Jy 1) h3;rwa [JA] at this
 have h6:0<=L:=GF (Bi n);have c:0<h:=Zs hN;have x:0<=L/h:=B3 h6 (Bi c);have h8:0<=v:=by unfold v Zr;nlinarith
 have hhv0:0<=Zr (Z2 d) (Z2 e):=by unfold Zr;have:=Zh d;have:=Zm d;have:=Zh e;have:=Zm e;nlinarith
 have i:|Z2 d-p| + |Z2 e-q| <=20*sqrt (v*L/h)+96*L/h:=by have h1:|Z2 d-p| < YU N p:=s.1;have h2:|Z2 e-q| < YU N q:=s.2;have h9:0<=p*(1-p):=(by nlinarith);have ha:0<=q*(1-q):=(by nlinarith);have hh:=V4 (B3 (B1 h9 h6) c.le) (B3 (B1 ha h6) c.le);have hb:p*(1-p)*L/h+q*(1-q)*L/h=v*L/h:=(by simp only[v,Zr];ring);rw[hb] at hh;unfold YU at h1 h2;change |Z2 d-p| < 10*sqrt (p*(1-p)*L/h)+48*L/h at h1;change |Z2 e-q| < 10*sqrt (q*(1-q)*L/h)+48*L/h at h2;have h96:48*L/h+48*L/h=96*L/h:=(by ring);linarith
 have g:|Zr (Z2 d) (Z2 e)-v| <=20*sqrt (v*L/h)+96*L/h:=Bh (WD (Zh d) (Zm d) (Zh e) (Zm e) hd he hf hg) i;have l:|(Z2 d-Z2 e)-(p-q)| <=20*sqrt (v*L/h)+96*L/h:=(by have hi:(Z2 d-Z2 e)-(p-q)=(Z2 d-p)-(Z2 e-q):=(by ring);rw[hi];exact Bh (By _ _) i)
 have j:M<=320*sqrt (v*L/h)+10400*L/h:=by
  have y:Zr (Z2 d) (Z2 e)<=2*v+200*L/h:=by
   have hj:20*sqrt (v*L/h)<=v+100*(L/h):=by have hsq_nn:0<=(sqrt v-10*sqrt (L/h))^2:=Bd _;have hc:sqrt (v*L/h)=sqrt v*sqrt (L/h):=(by rw[Ju,Jo h8]);rw[hc];nlinarith[Jw h8,Jw x]
   have h1:=(BH.mp g).2;simp only[Ju] at hj h1 ⊢;linarith
  have z:sqrt (Zr (Z2 d) (Z2 e)*L/h)<=2*sqrt (v*L/h)+15*L/h:=by
   have t:(2*v+200*L/h)*L/h<=(2*sqrt (v*L/h)+15*L/h)^2:=by
    have h1:sqrt (v*L/h)^2=v*L/h:=Jw (by positivity);have hcross:0<=60*sqrt (v*L/h)*(L/h):=by positivity
    calc
      (2*v+200*L/h)*L/h=2*(v*L/h)+200*(L/h)^2:=by ring
      _<=4*(v*L/h)+60*sqrt (v*L/h)*(L/h)+225*(L/h)^2:=by have:0<=v*L/h:=(by positivity);have:0<=(L/h)^2:=Bd _;linarith
      _=(2*sqrt (v*L/h))^2+60*sqrt (v*L/h)*(L/h)+(15*(L/h))^2:=by rw[BC,h1];ring
      _=(2*sqrt (v*L/h)+15*L/h)^2:=by ring
   calc
     sqrt (Zr (Z2 d) (Z2 e)*L/h)
         <= sqrt ((2*v+200*L/h)*L/h):=by
           refine G1 ?_
           rw[Ju,Ju];exact Uz y x
     _<=sqrt ((2*sqrt (v*L/h)+15*L/h)^2):=G1 t
     _=2*sqrt (v*L/h)+15*L/h:=Jx (by positivity)
  unfold M Zv;change 160*sqrt (Zr (Z2 d) (Z2 e)*L/h)+8000*L/h<=320*sqrt (v*L/h)+10400*L/h;simp only[Ju] at z ⊢;linarith
 have hD_le:((2*YZ N:ℕ):W)<=L/10:=by
  have hk:(YZ N:W)<=L/20:=Nat.floor_le (by positivity)
  push_cast;linarith
 by_cases h0:1600*(L/h)<=v
 . have h4:v/4<=Zr (Z2 d) (Z2 e):=by
    have k:20*sqrt (v*L/h)<=v/2:=by
     have h1:(20*sqrt (v*L/h))^2<=(v/2)^2:=by rw[BC,Jw (by positivity)];have:400*(v*L/h)=(1/4)*v*(1600*(L/h)):=(by ring);nlinarith
     nlinarith[Gk (v*L/h)]
    have h1:=(BH.mp g).1;simp only[Ju] at k h1;linarith
   have hsq_ge:(1/2:W)*sqrt (v*L/h)<=sqrt (Zr (Z2 d) (Z2 e)*L/h):=by
    have h1:(1/4:W)*(v*L/h)<=Zr (Z2 d) (Z2 e)*L/h:=by rw[Ju,Ju];have:(1/4:W)*(v*(L/h))=(v/4)*(L/h):=(by ring);rw[this];exact Uz h4 x
    calc
      (1/2:W)*sqrt (v*L/h)=sqrt ((1/4:W)*(v*L/h)):=by rw[Jo (by norm_num)];norm_num
      _<=sqrt (Zr (Z2 d) (Z2 e)*L/h):=G1 h1
   have o:80*sqrt (v*L/h)+8000*L/h<=M:=by unfold M Zv;change 80*sqrt (v*L/h)+8000*L/h<=160*sqrt (Zr (Z2 d) (Z2 e)*L/h)+8000*L/h;linarith
   refine⟨by simp only[Ju] at l o ⊢;linarith,j,?_⟩
   have h5:80*sqrt (v*L/h)<=M:=by have:0<=8000*L/h:=(by positivity);linarith
   have w:6400*(v*L/h)<=M^2:=by have h1:=Gw (by positivity) h5 2;rw[BC,Jw (by positivity)] at h1;linarith
   have h7:6400*v*L<=h*M^2:=by have:=UF w (Bi c);have hl:h*(6400*(v*L/h))=6400*v*L:=(by field_simp[Bk c]);linarith
   nlinarith
 . push Not at h0
   have k:sqrt (v*L/h)<=40*(L/h):=by
    calc
      sqrt (v*L/h)<=sqrt ((40*(L/h))^2):=by
        refine G1 ?_
        have:v*L/h=v*(L/h):=(by ring);nlinarith[x]
      _=40*(L/h):=Jx (by positivity)
   have o:8000*(L/h)<=M:=by unfold M Zv;have:0<=160*sqrt (Zr (Z2 d) (Z2 e)*L/h):=(by positivity);change 8000*(L/h)<=160*sqrt (Zr (Z2 d) (Z2 e)*L/h)+8000*L/h;have h8000:8000*L/h=8000*(L/h):=Ju _ _ _;linarith
   refine⟨by simp only[Ju] at l k;linarith,j,?_⟩
   have w:(8000*(L/h))^2<=M^2:=Gw (by positivity) o 2;have h7:64000000*L*(L/h)<=h*M^2:=(by have:=UF w (Bi c);have hl:h*(8000*(L/h))^2=64000000*L*(L/h):=(by field_simp[Bk c];ring);linarith)
   nlinarith
lemma W0 {N:ℕ} (z:3<=N) {c d:W} (v:0<=c) (hp1:c<=1) (hq0:0<=d) (hq1:d<=1) (g:|c-d| <= Zv N c d/2) :Zv N c d<=460*sqrt ((1-d)*Zc N/(Z8 N:W))+28800*Zc N/(Z8 N:W)/\Zv N c d<=460*sqrt (c*Zc N/(Z8 N:W))+28800*Zc N/(Z8 N:W):=by
 let L:=Zc N;let h:W:=(Z8 N:W);let M:=Zv N c d;have e:1<log (N:W):=by
  have h3:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast z);linarith[TD]
  have:=GH (Jy 1) h3;rwa [JA] at this
 have w:0<=L:=GF (Bi e);have j:0<h:=Zs z;have q:0<=L/h:=B3 w (Bi j);have hM0:0<=M:=by unfold M Zv;positivity
 have i:∀ u:W,0<=u->Zr c d<=2*u+M/2->M<=460*sqrt (u*L/h)+28800*L/h:=by
  intro u hu y;have k:sqrt (Zr c d*L/h)<=sqrt (2*u*L/h)+sqrt ((M/2)*L/h):=by
   calc
     sqrt (Zr c d*L/h)<=sqrt ((2*u+M/2)*L/h):=by
       refine G1 ?_
       rw[Ju,Ju];exact Uz y q
     _=sqrt (2*u*L/h+(M/2)*L/h):=by congr 1;ring
     _<=sqrt (2*u*L/h)+sqrt ((M/2)*L/h):=by
       have x:0<=2*u*L/h:=(by positivity);have h2:0<=(M/2)*L/h:=by positivity
       have s:(sqrt (2*u*L/h)+sqrt ((M/2)*L/h))^2>=2*u*L/h+(M/2)*L/h:=by have:=Jw x;have:=Jw h2;nlinarith[Gk (2*u*L/h),Gk ((M/2)*L/h)]
       have:sqrt (2*u*L/h+(M/2)*L/h)<=sqrt ((sqrt (2*u*L/h)+sqrt ((M/2)*L/h))^2):=G1 s;rwa [Jx (by positivity)] at this
  have l:160*sqrt (2*u*L/h)<=230*sqrt (u*L/h):=by
   have s:(160*sqrt (2*u*L/h))^2<=(230*sqrt (u*L/h))^2:=by rw[BC,BC,Jw (by positivity),Jw (by positivity)];have:2*u*L/h=2*(u*L/h):=(by ring);have:0<=u*L/h:=(by positivity);nlinarith
   nlinarith[Gk (2*u*L/h),Gk (u*L/h)]
  have n:160*sqrt ((M/2)*L/h)<=M/2+6400*(L/h):=by have hsq_nn:0<=(sqrt (M/2)-80*sqrt (L/h))^2:=Bd _;have t:sqrt ((M/2)*L/h)=sqrt (M/2)*sqrt (L/h):=(by rw[Ju,Jo (by linarith)]);rw[t];nlinarith[Jw (show 0<=M/2 by linarith),Jw q]
  have o:M=160*sqrt (Zr c d*L/h)+8000*L/h:=rfl;simp only[Ju] at k l n o ⊢;linarith
 constructor
 . refine i (1-d) (by linarith) ?_
   unfold Zr;have x:1-c<=1-d+M/2:=(by linarith[(BH.mp g).1]);nlinarith
 . refine i c v ?_
   unfold Zr;have x:d<=c+M/2:=(by linarith[(BH.mp g).1]);nlinarith
lemma ZQ {N:ℕ} (hN:3<=N) {p q:W} (t:0<=p) (hf:p<=1) (hg:0<=q) (hh:q<=1) {j i:U3 (Z8 N)} (l:Zo N p q j i) (v:|Z2 j-Z2 i| <= Zv N (Z2 j) (Z2 i)/2) :
 let L:=Zc N
 let h:W:=(Z8 N:W)
 let M:=Zv N (Z2 j) (Z2 i)
 |p-q| <= M /\
 M<=1000*sqrt ((1-q)*L/h)+45000*L/h /\
 M<=1000*sqrt (p*L/h)+45000*L/h /\
 1-p<=2*(1-q)+300000*L/h /\
 q<=2*p+300000*L/h:=by
 intro L h M;have n:1<log (N:W):=by
  have h3:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast hN);linarith[TD]
  have:=GH (Jy 1) h3;rwa [JA] at this
 have hi:0<=L:=GF (Bi n);have h4:0<h:=Zs hN;have o:0<=L/h:=B3 hi (Bi h4);have hj:=YH hN t hf hg hh l;have k:|p-q| <= M:=by
  have htri:|p-q| <= |Z2 j-Z2 i| + |(Z2 j-Z2 i)-(p-q)|:=by
   calc |p-q| = |(Z2 j-Z2 i)-((Z2 j-Z2 i)-(p-q))|:=by
         congr 1;ring
     _ <= |Z2 j-Z2 i| + |(Z2 j-Z2 i)-(p-q)|:=By _ _
  have hgb1:|(Z2 j-Z2 i)-(p-q)| <= M/4:=hj.1;have hpoly':|Z2 j-Z2 i| <= M/2:=v;have hM0:0<=M:=(by unfold M Zv;positivity);linarith
 have w:=W0 hN (Zh j) (Zm j) (Zh i) (Zm i) v;have z:1-Z2 i<=2*(1-q)+100*L/h:=by
  have hb:=l.2;unfold ZC YU at hb;have h1:1-Z2 i<=(1-q) + |Z2 i-q|:=(by linarith[(BH.mp (le_refl |Z2 i-q|)).1,B8 (Z2 i-q)]);have h2:q*(1-q)<=1-q:=by nlinarith
  have s:10*sqrt ((1-q)*L/h)<=(1-q)+25*(L/h):=by have c:0<=(sqrt (1-q)-5*sqrt (L/h))^2:=Bd _;have g:sqrt ((1-q)*L/h)=sqrt (1-q)*sqrt (L/h):=(by rw[Ju,Jo (by linarith)]);rw[g];nlinarith[Jw (show 0<=1-q by linarith),Jw o]
  have d:sqrt (q*(1-q)*L/h)<=sqrt ((1-q)*L/h):=by
   refine G1 ?_
   rw[Ju,Ju];exact Uz h2 o
  change |Z2 i-q| < 10*sqrt (q*(1-q)*L/h)+48*L/h at hb;simp only[Ju] at s d hb ⊢;linarith
 have h0:Z2 j<=2*p+100*L/h:=by
  have ha:=l.1;unfold ZC YU at ha;have h1:Z2 j<=p + |Z2 j-p|:=(by linarith[JL (Z2 j-p)]);have h2:p*(1-p)<=p:=by nlinarith
  have s:10*sqrt (p*L/h)<=p+25*(L/h):=by have c:0<=(sqrt p-5*sqrt (L/h))^2:=Bd _;have g:sqrt (p*L/h)=sqrt p*sqrt (L/h):=(by rw[Ju,Jo t]);rw[g];nlinarith[Jw t,Jw o]
  have d:sqrt (p*(1-p)*L/h)<=sqrt (p*L/h):=by
   refine G1 ?_
   rw[Ju,Ju];exact Uz h2 o
  change |Z2 j-p| < 10*sqrt (p*(1-p)*L/h)+48*L/h at ha;simp only[Ju] at s d ha ⊢;linarith
 have e:∀ x y:W,0<=x->0<=y->x<=2*y+100*L/h->460*sqrt (x*L/h)+28800*L/h<=1000*sqrt (y*L/h)+45000*L/h:=by
  intro x y hx hy hn;have hk:sqrt (x*L/h)<=2*sqrt (y*L/h)+10*L/h:=by
   have h6:(2*y+100*L/h)*L/h<=(2*sqrt (y*L/h)+10*L/h)^2:=by
    have h1:sqrt (y*L/h)^2=y*L/h:=Jw (by positivity);have hcross:0<=40*sqrt (y*L/h)*(L/h):=(by positivity);have h2:0<=y*L/h:=by positivity
    calc
      (2*y+100*L/h)*L/h=2*(y*L/h)+100*(L/h)^2:=by ring
      _<=4*(y*L/h)+40*sqrt (y*L/h)*(L/h)+100*(L/h)^2:=by linarith
      _=(2*sqrt (y*L/h))^2+40*sqrt (y*L/h)*(L/h)+(10*(L/h))^2:=by rw[BC,h1];ring
      _=(2*sqrt (y*L/h)+10*L/h)^2:=by ring
   calc
     sqrt (x*L/h)<=sqrt ((2*y+100*L/h)*L/h):=by
       refine G1 ?_
       rw[Ju,Ju];exact Uz hn o
     _<=sqrt ((2*sqrt (y*L/h)+10*L/h)^2):=G1 h6
     _=2*sqrt (y*L/h)+10*L/h:=Jx (by positivity)
  have c:0<=sqrt (y*L/h):=Gk _;simp only[Ju] at hk c ⊢;linarith
 have h7:M<=1000*sqrt ((1-q)*L/h)+45000*L/h:=Bh w.1 (e (1-Z2 i) (1-q) (by linarith[Zm i]) (by linarith) z);have h8:M<=1000*sqrt (p*L/h)+45000*L/h:=Bh w.2 (e (Z2 j) p (Zh j) t h0);have hl:1-p<=2*(1-q)+300000*L/h:=by
  have h1:1-p<=(1-q)+M:=by linarith[(BH.mp k).1]
  have s:1000*sqrt ((1-q)*L/h)<=(1-q)+250000*(L/h):=by have c:0<=(sqrt (1-q)-500*sqrt (L/h))^2:=Bd _;have g:sqrt ((1-q)*L/h)=sqrt (1-q)*sqrt (L/h):=(by rw[Ju,Jo (by linarith)]);rw[g];nlinarith[Jw (show 0<=1-q by linarith),Jw o]
  have h9:=h7;simp only[Ju] at s h9 ⊢;linarith
 have hm:q<=2*p+300000*L/h:=by
  have h1:q<=p+M:=by linarith[(BH.mp k).1]
  have s:1000*sqrt (p*L/h)<=p+250000*(L/h):=by have c:0<=(sqrt p-500*sqrt (L/h))^2:=Bd _;have g:sqrt (p*L/h)=sqrt p*sqrt (L/h):=(by rw[Ju,Jo t]);rw[g];nlinarith[Jw t,Jw o]
  have hc:=h8;simp only[Ju] at s hc ⊢;linarith
 exact⟨k,h7,h8,hl,hm⟩
def YW (N:ℕ) (p q:W):W:=1000000*(sqrt (Zr p q*log (Z8 N:W)/(Z8 N:W))+log (Z8 N:W)/(Z8 N:W))
lemma Wj {N:ℕ} (hN:3<=N) (k:Zc N<=log (Z8 N:W)) (hlogh:1<=log (Z8 N:W)) {p q:W} (y:0<=p) (z:p<=1) (h0:0<=q) (h4:q<=1) {d e:U3 (Z8 N)} (hbig:YW N p q < |p-q|) (hpoly:|Z2 d-Z2 e| <= Zv N (Z2 d) (Z2 e)/2) :|p-q| / 4 <= |Z2 d-p|\/|p-q| / 4 <= |Z2 e-q|:=by
 by_contra hno
 push Not at hno
 rcases hno with ⟨ha,hb⟩
 let L:=Zc N;let v:=log (Z8 N:W);let h:W:=(Z8 N:W);have c:0<h:=Zs hN;have g:1<log (N:W):=by
  have h3:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast hN);linarith[TD]
  have:=GH (Jy 1) h3;rwa [JA] at this
 have l:0<=L:=GF (Bi g);have hLh:0<=L/h:=B3 l (Bi c);have w:0<=v/h:=B3 (by linarith) (Bi c);have hd1_ge:|p-q| / 2 < |Z2 d-Z2 e|:=by
  have htri:|p-q| <= |Z2 d-Z2 e| + |Z2 d-p| + |Z2 e-q|:=by have x:p-q=(Z2 d-Z2 e)-(Z2 d-p)+(Z2 e-q):=(by ring);rw[x];exact Bh (B7 _ _) (Ba (By _ _) BI)
  linarith
 have i:Zr (Z2 d) (Z2 e)<=Zr p q + |p-q| / 2:=by have n:=WD (Zh d) (Zm d) (Zh e) (Zm e) y z h0 h4;linarith[(BH.mp n).2]
 have h1:sqrt (Zr p q*v/h) <= |p-q| / 1000000:=by unfold YW at hbig;have:0<=v/h:=w;linarith
 have h2:v/h <= |p-q| / 1000000:=by unfold YW at hbig;have:0<=sqrt (Zr p q*v/h):=Gk _;linarith
 have hsq_v:sqrt (Zr p q*L/h) <= |p-q| / 1000000:=by
  refine Bh (G1 ?_) h1
  have h5:0<=Zr p q:=(by unfold Zr;nlinarith);exact UA (UF k h5) (Bi c)
 have hsq_Δ:sqrt ((|p-q| / 2)*L/h) <= |p-q| / 1000:=by
  have o:(|p-q| / 2)*L/h<=(|p-q| / 1000)^2:=by have j:L/h <= |p-q| / 1000000:=Bh (UA k (Bi c)) h2;have h6:(|p-q| / 2)*L/h=(|p-q| / 2)*(L/h):=(by ring);rw[h6];nlinarith[B5 (p-q)]
  calc
    sqrt ((|p-q| / 2)*L/h)<=sqrt ((|p-q| / 1000)^2):=G1 o
    _ = |p-q| / 1000:=Jx (by positivity)
 have hsq_hv:sqrt (Zr (Z2 d) (Z2 e)*L/h)<=sqrt (Zr p q*L/h)+sqrt ((|p-q| / 2)*L/h):=by
  have s:0<=Zr p q*L/h:=B3 (B1 (by unfold Zr;nlinarith) l) c.le;have t:0<=(|p-q| / 2)*L/h:=by positivity
  calc
    sqrt (Zr (Z2 d) (Z2 e)*L/h)
        <= sqrt (Zr p q*L/h+(|p-q| / 2)*L/h):=by
          refine G1 ?_
          have:(Zr p q + |p-q| / 2)*L/h=Zr p q*L/h+(|p-q| / 2)*L/h:=(by ring);rw[<- this];exact UA (Uz i l) (Bi c)
    _<=sqrt ((sqrt (Zr p q*L/h)+sqrt ((|p-q| / 2)*L/h))^2):=by
          refine G1 ?_
          have:=Jw s;have:=Jw t;nlinarith[Gk (Zr p q*L/h),Gk ((|p-q| / 2)*L/h)]
    _=sqrt (Zr p q*L/h)+sqrt ((|p-q| / 2)*L/h):=Jx (by positivity)
 have hM_small:Zv N (Z2 d) (Z2 e) < |p-q|:=by have j:L/h <= |p-q| / 1000000:=Bh (UA k (Bi c)) h2;have hΔpos:0 < |p-q|:=J8 (by unfold YW;positivity) hbig;have h8000:8000*L/h=8000*(L/h):=(by ring);unfold Zv;change 160*sqrt (Zr (Z2 d) (Z2 e)*L/h)+8000*L/h < |p-q|;linarith
 linarith
structure Zt (N:ℕ):Prop where
 hN3:3<=N
 hh2:2<=Z8 N
 hN_le_3h:(N:W)<=3*(Z8 N:W)
 hL_ge:100<=Zc N
 hL_le_logh:Zc N<=log (Z8 N:W)
 hK_ge:1<=YZ N
 h2D_le_h:2*(2*YZ N)<=Z8 N
 hlog_ge:100<=log (N:W)
 hR_le_one:log (N:W)*(160*sqrt (Zc N/(Z8 N:W))+8000*Zc N/(Z8 N:W))<=1
 hclip_le:(144:W)*(6:W)^(4*YZ N)/log (N:W)<=1/(2*(YZ N:W)+1)
 hbias_rate:sqrt (Zc N/(Z8 N:W))*sqrt (log (Z8 N:W))/(2*(YZ N:W)+1)<=100*rate N
 hvar_rate:(6:W)^(2*YZ N)*Zc N/sqrt (Z8 N:W)<=rate N
 hbad_rate:(log (N:W))^(-12:W)*(log (Z8 N:W))^2/sqrt (Z8 N:W)<=rate N
 hbad_R_rate:(log (N:W))^(-5:W)*Zc N*sqrt (log (Z8 N:W))/sqrt (Z8 N:W)<=rate N
 hsqrt_h_rate:1/sqrt (Z8 N:W)<=2*rate N
set_option maxHeartbeats 800000 in
lemma Wb {N:ℕ} (hN100:100<=N) (hf:100<=Zc N) (i:100<=log (N:W)) (h0:(log (N:W))^2<=(N:W)^(1/4:W)) (h5:(Zc N)^2<=(log (N:W))^(1/4:W)) (h144:(144:W)*Zc N*(log (N:W))^(2/5:W)<=log (N:W)) (h6:(4:W)<=(log (N:W))^(9/80:W)) :Zt N:=by
 let c:=log (N:W);let L:=Zc N;let h:W:=(Z8 N:W);let q:=log h;let K:=YZ N;have hN3:3<=N:=by omega
 have hh2:2<=Z8 N:=by unfold Z8;omega
 have d:(0:W)<(N:W):=by positivity
 have e:(0:W)<h:=by positivity
 have n:(N:W)<=3*h:=by have:N<=3*Z8 N:=(by unfold Z8;omega);dsimp only[h];exact_mod_cast this
 have h8:h<=(N:W):=by have:Z8 N<=N:=(by unfold Z8;omega);dsimp only[h];exact_mod_cast this
 have g:q<=c:=GI e h8;have hlogN_le_2logh:c<=2*q:=by
  have z:c<=log (3*h):=GI d n;rw[Real.log_mul (by norm_num) (Bk e)] at z;have hlog3:log 3<=2:=(by have:(3:W)<=exp 2:=(by have:=Tz (1:W);rw[show (2:W)=1+1 by norm_num,Jz];nlinarith);have:=GI (by norm_num) this;rwa [JA] at this)
  linarith
 have hL_le_logh:L<=q:=by
  have hL_le_logN:L<=c/2:=by
   have:=UC (show 0<c/2 by linarith);rw[Real.log_div (by linarith) (by norm_num)] at this;have hlog2:log 2<=1:=(by have:=Tz (1:W);have h2:=GI (by norm_num) (show (2:W)<=exp 1 by linarith);rwa [JA] at h2)
   dsimp only[L,Zc,c] at this ⊢;linarith
  linarith
 have hK_ge:1<=K:=Nat.le_floor (by linarith);have hK_le:(K:W)<=L/20:=Nat.floor_le (by linarith);have hK_ge_L:L/40<=(K:W):=by have hw:=Nat.lt_floor_add_one (L/20);change L/20<(K:W)+1 at hw;linarith
 have h2D_le_h:2*(2*K)<=Z8 N:=by
  have z:((2*(2*K):ℕ):W)<=(Z8 N:W):=by
   have hlogh_le_h:q<=h:=Bh (UC e) (by linarith)
   push_cast;linarith
  exact_mod_cast z
 have ha:(6:W)^(4*K)<=c^(2/5:W):=by
  have hlog6:log 6<=2:=by
   have hj:(6:W)<=exp 2:=by have he:(2.7:W)<=exp 1:=(by linarith[Real.exp_one_gt_d9]);rw[show (2:W)=1+1 by norm_num,Jz];nlinarith
   have:=GI (by norm_num) hj;rwa [JA] at this
  have hk:(6:W)^(4*K)=exp (((4*K:ℕ):W)*log 6):=(by rw[<- G0,Tk (by norm_num)];ring_nf);have hl:c^(2/5:W)=exp ((2/5:W)*L):=by rw[Tk (by linarith)];dsimp only[L,Zc,c];ring_nf
  rw[hk,hl];refine GG.mpr ?_
  have h4K:((4*K:ℕ):W)<=L/5:=(by push_cast;linarith);have hlog6_nn:0<=log 6:=GF (by norm_num);nlinarith
 have hg:(6:W)^(2*K)<=c^(1/5:W):=by
  have hb:((6:W)^(2*K))^2<=(c^(1/5:W))^2:=by
   rw[<- BE,show 2*K*2=4*K by ring,<- G0 (c^(1/5:W)) 2,
    <- Jj (by linarith:0<=c)];norm_num;exact ha
  nlinarith[B4 (by norm_num:(0:W)<=6) (2*K),Gj (by linarith:0<=c) (1/5:W)]
 have j:sqrt (c/((N:W)*L))=rate N:=rfl;have w:c^(1/4:W)/sqrt (N:W)<=rate N:=by
  rw[<- j];have z:L<=c^(1/2:W):=(by have hL_le_sq:L<=L^2:=(by nlinarith);have hpow_le:c^(1/4:W)<=c^(1/2:W):=Uj (by linarith) (by norm_num);linarith)
  have hb:(c^(1/4:W)/sqrt (N:W))^2<=c/((N:W)*L):=by
   rw[BD,Jw d.le,<- G0 (c^(1/4:W)) 2,
    <- Jj (by linarith:0<=c),show (1/4:W)*(2:ℕ)=1/2 by norm_num,
    GC d (Bw d (by linarith))]
   have hh:c^(1/2:W)*c^(1/2:W)=c:=(by rw[<- Jk (by linarith:0<c)];norm_num);have hm:=UF z (B1 (Gj (by linarith:0<=c) (1/2:W)) d.le)
   calc c^(1/2:W)*((N:W)*L)=(c^(1/2:W)*(N:W))*L:=by ring
     _<=(c^(1/2:W)*(N:W))*c^(1/2:W):=hm
     _=(c^(1/2:W)*c^(1/2:W))*(N:W):=by ring
     _=c*(N:W):=by rw[hh]
  calc c^(1/4:W)/sqrt (N:W)=sqrt ((c^(1/4:W)/sqrt (N:W))^2):=(Jx (by positivity)).symm
    _<=sqrt (c/((N:W)*L)):=G1 hb
 have l:sqrt (N:W)<=2*sqrt h:=by
  calc sqrt (N:W)<=sqrt (4*h):=G1 (by linarith)
    _=2*sqrt h:=by rw[Jo (by norm_num)];norm_num
 have hN_ge_log8:c^8<=(N:W):=by have h4:=Gw (by positivity) h0 4;have hL:(c^2)^4=c^8:=(by ring);have hR:((N:W)^(1/4:W))^4=(N:W):=(by rw[<- G0 ((N:W)^(1/4:W)) 4,<- Jj d.le];norm_num);rw[hL,hR] at h4;exact h4
 have hR_le_one:c*(160*sqrt (L/h)+8000*L/h)<=1:=by
  have hh_ge:c^8/3<=h:=by linarith
  have v:L/h<=3/c^7:=by rw[GC e (by positivity)];have z:L*c^7<=c^8:=(by have:c*c^7=c^8:=(by ring);nlinarith[B4 (by linarith:0<=c) 7]);linarith
  have o:sqrt (L/h)<=2/c^3:=by
   have h7:3/c^7<=(2/c^3)^2:=by rw[BD,<- BE,show 3*2=6 by norm_num,GC (by positivity) (by positivity)];have:c^7=c*c^6:=(by ring);nlinarith[B4 (by linarith:0<=c) 6]
   calc sqrt (L/h)<=sqrt ((2/c^3)^2):=G1 (Bh v h7)
     _=2/c^3:=Jx (by positivity)
  have hn:c≠0:=by linarith
  have hterm1:c*(160*sqrt (L/h))<=1/2:=by have z:=UF (UF o (by norm_num:(0:W)<=160)) (show 0<=c by linarith);have h2:c*(160*(2/c^3))=320/c^2:=(by rw[show c^3=c*c^2 by ring];field_simp[hn];norm_num);have h3:320/c^2<=1/2:=(by rw[GC (by positivity) (by norm_num)];nlinarith);linarith
  have hterm2:c*(8000*L/h)<=1/2:=by
   have z:=UF (UF v (by norm_num:(0:W)<=8000)) (show 0<=c by linarith);have h2:c*(8000*(3/c^7))=24000/c^6:=by rw[show c^7=c*c^6 by ring];field_simp[hn];norm_num
   have h3:24000/c^6<=1/2:=by rw[GC (by positivity) (by norm_num)];have hp6:(100:W)^6<=c^6:=Gw (by norm_num) i 6;have h100:(48000:W)<=(100:W)^6:=(by norm_num);linarith
   have hre:c*(8000*L/h)=c*(8000*(L/h)):=(by ring);linarith
  linarith
 have hclip_le:(144:W)*(6:W)^(4*K)/c<=1/(2*(K:W)+1):=by have ho:2*(K:W)+1<=L:=(by linarith);rw[GC (by linarith) (by positivity),BG];have h1a:=Bb ha ho (by positivity) (Gj (by linarith) _);linarith
 have hbias_rate:sqrt (L/h)*sqrt q/(2*(K:W)+1)<=100*rate N:=by
  rw[<- j];have hp:L/20<=2*(K:W)+1:=by linarith
  have hq:sqrt (L/h)*sqrt q<=2*sqrt (L*c/(N:W)):=by
   rw[<- Jo (by positivity)];have hd:L/h*q<=4*(L*c/(N:W)):=(by have z:=UF g (show 0<=L/h by positivity);have h2:L/h*c=(L*c)/h:=(by ring);have h3:(L*c)/h<=4*(L*c/(N:W)):=(by rw[Jf,GC e d];nlinarith[B1 (show 0<=L by linarith) (show 0<=c by linarith)]);linarith)
   calc sqrt (L/h*q)<=sqrt (4*(L*c/(N:W))):=G1 hd
     _=2*sqrt (L*c/(N:W)):=by rw[Jo (by norm_num)];norm_num
  have hr:sqrt (L*c/(N:W))/(L/20)=20*sqrt (c/((N:W)*L)):=by have s:0<L:=(by linarith);have z:sqrt (L*c/(N:W))=sqrt L*sqrt (c/(N:W)):=(by rw[Ju,Jo s.le]);have h2:sqrt (c/((N:W)*L))=sqrt (c/(N:W))/sqrt L:=(by rw[<- div_div,Jp (by positivity)]);set sL:=sqrt L;have ht:L=sL*sL:=(TC s.le).symm;have hu:sL≠0:=Bk (Jq.mpr s);rw[z,h2,ht];field_simp[hu]
  calc sqrt (L/h)*sqrt q/(2*(K:W)+1)
      <= (2*sqrt (L*c/(N:W)))/(L/20):=div_le_div₀ (by positivity) hq (by positivity) hp
    _=2*(sqrt (L*c/(N:W))/(L/20)):=by ring
    _=40*sqrt (c/((N:W)*L)):=by rw[hr];ring
    _<=100*sqrt (c/((N:W)*L)):=by nlinarith[Gk (c/((N:W)*L))]
 have hvar_rate:(6:W)^(2*K)*L/sqrt h<=rate N:=by
  rw[<- j];have hc:L<=c^(1/8:W):=(by have hb:L^2<=(c^(1/8:W))^2:=(by rw[<- G0 (c^(1/8:W)) 2,<- Jj (by linarith:0<=c)];norm_num;exact h5);nlinarith[Gj (by linarith:0<=c) (1/8:W)])
  have t:sqrt L<=c^(1/16:W):=by
   calc sqrt L<=sqrt (c^(1/8:W)):=G1 hc
     _=c^(1/16:W):=by rw[G2,<- Jj (by linarith:0<=c)];norm_num
  have x:(6:W)^(2*K)*L*sqrt L<=(1/2:W)*sqrt c:=by
   have z:(6:W)^(2*K)*L*sqrt L<=c^(1/5:W)*c^(1/8:W)*c^(1/16:W):=Bb (Bb hg hc (by linarith) (Gj (by linarith) _)) t (Gk _) (by positivity);have h2:c^(1/5:W)*c^(1/8:W)*c^(1/16:W)=c^(31/80:W):=by rw[<- Jk (by linarith:0<c),<- Jk (by linarith:0<c)];norm_num
   have h3:c^(31/80:W)*4<=sqrt c:=by
    calc c^(31/80:W)*4<=c^(31/80:W)*c^(9/80:W):=UF h6 (Gj (by linarith) _)
      _=c^(1/2:W):=by rw[<- Jk (by linarith:0<c)];norm_num
      _=sqrt c:=(G2 _).symm
   have h31:0<=c^(31/80:W):=Gj (by linarith) _;linarith
  have y:sqrt (c/((N:W)*L))=sqrt c/(sqrt (N:W)*sqrt L):=(by rw[Jp (by linarith),Jo d.le]);rw[y,GC (Jq.mpr e) (Bw (Jq.mpr d) (Jq.mpr (by linarith)))]
  calc (6:W)^(2*K)*L*(sqrt (N:W)*sqrt L)=((6:W)^(2*K)*L*sqrt L)*sqrt (N:W):=by ring
    _<=((1/2:W)*sqrt c)*(2*sqrt h):=Bb x l (Gk _) (by positivity)
    _=sqrt c*sqrt h:=by ring
 have k:(1/2:W)/sqrt h<=rate N:=by have h2:(1/2:W)/sqrt h<=1/sqrt (N:W):=(by rw[GC (Jq.mpr e) (Jq.mpr d)];linarith);have h3:(1:W)<=c^(1/4:W):=Real.one_le_rpow (by linarith) (by norm_num);exact Bh h2 (Bh (UA h3 (Gk _)) w)
 have hbad_rate:c^(-12:W)*q^2/sqrt h<=rate N:=by
  refine Bh (UA ?_ (Gk _)) k
  have hb:q^2<=c^2:=Gw (by linarith) g 2;have h2:c^(-12:W)*c^2=c^(-10:W):=by rw[<- G0 c 2,<- Jk (by linarith:0<c)];norm_num
  have h3:c^(-10:W)<=1/2:=by rw[Jm (by linarith),inv_le_comm₀ (by positivity) (by norm_num)];have:(2:W)<=c^(10:ℕ):=(by have:=Gw (by norm_num) i 10;norm_num at this;linarith);simpa[G0] using this
  have h4:=UF hb (Gj (by linarith:0<=c) (-12:W));linarith
 have hbad_R_rate:c^(-5:W)*L*sqrt q/sqrt h<=rate N:=by
  refine Bh (UA ?_ (Gk _)) k
  have o:sqrt q<=c:=by have:sqrt q<=q:=(by have:=Jw (show 0<=q by linarith);nlinarith[Gk q]);linarith
  have h2:c^(-5:W)*L*sqrt q<=c^(-5:W)*c^2:=(by rw[Be];exact UF (by rw[sq];exact Bb (by linarith) o (Gk _) (by linarith)) (Gj (by linarith:0<=c) _));have h3:c^(-5:W)*c^2=c^(-3:W):=by rw[<- G0 c 2,<- Jk (by linarith:0<c)];norm_num
  have h4:c^(-3:W)<=1/2:=by rw[Jm (by linarith),inv_le_comm₀ (by positivity) (by norm_num)];have:(2:W)<=c^(3:ℕ):=(by have:=Gw (by norm_num) i 3;norm_num at this;linarith);simpa[G0] using this
  linarith
 have hsqrt_h_rate:1/sqrt h<=2*rate N:=by have:2*((1/2:W)/sqrt h)=1/sqrt h:=(by ring);linarith
 exact⟨hN3,hh2,n,hf,hL_le_logh,hK_ge,h2D_le_h,i,hR_le_one,hclip_le,hbias_rate,hvar_rate,hbad_rate,hbad_R_rate,hsqrt_h_rate⟩
lemma Wz:∃ N₀:ℕ,3<=N₀/\∀ N:ℕ,N₀<=N->Zt N:=by
 have i:Filter.Tendsto (fun N:ℕ=>(N:W)) JJ JJ:=tendsto_natCast_atTop_atTop;have c:Filter.Tendsto (fun N:ℕ=>log (N:W)) JJ JJ:=Real.tendsto_log_atTop.comp i;have n:Filter.Tendsto (fun N:ℕ=>Zc N) JJ JJ:=Real.tendsto_log_atTop.comp c;have s:∀ᶠ N:ℕ in JJ,100<=N:=Filter.eventually_ge_atTop 100;have j:∀ᶠ N:ℕ in JJ,100<=Zc N:=n.eventually_ge_atTop 100;have d:∀ᶠ N:ℕ in JJ,100<=log (N:W):=c.eventually_ge_atTop 100;have e:∀ᶠ N:ℕ in JJ,(log (N:W))^2<=(N:W)^(1/4:W):=by
  have v:=(isLittleO_log_rpow_atTop (show (0:W)<1/8 by norm_num)).bound (show (0:W)<1 by norm_num)
  filter_upwards [i.eventually v,d,s] with N hN hlog h100
  have w:(0:W)<(N:W):=(by positivity);rw[TA (by linarith),TA (Gj (Bi w) _),BG] at hN;have t:=Gw (by linarith) hN 2;have y:((N:W)^(1/8:W))^2=(N:W)^(1/4:W):=(by rw[<- G0 ((N:W)^(1/8:W)) 2,<- Jj (Bi w)];norm_num)
  rwa [y] at t
 have k:∀ᶠ N:ℕ in JJ,(Zc N)^2<=(log (N:W))^(1/4:W):=by
  have v:=(isLittleO_log_rpow_atTop (show (0:W)<1/8 by norm_num)).bound (show (0:W)<1 by norm_num)
  filter_upwards [c.eventually v,j,d] with N hN hL hlog
  change ‖Zc N‖<=1*‖(log (N:W))^(1/8:W)‖ at hN;rw[TA (by linarith:0<=Zc N),TA (Gj (by linarith) _),BG] at hN;have t:=Gw (by linarith) hN 2;have y:((log (N:W))^(1/8:W))^2=(log (N:W))^(1/4:W):=by
   rw[<- G0 ((log (N:W))^(1/8:W)) 2,
    <- Jj (by linarith:0<=log (N:W))]
   norm_num
  rwa [y] at t
 have l:∀ᶠ N:ℕ in JJ,(144:W)*(Zc N)*(log (N:W))^(2/5:W)<=log (N:W):=by
  have v:=(isLittleO_log_rpow_atTop (show (0:W)<3/5 by norm_num)).bound (show (0:W)<1/144 by norm_num)
  filter_upwards [c.eventually v,j,d] with N hN hL hlog
  change ‖Zc N‖<=1/144*‖(log (N:W))^(3/5:W)‖ at hN;rw[TA (by linarith:0<=Zc N),TA (Gj (by linarith) _)] at hN;have x:(144:W)*Zc N<=(log (N:W))^(3/5:W):=(by linarith);have o:=Uz x (Gj (by linarith:0<=log (N:W)) (2/5:W));rw[<- Jk (by linarith:0<log (N:W)),show (3/5:W)+2/5=1 by norm_num,Jl] at o;exact o
 have g:∀ᶠ N:ℕ in JJ,(4:W)<=(log (N:W))^(9/80:W):=((tendsto_rpow_atTop (show (0:W)<9/80 by norm_num)).comp c).eventually_ge_atTop 4;have q:∀ᶠ N:ℕ in JJ,Zt N:=by
  filter_upwards [s,j,d,e,k,l,g] with
   N hN100 hL100 hlog100 hlogN_N hL_logN h144 hlog980
  exact Wb hN100 hL100 hlog100 hlogN_N hL_logN h144 hlog980
 rcases Filter.eventually_atTop.mp q with ⟨N₀,hN₀⟩
 exact⟨max N₀ 3,JC _ _,fun N hN=>hN₀ N (Bh (JP _ _) hN)⟩
lemma Zt.localM_clipR {N:ℕ} (g:Zt N) {c d:W} (hp0:0<=c) (hp1:c<=1) (hq0:0<=d) (hq1:d<=1) :Zv N c d<=1/8/\Vm N c d=log (N:W)*Zv N c d:=by
 have e:(0:W)<(Z8 N:W):=Zs g.hN3;have j:0<=Zc N:=by linarith[g.hL_ge]
 have k:Zr c d<=1:=by unfold Zr;nlinarith
 have i:Zv N c d<=160*sqrt (Zc N/(Z8 N:W))+8000*Zc N/(Z8 N:W):=by
  unfold Zv;have hsq:sqrt (Zr c d*Zc N/(Z8 N:W))<=sqrt (Zc N/(Z8 N:W)):=by
   refine G1 ?_
   rw[Ju];exact mul_le_of_le_one_left (B3 j e.le) k
  linarith
 have l:log (N:W)*Zv N c d<=1:=Bh (UF i (by linarith[g.hlog_ge])) g.hR_le_one;refine⟨?_,JE l⟩
 have hM0:0<=Zv N c d:=by unfold Zv;positivity
 nlinarith[g.hlog_ge]
end U4a
section U4b1
open scoped Classical
lemma Y8 {l:Type*} [GT l] (μ:Bv l) [Tj μ] {k N:ℕ} (c:Fin k ↪ Fin N) :TY (fun (x:Fin N->l) (i:Fin k)=>x (c i)) (Measure.pi fun _:Fin N=>μ) (Measure.pi fun _:Fin k=>μ):=by
 have y:B0 (fun (x:Fin N->l) (i:Fin k)=>x (c i)):=Tl _ fun i=>Tv (c i);refine⟨y,?_⟩
 symm;refine Measure.pi_eq fun s hs=>?_
 rw[Gf y (Th hs)];let t:Fin N->Set l:=fun j=>if hj:∃ i:Fin k,c i=j then s (Classical.choose hj) else Set.univ;have n:(fun (x:Fin N->l) (i:Fin k)=>x (c i)) ⁻¹' Set.univ.pi s=Set.univ.pi t:=by
  ext x;simp only[Gz,GX,t];constructor
  . intro w j
    split_ifs with hj
    . have v:=Classical.choose_spec hj;have d:=w (Classical.choose hj);rwa [v] at d
    . trivial
  . intro w i;have hj:∃ i':Fin k,c i'=c i:=⟨i,rfl⟩;have e:=Classical.choose_spec hj;have g:Classical.choose hj=i:=c.injective e;have d:=w (c i);rw[dif_pos hj,g] at d;exact d
 rw[n,Measure.pi_pi];have o:Finset.image c univ ⊆ (univ:Finset (Fin N)):=TE _;rw[<- Finset.prod_subset o]
 . rw[Finset.prod_image (fun a _ b _ hab=>c.injective hab)]
   refine Ga rfl fun i _=>?_
   have hj:∃ i':Fin k,c i'=c i:=⟨i,rfl⟩;have g:Classical.choose hj=i:=c.injective (Classical.choose_spec hj);simp only[t,dif_pos hj,g]
 . intro j _ hj;have q:¬ ∃ i:Fin k,c i=j:=(by rintro ⟨i,rfl⟩;exact hj (Finset.mem_image_of_mem c (GP i)));simp only[t,dif_neg q,JI]
lemma YG {c e:Type*} [GT c] [GT e] (μ:Bv c) [Tj μ] {N:ℕ} {f:c->e} (g:B0 f) :TY (fun (x:Fin N->c) (i:Fin N)=>f (x i)) (Measure.pi fun _:Fin N=>μ) (Measure.pi fun _:Fin N=>μ.map f):=by
 have j:B0 (fun (x:Fin N->c) (i:Fin N)=>f (x i)):=Tl _ fun i=>g.comp (Tv i);refine⟨j,?_⟩
 symm;refine Measure.pi_eq fun s hs=>?_
 rw[Gf j (Th hs)];have d:(fun (x:Fin N->c) (i:Fin N)=>f (x i)) ⁻¹' Set.univ.pi s=Set.univ.pi (fun i=>f ⁻¹' s i):=by ext x;simp
 rw[d,Measure.pi_pi];refine Ga rfl fun i _=>(Gf g (hs i)).symm
lemma Yv {N:ℕ} (P:Bv W) [Tj P] :TY (fun x:U4 N=>(ZA x,Zu x)) (U6 N P) (U7 (Z8 N) P P):=by
 let h:=Z8 N;let t:Bv (U4 h):=U6 h P;let n:Bv (Fin (h+h)->W):=Measure.pi fun _:Fin (h+h)=>P;let ι:Fin (h+h) ↪ Fin N:=⟨fun k=>⟨k.val,by have:=k.isLt;unfold h Z8 at this ⊢;omega⟩,fun a b hab=>Fin.ext (by simpa using congrArg Fin.val hab)⟩;have hg:TY (fun (x:U4 N) (k:Fin (h+h))=>x (ι k)) (U6 N P) n:=Y8 P ι;let e:(Fin (h+h)->W)->U5 h:=fun z=>(fun i=>z (Fin.castAdd h i),fun j=>z (Fin.natAdd h j));let c:U5 h->(Fin (h+h)->W):=fun q k=>if hk:k.val<h then q.1 ⟨k.val,hk⟩ else q.2 ⟨k.val-h,by omega⟩;have v:B0 e:=(Tl _ fun i=>Tv _).prodMk (Tl _ fun j=>Tv _);have d:B0 c:=by
  refine Tl _ fun k=>?_
  by_cases hk:k.val<h
  . have g:(fun q:U5 h=>c q k)=(fun f:U4 h=>f ⟨k.val,hk⟩) ∘ Prod.fst:=(by ext q;simp[c,hk]);rw[g];exact (Tv (⟨k.val,hk⟩:Fin h)).comp J0
  . have g:(fun q:U5 h=>c q k)=(fun f:U4 h=>f ⟨k.val-h,by omega⟩) ∘ Prod.snd:=(by ext q;simp[c,hk]);rw[g];exact (Tv (⟨k.val-h,by omega⟩:Fin h)).comp J1
 have l:TY c (t.prod t) n:=by
  refine⟨d,?_⟩
  symm;refine Measure.pi_eq fun s hs=>?_
  rw[Gf d (Th hs)];have h0:c ⁻¹' Set.univ.pi s=(Set.univ.pi fun i:Fin h=>s (Fin.castAdd h i))×ˢ (Set.univ.pi fun j:Fin h=>s (Fin.natAdd h j)):=by
   ext ⟨a,b⟩;simp only[Gz,GX,Set.mem_prod,c];constructor
   . intro hx;refine⟨fun i=>?_,fun j=>?_⟩
     . have:=hx (Fin.castAdd h i);simpa[i.isLt] using this
     . have:=hx (Fin.natAdd h j);have h2:¬ (h+j.val<h):=(by omega);simpa[h2] using this
   . rintro ⟨ha,hb⟩ k
     by_cases hk:k.val<h
     . rw[dif_pos hk];have g:(Fin.castAdd h ⟨k.val,hk⟩:Fin (h+h))=k:=Fin.ext rfl;have h1:=ha ⟨k.val,hk⟩;rwa [g] at h1
     . rw[dif_neg hk];have g:(Fin.natAdd h ⟨k.val-h,by omega⟩:Fin (h+h))=k:=Fin.ext (by dsimp;omega);have h1:=hb ⟨k.val-h,by omega⟩;rwa [g] at h1
  rw[h0,Ge,Measure.pi_pi,Measure.pi_pi,Fin.prod_univ_add]
 have o:∀ q,e (c q)=q:=fun ⟨a,b⟩=>by
  ext i
  . simp[e,c,i.isLt]
  . simp[e,c]
 have w:TY e n (t.prod t):=by
  refine⟨v,?_⟩
  rw[<- l.map_eq,GV v d];have:e ∘ c=id:=funext o;rw[this,Measure.map_id]
 have y:(fun x:U4 N=>(ZA x,Zu x))=e ∘ (fun (x:U4 N) (k:Fin (h+h))=>x (ι k)):=by ext x i <;> rfl
 rw[y];exact w.comp hg
lemma Wk {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (F:(U5 (Z8 N))->(U5 (Z8 N))->Z) (k:B0 (GA F)) :∫⁻ xy:U5 N,F (ZA xy.1,ZA xy.2) (Zu xy.1,Zu xy.2)
 ∂(U7 N P Q) =
 ∫⁻ z1,∫⁻ z2,F z1 z2
  ∂(U7 (Z8 N) P Q)
  ∂(U7 (Z8 N) P Q):=by
 let l:=U6 N P;let n:=U6 N Q;let d:=U6 (Z8 N) P;let c:=U6 (Z8 N) Q;let G:(U5 (Z8 N))×(U5 (Z8 N))->Z:=fun p=>F (p.1.1,p.2.1) (p.1.2,p.2.2);have e:B0 G:=k.comp (((J0.comp J0).prodMk (J0.comp J1)).prodMk ((J1.comp J0).prodMk (J1.comp J1)));have o:=Yv (N:=N) P;have s:=Yv (N:=N) Q;have v:(∫⁻ xy,F (ZA xy.1,ZA xy.2) (Zu xy.1,Zu xy.2) ∂(l.prod n))=∫⁻ x12,∫⁻ y12,G (x12,y12) ∂(c.prod c) ∂(d.prod d):=(by have i:=o.prod s;rw[<- Jc G e.aemeasurable,<- i.lintegral_comp e];rfl)
 rw[v];have w:∀ x12,(∫⁻ y12,G (x12,y12) ∂(c.prod c))=∫⁻ y1,∫⁻ y2,F (x12.1,y1) (x12.2,y2) ∂c ∂c:=fun x12=>Jc _ (e.comp (Gm.prodMk Jr)).aemeasurable;simp_rw[w];rw[Jc (fun x12:U5 (Z8 N)=>∫⁻ y1,∫⁻ y2,F (x12.1,y1) (x12.2,y2) ∂c ∂c) (Uh (Uh (k.comp (((J0.comp (J0.comp J0)).prodMk (J1.comp J0)).prodMk ((J1.comp (J0.comp J0)).prodMk J1))))).aemeasurable];have j:∀ x1,(∫⁻ x2,∫⁻ y1,∫⁻ y2,F (x1,y1) (x2,y2) ∂c ∂c ∂d)=∫⁻ y1,∫⁻ x2,∫⁻ y2,F (x1,y1) (x2,y2) ∂c ∂d ∂c:=fun x1=>by
  refine UM ?_
  have t:B0 (fun q:(U5 (Z8 N))×(U4 (Z8 N))=>F (x1,q.1.2) (q.1.1,q.2)):=k.comp ((Gm.prodMk (J1.comp J0)).prodMk ((J0.comp J0).prodMk J1));exact (Uh t).aemeasurable
 simp_rw[j];have g:∀ x1 y1,(∫⁻ x2,∫⁻ y2,F (x1,y1) (x2,y2) ∂c ∂d)=∫⁻ z2,F (x1,y1) z2 ∂(d.prod c):=fun x1 y1=>(Jc (F (x1,y1)) (k.comp (Gm.prodMk Jr)).aemeasurable).symm;simp_rw[g];exact (Jc (fun z1=>∫⁻ z2,F z1 z2 ∂(d.prod c)) (Uh k).aemeasurable).symm
lemma Xr {p u:W} (y:1<=p) (j:0<u) (l:u<1) (P:Bv W) [Tj P] (z:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :min u (1-u) * |Zn P u| ^ (2*p)<=Z5 p P^2:=by
 obtain⟨g,w⟩:=YC y P z;have o:0<2*p:=by linarith
 rcases Bj 0 (Zn P u) with hq0 | hq0
 . have e:Ioo u 1 ⊆ Ioo (0:W) 1:=fun v i=>⟨j.trans i.1,i.2⟩;have d:IntegrableOn (fun v=>|Zn P v| ^ (2*p)) (Ioo u 1):=g.mono_set e;have c:IntegrableOn (fun _:W=>|Zn P u| ^ (2*p)) (Ioo u 1):=TN (hs:=TO.ne)
   have q:(1-u) * |Zn P u| ^ (2*p)<=∫ v in Ioo u 1,|Zn P v| ^ (2*p):=by
    have k:∫ _ in Ioo u 1,|Zn P u| ^ (2*p)=(1-u) * |Zn P u| ^ (2*p):=(by rw[Gd,JS,Gy,GK,Tc (by linarith)]);rw[<- k];refine Tx c d G4 fun v i=>?_
    have n:Zn P u<=Zn P v:=YA P ⟨j,l⟩ ⟨j.trans i.1,i.2⟩ i.1.le;refine TZ (B5 _) ?_ o.le
    rw[Js hq0,Js (hq0.trans n)];exact n
   have s:∫ v in Ioo u 1,|Zn P v| ^ (2*p)<=Z5 p P^2:=by rw[<- w];exact setIntegral_mono_set g (Uv fun v=>Gj (B5 _) _) e.eventuallyLE
   have t:min u (1-u) * |Zn P u| ^ (2*p)<=(1-u) * |Zn P u| ^ (2*p):=Uz (JB _ _) (Gj (B5 _) _);linarith
 . have e:Ioo (0:W) u ⊆ Ioo (0:W) 1:=fun v i=>⟨i.1,i.2.trans l⟩;have d:IntegrableOn (fun v=>|Zn P v| ^ (2*p)) (Ioo 0 u):=g.mono_set e;have c:IntegrableOn (fun _:W=>|Zn P u| ^ (2*p)) (Ioo 0 u):=TN (hs:=TO.ne)
   have q:u * |Zn P u| ^ (2*p)<=∫ v in Ioo 0 u,|Zn P v| ^ (2*p):=by
    have k:∫ _ in Ioo 0 u,|Zn P u| ^ (2*p)=u * |Zn P u| ^ (2*p):=(by rw[Gd,JS,Gy,GK,Bo,Tc j.le]);rw[<- k];refine Tx c d G4 fun v i=>?_
    have n:Zn P v<=Zn P u:=YA P ⟨i.1,i.2.trans l⟩ ⟨j,l⟩ i.2.le;refine TZ (B5 _) ?_ o.le
    rw[Jt hq0,Jt (n.trans hq0)];linarith
   have s:∫ v in Ioo 0 u,|Zn P v| ^ (2*p)<=Z5 p P^2:=by rw[<- w];exact setIntegral_mono_set g (Uv fun v=>Gj (B5 _) _) e.eventuallyLE
   have t:min u (1-u) * |Zn P u| ^ (2*p)<=u * |Zn P u| ^ (2*p):=Uz (JO _ _) (Gj (B5 _) _);linarith
lemma YO {p a b:W} (v:1<p) (hab:a<b) :∫⁻ z in {z:W×W | a<=z.1/\z.1<z.2/\z.2<b},ofReal (p*(p-1)*(z.2-z.1)^(p-2))=ofReal ((b-a)^p):=by
 let c:W:=(a+b)/2;let A:W:=(b-a)/2;have x:0<A:=by simp only[A];linarith
 have n:2*A=b-a:=by simp only[A];ring
 obtain⟨l,q⟩:=ZG v x
 let S:Set (W×W):={z:W×W | -A<=z.1/\z.1<z.2/\z.2<A}
 let e:Set (W×W):={z:W×W | a<=z.1/\z.1<z.2/\z.2<b};have g:Ji S:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have d:Ji e:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have o:TY (fun z:W×W=>(z.1+c,z.2+c)) volume volume:=(by rw[T3];exact (measurePreserving_add_right volume c).prod (measurePreserving_add_right volume c))
 have j:B0 (fun z:W×W=>e.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) z):=((Gm.mul ((J1.sub J0).pow_const _)).ennreal_ofReal).indicator d;rw[<- Tw d,<- o.lintegral_comp j];have k:(fun z:W×W=>e.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))) (z.1+c,z.2+c))=S.indicator (fun w=>ofReal (p*(p-1)*(w.2-w.1)^(p-2))):=by
  ext ⟨s,t⟩;simp only[indicator,e,S,Gg,add_sub_add_right_eq_sub]
  have i:(a<=s+c/\s+c<t+c/\t+c<b) ↔ (-A<=s/\s<t/\t<A):=by simp only[c,A];constructor <;> intro ⟨h1,h2,h3⟩ <;> exact⟨by linarith,by linarith,by linarith⟩
  by_cases h:-A<=s/\s<t/\t<A
  . rw[BO (i.mpr h),BO h]
  . rw[BP (fun y=>h (i.mp y)),BP h]
 rw[k,Tw g,<- Ue l]
 . rw[q,n]
 . filter_upwards [GN g] with z hz
   exact B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[hz.2.1]) _)
lemma Y9 {p a M:W} (hp:1<=p) (g:W->W) (o:∀ t,0<=g t) (h0:∀ t,g t<=1) (h1:IntegrableOn (fun t:W=>t^(2*p-1)*g t) (Ioi 0)/\∫ t in Ioi (0:W),t^(2*p-1)*g t<=M^2/(2*p)) :∫⁻ t in Ioi a,ofReal ((t-a)^(2*p-1)*g t)<=ofReal (2^(2*p)*(|a| ^ (2*p)+M^2)/(2*p)):=by
 have l:0<2*p:=by linarith
 have q:0<=2*p-1:=by linarith
 have c:a <= |a|:=JL a;have i:Ioi a=Ioc a |a| ∪ Ioi |a|:=(Set.Ioc_union_Ioi_eq_Ioi c).symm;rw[i,lintegral_union G5 Set.Ioc_disjoint_Ioi_same];have j:∫⁻ t in Ioc a |a|,ofReal ((t-a)^(2*p-1)*g t)<=ofReal (2^(2*p) * |a| ^ (2*p)/(2*p)):=by
  have d:∫⁻ t in Ioc a |a|,ofReal ((t-a)^(2*p-1)*g t)<=∫⁻ t in Ioc a |a|,ofReal ((t-a)^(2*p-1)):=by
   refine Td G7 (Uv fun t e=>?_)
   exact UL (UZ (Gj (by linarith[e.1]) _) (h0 t))
  have n:IntegrableOn (fun t:W=>(t-a)^(2*p-1)) (Ioc a |a|):=by have hi:=(U9 (r:=2*p-1) (by linarith:(-1:W)<2*p-1) (a:=0) (b:=|a| - a)).comp_sub_right a;have h2:IntervalIntegrable (fun t:W=>(t-a)^(2*p-1)) volume a |a|:=(by simpa[Bn,Jg] using hi);exact (U8 c).mp h2
  refine Bh d ?_
  have s:∀ᵐ t ∂volume.restrict (Ioc a |a|),0<=(t-a)^(2*p-1):=by
   filter_upwards [GN G7] with t e;exact Gj (by linarith[e.1]) _
  rw[<- Ue n s];refine UL ?_
  rw[<- Um c,Ua (fun u:W=>u^(2*p-1)) a,Bn,integral_rpow (Or.inl (by linarith:(-1:W)<2*p-1)),show 2*p-1+1=2*p by ring,GZ l.ne',Bo];refine UA ?_ l.le
  calc (|a| - a)^(2*p)<=(2 * |a|)^(2*p):=
        TZ (by linarith) (by linarith[B8 a]) l.le
    _=2^(2*p) * |a| ^ (2*p):=Jn JN (B5 a)
 have k:∫⁻ t in Ioi |a|,ofReal ((t-a)^(2*p-1)*g t)<=ofReal (2^(2*p)*M^2/(2*p)):=by
  obtain⟨z,h3⟩:=h1;have v:Ioi |a| ⊆ Ioi (0:W):=fun t e=>J8 (B5 a) e;have d:∫⁻ t in Ioi |a|,ofReal ((t-a)^(2*p-1)*g t)<=∫⁻ t in Ioi (0:W),ofReal (2^(2*p)*(t^(2*p-1)*g t)):=by
   refine Bh (Td G5 (Uv fun t e=>?_)) (lintegral_mono_set v)
   refine UL ?_
   have w:0<t:=J8 (B5 a) e;have x:(t-a)^(2*p-1)<=2^(2*p)*t^(2*p-1):=by
    calc (t-a)^(2*p-1)<=(2*t)^(2*p-1):=
          TZ (by linarith[c,e.out]) (by linarith[B8 a,e.out]) q
      _=2^(2*p-1)*t^(2*p-1):=Jn JN w.le
      _<=2^(2*p)*t^(2*p-1):=Uz (Uj one_le_two (by linarith)) (Gj w.le _)
   linarith[Uz x (o t)]
  refine Bh d ?_
  have y:∀ᵐ t ∂volume.restrict (Ioi (0:W)),0<=2^(2*p)*(t^(2*p-1)*g t):=by
   filter_upwards [GN G5] with t e
   exact B1 (Gj JN _) (B1 (Gj e.le _) (o t))
  rw[<- Ue (z.const_mul _) y,TL];refine UL ?_
  have hmul:=UF h3 (Gj JN (2*p));linarith[show 2^(2*p)*(M^2/(2*p))=2^(2*p)*M^2/(2*p) by ring]
 calc _<=ofReal (2^(2*p) * |a| ^ (2*p)/(2*p)) +
       ofReal (2^(2*p)*M^2/(2*p)):=Ba j k
   _=_:=by rw[<- TI (by positivity) (by positivity)];congr 1;ring
lemma Ym {p a:W} (c:1<=p) (Q:Bv W) [Tj Q] (d:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :∫⁻ t in Ioi a,ofReal ((t-a)^(2*p-1)*ZV Q t)<=ofReal (2^(2*p)*(|a| ^ (2*p)+Z5 p Q^2)/(2*p)):=Y9 c (ZV Q) (Ye Q) (WP Q) (Yi c Q d)
lemma lintegral_shifted_layer_cake_cdf {p b:W} (g:1<=p) (P:Bv W) [Tj P] (j:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) :∫⁻ s in Set.Iio b,ofReal ((b-s)^(2*p-1)*Z3 P s)<=ofReal (2^(2*p)*(|b| ^ (2*p)+Z5 p P^2)/(2*p)):=by
 have c:TY Neg.neg (volume:Bv W) volume:=Ur volume;have d:B0 (fun s:W=>(Set.Iio b).indicator (fun w=>ofReal ((b-w)^(2*p-1)*Z3 P w)) s):=(((Gm.sub Jr).pow_const _).mul (Z7 P)).ennreal_ofReal.indicator measurableSet_Iio;rw[<- Tw measurableSet_Iio,<- c.lintegral_comp d];have e:(fun u:W=>(Set.Iio b).indicator (fun w=>ofReal ((b-w)^(2*p-1)*Z3 P w)) (-u))=(Ioi (-b)).indicator (fun u=>ofReal ((u-(-b))^(2*p-1)*Z3 P (-u))):=by
  ext u;simp only[indicator,Set.mem_Iio,JU,sub_neg_eq_add]
  by_cases i:-b<u
  . rw[BO (by linarith),BO i];ring_nf
  . rw[BP (by linarith),BP i]
 rw[e,Tw G5,<- BA b];exact Y9 g (fun u=>Z3 P (-u)) (fun u=>Zf P (-u)) (fun u=>Zj P (-u)) (Y1 g P j)
def Zg (h:ℕ) (c d e:W) (u:W):W:=c*min u (1/(h:W))+d*(if 1/(h:W)<=u then sqrt u else 0)+e*(min 1 ((h:W)*u))^((2:W)/3)
lemma Xk {h:ℕ} {c d e:W} (hc1:0<=c) (hc2:0<=d) (hc3:0<=e) {u:W} (g:0<=u):0<=Zg h c d e u:=by
 unfold Zg;have h1:0<=min u (1/(h:W)):=BM g (by positivity)
 have h2:0<=(if 1/(h:W)<=u then sqrt u else 0):=by split_ifs <;> positivity
 have h3:0<=(min 1 ((h:W)*u))^((2:W)/3):=Gj (BM JM (by positivity)) _;nlinarith
lemma YL (h:ℕ) (g i j:W):B0 (Zg h g i j):=by unfold Zg;have c:B0 (fun u:W=>g*min u (1/(h:W))):=Gm.mul (Jr.min Gm);have d:B0 (fun u:W=>i*(if 1/(h:W)<=u then sqrt u else 0)):=Gm.mul (J3 (Go Gm Jr) Uk Gm);have e:B0 (fun u:W=>j*(min 1 ((h:W)*u))^((2:W)/3)):=Gm.mul ((Gm.min (Gm.mul Jr)).pow_const _);exact (c.add d).add e
lemma X1 {p M:W} {h:ℕ} {c d e:W} (l:0<=c) (n:0<=d) (o:0<=e) (g:W->W) (w:∀ t,0<=g t) (x:IntegrableOn (fun t:W=>t^(p-1)*min (g t) (1/(h:W))) (Ioi 0)/\∫ t in Ioi (0:W),t^(p-1)*min (g t) (1/(h:W))<=2*M/(p*sqrt (h:W))) (y:IntegrableOn (fun t:W=>if 1/(h:W)<=g t then t^(p-1)*sqrt (g t) else 0) (Ioi 0)/\∫ t in Ioi (0:W),(if 1/(h:W)<=g t then t^(p-1)*sqrt (g t) else 0)<=2*M*sqrt (log (h:W))) (z:IntegrableOn (fun t:W=>t^(p-1)*(min 1 ((h:W)*g t))^((2:W)/3)) (Ioi 0)/\∫ t in Ioi (0:W),t^(p-1)*(min 1 ((h:W)*g t))^((2:W)/3)<=4*M*sqrt (h:W)/p) :∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*Zg h c d e (g t))<=ofReal ((c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*M):=by
 obtain⟨j,h4⟩:=x;obtain⟨k,h5⟩:=y;obtain⟨v,h6⟩:=z
 have i:∀ t:W,t^(p-1)*Zg h c d e (g t)=c*(t^(p-1)*min (g t) (1/(h:W)))+d*(if 1/(h:W)<=g t then t^(p-1)*sqrt (g t) else 0)+e*(t^(p-1)*(min 1 ((h:W)*g t))^((2:W)/3)):=by intro t;unfold Zg;split_ifs <;> ring
 have q:IntegrableOn (fun t:W=>t^(p-1)*Zg h c d e (g t)) (Ioi (0:W)):=by simp_rw[i];exact ((j.const_mul c).add (k.const_mul d)).add (v.const_mul e)
 have h0:∀ᵐ t ∂volume.restrict (Ioi (0:W)),0<=t^(p-1)*Zg h c d e (g t):=by
  filter_upwards [GN G5] with t ht
  exact B1 (Gj ht.le _) (Xk l n o (w t))
 rw[<- Ue q h0];refine UL ?_
 simp_rw[i];have s:IntegrableOn (fun t:W=>c*(t^(p-1)*min (g t) (1/(h:W)))+d*(if 1/(h:W)<=g t then t^(p-1)*sqrt (g t) else 0)) (Ioi 0):=(j.const_mul c).add (k.const_mul d);rw[JF s (v.const_mul e),JF (j.const_mul c) (k.const_mul d),TL,TL,TL];have h1:=UF h4 l;have h2:=UF h5 n;have h3:=UF h6 o;linarith[show c*(2*M/(p*sqrt (h:W)))+d*(2*M*sqrt (log (h:W)))+e*(4*M*sqrt (h:W)/p)=(c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*M by ring]
lemma YI {p:W} (c:1<=p) (Q:Bv W) [Tj Q] (d:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) {h:ℕ} (e:2<=h) {g i j:W} (k:0<=g) (l:0<=i) (n:0<=j) :∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*Zg h g i j (ZV Q t))<=ofReal ((g*(2/(p*sqrt (h:W)))+i*(2*sqrt (log (h:W)))+j*(4*sqrt (h:W)/p))*Z5 p Q):=X1 k l n (ZV Q) (Ye Q) (XR c Q d e) (XH c Q d e) (X5 c Q d e)
lemma Yw {p:W} (c:1<=p) (P:Bv W) [Tj P] (d:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) {h:ℕ} (e:2<=h) {g i j:W} (k:0<=g) (l:0<=i) (n:0<=j) :∫⁻ u in Ioi (0:W),ofReal (u^(p-1)*Zg h g i j (Z3 P (-u)))<=ofReal ((g*(2/(p*sqrt (h:W)))+i*(2*sqrt (log (h:W)))+j*(4*sqrt (h:W)/p))*Z5 p P):=X1 k l n (fun u=>Z3 P (-u)) (fun u=>Zf P (-u)) (Xw c P d e) (Xo c P d e) (YV c P d e)
lemma W1 (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*(1:W)) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*(1:W)) ∂Q<⊤) {h:ℕ} (s:2<=h) {c d e:W} (j:0<=c) (k:0<=d) (l:0<=e) :∫⁻ t:W,ofReal (min (Zg h c d e (Z3 P t)) (Zg h c d e (ZV Q t)))<=ofReal ((c*(2/sqrt (h:W))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)))*(Z5 1 P+Z5 1 Q)):=by
 have i:(Set.univ:Set W)=Iic (0:W) ∪ Ioi (0:W):=(Set.Iic_union_Ioi).symm;rw[<- setLIntegral_univ,i,lintegral_union G5 (Set.Iic_disjoint_Ioi BI)];have n:∫⁻ t in Iic (0:W),ofReal (min (Zg h c d e (Z3 P t)) (Zg h c d e (ZV Q t)))<=ofReal ((c*(2/sqrt (h:W))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)))*Z5 1 P):=by
  have v:∫⁻ t in Iic (0:W),ofReal (min (Zg h c d e (Z3 P t)) (Zg h c d e (ZV Q t)))<=∫⁻ t in Iic (0:W),ofReal (Zg h c d e (Z3 P t)):=Td G6 (Uv fun t _=>UL (JO _ _));refine Bh v ?_
  rw[UB Iio_ae_eq_Iic.symm];have g:TY Neg.neg (volume:Bv W) volume:=Ur volume;have hm:B0 (fun t:W=>(Set.Iio (0:W)).indicator (fun w=>ofReal (Zg h c d e (Z3 P w))) t):=((YL h c d e).comp (Z7 P)).ennreal_ofReal.indicator measurableSet_Iio;rw[<- Tw measurableSet_Iio,<- g.lintegral_comp hm];have o:(fun u:W=>(Set.Iio (0:W)).indicator (fun w=>ofReal (Zg h c d e (Z3 P w))) (-u))=(Ioi (0:W)).indicator (fun u=>ofReal (u^((1:W)-1)*Zg h c d e (Z3 P (-u)))):=by
   ext u;simp only[indicator,Set.mem_Iio,JU,Bn,Real.rpow_zero,BG]
   by_cases z:0<u
   . rw[BO (by linarith),BO z]
   . rw[BP (by linarith),BP z]
  rw[o,Tw G5];simpa using Yw BI P hP s j k l
 have q:∫⁻ t in Ioi (0:W),ofReal (min (Zg h c d e (Z3 P t)) (Zg h c d e (ZV Q t)))<=ofReal ((c*(2/sqrt (h:W))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)))*Z5 1 Q):=by
  have v:∫⁻ t in Ioi (0:W),ofReal (min (Zg h c d e (Z3 P t)) (Zg h c d e (ZV Q t)))<=∫⁻ t in Ioi (0:W),ofReal (t^((1:W)-1)*Zg h c d e (ZV Q t)):=by
   refine Td G5 (Uv fun t _=>?_)
   simp only[Bn,Real.rpow_zero,BG];exact UL (JB _ _)
  refine Bh v ?_
  simpa using YI BI Q hQ s j k l
 refine Bh (Ba n q) ?_
 have hB1:0<=Z5 1 P:=Zp 1 P;have hB2:0<=Z5 1 Q:=Zp 1 Q;have hlog0:0<=log (h:W):=GF (by exact_mod_cast Bh (by norm_num) s);rw[<- TI (by positivity) (by positivity)];refine UL ?_;ring_nf;exact BI
lemma XB {p:W} (w:1<p) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) {h:ℕ} (hh:2<=h) {c d e:W} (g:0<=c) (i:0<=d) (j:0<=e) :∫⁻ z in {z:W×W | z.1<z.2},ofReal (p*(p-1)*(z.2-z.1)^(p-2)*min (Zg h c d e (Z3 P z.1)) (Zg h c d e (ZV Q z.2)))<=ofReal ((p*(1+(p-1)*2^p))*(c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*(Z5 p P+Z5 p Q)):=by
 have h3:0<p:=zero_lt_one.trans w;have h0:0<p-1:=BB.mpr w;have l:0<=p*(p-1):=B1 h3.le h0.le;have h1:=XS w ((YL h c d e).comp (Z7 P)) ((YL h c d e).comp (Yd Q)) (fun s=>Xk g i j (Zf P s)) (fun t=>Xk g i j (Ye Q t))
 have n:(∫⁻ z in {z:W×W | z.1<z.2},ofReal (p*(p-1)*(z.2-z.1)^(p-2)*min (Zg h c d e (Z3 P z.1)) (Zg h c d e (ZV Q z.2))))=ofReal (p*(p-1))*∫⁻ z in {z:W×W | z.1<z.2},ofReal ((z.2-z.1)^(p-2)*min (Zg h c d e (Z3 P z.1)) (Zg h c d e (ZV Q z.2))):=by
  rw[<- To _ _ T9];refine T1 (Gn J0 J1) fun z _=>?_
  rw[Be,TH l]
 rw[n];have o:=Yw w.le P hP hh g i j;have k:=YI w.le Q hQ hh g i j;have q:(∫⁻ u in Ioi (0:W),ofReal (u^(p-1)*Zg h c d e (Z3 P (-u))))+(∫⁻ t in Ioi (0:W),ofReal (t^(p-1)*Zg h c d e (ZV Q t)))<=ofReal ((c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*(Z5 p P+Z5 p Q)):=by
  refine Bh (Ba o k) ?_
  have hB1:0<=Z5 p P:=Zp p P;have hB2:0<=Z5 p Q:=Zp p Q;have hlog0:0<=log (h:W):=GF (by exact_mod_cast Bh (by norm_num) hh);rw[<- TI (by positivity) (by positivity)];refine UL ?_;ring_nf;exact BI
 calc ofReal (p*(p-1))*∫⁻ z in {z:W×W | z.1<z.2},
       ofReal ((z.2-z.1)^(p-2)*min (Zg h c d e (Z3 P z.1)) (Zg h c d e (ZV Q z.2)))
     <= ofReal (p*(p-1))*(ofReal (1/(p-1)+2^p)*ofReal ((c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*(Z5 p P+Z5 p Q))):=UF (Bh h1 (UF q BQ)) BQ
   _=ofReal ((p*(1+(p-1)*2^p))*(c*(2/(p*sqrt (h:W)))+d*(2*sqrt (log (h:W)))+e*(4*sqrt (h:W)/p))*(Z5 p P+Z5 p Q)):=by rw[<- Be,<- TH l,<- TH (by positivity)];congr 1;have v:p*(p-1)*(1/(p-1)+2^p)=p*(1+(p-1)*2^p):=(by field_simp[h0.ne']);rw[v];ring
def Zk {h:ℕ} (c d:U3 h):Prop:=(∃ i,c i=true)/\(∃ j,d j=false)
def YX (N:ℕ) (c d:U3 (Z8 N)):Prop:=Zv N (Z2 c) (Z2 d)/2<Z2 c-Z2 d
def Wt (N:ℕ) (c d:U3 (Z8 N)):Prop:=Z2 c-Z2 d < -(Zv N (Z2 c) (Z2 d)/2)
def Zy (N:ℕ) (c d:U3 (Z8 N)):Prop:=|Z2 c-Z2 d| <= Zv N (Z2 c) (Z2 d)/2
lemma ZN {h:ℕ} (p q c:W) :∑ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*c=c:=by
 have d:∀ a:U3 h,∑ b:U3 h,Z0 p a*Z0 q b*c=Z0 p a*c:=fun a=>by
  rw[<- J5,<- J4,Zi,BF]
 simp_rw[d,<- J5,Zi,BG]
lemma YM {h:ℕ} (l:0<h) (p:W) :∑ a:U3 h,Z0 p a*Z2 a=p:=by
 have c:(0:W)<(h:W):=by exact_mod_cast l
 have d:∀ i:Fin h,∑ a:U3 h,Z0 p a*(if a i then (1:W) else 0)=p:=by
  intro i;have g:∀ a:U3 h,(if a i then (1:W) else 0)=∏ j:Fin h,(if j=i then (if a j then (1:W) else 0) else 1):=by
   intro a;rw[<- mul_prod_erase univ _ (GP i),BO rfl];have:∏ j∈univ.erase i,(if j=i then (if a j then (1:W) else 0) else (1:W))=1:=prod_eq_one fun j k=>by rw[BP (T4 k)]
   rw[this,BF]
  simp_rw[g]
  rw[Y7 p (fun j b=>if j=i then (if b then (1:W) else 0) else 1),
   <- mul_prod_erase univ _ (GP i)]
  have n:∑ b:Bool,Zb p b*(if i=i then (if b then (1:W) else 0) else 1)=p:=by simp[Zb]
  have e:∏ j∈univ.erase i,∑ b:Bool,Zb p b*(if j=i then (if b then (1:W) else 0) else 1)=1:=prod_eq_one fun j k=>by
   simp only[BP (T4 k),BF];exact Va p
  rw[n,e,BF]
 calc ∑ a:U3 h,Z0 p a*Z2 a
     = (h:W)⁻¹*∑ i:Fin h,∑ a:U3 h,Z0 p a*(if a i then (1:W) else 0):=by
       rw[GO,J4];refine Gp rfl fun a _=>?_
       unfold Z2;rw[<- J4];ring
   _=(h:W)⁻¹*((h:W)*p):=by simp_rw[d];simp[Gq,Gs,Gu,JH]
   _=p:=by field_simp[c.ne']
lemma X8 (h:ℕ) (i:0<h) {x:W} (e:0<=x) (g:x<=1) :x*(1-x)^h<=min x (1/(h:W)):=by
 have c:(0:W)<(h:W):=by exact_mod_cast i
 refine BM ?_ ?_
 . exact UZ e (JY (by linarith) (by linarith))
 . have d:1+(h:W)*x<=(1+x)^h:=by
    clear i c g
    induction h with
    | zero => simp
    | succ k ih =>
      push_cast
      rw[pow_succ];have hkx:0<=(k:W)*x:=B1 (Nat.cast_nonneg k) e;nlinarith[B4 (by linarith:0<=1+x) k]
   have hprod:(1+(h:W)*x)*(1-x)^h<=1:=by
    calc (1+(h:W)*x)*(1-x)^h
        <= (1+x)^h*(1-x)^h:=Uz d (B4 (by linarith) h)
      _=((1+x)*(1-x))^h:=(BC _ _ h).symm
      _<=1^h:=Gw (by nlinarith) (by nlinarith) h
      _=1:=one_pow h
   rw[le_div_iff₀ c];have hnn:0<=(1-x)^h:=B4 (by linarith) h;nlinarith
lemma WA {N:ℕ} (hU:Zt N) {d c:W} (e:0<=d) (s:d<=1) (k:0<=c) (t:c<=1) :
 let h:=Z8 N
 ∑ a1:U3 h,∑ b1:U3 h,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2* |Ze N a1 b1 a2 b2-max (d-c) 0|) else 0)<=4*min (min d (1/(h:W))) (min (1-c) (1/(h:W))):=by
 intro h;have z:0<h:=J9 (by norm_num) hU.hh2;have v:∀ a1 b1:U3 h,¬ Zk a1 b1->∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2* |Ze N a1 b1 a2 b2-max (d-c) 0| <= 2*min d (1-c):=by
  intro a1 b1 g;have hk:∀ a2 b2,Ze N a1 b1 a2 b2=max (Z2 a2-Z2 b2) 0:=fun a2 b2=>by
   unfold Ze;exact BP g
  have h0:∀ a2 b2:U3 h,|max (Z2 a2-Z2 b2) 0-max (d-c) 0| <=min (Z2 a2) (1-Z2 b2)+min d (1-c):=by
   intro a2 b2;have w:0<=max (Z2 a2-Z2 b2) 0:=JC _ _;have x:0<=max (d-c) 0:=JC _ _;have h3:max (Z2 a2-Z2 b2) 0<=min (Z2 a2) (1-Z2 b2):=BN (BM (by linarith[Zh b2]) (by linarith[Zm a2])) (BM (Zh a2) (by linarith[Zm b2]));have h4:max (d-c) 0<=min d (1-c):=BN (BM (by linarith) (by linarith)) (BM e (by linarith))
   rw[BH];constructor <;> linarith
  have hsum_min:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2*min (Z2 a2) (1-Z2 b2)<=min d (1-c):=by
   refine BM ?_ ?_
   . calc ∑ a2,∑ b2,Z0 d a2*Z0 c b2*min (Z2 a2) (1-Z2 b2)
         <= ∑ a2,∑ b2,Z0 d a2*Z0 c b2*Z2 a2:=G8 fun a2 _=>G8 fun b2 _=>UF (JO _ _) (B1 (Z6 e s a2) (Z6 k t b2))
       _=(∑ a2,Z0 d a2*Z2 a2)*(∑ b2,Z0 c b2):=by
           rw[J5];refine Gp rfl fun a2 _=>?_
           rw[J4];refine Gp rfl fun b2 _=>by ring
       _=d:=by rw[YM z d,Zi,BF]
   . calc ∑ a2,∑ b2,Z0 d a2*Z0 c b2*min (Z2 a2) (1-Z2 b2)
         <= ∑ a2,∑ b2,Z0 d a2*Z0 c b2*(1-Z2 b2):=G8 fun a2 _=>G8 fun b2 _=>UF (JB _ _) (B1 (Z6 e s a2) (Z6 k t b2))
       _=(∑ a2,Z0 d a2)*(∑ b2,Z0 c b2*(1-Z2 b2)):=by
           rw[J5];refine Gp rfl fun a2 _=>?_
           rw[J4];refine Gp rfl fun b2 _=>by ring
       _=1-c:=by rw[Zi,BG];simp_rw[mul_sub,BF,UY,Zi,YM z c]
  have hsum_const:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2*min d (1-c)=min d (1-c):=ZN d c (min d (1-c))
  calc ∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2 * |Ze N a1 b1 a2 b2-max (d-c) 0|
      <= ∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2*(min (Z2 a2) (1-Z2 b2)+min d (1-c)):=G8 fun a2 _=>G8 fun b2 _=>by
          rw[hk a2 b2];exact UF (h0 a2 b2) (B1 (Z6 e s a2) (Z6 k t b2))
    _=(∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2*min (Z2 a2) (1-Z2 b2))+(∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 c b2*min d (1-c)):=by simp_rw[mul_add,UX]
    _<=2*min d (1-c):=by linarith
 have y:∑ a1:U3 h,∑ b1:U3 h,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1 else 0)<=(1-d)^h+c^h:=by
  calc ∑ a1,∑ b1,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1 else 0)
      <= ∑ a1,∑ b1,((if ¬ ∃ i,a1 i=true then Z0 d a1*Z0 c b1 else 0)+(if ¬ ∃ j,b1 j=false then Z0 d a1*Z0 c b1 else 0)):=by
        refine G8 fun a1 _=>G8 fun b1 _=>?_
        have hw:=B1 (Z6 e s a1) (Z6 k t b1)
        by_cases w:∃ i,a1 i=true <;> by_cases x:∃ j,b1 j=false
        . simp[Zk,w,x]
        . simp[Zk,w,x]
        . simp[Zk,w,x]
        . simp only[Zk,w,x,and_self,not_false_eq_true,↓reduceIte];linarith
    _=(∑ a1:U3 h,(if ¬ ∃ i,a1 i=true then Z0 d a1 else 0))*(∑ b1:U3 h,Z0 c b1)+(∑ a1:U3 h,Z0 d a1)*(∑ b1:U3 h,(if ¬ ∃ j,b1 j=false then Z0 c b1 else 0)):=by
        simp_rw[UX];congr 1
        . rw[J5];refine Gp rfl fun a1 _=>?_
          by_cases w:∃ i,a1 i=true
          . simp[w]
          . simp[w,J4]
        . rw[J5];refine Gp rfl fun a1 _=>?_
          rw[J4];refine Gp rfl fun b1 _=>?_
          by_cases x:∃ j,b1 j=false
          . simp[x]
          . simp[x]
    _=(1-d)^h+c^h:=by rw[Xp,Xf,Zi,Zi,BF,BG]
 have hstep:∑ a1:U3 h,∑ b1:U3 h,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1*(∑ a2,∑ b2,Z0 d a2*Z0 c b2* |Ze N a1 b1 a2 b2-max (d-c) 0|) else 0)<=2*min d (1-c)*((1-d)^h+c^h):=by
  calc ∑ a1,∑ b1,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1 *
          (∑ a2,∑ b2,Z0 d a2*Z0 c b2* |Ze N a1 b1 a2 b2-max (d-c) 0|) else 0)
      <= ∑ a1,∑ b1,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1*(2*min d (1-c)) else 0):=by
        refine G8 fun a1 _=>G8 fun b1 _=>?_
        by_cases g:Zk a1 b1
        . simp[g]
        . simp only[g,not_false_eq_true,↓reduceIte];exact UF (v a1 b1 g) (B1 (Z6 e s a1) (Z6 k t b1))
    _=2*min d (1-c)*∑ a1,∑ b1,(if ¬ Zk a1 b1 then Z0 d a1*Z0 c b1 else 0):=by
        rw[J4];refine Gp rfl fun a1 _=>?_
        rw[J4];refine Gp rfl fun b1 _=>?_
        split_ifs <;> ring
    _<=2*min d (1-c)*((1-d)^h+c^h):=UF y (by positivity[BM e (by linarith:0<=1-c)])
 have ht1:min d (1-c)*(1-d)^h<=min (min d (1/(h:W))) (min (1-c) (1/(h:W))):=by have hA:=X8 h z e s;have l:0<=(1-d)^h:=B4 (by linarith) h;have n:(1-d)^h<=1:=JY (by linarith) (by linarith);have o:min d (1-c)*(1-d)^h<=min d (1/(h:W)):=Bh (Uz (JO _ _) l) hA;have q:min d (1-c)*(1-d)^h<=1-c:=Bh (UZ (BM e (by linarith)) n) (JB _ _);exact BM o (BM q (Bh o (JB _ _)))
 have ht2:min d (1-c)*c^h<=min (min d (1/(h:W))) (min (1-c) (1/(h:W))):=by have hB:(1-c)*c^h<=min (1-c) (1/(h:W)):=(by simpa[sub_sub_cancel] using X8 h z (by linarith:0<=1-c) (by linarith));have l:0<=c^h:=B4 k h;have n:c^h<=1:=JY k t;have q:min d (1-c)*c^h<=min (1-c) (1/(h:W)):=Bh (Uz (JB _ _) l) hB;have o:min d (1-c)*c^h<=d:=Bh (UZ (BM e (by linarith)) n) (JO _ _);exact BM (BM o (Bh q (JB _ _))) q
 linarith
lemma Xz {h:ℕ} (l:0<h) (d e:W) :∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*((Z2 a2-Z2 b2)-(d-e))^2=Zr d e/(h:W):=by
 have hh_pos:(0:W)<(h:W):=by exact_mod_cast l
 have g:∀ a2 b2:U3 h,Z2 a2-Z2 b2=Y2 h 1 (YS a2 b2):=by
  intro a2 b2;unfold Y2 Z2 YS;rw[Nat.choose_one_right]
  have c:(univ.powersetCard 1:Finset (Finset (Fin h)))=univ.image (fun i:Fin h=>({i}:Finset (Fin h))):=by ext S;simp only[US,TE,true_and,Finset.mem_image,GP,Finset.card_eq_one,eq_comm]
  rw[c,Finset.sum_image (fun i _ j _ hij=>Finset.singleton_injective hij)];simp only[Finset.prod_singleton,UY,mul_sub]
 simp_rw[g];have k:=XU (h:=h) (m:=1) (by omega) d e;simp only[pow_one,Finset.Icc_self,Finset.sum_singleton,Nat.choose_self,Nat.cast_one,one_pow,tsub_self,BG,Nat.choose_one_right] at k;simpa[Zr] using k
set_option maxHeartbeats 800000 in
lemma Yh {N:ℕ} (z:Zt N) {d e:W} (hb:0<=d) (hc:d<=1) (he:0<=e) (hf:e<=1) {a1 b1:U3 (Z8 N)} (h7:Zk a1 b1) (hg:Zo N d e a1 b1) (s:Zy N a1 b1) :
 let h:=Z8 N
 let M:=Zv N (Z2 a1) (Z2 b1)
 let K:=YZ N
 let l:=∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*Ze N a1 b1 a2 b2
 |l-max (d-e) 0| <= 3*M/(2*(K:W)+1) /\
 ∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*(Ze N a1 b1 a2 b2-l)^2<=(2*(6:W)^(2*K)*M)^2:=by
 intro h M K l;have hh:0<h:=J9 (by norm_num) z.hh2;have h8:(0:W)<(h:W):=by exact_mod_cast hh
 have hK1:(1:W)<=(K:W):=by exact_mod_cast z.hK_ge
 have hL0:0<=Zc N:=by linarith[z.hL_ge]
 have g:0<M:=by unfold M Zv;have h1:0<=160*sqrt (Zr (Z2 a1) (Z2 b1)*Zc N/(h:W)):=(by positivity);have h2:0<8000*Zc N/(h:W):=Bx (by linarith[z.hL_ge]) h8;linarith
 have j:Vm N (Z2 a1) (Z2 b1)=log (N:W)*M:=(z.localM_clipR (Zh a1) (Zm a1) (Zh b1) (Zm b1)).2;let R:=Vm N (Z2 a1) (Z2 b1);have hj:0<R:=by rw[show R=log (N:W)*M from j];nlinarith[z.hlog_ge]
 have hr:=YH z.hN3 hb hc he hf hg;have ho:=ZQ z.hN3 hb hc he hf hg s;have o:|d-e| <= M:=ho.1;let c:ℕ->W:=fun m=>(Zw K).coeff m;let f:(U3 h)->(U3 h)->W:=fun a2 b2=>((Z2 a2-Z2 b2)+ZK (2*K) h c M a2 b2)/2;have t:∀ a2 b2,Ze N a1 b1 a2 b2=Y4 R (f a2 b2):=fun a2 b2=>by
  have ha:¬ (M/2<Z2 a1-Z2 b1):=BK.mpr (BH.mp s).2;have v:¬ (Z2 a1-Z2 b1 < -(M/2)):=BK.mpr (BH.mp s).1;dsimp only[Ze];dsimp only[Zk] at h7;rw[BO h7,BP ha,BP v]
 let i:=∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*f a2 b2;have k:∑ m∈range (2*K+1),c m*((d-e)/M)^m=(Zw K).eval ((d-e)/M):=by rw[Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (XY K))]
 have q:i=((d-e)+M*(Zw K).eval ((d-e)/M))/2:=by
  have ht:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*(Z2 a2-Z2 b2)=d-e:=by
   simp_rw[mul_sub,UY];have h1:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*Z2 a2=d:=by
    have:∀ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*Z2 a2=Z0 d a2*Z2 a2*∑ b2:U3 h,Z0 e b2:=fun a2=>by
     rw[J4];refine Gp rfl fun b2 _=>by ring
    simp_rw[this,Zi,BF];exact YM hh d
   have h2:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*Z2 b2=e:=by
    have:∀ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*Z2 b2=Z0 d a2*∑ b2:U3 h,Z0 e b2*Z2 b2:=fun a2=>by
     rw[J4];refine Gp rfl fun b2 _=>by ring
    simp_rw[this,YM hh e,<- J5,Zi,BG]
   linarith
  have hm:=Wq (D:=2*K) (h:=h) (by have:=z.h2D_le_h;omega) c M d e;rw[k] at hm;have hk:i=((∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*(Z2 a2-Z2 b2))+(∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*ZK (2*K) h c M a2 b2))/2:=by
   simp only[i,f];rw[<- UX,Finset.sum_div];refine Gp rfl fun a2 _=>?_
   rw[<- UX,Finset.sum_div];refine Gp rfl fun b2 _=>by ring
  rw[hk,ht,hm]
 have j1:|(d-e)/M| <= 1:=by rw[abs_div,B6 g,Bc g];exact o
 have hi:=WF K ((d-e)/M) (BH.mp j1);have hμf_bias:|i-max (d-e) 0| <= 3*M/(2*(2*(K:W)+1)):=by
  have hu:max (d-e) 0=((d-e) + |d-e|)/2:=by
   rcases Bj 0 (d-e) with h0 | h0
   . rw[JQ h0,Js h0];ring
   . rw[JD h0,Jt h0];ring
  have hl:M * |(d-e)/M| = |d-e|:=(by rw[abs_div,B6 g];field_simp[g.ne']);have hp:i-max (d-e) 0=(M/2)*((Zw K).eval ((d-e)/M) - |(d-e)/M|):=(by rw[q,hu,<- hl];ring);rw[hp,Bz,B6 (by positivity:0<M/2)]
  calc (M/2)*abs ((Zw K).eval ((d-e)/M) - |(d-e)/M|)
      <= (M/2)*(3/(2*(K:W)+1)):=UF hi (by positivity)
    _=3*M/(2*(2*(K:W)+1)):=by rw[div_mul_div_comm,Bl M 3]
 have h9:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*(f a2 b2-i)^2<=(2*(6:W)^(2*K)*M)^2:=by
  have hn:=XQ (D:=2*K) (h:=h) z.h2D_le_h c hb hc he hf
   g o (by simpa[Zr] using hr.2.2)
  rw[k] at hn;have j2:∑ m∈range (2*K+1),|c m| <= 2*(3:W)^(2*K):=WK K;have hv_p2:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M))^2<=(2*(6:W)^(2*K)*M)^2:=by
   refine Bh hn (Gw (by positivity) ?_ 2)
   have h6:(2:W)^(2*K)*(3:W)^(2*K)=(6:W)^(2*K):=by rw[<- BC];norm_num
   calc M*(2:W)^(2*K)*∑ m∈range (2*K+1),|c m|
       <= M*(2:W)^(2*K)*(2*(3:W)^(2*K)):=UF j2 (by positivity)
     _=2*((2:W)^(2*K)*(3:W)^(2*K))*M:=by ring
     _=2*(6:W)^(2*K)*M:=by rw[h6]
  have hv_d:∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2*((Z2 a2-Z2 b2)-(d-e))^2<=M^2:=by rw[Xz hh d e,JW h8];have h4D:(4:W)*((2*K:ℕ):W)*Zr d e<=(h:W)*M^2:=hr.2.2;have hhv0:0<=Zr d e:=(by unfold Zr;nlinarith);have hD2:(1:W)<=4*((2*K:ℕ):W):=(by push_cast;linarith);nlinarith
  have x:∀ a2 b2:U3 h,(f a2 b2-i)^2<=(1/2:W)*(((Z2 a2-Z2 b2)-(d-e))^2+(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M))^2):=by intro a2 b2;have hd:f a2 b2-i=(((Z2 a2-Z2 b2)-(d-e))+(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M)))/2:=(by simp only[f,q];ring);rw[hd];nlinarith[Bd (((Z2 a2-Z2 b2)-(d-e))-(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M)))]
  have h6ge:(1:W)<=(6:W)^(2*K):=one_le_pow₀ (by norm_num)
  calc ∑ a2,∑ b2,Z0 d a2*Z0 e b2*(f a2 b2-i)^2
      <= (1/2:W)*((∑ a2,∑ b2,Z0 d a2*Z0 e b2*((Z2 a2-Z2 b2)-(d-e))^2)+(∑ a2,∑ b2,Z0 d a2*Z0 e b2*(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M))^2)):=by
        rw[<- UX,J4];refine G8 fun a2 _=>?_
        rw[<- UX,J4];refine G8 fun b2 _=>?_
        have hw:=B1 (Z6 hb hc a2) (Z6 he hf b2);have hs:=x a2 b2;have hv:(1/2:W)*(Z0 d a2*Z0 e b2*((Z2 a2-Z2 b2)-(d-e))^2+Z0 d a2*Z0 e b2*(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M))^2)=Z0 d a2*Z0 e b2*((1/2:W)*(((Z2 a2-Z2 b2)-(d-e))^2+(ZK (2*K) h c M a2 b2-M*(Zw K).eval ((d-e)/M))^2)):=(by ring);rw[hv];exact UF hs hw
    _<=(1/2:W)*(M^2+(2*(6:W)^(2*K)*M)^2):=by linarith
    _<=(2*(6:W)^(2*K)*M)^2:=by
        have:M^2<=(2*(6:W)^(2*K)*M)^2:=by refine Gw g.le ?_ 2;nlinarith
        linarith
 let w:(U3 h)×(U3 h)->W:=fun y=>Z0 d y.1*Z0 e y.2;have hx:∀ y,0<=w y:=fun y=>B1 (Z6 hb hc y.1) (Z6 he hf y.2);have j3:∑ y:(U3 h)×(U3 h),w y=1:=(by rw[T8];simp_rw[w,<- J4,Zi,BF,Zi])
 have hμf_le_R2:|i| <= R/2:=by
  have hmax_le:|max (d-e) 0| <= M:=by rw[Js (JC _ _)];exact BN (Bh (JL _) o) g.le
  have h7:|i| <= |i-max (d-e) 0| + |max (d-e) 0|:=(by simpa[Jg] using B7 (i-max (d-e) 0) (max (d-e) 0));have h3:3*M/(2*(2*(K:W)+1))<=M:=(by rw[JW (by linarith)];nlinarith);have hR2:2*M<=R/2:=(by rw[show R=log (N:W)*M from j];nlinarith[z.hlog_ge]);linarith
 have hclip_bias:|l-i| <= M/(2*(K:W)+1):=by
  have hy:=V5 w hx hj (fun y=>f y.1 y.2) (by rwa [T8]);simp only[T8,w] at hy;have n:l=∑ a2,∑ b2,Z0 d a2*Z0 e b2*Y4 R (f a2 b2):=(by simp only[l,t]);rw[n]
  calc |∑ a2,∑ b2,Z0 d a2*Z0 e b2*Y4 R (f a2 b2)-i|
      <= (2/R)*∑ a2,∑ b2,Z0 d a2*Z0 e b2*(f a2 b2-i)^2:=hy
    _<=(2/R)*(2*(6:W)^(2*K)*M)^2:=UF h9 (by positivity)
    _=(8*(6:W)^(4*K)/log (N:W))*M:=by rw[show R=log (N:W)*M from j];have j4:((6:W)^(2*K))^2=(6:W)^(4*K):=(by rw[<- BE];congr 1;ring);rw[BC,BC,j4];field_simp[g.ne',(show log (N:W)≠0 by linarith[z.hlog_ge])];ring
    _<=(144*(6:W)^(4*K)/log (N:W))*M:=by
        refine Uz (UA ?_ (by linarith[z.hlog_ge])) g.le
        nlinarith[B4 (show (0:W)<=6 by norm_num) (4*K)]
    _<=(1/(2*(K:W)+1))*M:=Uz z.hclip_le g.le
    _=M/(2*(K:W)+1):=by ring
 refine⟨?_,?_⟩
 . have h7:|l-max (d-e) 0| <= |l-i| + |i-max (d-e) 0|:=by
    simpa[sub_add_sub_cancel] using B7 (l-i) (i-max (d-e) 0)
   have hz:0<2*(K:W)+1:=(by linarith);have h32:3*M/(2*(2*(K:W)+1))=(3/2)*(M/(2*(K:W)+1)):=(by rw[div_mul_div_comm]);have h3m:3*M/(2*(K:W)+1)=3*(M/(2*(K:W)+1)):=Ju _ _ _;linarith[B3 g.le hz.le]
 . have hq:=Wv w hx j3 R (fun y=>f y.1 y.2);simp only[T8,w] at hq;have n:l=∑ a2,∑ b2,Z0 d a2*Z0 e b2*Y4 R (f a2 b2):=(by simp only[l,t]);simp_rw[t,<- n] at hq ⊢;exact Bh hq h9
lemma W5 {N:ℕ} (x:Zt N) {c d:W} (k:0<=c) (l:c<=1) (n:0<=d) (o:d<=1) :
 let h:=Z8 N
 let L:=Zc N
 let K:=YZ N
 let y:=138000*L/(2*(K:W)+1)
 let z:=3000*sqrt (L/(h:W))/(2*(K:W)+1)
 ∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1* |(∑ a2:U3 h,∑ b2:U3 h,Z0 c a2*Z0 d b2*Ze N a1 b1 a2 b2)-max (c-d) 0| else 0)<=min (Zg h y z 0 c) (Zg h y z 0 (1-d)):=by
 intro h L K y z;have g:(0:W)<(h:W):=Zs x.hN3;have h3:1<=L:=by linarith[x.hL_ge]
 have q:0<2*(K:W)+1:=by positivity
 have s:∀ u:W,0<=u->min 1 ((h:W)*u)*(3*(1000*sqrt (u*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1))<=Zg h y z 0 u:=by
  intro u hu;unfold Zg;simp only[Br,Bp,y,z]
  by_cases e:1/(h:W)<=u
  . rw[BO e,JR (by rw[JW g] at e;linarith),JE e,BG];have h4:sqrt (u*L/(h:W))=sqrt (L/(h:W))*sqrt u:=(by rw[Ju,Jo hu,Bl]);rw[h4];have h0:3*(1000*(sqrt (L/(h:W))*sqrt u)+45000*L/(h:W))/(2*(K:W)+1)=(135000*L/(2*(K:W)+1))*(1/(h:W))+(3000*sqrt (L/(h:W))/(2*(K:W)+1))*sqrt u:=(by ring);rw[h0]
    have hle:135000*L/(2*(K:W)+1)*(1/(h:W))<=138000*L/(2*(K:W)+1)*(1/(h:W)):=by refine Uz (UA (by linarith) q.le) (by positivity)
    linarith
  . push Not at e;rw[BP (BJ.mpr e),Bs,Bp,JR e.le,JE (by rw[lt_div_iff₀ g] at e;linarith)]
    have hsq_le:sqrt (u*L/(h:W))<=L/(h:W):=by
     calc sqrt (u*L/(h:W))
         <= sqrt ((L/(h:W))^2):=by
           refine G1 ?_
           rw[Ju,sq];exact Uz (Bh e.le (UA h3 g.le)) (by positivity)
       _=L/(h:W):=Jx (by positivity)
    have hM:3*(1000*sqrt (u*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)<=138000*(L/(h:W))/(2*(K:W)+1):=by
     refine UA ?_ q.le
     have:45000*L/(h:W)=45000*(L/(h:W)):=Ju _ _ _;linarith
    calc (h:W)*u*(3*(1000*sqrt (u*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1))
        <= (h:W)*u*(138000*(L/(h:W))/(2*(K:W)+1)):=UF hM (by positivity)
      _=138000*L/(2*(K:W)+1)*u:=by field_simp[g.ne']
 have t:∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1 else 0)<=min 1 ((h:W)*c):=by
  calc ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then
          Z0 c a1*Z0 d b1 else 0)
      <= ∑ a1,∑ b1,(if ∃ i,a1 i=true then Z0 c a1*Z0 d b1 else 0):=G8 fun a1 _=>G8 fun b1 _=>by
          have hw:=B1 (Z6 k l a1) (Z6 n o b1);split_ifs with h1 h2
          . exact BI
          . exact absurd h1.1.1 h2
          . exact hw
          . exact BI
    _=(∑ a1:U3 h,(if ∃ i,a1 i=true then Z0 c a1 else 0))*(∑ b1:U3 h,Z0 d b1):=by
        rw[J5];refine Gp rfl fun a1 _=>?_
        by_cases h1:∃ i,a1 i=true
        . rw[BO h1,J4];refine Gp rfl fun b1 _=>by rw[BO h1]
        . rw[BP h1,Br];exact sum_eq_zero fun b1 _=>BP h1
    _<=min 1 ((h:W)*c):=by rw[Zi,BF];exact Yt k l
 have v:∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1 else 0)<=min 1 ((h:W)*(1-d)):=by
  calc ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then
          Z0 c a1*Z0 d b1 else 0)
      <= ∑ a1,∑ b1,(if ∃ j,b1 j=false then Z0 c a1*Z0 d b1 else 0):=G8 fun a1 _=>G8 fun b1 _=>by
          have hw:=B1 (Z6 k l a1) (Z6 n o b1);split_ifs with h1 h2
          . exact BI
          . exact absurd h1.1.2 h2
          . exact hw
          . exact BI
    _=(∑ a1,Z0 c a1)*(∑ b1,(if ∃ j,b1 j=false then Z0 d b1 else 0)):=by
        rw[J5];refine Gp rfl fun a1 _=>?_
        rw[J4];refine Gp rfl fun b1 _=>?_
        by_cases h2:∃ j,b1 j=false <;> simp[h2]
    _<=min 1 ((h:W)*(1-d)):=by rw[Zi,BG];exact YK n o
 refine BM ?_ ?_
 . refine Bh ?_ (s c k)
   calc ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then
           Z0 c a1*Z0 d b1* |(∑ a2,∑ b2,Z0 c a2*Z0 d b2*Ze N a1 b1 a2 b2)-max (c-d) 0| else 0)
       <= ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1*(3*(1000*sqrt (c*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)) else 0):=by
         refine G8 fun a1 _=>G8 fun b1 _=>?_
         split_ifs with hc
         . refine UF ?_
             (B1 (Z6 k l a1) (Z6 n o b1))
           have w:=(Yh x k l n o hc.1 hc.2.1 hc.2.2).1;have hMp:=(ZQ x.hN3 k l n o hc.2.1 hc.2.2).2.2.1;exact Bh w (UA (by linarith) q.le)
         . exact BI
     _=(∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1 else 0))*(3*(1000*sqrt (c*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)):=by
         rw[J5];refine Gp rfl fun a1 _=>?_
         rw[J5];refine Gp rfl fun b1 _=>by split_ifs <;> ring
     _<=min 1 ((h:W)*c)*(3*(1000*sqrt (c*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)):=Uz t (by positivity)
 . refine Bh ?_ (s (1-d) (by linarith))
   calc ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then
           Z0 c a1*Z0 d b1* |(∑ a2,∑ b2,Z0 c a2*Z0 d b2*Ze N a1 b1 a2 b2)-max (c-d) 0| else 0)
       <= ∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1*(3*(1000*sqrt ((1-d)*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)) else 0):=by
         refine G8 fun a1 _=>G8 fun b1 _=>?_
         split_ifs with hc
         . refine UF ?_
             (B1 (Z6 k l a1) (Z6 n o b1))
           have w:=(Yh x k l n o hc.1 hc.2.1 hc.2.2).1;have hMq:=(ZQ x.hN3 k l n o hc.2.1 hc.2.2).2.1;exact Bh w (UA (by linarith) q.le)
         . exact BI
     _=(∑ a1,∑ b1,(if Zk a1 b1/\Zo N c d a1 b1/\Zy N a1 b1 then Z0 c a1*Z0 d b1 else 0))*(3*(1000*sqrt ((1-d)*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)):=by
         rw[J5];refine Gp rfl fun a1 _=>?_
         rw[J5];refine Gp rfl fun b1 _=>by split_ifs <;> ring
     _<=min 1 ((h:W)*(1-d))*(3*(1000*sqrt ((1-d)*L/(h:W))+45000*L/(h:W))/(2*(K:W)+1)):=Uz v (by positivity)
lemma Yu {N:ℕ} (j:Zt N) {p:W} (k:0<=p) (l:p<=1) :∑ a:U3 (Z8 N),(if ¬ ZC N p a then Z0 p a else 0)<=2*(log (N:W))^(-12:W):=by
 have q:0<Z8 N:=J9 (by norm_num) j.hh2;have hh_pos:(0:W)<(Z8 N:W):=by exact_mod_cast q
 have hLpos:0<Zc N:=by linarith[j.hL_ge]
 have c:0<log (N:W):=by linarith[j.hlog_ge]
 have n:sqrt (8*p*(1-p)*(12*Zc N)/(Z8 N:W))+4*(12*Zc N)/(Z8 N:W)<=YU N p:=by
  unfold YU;have h1:sqrt (8*p*(1-p)*(12*Zc N)/(Z8 N:W))<=10*sqrt (p*(1-p)*Zc N/(Z8 N:W)):=(by have g:8*p*(1-p)*(12*Zc N)/(Z8 N:W)=96*(p*(1-p)*Zc N/(Z8 N:W)):=(by ring);rw[g,Jo (by norm_num)];have o:sqrt 96<=10:=(by rw[Real.sqrt_le_left (by norm_num)];norm_num);exact Uz o (Gk _))
  have h2:4*(12*Zc N)/(Z8 N:W)=48*Zc N/(Z8 N:W):=(by ring);linarith
 have e:=Xt q k l (by linarith:0<12*Zc N) n;have i:exp (-(12*Zc N))=(log (N:W))^(-12:W):=(by unfold Zc;rw[Tk c];congr 1;ring)
 have d:∑ a:U3 (Z8 N),(if ¬ ZC N p a then Z0 p a else 0)=∑ a:U3 (Z8 N),(if YU N p <= |Z2 a-p| then Z0 p a else 0):=Gp rfl fun a _=>by simp only[ZC,BK]
 rw[d,<- i];exact e
lemma X9 {A B:W} (d:0<=A) (e:0<=B) :min A B<=A^((2:W)/3)*B^((1:W)/3):=by have g:(min A B)^((2:W)/3)<=A^((2:W)/3):=TZ (BM d e) (JO A B) (by norm_num);have i:(min A B)^((1:W)/3)<=B^((1:W)/3):=TZ (BM d e) (JB A B) (by norm_num);have c:=Bb g i (Gj (BM d e) _) (Gj d _);rw[<- Real.rpow_add' (BM d e) (by norm_num),show (2:W)/3+1/3=1 by norm_num,Jl] at c;exact c
lemma X2 {N:ℕ} (w:Zt N) {c d:W} (j:0<=c) (k:c<=1) (n:0<=d) (o:d<=1) :
 let h:=Z8 N
 let L:=Zc N
 460*log (N:W)*sqrt (L/(h:W))*(∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0))<=Zg h 8000 (920*(log (N:W))^(-5:W)*sqrt (L/(h:W))) 0 c:=by
 intro h L;have hh:0<h:=J9 (by norm_num) w.hh2;have e:(0:W)<(h:W):=by exact_mod_cast hh
 have g:0<log (N:W):=by linarith[w.hlog_ge]
 have z:0<L:=by linarith[w.hL_ge]
 have v:L<=log (N:W):=Bh w.hL_le_logh (GI e (by exact_mod_cast Nat.div_le_self N 2));have hbad1_p:=Yu w j k;have h0:=Yu w n o
 by_cases q:1/(h:W)<=c
 . unfold Zg;simp only[Br,Bp,BO q]
   have x:∑ a1:U3 h,∑ b1:U3 h,(if ¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1 else 0)<=4*(log (N:W))^(-12:W):=by
    calc ∑ a1,∑ b1,(if ¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1 else 0)
        <= ∑ a1,∑ b1,((if ¬ ZC N c a1 then Z0 c a1*Z0 d b1 else 0)+(if ¬ ZC N d b1 then Z0 c a1*Z0 d b1 else 0)):=by
          refine G8 fun a1 _=>G8 fun b1 _=>?_
          have hw:=B1 (Z6 j k a1) (Z6 n o b1)
          by_cases t:ZC N c a1 <;> by_cases h2:ZC N d b1 <;> simp[Zo,t,h2]
          linarith
      _=(∑ a1:U3 h,(if ¬ ZC N c a1 then Z0 c a1 else 0))*(∑ b1:U3 h,Z0 d b1)+(∑ a1:U3 h,Z0 c a1)*(∑ b1:U3 h,(if ¬ ZC N d b1 then Z0 d b1 else 0)):=by
          simp_rw[UX];congr 1
          . rw[J5];refine Gp rfl fun a1 _=>?_
            by_cases t:ZC N c a1
            . rw[BP (not_not.mpr t),Br];exact sum_eq_zero fun b1 _=>BP (not_not.mpr t)
            . rw[BO t,J4];refine Gp rfl fun b1 _=>by rw[BO t]
          . rw[J5];refine Gp rfl fun a1 _=>?_
            rw[J4];refine Gp rfl fun b1 _=>by by_cases h2:ZC N d b1 <;> simp[h2]
      _<=4*(log (N:W))^(-12:W):=by rw[Zi,Zi,BF,BG];linarith
   have t:∑ a1,∑ b1,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0)<=∑ a1,∑ b1,Z0 c a1*Z0 d b1*((if ¬ Zo N c d a1 b1 then (1:W) else 0)*sqrt (Z2 a1)):=by
    refine G8 fun a1 _=>G8 fun b1 _=>?_
    have hw:=B1 (Z6 j k a1) (Z6 n o b1)
    by_cases t:Zk a1 b1/\¬ Zo N c d a1 b1
    . rw[BO t,BO t.2,BG]
    . rw[BP t];by_cases h2:Zo N c d a1 b1 <;> simp[h2];positivity[hw]
   have y:=sum_mul_sq_le_sq_mul_sq (univ:Finset ((U3 h)×(U3 h))) (fun l=>sqrt (Z0 c l.1*Z0 d l.2)*(if ¬ Zo N c d l.1 l.2 then (1:W) else 0)) (fun l=>sqrt (Z0 c l.1*Z0 d l.2)*sqrt (Z2 l.1));have hp:∑ l:(U3 h)×(U3 h),(sqrt (Z0 c l.1*Z0 d l.2)*(if ¬ Zo N c d l.1 l.2 then (1:W) else 0))*(sqrt (Z0 c l.1*Z0 d l.2)*sqrt (Z2 l.1))=∑ a1,∑ b1,Z0 c a1*Z0 d b1*((if ¬ Zo N c d a1 b1 then (1:W) else 0)*sqrt (Z2 a1)):=by
    rw[T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
    have hw:=TC (B1 (Z6 j k a) (Z6 n o b))
    calc _=(sqrt (Z0 c a*Z0 d b) *
            sqrt (Z0 c a*Z0 d b)) *
            ((if ¬ Zo N c d a b then (1:W) else 0)*sqrt (Z2 a)):=by ring
      _=Z0 c a*Z0 d b*((if ¬ Zo N c d a b then (1:W) else 0)*sqrt (Z2 a)):=by rw[hw]
   have hz:∑ l:(U3 h)×(U3 h),(sqrt (Z0 c l.1*Z0 d l.2)*(if ¬ Zo N c d l.1 l.2 then (1:W) else 0))^2=∑ a1,∑ b1,(if ¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1 else 0):=by
    rw[T8];refine Gp rfl fun a _=>Gp rfl fun b _=>?_
    rw[BC,Jw (B1 (Z6 j k a) (Z6 n o b))]
    split_ifs <;> simp
   have j0:∑ l:(U3 h)×(U3 h),(sqrt (Z0 c l.1*Z0 d l.2)*sqrt (Z2 l.1))^2=c:=by
    rw[T8];have h5:∀ (a1 b1:U3 h),(sqrt (Z0 c a1*Z0 d b1)*sqrt (Z2 a1))^2=Z0 c a1*Z2 a1*Z0 d b1:=fun a1 b1=>by
     rw[BC,Jw (B1 (Z6 j k a1) (Z6 n o b1)),Jw (Zh a1)];ring
    simp_rw[h5,<- J4,Zi,BF];exact YM hh c
   rw[hp,hz,j0] at y;have h9:∑ a1,∑ b1,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0)<=2*(log (N:W))^(-6:W)*sqrt c:=by
    have hq:0<=∑ a1,∑ b1,Z0 c a1*Z0 d b1*((if ¬ Zo N c d a1 b1 then (1:W) else 0)*sqrt (Z2 a1)):=G9 fun a _=>G9 fun b _=>B1 (B1 (Z6 j k a) (Z6 n o b)) (by split_ifs <;> positivity)
    have hl:0<=∑ a1,∑ b1,(if ¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1 else 0):=G9 fun a _=>G9 fun b _=>by
     by_cases hc:Zo N c d a b <;> simp[hc,B1 (Z6 j k a) (Z6 n o b)]
    have hm:=(Real.le_sqrt hq (B1 hl j)).mpr y;rw[Jo hl] at hm
    have hr:sqrt (4*(log (N:W))^(-12:W))=2*(log (N:W))^(-6:W):=by rw[Jo (by norm_num),show sqrt 4=2 by rw[Real.sqrt_eq_iff_mul_self_eq] <;> norm_num,G2,<- Jj g.le];norm_num
    refine Bh t (Bh hm ?_)
    rw[<- hr];exact Uz (G1 x) (Gk c)
   have h6:log (N:W)*(log (N:W))^(-6:W)=(log (N:W))^(-5:W):=by
    rw[show log (N:W)*(log (N:W))^(-6:W)=(log (N:W))^(1:W)*(log (N:W))^(-6:W) by rw[Jl],
     <- Jk g];norm_num
   have hterm0:0<=8000*min c (1/(h:W)):=B1 (by norm_num) (BM j (by positivity))
   calc 460*log (N:W)*sqrt (L/(h:W))*_
       <= 460*log (N:W)*sqrt (L/(h:W))*(2*(log (N:W))^(-6:W)*sqrt c):=UF h9 (by positivity)
     _=920*(log (N:W)*(log (N:W))^(-6:W))*sqrt (L/(h:W))*sqrt c:=by ring
     _=920*(log (N:W))^(-5:W)*sqrt (L/(h:W))*sqrt c:=by rw[h6]
     _<=_:=by linarith
 . push Not at q;have j1:(h:W)*c<=1:=(by rw[lt_div_iff₀ e] at q;linarith);unfold Zg;simp only[Br,Bp,BP (BJ.mpr q),JR q.le]
   have hd:log (N:W)*sqrt L*exp (3-47*L)<=1:=by
    have t:exp (3-47*L)<=exp (-2*L):=GG.mpr (by linarith[w.hL_ge]);have h2:exp (-2*L)=(log (N:W))^(-2:W):=by unfold L Zc;rw[Tk g];congr 1;ring
    have h3:sqrt L<=log (N:W):=by have:sqrt L<=L:=(by nlinarith[Jw z.le,Gk L,w.hL_ge]);linarith
    calc log (N:W)*sqrt L*exp (3-47*L)
        <= log (N:W)*log (N:W)*(log (N:W))^(-2:W):=Bb (UF h3 g.le) (by rw[<- h2];exact t) (Jy _).le (by positivity)
      _=1:=by rw[<- sq,<- G0 (log (N:W)) 2,<- Jk g];norm_num
   have he:log (N:W)*(log (N:W))^(-12:W)*L<=1:=by
    calc log (N:W)*(log (N:W))^(-12:W)*L
        <= log (N:W)*(log (N:W))^(-12:W)*log (N:W):=UF v (B1 g.le (Gj g.le _))
      _=(log (N:W))^(-10:W):=by rw[Bl _ (log (N:W)),<- Be,<- sq,<- G0 (log (N:W)) 2,<- Jk g];norm_num
      _<=1:=Ud (by linarith[w.hlog_ge]) (by norm_num)
   have hf:∑ a1,∑ b1,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0)<=(∑ a1:U3 h,(if 47*L<=(h:W)*Z2 a1 then Z0 c a1*(sqrt (h:W)*Z2 a1) else 0))+(∑ a1:U3 h,(if (∃ i,a1 i=true)/\ZC N c a1 then Z0 c a1*(8*sqrt (L/(h:W))) else 0))*(∑ b1:U3 h,(if ¬ ZC N d b1 then Z0 d b1 else 0)):=by
    have hg:∑ a1,∑ b1,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0)<=∑ a1,∑ b1,((if 47*L<=(h:W)*Z2 a1 then Z0 c a1*Z0 d b1*(sqrt (h:W)*Z2 a1) else 0)+(if ((∃ i,a1 i=true)/\ZC N c a1)/\¬ ZC N d b1 then Z0 c a1*Z0 d b1*(8*sqrt (L/(h:W))) else 0)):=by
     refine G8 fun a1 _=>G8 fun b1 _=>?_
     have hw:=B1 (Z6 j k a1) (Z6 n o b1)
     by_cases hc:Zk a1 b1/\¬ Zo N c d a1 b1
     . rw[BO hc]
       by_cases ha:ZC N c a1
       . have j2:¬ ZC N d b1:=fun hb=>hc.2 ⟨ha,hb⟩
         have hu1_le:Z2 a1<=60*(L/(h:W)):=by
          have hga:|Z2 a1-c| < YU N c:=ha;unfold YU at hga;have hn:sqrt (c*(1-c)*L/(h:W))<=L/(h:W):=by
           calc _<=sqrt ((L/(h:W))^2):=G1 (by
                 rw[Ju,sq]
                 exact Uz (Bh (show c*(1-c)<=1/(h:W) by nlinarith) (UA (by linarith[w.hL_ge]) e.le)) (by positivity))
             _=L/(h:W):=Jx (by positivity)
          have hps_le:c<=L/(h:W):=Bh q.le (UA (by linarith[w.hL_ge]) e.le);have h48:48*L/(h:W)=48*(L/(h:W)):=Ju _ _ _;linarith[(abs_lt.mp hga).2]
         have s:sqrt (Z2 a1)<=8*sqrt (L/(h:W)):=by
          calc _<=sqrt (64*(L/(h:W))):=G1 (by linarith[show 0<=L/(h:W) by positivity])
            _=8*sqrt (L/(h:W)):=by rw[Jo (by norm_num)];norm_num
         have hnn_first:0<=(if 47*L<=(h:W)*Z2 a1 then Z0 c a1*Z0 d b1*(sqrt (h:W)*Z2 a1) else 0):=by split_ifs <;> positivity[hw,Zh a1]
         have ht:((∃ i,a1 i=true)/\ZC N c a1)/\¬ ZC N d b1:=⟨⟨hc.1.1,ha⟩,j2⟩;rw[BO ht];linarith[UF s hw]
       . have hj:47*L<=(h:W)*Z2 a1:=by
          have hge:YU N c <= |Z2 a1-c|:=BK.mp ha;have h7:48*L/(h:W) <= |Z2 a1-c|:=by unfold YU at hge;linarith[Gk (c*(1-c)*L/(h:W))]
          have hpos_diff:48*L/(h:W)<=Z2 a1-c:=by
           rcases Bj c (Z2 a1) with hle | hle
           . rwa [Js (B9.mpr hle)] at h7
           . exfalso;rw[Jt (sub_nonpos.mpr hle)] at h7;have:48*L/(h:W)<=1/(h:W):=(by linarith[Zh a1]);rw[Uy e] at this;linarith[w.hL_ge]
          have t:47*L/(h:W)<=Z2 a1:=by have:1/(h:W)<=L/(h:W):=UA (by linarith[w.hL_ge]) e.le;have h48':48*L/(h:W)=48*(L/(h:W)):=Ju _ _ _;have h47':47*L/(h:W)=47*(L/(h:W)):=Ju _ _ _;linarith
          rw[JW e] at t;linarith
         have s:sqrt (Z2 a1)<=sqrt (h:W)*Z2 a1:=by
          have hn:Z2 a1<=(h:W)*(Z2 a1)^2:=by nlinarith[Zh a1,w.hL_ge]
          calc _<=sqrt ((sqrt (h:W)*Z2 a1)^2):=G1 (by rw[BC,Jw e.le];exact hn)
            _=sqrt (h:W)*Z2 a1:=Jx (B1 (Gk _) (Zh a1))
         have hnn_second:0<=(if ((∃ i,a1 i=true)/\ZC N c a1)/\¬ ZC N d b1 then Z0 c a1*Z0 d b1*(8*sqrt (L/(h:W))) else 0):=by split_ifs <;> positivity[hw]
         rw[BO hj];linarith[UF s hw]
     . rw[BP hc];exact B2 (by split_ifs <;> positivity[hw,Zh a1]) (by split_ifs <;> positivity[hw])
    refine Bh hg ?_;simp_rw[UX]
    refine Ba (le_of_eq ?_) (le_of_eq ?_)
    . refine Gp rfl fun a1 _=>?_
      by_cases hj:47*L<=(h:W)*Z2 a1
      . simp only[BO hj];have:∀ b1:U3 h,Z0 c a1*Z0 d b1*(sqrt (h:W)*Z2 a1)=(Z0 c a1*(sqrt (h:W)*Z2 a1))*Z0 d b1:=fun _=>by ring
        simp_rw[this,<- J4,Zi,BF]
      . simp[hj]
    . rw[J5];refine Gp rfl fun a1 _=>?_
      by_cases ha:(∃ i,a1 i=true)/\ZC N c a1
      . rw[BO ha,J4];refine Gp rfl fun b1 _=>?_
        by_cases hb:¬ ZC N d b1
        . rw[BO ⟨ha,hb⟩,BO hb];ring
        . rw[BP (fun h'=>hb h'.2),BP hb,Bs]
      . rw[BP ha,Br];exact sum_eq_zero fun b1 _=>BP (fun h'=>ha h'.1)
   have hA:∑ a1:U3 h,(if 47*L<=(h:W)*Z2 a1 then Z0 c a1*(sqrt (h:W)*Z2 a1) else 0)<=sqrt (h:W)*(c*exp (3-47*L)):=by
    have h5:∑ a1:U3 h,(if 47*L<=(h:W)*Z2 a1 then Z0 c a1*(sqrt (h:W)*Z2 a1) else 0)=sqrt (h:W)*∑ a1:U3 h,(if 47*L<=(h:W)*Z2 a1 then Z0 c a1*Z2 a1 else 0):=by rw[J4];refine Gp rfl fun a1 _=>by split_ifs <;> ring
    rw[h5];exact UF (WX hh j k j1) (Gk _)
   have hB:(∑ a1,(if (∃ i,a1 i=true)/\ZC N c a1 then Z0 c a1*(8*sqrt (L/(h:W))) else 0))<=((h:W)*c)*(8*sqrt (L/(h:W))):=by
    have hv:∑ a1:U3 h,(if (∃ i,a1 i=true)/\ZC N c a1 then Z0 c a1*(8*sqrt (L/(h:W))) else 0)<=(∑ a1:U3 h,(if ∃ i,a1 i=true then Z0 c a1 else 0))*(8*sqrt (L/(h:W))):=by
     rw[J5];refine G8 fun a1 _=>?_
     split_ifs with t h2
     . exact BI
     . exact absurd t.1 h2
     . exact B1 (Z6 j k a1) (by positivity)
     . simp
    exact Bh hv (Uz (Bh (Yt j k) (JB _ _)) (by positivity))
   have hpartA:460*log (N:W)*sqrt (L/(h:W))*(sqrt (h:W)*(c*exp (3-47*L)))<=460*c:=by
    have y:sqrt (L/(h:W))*sqrt (h:W)=sqrt L:=by rw[Jp z.le,GE _ (Jq.mpr e).ne']
    calc _=460*c*(log (N:W)*(sqrt (L/(h:W))*sqrt (h:W))*exp (3-47*L)):=by ring
      _=460*c*(log (N:W)*sqrt L*exp (3-47*L)):=by rw[y]
      _<=460*c*1:=UF hd (by positivity)
      _=460*c:=BF _
   have hpartB:460*log (N:W)*sqrt (L/(h:W))*(((h:W)*c*(8*sqrt (L/(h:W))))*(2*(log (N:W))^(-12:W)))<=7360*c:=by
    have y:sqrt (L/(h:W))*sqrt (L/(h:W))*(h:W)=L:=by rw[TC (by positivity),GE _ e.ne']
    calc _=7360*c*(log (N:W)*(log (N:W))^(-12:W)*(sqrt (L/(h:W))*sqrt (L/(h:W))*(h:W))):=by ring
      _=7360*c*(log (N:W)*(log (N:W))^(-12:W)*L):=by rw[y]
      _<=7360*c*1:=UF he (by positivity)
      _=7360*c:=BF _
   have hk:=Bb hB h0 (G9 fun b1 _=>by by_cases hb:ZC N d b1 <;> simp[hb,Z6 n o b1]) (by positivity)
   have hx:=UF (Bh hf (Ba hA hk)) (by positivity:0<=460*log (N:W)*sqrt (L/(h:W)));rw[mul_add] at hx;linarith
lemma WJ {N:ℕ} (v:Zt N) {c d:W} (w:0<=c) (x:c<=1) (y:0<=d) (z:d<=1) :
 let h:=Z8 N
 let L:=Zc N
 460*log (N:W)*sqrt (L/(h:W))*(∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (Z2 a1) else 0))<=Zg h 8000 (920*(log (N:W))^(-5:W)*sqrt (L/(h:W))) 0 c /\
 460*log (N:W)*sqrt (L/(h:W))*(∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (1-Z2 b1) else 0))<=Zg h 8000 (920*(log (N:W))^(-5:W)*sqrt (L/(h:W))) 0 (1-d):=by
 intro h L;refine⟨X2 v w x y z,?_⟩
 have l:(0:W)<(h:W):=Zs v.hN3;let e:(U3 h) ≃ (U3 h):=
  { toFun:=fun a i=>!a i,invFun:=fun a i=>!a i,
    left_inv:=fun a=>by ext i;simp,right_inv:=fun a=>by ext i;simp }
 have n:∀ a:U3 h,Z2 (e a)=1-Z2 a:=fun a=>by
  change Z2 (fun i=>!a i)=1-Z2 a;unfold Z2;have o:∑ i:Fin h,(if !a i then (1:W) else 0)=(h:W)-∑ i:Fin h,(if a i then (1:W) else 0):=by
   have:∀ i:Fin h,(if !a i then (1:W) else 0)=1-(if a i then (1:W) else 0):=fun i=>by cases a i <;> simp
   simp_rw[this,UY,Gq,Gs,Gu,JH,BF]
  rw[o,mul_sub,GD l.ne']
 have q:∀ (u:W) (a:U3 h),Z0 (1-u) (e a)=Z0 u a:=fun u a=>by
  change Z0 (1-u) (fun i=>!a i)=Z0 u a;unfold Z0 Zb
  exact Ga rfl fun i _=>by cases hbi:a i <;> simp[hbi]
 have g:∀ (u:W) (a:U3 h),ZC N (1-u) (e a) ↔ ZC N u a:=fun u a=>by
  unfold ZC YU;rw[n a,show (1-Z2 a)-(1-u)=-(Z2 a-u) by ring,BA,show (1-u)*(1-(1-u))=u*(1-u) by ring]
 have s:∀ a b:U3 h,Zk (e b) (e a) ↔ Zk a b:=fun a b=>by
  unfold Zk;dsimp only[e];simp[Bt]
 have j:∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N c d a1 b1 then Z0 c a1*Z0 d b1*sqrt (1-Z2 b1) else 0)=∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N (1-d) (1-c) a1 b1 then Z0 (1-d) a1*Z0 (1-c) b1*sqrt (Z2 a1) else 0):=by
  symm;rw[GO,<- J7 e];refine Gp rfl fun a1 _=>?_
  rw[<- J7 e];refine Gp rfl fun b1 _=>?_
  have k:(Zk (e b1) (e a1)/\¬ Zo N (1-d) (1-c) (e b1) (e a1)) ↔ (Zk a1 b1/\¬ Zo N c d a1 b1):=(by simp only[s a1 b1,Zo,g d b1,g c a1,Bt]);rw[n b1,q d b1,q c a1,Bl (Z0 d b1) (Z0 c a1)]
  by_cases t:Zk a1 b1/\¬ Zo N c d a1 b1
  . rw[BO (k.mpr t),BO t]
  . rw[BP (fun h'=>t (k.mp h')),BP t]
 rw[j];exact X2 v (by linarith) (by linarith) (by linarith) (by linarith)
set_option maxHeartbeats 800000 in
lemma WB {N:ℕ} (hU:Zt N) {d e:W} (j6:0<=d) (jj:d<=1) (jk:0<=e) (jl:e<=1) :
 let h:=Z8 N
 let L:=Zc N
 let LH:=log (h:W)
 let c1:W:=8010
 let c2:W:=25000000*(log (N:W))^(-12:W)*sqrt (LH/(h:W))+920*(log (N:W))^(-5:W)*sqrt (L/(h:W))
 let c3:W:=4500000000000/(h:W)
 ∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N d e a1 b1 then Z0 d a1*Z0 e b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 d a2*Z0 e b2* |Ze N a1 b1 a2 b2-max (d-e) 0|) else 0)<=min (Zg h c1 c2 c3 d) (Zg h c1 c2 c3 (1-e)):=by
 intro h L LH c1 c2 c3;let g:=log (N:W);have hh:0<h:=J9 (by norm_num) hU.hh2;have c:(0:W)<(h:W):=by exact_mod_cast hh
 have l:0<g:=by linarith[hU.hlog_ge]
 have hLpos:0<L:=by linarith[hU.hL_ge]
 have k8:1<=LH:=by linarith[hU.hL_ge,hU.hL_le_logh]
 have je:LH<=g:=GI c (by exact_mod_cast Nat.div_le_self N 2);have kc:L<=g:=Bh hU.hL_le_logh je;let w:(U3 h)->(U3 h)->W:=fun a b=>Z0 d a*Z0 e b;have h4:∀ a b,0<=w a b:=fun a b=>B1 (Z6 j6 jj a) (Z6 jk jl b);let z:(U3 h)->(U3 h)->Prop:=fun a b=>Zk a b/\¬ Zo N d e a b;let hj:(U3 h)->(U3 h)->Prop:=fun a b=>|d-e| / 4 <= |Z2 a-d|\/|d-e| / 4 <= |Z2 b-e|;let k:W:=∑ a1,∑ b1,(if z a1 b1 then w a1 b1 else 0);let dB:W:=YW N d e;let hv:W:=Zr d e;let t:(U3 h)->(U3 h)->W:=fun a1 b1=>∑ a2:U3 h,∑ b2:U3 h,w a2 b2 * |Ze N a1 b1 a2 b2-max (d-e) 0|;let jo:W:=∑ a1,∑ b1,(if z a1 b1 then w a1 b1*t a1 b1 else 0);change jo<=_;have h5:∀ (P1 P2:(U3 h)->Prop) [∀ a,Decidable (P1 a)] [∀ b,Decidable (P2 b)],∑ a1,∑ b1,((if P1 a1 then w a1 b1 else 0)+(if P2 b1 then w a1 b1 else 0))=(∑ a1:U3 h,(if P1 a1 then Z0 d a1 else 0))+(∑ b1:U3 h,(if P2 b1 then Z0 e b1 else 0)):=fun P1 P2 _ _=>by
  simp_rw[UX];congr 1
  . calc (∑ a1,∑ b1,(if P1 a1 then w a1 b1 else 0))
        = (∑ a1:U3 h,(if P1 a1 then Z0 d a1 else 0))*(∑ b1:U3 h,Z0 e b1):=by rw[J5];refine Gp rfl fun a1 _=>by by_cases h1:P1 a1 <;> simp[h1,w,J4]
      _=_:=by rw[Zi,BF]
  . calc (∑ a1,∑ b1,(if P2 b1 then w a1 b1 else 0))
        = (∑ a1:U3 h,Z0 d a1)*(∑ b1:U3 h,(if P2 b1 then Z0 e b1 else 0)):=by
          rw[J5];refine Gp rfl fun a1 _=>by
            rw[J4];refine Gp rfl fun b1 _=>by by_cases h2:P2 b1 <;> simp[h2,w]
      _=_:=by rw[Zi,BG]
 have jz:∑ a2:U3 h,∑ b2:U3 h,w a2 b2 * |(Z2 a2-Z2 b2)-(d-e)| <=sqrt (hv/(h:W)):=by
  have kg:=sum_mul_sq_le_sq_mul_sq (univ:Finset ((U3 h)×(U3 h))) (fun ab=>sqrt (w ab.1 ab.2)) (fun ab=>sqrt (w ab.1 ab.2) * |(Z2 ab.1-Z2 ab.2)-(d-e)|);have kp:∑ ab:(U3 h)×(U3 h),sqrt (w ab.1 ab.2)*(sqrt (w ab.1 ab.2) * |(Z2 ab.1-Z2 ab.2)-(d-e)|)=∑ a2,∑ b2,w a2 b2 * |(Z2 a2-Z2 b2)-(d-e)|:=by
   rw[T8];refine Gp rfl fun a2 _=>Gp rfl fun b2 _=>?_
   rw[<- Be,TC (h4 a2 b2)]
  have kq:∑ ab:(U3 h)×(U3 h),(sqrt (w ab.1 ab.2))^2=1:=by
   rw[T8];simp_rw[show ∀ a2 b2,(sqrt (w a2 b2))^2=Z0 d a2*Z0 e b2 from fun a2 b2=>Jw (h4 a2 b2),
    <- J4,Zi,BF,Zi]
  have kr:∑ ab:(U3 h)×(U3 h),(sqrt (w ab.1 ab.2) * |(Z2 ab.1-Z2 ab.2)-(d-e)|)^2=hv/(h:W):=by
   rw[T8]
   simp_rw[show ∀ a2 b2,(sqrt (w a2 b2) * |(Z2 a2-Z2 b2)-(d-e)|)^2=Z0 d a2*Z0 e b2*((Z2 a2-Z2 b2)-(d-e))^2 from fun a2 b2=>by
    rw[BC,Jw (h4 a2 b2),BL]]
   exact Xz hh d e
  rw[kp,kq,kr,BG] at kg;have kh:0<=∑ a2,∑ b2,w a2 b2 * |(Z2 a2-Z2 b2)-(d-e)|:=G9 fun a2 _=>G9 fun b2 _=>B1 (h4 a2 b2) (B5 _);exact (Real.le_sqrt kh (B3 (by unfold hv Zr;nlinarith) c.le)).mpr kg
 have hm:∀ (P_ev:(U3 h)->(U3 h)->Prop),(∀ a1 b1,P_ev a1 b1->Zk a1 b1)->(∑ a1,∑ b1,(if P_ev a1 b1 then w a1 b1 else 0))<=min 1 ((h:W)*d)/\(∑ a1,∑ b1,(if P_ev a1 b1 then w a1 b1 else 0))<=min 1 ((h:W)*(1-e)):=by
  intro P_ev jx;constructor
  . calc _<=∑ a1,∑ b1,(if ∃ i,a1 i=true then w a1 b1 else 0):=
          G8 fun a1 _=>G8 fun b1 _=>by
            split_ifs with h1 h2;· exact BI
            . exact absurd (jx a1 b1 h1).1 h2
            . exact h4 a1 b1
            . exact BI
      _=(∑ a1:U3 h,(if ∃ i,a1 i=true then Z0 d a1 else 0))*(∑ b1:U3 h,Z0 e b1):=by
          rw[J5];refine Gp rfl fun a1 _=>?_
          by_cases h1:∃ i,a1 i=true <;> simp[h1,w,J4]
      _<=min 1 ((h:W)*d):=by rw[Zi,BF];exact Yt j6 jj
  . calc _<=∑ a1,∑ b1,(if ∃ j,b1 j=false then w a1 b1 else 0):=
          G8 fun a1 _=>G8 fun b1 _=>by
            split_ifs with h1 h2;· exact BI
            . exact absurd (jx a1 b1 h1).2 h2
            . exact h4 a1 b1
            . exact BI
      _=(∑ a1,Z0 d a1)*(∑ b1,(if ∃ j,b1 j=false then Z0 e b1 else 0)):=by
          rw[J5];refine Gp rfl fun a1 _=>?_
          rw[J4];refine Gp rfl fun b1 _=>by by_cases h2:∃ j,b1 j=false <;> simp[h2,w]
      _<=min 1 ((h:W)*(1-e)):=by rw[Zi,BG];exact YK jk jl
 have jf:k<=4*g^(-12:W):=by
  dsimp only[k]
  calc _<=∑ a1,∑ b1,((if ¬ ZC N d a1 then w a1 b1 else 0)+(if ¬ ZC N e b1 then w a1 b1 else 0)):=
        G8 fun a1 _=>G8 fun b1 _=>by
          have hw:=h4 a1 b1
          by_cases hc:z a1 b1
          . rw[BO hc]
            by_cases h1:ZC N d a1 <;> by_cases h2:ZC N e b1
            . exact absurd ⟨h1,h2⟩ hc.2
            . simp[h1,h2]
            . simp[h1,h2]
            . simp[h1,h2];linarith
          . rw[BP hc];exact B2 (by split_ifs <;> linarith) (by split_ifs <;> linarith)
    _=_:=h5 (fun a1=>¬ ZC N d a1) (fun b1=>¬ ZC N e b1)
    _<=4*g^(-12:W):=by linarith[Yu hU j6 jj,Yu hU jk jl]
 have hz:=hm z (fun _ _ h=>h.1);have ks:k<=min 1 ((h:W)*d):=by convert hz.1
 have kt:k<=min 1 ((h:W)*(1-e)):=by convert hz.2
 have x:k<=min (min 1 ((h:W)*d)) (4*g^(-12:W))/\k<=min (min 1 ((h:W)*(1-e))) (4*g^(-12:W)):=⟨BM ks jf,BM kt jf⟩;have jh:(4:W)^((1:W)/3)<=2:=(by have h48:(4:W)^((1:W)/3)<=(8:W)^((1:W)/3):=TZ (by norm_num) (by norm_num) (by norm_num);have h8:(8:W)^((1:W)/3)=2:=(by rw[show (8:W)=2^(3:ℕ) by norm_num,<- G0,<- Jj JN];norm_num);linarith)
 have j2:(4*g^(-12:W))^((1:W)/3)<=2*g^(-4:W):=by rw[Jn (by norm_num) (Gj l.le _),<- Jj l.le,show (-12:W)*(1/3)=-4 by norm_num];exact Uz jh (Gj l.le _)
 have j0:g^(-4:W)*LH<=1:=by
  calc _<=g^(-4:W)*g:=UF je (Gj l.le _)
    _=g^(-3:W):=by rw[show g^(-4:W)*g=g^(-4:W)*g^(1:W) by rw[Jl],<- Jk l];norm_num
    _<=1:=Ud (by linarith[hU.hlog_ge]) (by norm_num)
 have jp:g^(-3:W)*L<=1:=by
  calc _<=g^(-3:W)*g:=UF kc (Gj l.le _)
    _=g^(-2:W):=by rw[show g^(-3:W)*g=g^(-3:W)*g^(1:W) by rw[Jl],<- Jk l];norm_num
    _<=1:=Ud (by linarith[hU.hlog_ge]) (by norm_num)
 by_cases hbig:dB < |d-e|
 . let j1:W:=∑ a1,∑ b1,(if Zk a1 b1/\hj a1 b1 then w a1 b1 else 0)
   have j8:j1<=4*(h:W)^(-6:W):=by
    have ji:∀ v:W,v*(1-v)<=hv->sqrt (8*v*(1-v)*(6*LH)/(h:W))+4*(6*LH)/(h:W) <= |d-e| / 4:=by
     intro v hvv;unfold dB YW at hbig;have hv1:sqrt (8*v*(1-v)*(6*LH)/(h:W))<=7*sqrt (hv*LH/(h:W)):=by
      have ku:8*v*(1-v)*(6*LH)/(h:W)<=49*(hv*LH/(h:W)):=by
       have h1:8*v*(1-v)*(6*LH)/(h:W)=48*(v*(1-v)*(LH/(h:W))):=(by ring);have h2:49*(hv*LH/(h:W))=49*(hv*(LH/(h:W))):=(by ring);rw[h1,h2];have ki:0<=hv:=by unfold hv Zr;nlinarith
       nlinarith[B3 (by linarith:0<=LH) c.le]
      calc _<=sqrt (49*(hv*LH/(h:W))):=G1 ku
        _=7*sqrt (hv*LH/(h:W)):=by rw[Jo (by norm_num)];norm_num
     have h24:4*(6*LH)/(h:W)=24*(LH/(h:W)):=(by ring);linarith[Gk (hv*LH/(h:W)),B3 (by linarith:0<=LH) c.le]
    have kv:=Xt hh j6 jj (by linarith:0<6*LH) (ji d (by unfold hv Zr;nlinarith));have kw:=Xt hh jk jl (by linarith:0<6*LH) (ji e (by unfold hv Zr;nlinarith));have kj:exp (-(6*LH))=(h:W)^(-6:W):=(by unfold LH;rw[Tk c];congr 1;ring);rw[kj] at kv kw;dsimp only[j1]
    calc _<=∑ a1,∑ b1,((if |d-e| / 4 <= |Z2 a1-d| then w a1 b1 else 0) +
            (if |d-e| / 4 <= |Z2 b1-e| then w a1 b1 else 0)):=
          G8 fun a1 _=>G8 fun b1 _=>by
            have hw:=h4 a1 b1;dsimp only[hj]
            by_cases ha:|d-e| / 4 <= |Z2 a1-d| <;> by_cases hb:|d-e| / 4 <= |Z2 b1-e|
            . by_cases ht:Zk a1 b1
              . simp only[ht,ha,hb,true_or,and_self,↓reduceIte];linarith
              . simp only[ht,ha,hb,true_or,false_and,↓reduceIte];linarith
            . by_cases ht:Zk a1 b1
              . simp[ht,ha,hb]
              . simp only[ht,ha,hb,true_or,false_and,↓reduceIte,Bp];exact hw
            . by_cases ht:Zk a1 b1
              . simp[ht,ha,hb]
              . simp only[ht,ha,hb,or_true,false_and,↓reduceIte,Bq];exact hw
            . simp[ha,hb]
      _=_:=h5 (fun a1=>|d-e| / 4 <= |Z2 a1-d|) (fun b1=>|d-e| / 4 <= |Z2 b1-e|)
      _<=4*(h:W)^(-6:W):=by linarith
   have hy:2*(4*(h:W)^(-6:W))^((1:W)/3)<=4/(h:W):=by
    rw[Jn (by norm_num) (Gj c.le _),<- Jj c.le,show (-6:W)*(1/3)=-2 by norm_num];have k0:(h:W)^(-2:W)<=1/(h:W):=(by rw[Jm c.le,one_div,inv_le_inv₀ (by positivity) c];have hh1:(1:W)<=(h:W):=(by exact_mod_cast Bh (by norm_num) hU.hh2);simpa[G0] using (show (h:W)<=(h:W)^(2:ℕ) by nlinarith))
    calc _<=2*(2*(1/(h:W))):=UF (Bb jh k0 (Gj c.le _) JN) JN
      _=4/(h:W):=by ring
   have jq:∀ a1 b1:U3 h,z a1 b1->t a1 b1<=(if YX N a1 b1/\0<=d-e then sqrt (hv/(h:W)) else 0)+(if hj a1 b1 then 2 else 0):=by
    intro a1 b1 ⟨htri,_⟩;have kx:0<=Zv N (Z2 a1) (Z2 b1):=by unfold Zv;positivity
    have j9:t a1 b1<=2:=by
     calc _<=∑ a2,∑ b2,w a2 b2*2:=G8 fun a2 _=>G8 fun b2 _=>
           UF (by
             have h1:=ZF hU.hN3 a1 b1 a2 b2;have h2:|max (d-e) 0| <= 1:=by rw[Js (JC _ _)];exact BN (by linarith) JM
             exact Bh (By _ _) (by linarith)) (h4 a2 b2)
       _=2:=ZN d e 2
    by_cases n:YX N a1 b1
    . by_cases q:0<=d-e
      . rw[BO ⟨n,q⟩];dsimp only[t]
        simp_rw[show ∀ a2 b2,Ze N a1 b1 a2 b2=Z2 a2-Z2 b2 from fun _ _=>by
         dsimp only[Ze];dsimp only[Zk] at htri;dsimp only[YX] at n;rw[BO htri,BO n],JQ q]
        have kh:0<=(if hj a1 b1 then (2:W) else 0):=by split_ifs <;> norm_num
        linarith[jz]
      . push Not at q
        have jr:hj a1 b1:=by
         have ja:|d-e| <= |(Z2 a1-d)-(Z2 b1-e)|:=by rw[abs_of_neg q,show (Z2 a1-d)-(Z2 b1-e)=(Z2 a1-Z2 b1)-(d-e) by ring,B6 (by linarith[J8 (by linarith:(0:W)<=Zv N (Z2 a1) (Z2 b1)/2) n])];linarith[J8 (by linarith:(0:W)<=Zv N (Z2 a1) (Z2 b1)/2) n]
         have k1:=Bh ja (By (Z2 a1-d) (Z2 b1-e));have k2:0 < |d-e|:=abs_pos.mpr (ne_of_lt q);dsimp only[hj];by_contra hno;push Not at hno;linarith
        rw[BP (fun h'=>(BJ.mpr q) h'.2),BO jr,Bq];exact j9
    . by_cases s:Wt N a1 b1
      . by_cases q:d-e<=0
        . dsimp only[t]
          simp_rw[show ∀ a2 b2,Ze N a1 b1 a2 b2=0 from fun _ _=>by
           dsimp only[Ze];dsimp only[Zk] at htri;dsimp only[YX] at n;dsimp only[Wt] at s
           rw[BO htri,BP n,BO s],JD q,Bn,Bg,Bs,sum_const_zero]
          exact B2 (by split_ifs <;> positivity) (by split_ifs <;> norm_num)
        . push Not at q
          have jr:hj a1 b1:=by
           have ja:|d-e| <= |(Z2 a1-d)-(Z2 b1-e)|:=by rw[B6 q,show (Z2 a1-d)-(Z2 b1-e)=(Z2 a1-Z2 b1)-(d-e) by ring,abs_of_neg (by linarith[J9 s (by linarith:-(Zv N (Z2 a1) (Z2 b1)/2)<=0)])];linarith[J9 s (by linarith:-(Zv N (Z2 a1) (Z2 b1)/2)<=0)]
           have k1:=Bh ja (By (Z2 a1-d) (Z2 b1-e));have k2:0 < |d-e|:=abs_pos.mpr (Bk q);dsimp only[hj];by_contra hno;push Not at hno;linarith
          rw[BP (fun h'=>n h'.1),BO jr,Bq];exact j9
      . have jb:Zy N a1 b1:=BH.mpr ⟨BK.mp s,BK.mp n⟩;rw[BP (fun h'=>n h'.1),BO (Wj hU.hN3 hU.hL_le_logh k8 j6 jj jk jl hbig jb),Bq];exact j9
   have hn:∀ (u:W),0<=u->(0<=d-e->hv<=2*u)->k<=min (min 1 ((h:W)*u)) (4*g^(-12:W))->j1<=min 1 ((h:W)*u)->jo<=Zg h c1 c2 c3 u:=by
    intro u j7 kn h9 k5;have hterm1:(if 0<=d-e then k*sqrt (hv/(h:W)) else 0)<=c1*min u (1/(h:W))+c2*(if 1/(h:W)<=u then sqrt u else 0):=by
     by_cases q:0<=d-e
     . rw[BO q]
       have ka:sqrt (hv/(h:W))<=2*sqrt (u/(h:W)):=by
        calc _<=sqrt (4*(u/(h:W))):=G1 (by rw[<- Ju];exact UA (by linarith[kn q]) c.le)
          _=2*sqrt (u/(h:W)):=by rw[Jo (by norm_num)];norm_num
       by_cases o:1/(h:W)<=u
       . rw[BO o];have h1:=Bh h9 (JB _ _)
         have jc:sqrt (u/(h:W))<=sqrt (LH/(h:W))*sqrt u:=by rw[Jp j7,Jp (by linarith),TR];have h1LH:1<=sqrt LH:=(Real.le_sqrt JM (by linarith)).mpr (by linarith);exact UA (by nlinarith[Gk u]) (Gk _)
         have hterm0:0<=c1*min u (1/(h:W)):=B1 (by norm_num) (BM j7 (by positivity));have htermR:0<=920*g^(-5:W)*sqrt (L/(h:W))*sqrt u:=by positivity
         calc _<=(4*g^(-12:W))*(2*(sqrt (LH/(h:W))*sqrt u)):=
               Bb h1 (Bh ka (UF jc JN)) (Gk _) (by positivity)
           _=8*g^(-12:W)*sqrt (LH/(h:W))*sqrt u:=by ring
           _<=_:=by have hA0:0<=g^(-12:W)*sqrt (LH/(h:W))*sqrt u:=(by positivity);simp only[c2];linarith
       . push Not at o;rw[BP (BJ.mpr o),Bs,Bp,JR o.le];have h1:=Bh h9 (Bh (JO _ _) (JB _ _))
         have jc:sqrt (u/(h:W))<=1/(h:W):=by
          calc _<=sqrt ((1/(h:W))^2):=G1 (by rw[BD,one_pow,sq,<- div_div,Uy c];exact o.le)
            _=1/(h:W):=Jx (by positivity)
         calc _<=((h:W)*u)*(2*(1/(h:W))):=Bb h1 (Bh ka (UF jc JN)) (Gk _) (by positivity)
           _=2*u:=by field_simp[c.ne']
           _<=c1*u:=by simp only[c1];linarith
     . rw[BP q];exact B2 (B1 (by norm_num) (BM j7 (by positivity))) (B1 (by positivity) (by split_ifs <;> positivity))
    have hterm2:2*j1<=c3*(min 1 ((h:W)*u))^((2:W)/3):=by
     have ky:=Bh (BM k5 j8) (X9 (BM JM (by positivity)) (by positivity))
     calc _<=(2*(4*(h:W)^(-6:W))^((1:W)/3))*(min 1 ((h:W)*u))^((2:W)/3):=by linarith[UF ky JN]
       _<=(4/(h:W))*(min 1 ((h:W)*u))^((2:W)/3):=Uz hy (Gj (BM JM (by positivity)) _)
       _<=c3*(min 1 ((h:W)*u))^((2:W)/3):=Uz (UA (by norm_num) c.le) (Gj (BM JM (by positivity)) _)
    have hsum_le:jo<=(if 0<=d-e then k*sqrt (hv/(h:W)) else 0)+2*j1:=by
     calc _<=∑ a1,∑ b1,((if z a1 b1/\0<=d-e then w a1 b1*sqrt (hv/(h:W)) else 0) +
             (if Zk a1 b1/\hj a1 b1 then w a1 b1*2 else 0)):=
           G8 fun a1 _=>G8 fun b1 _=>by
             have hw:=h4 a1 b1
             by_cases hc:z a1 b1
             . rw[BO hc];have jm:=UF (jq a1 b1 hc) hw;rw[mul_add] at jm;refine Bh jm (Ba ?_ ?_)
               . by_cases q:0<=d-e
                 . by_cases hl:YX N a1 b1
                   . simp[hc,q,hl]
                   . simp only[hc,q,hl,false_and,and_self,↓reduceIte,Bs];positivity[hw]
                 . simp[hc,q]
               . by_cases hd:hj a1 b1 <;> simp[hc.1,hd]
             . rw[BP hc];exact B2 (by split_ifs <;> positivity[hw]) (by split_ifs <;> positivity[hw])
       _=_:=by
           simp_rw[UX];congr 1
           . by_cases q:0<=d-e
             . rw[BO q];dsimp only[k];rw[J5];refine Gp rfl fun a1 _=>?_
               rw[J5];refine Gp rfl fun b1 _=>by by_cases hc:z a1 b1 <;> simp[hc,q]
             . simp[q]
           . dsimp only[j1];rw[J4];refine Gp rfl fun a1 _=>?_
             rw[J4];refine Gp rfl fun b1 _=>by split_ifs <;> ring
    unfold Zg;linarith
   have ho:=hm (fun a1 b1=>Zk a1 b1/\hj a1 b1) (fun _ _ h=>h.1);exact BM (hn d j6 (fun q=>by unfold hv Zr;nlinarith) x.1 (by convert ho.1)) (hn (1-e) (by linarith) (fun q=>by unfold hv Zr;nlinarith) x.2 (by convert ho.2))
 . push Not at hbig
   have jd:∀ a1 b1:U3 h,Zk a1 b1->t a1 b1<=(if Zy N a1 b1 then g*Zv N (Z2 a1) (Z2 b1) else 0)+2*dB:=by
    intro a1 b1 htri;have hv_le_d:sqrt (hv/(h:W))<=dB:=(by unfold dB YW;have ki:0<=hv:=(by unfold hv Zr;nlinarith);have h1:sqrt (hv/(h:W))<=sqrt (hv*LH/(h:W)):=G1 (UA (by nlinarith) c.le);linarith[Gk (hv*LH/(h:W)),B3 (by linarith:0<=LH) c.le])
    have hmax_le:|max (d-e) 0| <= |d-e|:=(by rw[Js (JC _ _)];exact BN (JL _) (B5 _));have kx:0<=Zv N (Z2 a1) (Z2 b1):=(by unfold Zv;positivity);have js:=(hU.localM_clipR (Zh a1) (Zm a1) (Zh b1) (Zm b1)).2
    by_cases n:YX N a1 b1
    . rw[BP (fun hp:Zy N a1 b1=>(BK.mpr (BH.mp hp).2) n),Bq]
      have hk:∀ a2 b2,Ze N a1 b1 a2 b2=Z2 a2-Z2 b2:=fun _ _=>by
       dsimp only[Ze];dsimp only[Zk] at htri;dsimp only[YX] at n;rw[BO htri,BO n]
      have jt:∀ (a2 b2:U3 h),|(Z2 a2-Z2 b2)-max (d-e) 0| <= |(Z2 a2-Z2 b2)-(d-e)| + |d-e|:=fun a2 b2=>by
       have h1:|(d-e)-max (d-e) 0| <= |d-e|:=by
        rcases Bj 0 (d-e) with h0 | h0
        . rw[JQ h0,Bn,Bg];exact B5 _
        . rw[JD h0,Bo]
       have h2:=B7 ((Z2 a2-Z2 b2)-(d-e)) ((d-e)-max (d-e) 0);rw[sub_add_sub_cancel] at h2;linarith
      calc _<=∑ a2,∑ b2,w a2 b2*(|(Z2 a2-Z2 b2)-(d-e)| + |d-e|):=
            G8 fun a2 _=>G8 fun b2 _=>by rw[hk a2 b2];exact UF (jt a2 b2) (h4 a2 b2)
        _=(∑ a2,∑ b2,w a2 b2 * |(Z2 a2-Z2 b2)-(d-e)|) + |d-e|:=by simp_rw[mul_add,UX];exact congrArg (_+·) (ZN d e _)
        _<=2*dB:=by linarith
    . by_cases s:Wt N a1 b1
      . rw[BP (fun hp:Zy N a1 b1=>(BK.mpr (BH.mp hp).1) s),Bq];dsimp only[t]
        simp_rw[show ∀ a2 b2,Ze N a1 b1 a2 b2=0 from fun _ _=>by
         dsimp only[Ze];dsimp only[Zk] at htri;dsimp only[YX] at n;dsimp only[Wt] at s
         rw[BO htri,BP n,BO s],zero_sub,BA]
        rw[ZN d e];linarith[show 0<=dB by unfold dB YW;positivity]
      . have jb:Zy N a1 b1:=BH.mpr ⟨BK.mp s,BK.mp n⟩;rw[BO jb]
        have hk:∀ a2 b2,|Ze N a1 b1 a2 b2| <= g*Zv N (Z2 a1) (Z2 b1):=fun _ _=>by
         dsimp only[Ze];dsimp only[Zk] at htri;dsimp only[YX] at n;dsimp only[Wt] at s;rw[BO htri,BP n,BP s,<- js];exact Wr (by rw[js];positivity) _
        calc _<=∑ a2,∑ b2,w a2 b2*(g*Zv N (Z2 a1) (Z2 b1) + |d-e|):=
              G8 fun a2 _=>G8 fun b2 _=>UF (Bh (By _ _) (by linarith[hk a2 b2])) (h4 a2 b2)
          _=g*Zv N (Z2 a1) (Z2 b1) + |d-e|:=ZN d e _
          _<=_:=by linarith[show 0<=dB by unfold dB YW;positivity]
   have j3:∀ u:W,0<=u->hv<=2*u+dB->2*dB<=6000000*sqrt (u*LH/(h:W))+2100000000000*(LH/(h:W)):=by
    intro u j7 kf;have kk:0<=dB:=(by unfold dB YW;positivity);have kb:0<=LH/(h:W):=B3 (by linarith) c.le;have hsq_hv:sqrt (hv*LH/(h:W))<=sqrt (2*u*LH/(h:W))+sqrt (dB*LH/(h:W)):=by
     calc _<=sqrt ((2*u+dB)*LH/(h:W)):=G1 (by rw[Ju,Ju];exact Uz kf kb)
       _=sqrt (2*u*LH/(h:W)+dB*LH/(h:W)):=by congr 1;ring
       _<=_:=by
           have h1:0<=2*u*LH/(h:W):=(by positivity);have h2:0<=dB*LH/(h:W):=by positivity
           calc _<=sqrt ((sqrt (2*u*LH/(h:W))+sqrt (dB*LH/(h:W)))^2):=
                 G1 (by nlinarith[Jw h1,Jw h2,Gk (2*u*LH/(h:W)),Gk (dB*LH/(h:W))])
             _=_:=Jx (by positivity)
    have h1:sqrt (2*u*LH/(h:W))<=(3/2:W)*sqrt (u*LH/(h:W)):=by rw[show 2*u*LH/(h:W)=2*(u*LH/(h:W)) by ring,Jo JN];exact Uz (by rw[Real.sqrt_le_left (by norm_num)];norm_num) (Gk _)
    have h2:1000000*sqrt (dB*LH/(h:W))<=dB/2+500000000000*(LH/(h:W)):=by rw[Ju,Jo kk];nlinarith[Bd (sqrt dB-1000000*sqrt (LH/(h:W))),Jw kk,Jw kb]
    have hdef:dB=1000000*(sqrt (hv*LH/(h:W))+LH/(h:W)):=rfl;linarith
   have hg:=WJ hU j6 jj jk jl;let j4:W:=∑ a1,∑ b1,(if z a1 b1/\Zy N a1 b1 then w a1 b1*(g*Zv N (Z2 a1) (Z2 b1)) else 0);let k3:W:=920*g^(-5:W)*sqrt (L/(h:W));have hq:∀ (u:W) (f:(U3 h)->(U3 h)->W),(∀ a1 b1,0<=f a1 b1)->(∀ a1 b1,Zy N a1 b1->Zv N (Z2 a1) (Z2 b1)<=460*sqrt (f a1 b1*L/(h:W))+28800*L/(h:W))->460*g*sqrt (L/(h:W))*(∑ a1,∑ b1,(if z a1 b1 then w a1 b1*sqrt (f a1 b1) else 0))<=Zg h 8000 k3 0 u->j4<=Zg h 8000 k3 0 u+k*(28800*g*(L/(h:W))):=by
    intro u f q0 q1 hsqf;have ju:j4<=460*g*sqrt (L/(h:W))*(∑ a1,∑ b1,(if z a1 b1 then w a1 b1*sqrt (f a1 b1) else 0))+k*(28800*g*(L/(h:W))):=by
     calc _<=∑ a1,∑ b1,((if z a1 b1 then w a1 b1*(460*g*sqrt (L/(h:W))*sqrt (f a1 b1)) else 0) +
             (if z a1 b1 then w a1 b1*(28800*g*(L/(h:W))) else 0)):=
           G8 fun a1 _=>G8 fun b1 _=>by
             have hw:=h4 a1 b1
             by_cases hc:z a1 b1
             . rw[BO hc,BO hc]
               by_cases hi:Zy N a1 b1
               . rw[BO ⟨hc,hi⟩];have kl:=q1 a1 b1 hi;rw[Ju,Jo (q0 a1 b1),Bl (sqrt (f a1 b1))] at kl;have hmul:=UF (UF kl l.le) hw;linarith[show w a1 b1*(g*(460*(sqrt (L/(h:W))*sqrt (f a1 b1))+28800*L/(h:W)))=w a1 b1*(460*g*sqrt (L/(h:W))*sqrt (f a1 b1))+w a1 b1*(28800*g*(L/(h:W))) by ring]
               . rw[BP (fun h'=>hi h'.2)];exact B2 (B1 hw (by positivity)) (B1 hw (by positivity))
             . rw[BP (fun h'=>hc h'.1),BP hc,BP hc,Bp]
       _=_:=by
           simp_rw[UX];congr 1
           . rw[J4];refine Gp rfl fun a1 _=>?_
             rw[J4];refine Gp rfl fun b1 _=>by split_ifs <;> ring
           . dsimp only[k];rw[J5];refine Gp rfl fun a1 _=>?_
             rw[J5];refine Gp rfl fun b1 _=>by split_ifs <;> ring
    linarith
   have h3:∀ (u:W),0<=u->hv<=2*u+dB->k<=min (min 1 ((h:W)*u)) (4*g^(-12:W))->j4<=Zg h 8000 k3 0 u+k*(28800*g*(L/(h:W)))->jo<=Zg h c1 c2 c3 u:=by
    intro u j7 kf h9 hpoly_part;let y:W:=(min 1 ((h:W)*u))^((2:W)/3);have h6:0<=y:=Gj (BM JM (by positivity)) _;have hr:k<=2*g^(-4:W)*y:=by
     have:=Bh h9 (X9 (BM JM (by positivity)) (by positivity))
     calc _<=(4*g^(-12:W))^((1:W)/3)*y:=by linarith
       _<=(2*g^(-4:W))*y:=Uz j2 h6
    have jv:k<=4*g^(-12:W):=Bh h9 (JB _ _);have hL_term:k*(28800*g*(L/(h:W)))<=(57600/(h:W))*y:=by
     have h7:2*g^(-4:W)*(28800*g*(L/(h:W)))<=57600/(h:W):=by
      have h1:g^(-4:W)*g=g^(-3:W):=by rw[show g^(-4:W)*g=g^(-4:W)*g^(1:W) by rw[Jl],<- Jk l];norm_num
      calc _=(57600/(h:W))*((g^(-4:W)*g)*L):=by ring
        _=(57600/(h:W))*(g^(-3:W)*L):=by rw[h1]
        _<=(57600/(h:W))*1:=UF jp (by positivity)
        _=_:=BF _
     calc _<=(2*g^(-4:W)*y)*(28800*g*(L/(h:W))):=Uz hr (by positivity)
       _=(2*g^(-4:W)*(28800*g*(L/(h:W))))*y:=by ring
       _<=_:=Uz h7 h6
    have hdB_term:k*(2*dB)<=24000000*g^(-12:W)*sqrt (LH/(h:W))*(if 1/(h:W)<=u then sqrt u else 0)+(4300000000000/(h:W))*y:=by
     have hterm_LH:k*(2100000000000*(LH/(h:W)))<=(4200000000000/(h:W))*y:=by
      have h7:2*g^(-4:W)*(2100000000000*(LH/(h:W)))<=4200000000000/(h:W):=by
       calc _=(4200000000000/(h:W))*(g^(-4:W)*LH):=by ring
         _<=(4200000000000/(h:W))*1:=UF j0 (by positivity)
         _=_:=BF _
      calc _<=(2*g^(-4:W)*y)*(2100000000000*(LH/(h:W))):=Uz hr (by positivity)
        _=(2*g^(-4:W)*(2100000000000*(LH/(h:W))))*y:=by ring
        _<=_:=Uz h7 h6
     have hterm_sq:k*(6000000*sqrt (u*LH/(h:W)))<=24000000*g^(-12:W)*sqrt (LH/(h:W))*(if 1/(h:W)<=u then sqrt u else 0)+(100000000000/(h:W))*y:=by
      by_cases o:1/(h:W)<=u
      . rw[BO o,Ju,Jo j7,Bl (sqrt u)];have h1:=Uz jv (by positivity:0<=6000000*(sqrt (LH/(h:W))*sqrt u));have h2:0<=(100000000000/(h:W))*y:=B1 (by positivity) h6;linarith
      . push Not at o;rw[BP (BJ.mpr o),Bs,Bq]
        have k4:sqrt (u*LH/(h:W))<=LH/(h:W):=by
         calc _<=sqrt ((LH/(h:W))^2):=G1 (by rw[Ju,sq];exact Uz (Bh o.le (UA k8 c.le)) (by positivity))
           _=LH/(h:W):=Jx (by positivity)
        have h7:2*g^(-4:W)*(6000000*(LH/(h:W)))<=100000000000/(h:W):=by
         calc _=(12000000/(h:W))*(g^(-4:W)*LH):=by ring
           _<=(12000000/(h:W))*1:=UF j0 (by positivity)
           _<=_:=by rw[BF];exact UA (by norm_num) c.le
        calc _<=(2*g^(-4:W)*y)*(6000000*(LH/(h:W))):=
              Bb hr (UF k4 (by norm_num)) (by positivity) (by positivity)
          _=(2*g^(-4:W)*(6000000*(LH/(h:W))))*y:=by ring
          _<=_:=Uz h7 h6
     have jw:0<=k:=G9 fun a1 _=>G9 fun b1 _=>by split_ifs <;> [exact h4 a1 b1;exact BI]
     have ju:=UF (j3 u j7 kf) jw;rw[mul_add] at ju;have hadd:(100000000000/(h:W))*y+(4200000000000/(h:W))*y=(4300000000000/(h:W))*y:=(by ring);linarith
    have htot_split:jo<=j4+k*(2*dB):=by
     calc _<=∑ a1,∑ b1,((if z a1 b1/\Zy N a1 b1 then w a1 b1*(g*Zv N (Z2 a1) (Z2 b1)) else 0) +
             (if z a1 b1 then w a1 b1*(2*dB) else 0)):=
           G8 fun a1 _=>G8 fun b1 _=>by
             have hw:=h4 a1 b1
             by_cases hc:z a1 b1
             . rw[BO hc,BO hc];have jm:=UF (jd a1 b1 hc.1) hw;rw[mul_add] at jm
               by_cases hi:Zy N a1 b1
               . rw[BO ⟨hc,hi⟩];rwa [BO hi] at jm
               . rw[BP (fun h'=>hi h'.2)];rwa [BP hi,Bs] at jm
             . rw[BP hc,BP (fun h'=>hc h'.1),BP hc,Bp]
       _=_:=by
           simp_rw[UX];congr 1
           dsimp only[k];rw[J5];refine Gp rfl fun a1 _=>?_
           rw[J5];refine Gp rfl fun b1 _=>by split_ifs <;> ring
    unfold Zg at hpoly_part ⊢;simp only[Br,Bp,c1,c2,c3,k3] at hpoly_part ⊢;have hmin0:0<=min u (1/(h:W)):=BM j7 (by positivity)
    have km:0<=(if 1/(h:W)<=u then sqrt u else 0):=by split_ifs <;> positivity
    have hfac:0<=g^(-12:W)*sqrt (LH/(h:W))*(if 1/(h:W)<=u then sqrt u else 0):=B1 (B1 (Gj l.le (-12:W)) (Gk _)) km;have h57:57600/(h:W)+4300000000000/(h:W)<=4500000000000/(h:W):=(by rw[<- add_div];exact UA (by norm_num) c.le);nlinarith
   exact BM
    (h3 d j6 (by unfold hv Zr;nlinarith[(BH.mp hbig).1]) x.1
      (hq d (fun a1 _=>Z2 a1) (fun a1 _=>Zh a1) (fun a1 b1 hi=>(W0 hU.hN3 (Zh a1) (Zm a1) (Zh b1) (Zm b1) hi).2) hg.1))
    (h3 (1-e) (by linarith) (by unfold hv Zr;nlinarith[(BH.mp hbig).1]) x.2
      (hq (1-e) (fun _ b1=>1-Z2 b1) (fun _ b1=>by linarith[Zm b1]) (fun a1 b1 hi=>(W0 hU.hN3 (Zh a1) (Zm a1) (Zh b1) (Zm b1) hi).1) hg.2))
lemma W6 {N:ℕ} (t:3<=N) {p q:W} (k:0<=p) (v:p<=1) (l:0<=q) (w:q<=1) {z b1:U3 (Z8 N)} (i:Zo N p q z b1) (j:Zy N z b1) :
 let L:=Zc N
 let h:W:=(Z8 N:W)
 let M:=Zv N (Z2 z) (Z2 b1)
 M<=1100000*(sqrt ((1-p)*L/h)+L/h) /\
 M<=1100000*(sqrt (q*L/h)+L/h):=by
 intro L h M;have d:1<log (N:W):=by
  have h3:exp 1<(N:W):=by have hN3:(3:W)<=(N:W):=(by exact_mod_cast t);linarith[TD]
  have:=GH (Jy 1) h3;rwa [JA] at this
 have h1:0<=L:=GF (Bi d);have g:0<h:=Zs t;have n:0<=L/h:=B3 h1 g.le;have o:0<=M:=by unfold M Zv;positivity
 have c:=ZQ t k v l w i j;have e:∀ x y:W,0<=x->0<=y->y<=x+M->M<=1000*sqrt (y*L/h)+45000*L/h->M<=1100000*(sqrt (x*L/h)+L/h):=by
  intro x y hx hy h2 hMy;have hsq1:sqrt (y*L/h)<=sqrt (x*L/h)+sqrt (M*L/h):=by
   calc sqrt (y*L/h)<=sqrt (x*L/h+M*L/h):=by
         refine G1 ?_
         have:(x+M)*L/h=x*L/h+M*L/h:=(by ring);rw[<- this,Ju,Ju];exact Uz h2 n
     _<=sqrt ((sqrt (x*L/h)+sqrt (M*L/h))^2):=by
         refine G1 ?_
         nlinarith[Jw (show 0<=x*L/h by positivity),Jw (show 0<=M*L/h by positivity),Gk (x*L/h),Gk (M*L/h)]
     _=sqrt (x*L/h)+sqrt (M*L/h):=Jx (by positivity)
  have ham:1000*sqrt (M*L/h)<=M/2+500000*(L/h):=by have s:sqrt (M*L/h)=sqrt M*sqrt (L/h):=(by rw[Ju,Jo o]);rw[s];nlinarith[Bd (sqrt M-1000*sqrt (L/h)),Jw o,Jw n]
  have h45:45000*L/h=45000*(L/h):=Ju _ _ _;have hsq0:0<=sqrt (x*L/h):=Gk _;linarith
 exact⟨e (1-p) (1-q) (by linarith) (by linarith) (by linarith[(BH.mp c.1).2]) c.2.1,e q p l k (by linarith[(BH.mp c.1).2]) c.2.2.1⟩
def Xh (N:ℕ) (p q:W):W:=min (45000*(sqrt ((1-q)*Zc N/(Z8 N:W))+Zc N/(Z8 N:W))) (1100000*(sqrt ((1-p)*Zc N/(Z8 N:W))+Zc N/(Z8 N:W)))
def Xi (N:ℕ) (p q:W):W:=min (45000*(sqrt (p*Zc N/(Z8 N:W))+Zc N/(Z8 N:W))) (1100000*(sqrt (q*Zc N/(Z8 N:W))+Zc N/(Z8 N:W)))
lemma WS {N:ℕ} (d:3<=N) (p q:W):0<=Xh N p q:=by
 have c:1<log (N:W):=by
  have e:exp 1<(N:W):=by have:(3:W)<=(N:W):=(by exact_mod_cast d);linarith[TD]
  have:=GH (Jy 1) e;rwa [JA] at this
 have hL0:0<=Zc N:=GF c.le;have hh_pos:0<(Z8 N:W):=Zs d;unfold Xh;exact BM (by positivity) (by positivity)
lemma WT {N:ℕ} (d:3<=N) (p q:W):0<=Xi N p q:=by
 have c:1<log (N:W):=by
  have e:exp 1<(N:W):=by have:(3:W)<=(N:W):=(by exact_mod_cast d);linarith[TD]
  have:=GH (Jy 1) e;rwa [JA] at this
 have hL0:0<=Zc N:=GF c.le;have hh_pos:0<(Z8 N:W):=Zs d;unfold Xi;exact BM (by positivity) (by positivity)
lemma XL {N:ℕ} (n:3<=N) {p q:W} (i:0<=p) (j:p<=1) (k:0<=q) (l:q<=1) {o s:U3 (Z8 N)} (c:Zo N p q o s) (d:Zy N o s) :Zv N (Z2 o) (Z2 s)<=Xh N p q/\1-p<=2*(1-q)+300000*(Zc N/(Z8 N:W)):=by
 have g:1<log (N:W):=by
  have x:exp 1<(N:W):=by have:(3:W)<=(N:W):=(by exact_mod_cast n);linarith[TD]
  have:=GH (Jy 1) x;rwa [JA] at this
 have t:0<=Zc N:=GF g.le;have e:0<(Z8 N:W):=Zs n;have w:=ZQ n i j k l c d;have hs:=W6 n i j k l c d;have v:Zv N (Z2 o) (Z2 s)<=45000*(sqrt ((1-q)*Zc N/(Z8 N:W))+Zc N/(Z8 N:W)):=(by have h1:=w.2.1;have h45:45000*Zc N/(Z8 N:W)=45000*(Zc N/(Z8 N:W)):=Ju _ _ _;nlinarith[Gk ((1-q)*Zc N/(Z8 N:W)),B3 t e.le])
 have htail:=w.2.2.2.1;have h300:300000*Zc N/(Z8 N:W)=300000*(Zc N/(Z8 N:W)):=Ju _ _ _;exact⟨BM v hs.1,by linarith⟩
lemma XM {N:ℕ} (n:3<=N) {p q:W} (i:0<=p) (j:p<=1) (k:0<=q) (l:q<=1) {o s:U3 (Z8 N)} (c:Zo N p q o s) (d:Zy N o s) :Zv N (Z2 o) (Z2 s)<=Xi N p q/\q<=2*p+300000*(Zc N/(Z8 N:W)):=by
 have g:1<log (N:W):=by
  have x:exp 1<(N:W):=by have:(3:W)<=(N:W):=(by exact_mod_cast n);linarith[TD]
  have:=GH (Jy 1) x;rwa [JA] at this
 have t:0<=Zc N:=GF g.le;have e:0<(Z8 N:W):=Zs n;have w:=ZQ n i j k l c d;have hs:=W6 n i j k l c d;have v:Zv N (Z2 o) (Z2 s)<=45000*(sqrt (p*Zc N/(Z8 N:W))+Zc N/(Z8 N:W)):=(by have h1:=w.2.2.1;have h45:45000*Zc N/(Z8 N:W)=45000*(Zc N/(Z8 N:W)):=Ju _ _ _;nlinarith[Gk (p*Zc N/(Z8 N:W)),B3 t e.le])
 have htail:=w.2.2.2.2;have h300:300000*Zc N/(Z8 N:W)=300000*(Zc N/(Z8 N:W)):=Ju _ _ _;exact⟨BM v hs.2,by linarith⟩
lemma Yf {h L C2 K r1 r2 u ρ M1 M2:W} (k:0<h) (x:1<=L) (l:1<=C2) (hK:0<=K) (n:K^2*(3*C2+7)<=2000000000000000000) (o:0<=r1) (q:0<=r2) (w:0<=u) (c:0<=ρ) (g:ρ<=1) (d:0<=M2) (e:ρ*sqrt r1<=sqrt r2) (i:r2<=2*u+C2*(L/h)) (s:M1<=K*(sqrt (r1*L/h)+L/h)) (t:M2<=K*(sqrt (r2*L/h)+L/h)) :min 1 (h*u)*ρ*M1*M2<=2000000000000000000*(L^2/h)*u:=by
 have y:=XE (h:=h) (L:=L) (C2:=C2) (r1:=r1) (r2:=r2) (q2:=u) (ρ:=ρ)
  k x l o q w c g e i
 have v:=Bb s t d (by positivity);have j:min 1 (h*u)*ρ*M1*M2<=K^2*(min 1 (h*u)*ρ*(sqrt (r1*L/h)+L/h)*(sqrt (r2*L/h)+L/h)):=(by have z:=UF v (B1 (BM JM (B1 k.le w)) c);linarith[show min 1 (h*u)*ρ*(M1*M2)=min 1 (h*u)*ρ*M1*M2 by ring,show min 1 (h*u)*ρ*(K*(sqrt (r1*L/h)+L/h)*(K*(sqrt (r2*L/h)+L/h)))=K^2*(min 1 (h*u)*ρ*(sqrt (r1*L/h)+L/h)*(sqrt (r2*L/h)+L/h)) by ring])
 have z:=Bh j (UF y (Bd K));have h4:=Uz n (show 0<=(L^2/h)*u by nlinarith[B3 (Bd L) k.le]);linarith[show K^2*((3*C2+7)*(L^2/h)*u)=K^2*(3*C2+7)*((L^2/h)*u) by ring,show 2000000000000000000*(L^2/h)*u=2000000000000000000*((L^2/h)*u) by ring]
lemma Wl {N:ℕ} (x:Zt N) {t v q q2:W} (d:0<=t) (e:t<=1) (g:0<=v) (i:v<=1) (j:0<=q) (k:q<=1) (l:0<=q2) (n:q2<=1) (s:1-q<=2*(1-q2)+300000*(Zc N/(Z8 N:W))) :
 let h:W:=(Z8 N:W)
 let L:=Zc N
 let ρ:=max |Z9 (Za t q)| |Z9 (Za v q2)|
 min 1 (h*(1-q2))*ρ*Xh N t v*Xh N q q2<=2000000000000000000*(L^2/h)*(1-q2):=by
 intro h L ρ;have c:0<h:=Zs x.hN3;have w:1<=L:=by linarith[x.hL_ge]
 have o:0<=Xh N q q2:=WS x.hN3 q q2
 rcases Bj |Z9 (Za t q)| |Z9 (Za v q2)| with hle | hle
 . simp only[ρ,JD hle];exact Yf c w BI (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (B5 _) (Y0 (ZU g i l n) (Yb v q2)) o (Yz g i l n) (by linarith[B3 (by linarith:0<=L) c.le]) (JO _ _) (JO _ _)
 . simp only[ρ,JQ hle];exact Yf c w (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (B5 _) (Y0 (ZU d e j k) (Yb t q)) o (Yz d e j k) s (JB _ _) (JB _ _)
lemma Wm {N:ℕ} (x:Zt N) {t v j q2:W} (e:0<=t) (k:t<=1) (g:0<=v) (l:v<=1) (c:0<=j) (n:j<=1) (i:0<=q2) (o:q2<=1) (s:q2<=2*j+300000*(Zc N/(Z8 N:W))) :
 let h:W:=(Z8 N:W)
 let L:=Zc N
 let ρ:=max |Z9 (Za t j)| |Z9 (Za v q2)|
 min 1 (h*j)*ρ*Xi N t v*Xi N j q2<=2000000000000000000*(L^2/h)*j:=by
 intro h L ρ;have d:0<h:=Zs x.hN3;have w:1<=L:=by linarith[x.hL_ge]
 have q:0<=Xi N j q2:=WT x.hN3 j q2
 rcases Bj |Z9 (Za t j)| |Z9 (Za v q2)| with hle | hle
 . simp only[ρ,JD hle];exact Yf d w (by norm_num) (by norm_num) (by norm_num) g i c (B5 _) (Y0 (ZU g l i o) (Yb v q2)) q (YF g l i o) s (JB _ _) (JB _ _)
 . simp only[ρ,JQ hle];exact Yf d w BI (by norm_num) (by norm_num) e c c (B5 _) (Y0 (ZU e k c n) (Yb t j)) q (YF e k c n) (by linarith[B3 (by linarith:0<=L) d.le]) (JO _ _) (JO _ _)
end U4b1
section U4b2a
open scoped Classical
lemma Yr {i:Type*} [GT i] (μ:Bv i) [Tj μ] {f:i->W} (o:B0 f) {B:W} (q:0<=B) (k:∫⁻ x,ofReal ((f x)^2) ∂μ<=ofReal B) :∫⁻ x,ofReal |f x| ∂μ<=ofReal (sqrt B):=by
 have c:∀ t:W,0<t->∫⁻ x,ofReal |f x| ∂μ<=ofReal (B/(2*t)+t/2):=by
  intro t j;have l:∀ x:i,ofReal |f x| <=ofReal (1/(2*t))*ofReal ((f x)^2)+ofReal (t/2):=by
   intro x;rw[<- TH (by positivity),<- TI (by positivity) (by positivity)];refine UL ?_
   have hnn:0<=(|f x| - t)^2:=Bd _;have hsqx:|f x| ^ 2=(f x)^2:=BL (f x);have d:|f x| * (2*t)<=(f x)^2+t^2:=(by nlinarith);have e:0<2*t:=by positivity
   calc |f x| = (|f x| * (2*t))/(2*t):=by field_simp[e.ne']
     _<=((f x)^2+t^2)/(2*t):=UA d e.le
     _=1/(2*t)*(f x)^2+t/2:=by field_simp[j.ne']
  calc ∫⁻ x,ofReal |f x| ∂μ
      <= ∫⁻ x,(ofReal (1/(2*t))*ofReal ((f x)^2)+ofReal (t/2)) ∂μ:=Jb l
    _=ofReal (1/(2*t))*(∫⁻ x,ofReal ((f x)^2) ∂μ)+ofReal (t/2):=by rw[lintegral_add_right _ Gm,lintegral_const_mul _ ((o.pow_const 2).ennreal_ofReal),GS,JI,BF]
    _<=ofReal (1/(2*t))*ofReal B+ofReal (t/2):=Ba (UF k BQ) BI
    _=ofReal (B/(2*t)+t/2):=by rw[<- TH (by positivity),<- TI (by positivity) (by positivity)];congr 1;ring
 rcases Ja q with rfl | hBpos
 . rw[Real.sqrt_zero,ENNReal.ofReal_zero]
   refine ENNReal.le_of_forall_pos_le_add fun ε hε _=>?_
   rw[Bq];have g:(0:W)<(ε:W):=NNReal.coe_pos.mpr hε;have s:=c (ε:W) g;have v:(0:W)/(2*(ε:W))+(ε:W)/2<=(ε:W):=by rw[zero_div,Bq];linarith
   calc ∫⁻ x,ofReal |f x| ∂μ<=ofReal (0/(2*(ε:W))+(ε:W)/2):=s
     _<=ofReal (ε:W):=UL v
     _=(ε:Z):=ENNReal.ofReal_coe_nnreal
 . have j:0<sqrt B:=Jq.mpr hBpos
   have n:B/(2*sqrt B)+sqrt B/2=sqrt B:=by have hs:=TC hBpos.le;field_simp[j.ne'];linarith
   simpa[n] using c (sqrt B) j
lemma Xx {l:Type*} [GT l] (μ:Bv l) [Tj μ] {h:ℕ} {i j:Fin h} (hij:i≠j) :TY (fun x:Fin h->l=>(x i,x j)) (Measure.pi fun _:Fin h=>μ) (μ.prod μ):=by
 let v:Fin 2 ↪ Fin h:=⟨fun k=>if k.val=0 then i else j,by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all⟩
 have h1:=Y8 μ v;let e:(Fin 2->l)->l×l:=fun z=>(z 0,z 1);let c:l×l->(Fin 2->l):=fun y k=>if k.val=0 then y.1 else y.2;have n:B0 e:=(Tv 0).prodMk (Tv 1);have d:B0 c:=by
  refine Tl _ fun k=>?_
  fin_cases k
  . simpa[c] using J0
  . simpa[c] using J1
 have g:TY c (μ.prod μ) (Measure.pi fun _:Fin 2=>μ):=by
  refine⟨d,?_⟩
  symm;refine Measure.pi_eq fun s hs=>?_
  rw[Gf d (Th hs)];have t:c ⁻¹' Set.univ.pi s=s 0×ˢ s 1:=by
   ext ⟨a,b⟩;simp only[Gz,GX,Set.mem_prod,c];constructor
   . intro w;exact⟨by simpa using w 0,by simpa using w 1⟩
   . rintro ⟨ha,hb⟩ k;fin_cases k <;> simpa
  rw[t,Ge,Fin.prod_univ_two]
 have o:TY e (Measure.pi fun _:Fin 2=>μ) (μ.prod μ):=by
  refine⟨n,?_⟩
  rw[<- g.map_eq,GV n d];have:e ∘ c=id:=funext fun ⟨a,b⟩=>rfl;rw[this,Measure.map_id]
 have q:(fun x:Fin h->l=>(x i,x j))=e ∘ (fun (x:Fin h->l) k=>x (v k)):=by ext x <;> rfl
 rw[q];exact o.comp h1
lemma YP {h:ℕ} (hh:0<h) (P:Bv W) [Tj P] {g:W->W} (hg:B0 g) {C:W} (hC:0<=C) (v:∀ r,|g r| <= C) :∫⁻ x:U4 h,ofReal |((h:W)⁻¹*∑ i:Fin h,(g (x i)-∫ r,g r ∂P))|
 ∂(U6 h P) <=
 ofReal (sqrt ((∫ r,(g r)^2 ∂P)/(h:W))):=by
 let o:Bv (U4 h):=U6 h P;have d:(0:W)<(h:W):=by exact_mod_cast hh
 let c:=∫ r,g r ∂P;let f:W->W:=fun r=>g r-c;have e:Integrable g P:=Ty hg.aestronglyMeasurable C (Uv fun r=>by
  rw[Gl];exact v r)
 have l:B0 f:=hg.sub Gm;have k:∀ r,|f r| <= C + |c|:=fun r=>Bh (By _ _) (by linarith[v r]);have hf_int:Integrable f P:=e.sub (Gx c);have w:∫ r,f r ∂P=0:=by simp only[f,JG e (Gx c),integral_const,Jv,Bu,c,Bn]
 have hf2_int:Integrable (fun r=>(f r)^2) P:=Ty (l.pow_const 2).aestronglyMeasurable ((C + |c|)^2) (Uv fun r=>by
  rw[Gl,Js (Bd _),<- BL]
  exact Gw (B5 _) (k r) 2)
 have q:Integrable (fun r=>(g r)^2) P:=Ty (hg.pow_const 2).aestronglyMeasurable (C^2) (Uv fun r=>by
  rw[Gl,Js (Bd _),<- BL]
  exact Gw (B5 _) (v r) 2)
 have y:∫ r,(f r)^2 ∂P<=∫ r,(g r)^2 ∂P:=by have h5:(fun r=>(f r)^2)=fun r=>((g r)^2-(2*c)*g r)+c^2:=(by ext r;simp only[f];ring);have h8:Integrable (fun r=>(g r)^2-(2*c)*g r) P:=q.sub (e.const_mul (2*c));rw[h5,JF h8 (Gx _),JG q (e.const_mul (2*c)),TL,integral_const,Jv,Bu];change (∫ r,(g r)^2 ∂P)-2*c*c+c^2<=∫ r,(g r)^2 ∂P;nlinarith
 let S:(U4 h)->W:=fun x=>(h:W)⁻¹*∑ i:Fin h,f (x i);have h2:B0 S:=Gm.mul (T7 _ fun i _=>l.comp (Tv i));have z:Integrable (fun x=>(S x)^2) o:=by
  have h9:∀ x,|(S x)^2| <= (C + |c|)^2:=fun x=>by
   rw[Js (Bd _),<- BL];refine Gw (B5 _) ?_ 2
   simp only[S,Bz,B6 (inv_pos.mpr d)]
   calc (h:W)⁻¹ * |∑ i:Fin h,f (x i)|
       <= (h:W)⁻¹*∑ i:Fin h,|f (x i)|:=UF (UH _ _) (by positivity)
     _<=(h:W)⁻¹*∑ _i:Fin h,(C + |c|):=UF (G8 fun i _=>k (x i)) (by positivity)
     _=C + |c|:=by simp only[Gq,Gs,Gu,JH];field_simp[d.ne']
  exact Ty (h2.pow_const 2).aestronglyMeasurable ((C + |c|)^2) (Uv fun x=>by rw[Gl];exact h9 x)
 have h3:∫ x,(S x)^2 ∂o=(∫ r,(f r)^2 ∂P)/(h:W):=by
  have h6:∀ x:U4 h,(S x)^2=((h:W)⁻¹)^2*∑ i:Fin h,∑ j:Fin h,f (x i)*f (x j):=fun x=>by
   simp only[S,sq,J5,J4];refine Gp rfl fun i _=>Gp rfl fun j _=>by ring
  have n:∀ i j:Fin h,Integrable (fun x:U4 h=>f (x i)*f (x j)) o:=fun i j=>Ty ((l.comp (Tv i)).mul (l.comp (Tv j))).aestronglyMeasurable ((C + |c|)^2) (Uv fun x=>by
   rw[Gl,Bz,sq]
   exact Bb (k (x i)) (k (x j)) (B5 _) (by positivity))
  have s:∀ i j:Fin h,∫ x:U4 h,f (x i)*f (x j) ∂o=if i=j then ∫ r,(f r)^2 ∂P else 0:=by
   intro i j
   by_cases h4:i=j
   . subst h4;rw[BO rfl];have t:TY (fun x:U4 h=>x i) o P:=measurePreserving_eval _ i;have h1:(∫ x:U4 h,(f (x i))^2 ∂o)=∫ r,(f r)^2 ∂P:=(by rw[<- t.map_eq,integral_map t.measurable.aemeasurable (l.pow_const 2).aestronglyMeasurable]);simpa[sq] using h1
   . rw[BP h4];have t:=Xx P h4
     have h1:(∫ x:U4 h,f (x i)*f (x j) ∂o)=∫ ab:W×W,f ab.1*f ab.2 ∂(P.prod P):=by have hb:AEStronglyMeasurable (fun ab:W×W=>f ab.1*f ab.2) (P.prod P):=((l.comp J0).mul (l.comp J1)).aestronglyMeasurable;symm;rw[<- t.map_eq,integral_map t.measurable.aemeasurable (by simpa[t.map_eq] using hb)]
     rw[h1,integral_prod_mul,w,Bs]
  simp_rw[h6];rw[TL,TT _ fun i _=>integrable_finsetSum _ fun j _=>n i j];have h0:∀ i:Fin h,∫ x:U4 h,∑ j:Fin h,f (x i)*f (x j) ∂o=∫ r,(f r)^2 ∂P:=fun i=>by
   rw[TT _ fun j _=>n i j];simp[s]
  simp_rw[h0,Gq,Gs,Gu,JH];field_simp[d.ne']
 refine Yr o h2 (B3 (integral_nonneg fun _=>Bd _) d.le) ?_
 rw[<- Ue z (Uv fun _=>Bd _),h3];exact UL (UA y d.le)
def XC (p:W) (P Q:Bv W):W:=if p=1 then ∫ t:W,max (Z3 P t-Z3 Q t) 0
 else ∫ z in {z:W×W | z.1<z.2},p*(p-1)*(z.2-z.1)^(p-2)*max (Z3 P z.1-Z3 Q z.2) 0
def Vp (N:ℕ) (c d:W) (e g:U3 (Z8 N)):W:=∑ a2:U3 (Z8 N),∑ b2:U3 (Z8 N),Z0 c a2*Z0 d b2*Ze N e g a2 b2
lemma Xa {N:ℕ} (o:3<=N) {c d:W} (i:0<=c) (j:c<=1) (k:0<=d) (l:d<=1) (e g:U3 (Z8 N)):|Vp N c d e g| <= 1:=by
 unfold Vp
 calc |∑ a2,∑ b2,Z0 c a2*Z0 d b2*Ze N e g a2 b2|
     <= ∑ a2,∑ b2,|Z0 c a2*Z0 d b2*Ze N e g a2 b2|:=Bh (UH _ _) (G8 fun _ _=>UH _ _)
   _<=∑ a2,∑ b2,Z0 c a2*Z0 d b2*1:=by
       refine G8 fun a2 _=>G8 fun b2 _=>?_
       have n:=B1 (Z6 i j a2) (Z6 k l b2);rw[Bz,Js n];exact UF (ZF o e g a2 b2) n
   _=1:=ZN c d 1
def Yx (N:ℕ) (e g:W) (c d i j:U3 (Z8 N)):W:=if ¬ Zk c d then Ze N c d i j-max (e-g) 0 else 0
def Yy (N:ℕ) (e g:W) (c d i j:U3 (Z8 N)):W:=if Zk c d/\¬ Zo N e g c d then Ze N c d i j-max (e-g) 0 else 0
def YN (N:ℕ) (e g:W) (c d i j:U3 (Z8 N)):W:=if Zk c d/\Zo N e g c d/\YX N c d then (Z2 i-Z2 j)-(e-g) else 0
def Yp (N:ℕ) (e g:W) (c d:U3 (Z8 N)):W:=if Zk c d/\Zo N e g c d/\Zy N c d then Vp N e g c d-max (e-g) 0 else 0
def YD (N:ℕ) (g e:W) (c d i j:U3 (Z8 N)):W:=if Zk c d/\Zo N g e c d/\Zy N c d/\(3/8:W)<=e then Ze N c d i j-Vp N g e c d else 0
def YE (N:ℕ) (g e:W) (c d i j:U3 (Z8 N)):W:=if Zk c d/\Zo N g e c d/\Zy N c d/\e<(3/8:W) then Ze N c d i j-Vp N g e c d else 0
lemma Vh {N:ℕ} (x:Zt N) {k j:W} (y:0<=k) (z:k<=1) (h0:0<=j) (h1:j<=1) (g i n o:U3 (Z8 N)) :Ze N g i n o-max (k-j) 0=Yx N k j g i n o+Yy N k j g i n o+YN N k j g i n o+Yp N k j g i+YD N k j g i n o+YE N k j g i n o:=by
 unfold Yx Yy YN Yp YD YE
 by_cases c:Zk g i
 . by_cases d:Zo N k j g i
   . have t:=(YH x.hN3 y z h0 h1 d).1
     have hM0:0<=Zv N (Z2 g) (Z2 i):=by have hL0:0<=Zc N:=(by linarith[x.hL_ge]);have hh0:0<(Z8 N:W):=Zs x.hN3;unfold Zv;positivity
     by_cases hlin:YX N g i
     . have e:¬ Zy N g i:=fun hp=>(BK.mpr (BH.mp hp).2) hlin
       have q:0<=k-j:=by unfold YX at hlin;have:=(BH.mp t).2;linarith
       have hk:Ze N g i n o=Z2 n-Z2 o:=by dsimp only[Ze];dsimp only[Zk] at c;dsimp only[YX] at hlin;rw[BO c,BO hlin]
       simp[c,d,hlin,e,hk,JQ q]
     . by_cases hzero:Wt N g i
       . have e:¬ Zy N g i:=fun hp=>(BK.mpr (BH.mp hp).1) hzero
         have s:k-j<=0:=by unfold Wt at hzero;have:=(BH.mp t).1;linarith
         have hk:Ze N g i n o=0:=by dsimp only[Ze];dsimp only[Zk] at c;dsimp only[YX] at hlin;dsimp only[Wt] at hzero;rw[BO c,BP hlin,BO hzero]
         simp[c,d,hlin,e,hk,JD s]
       . have l:Zy N g i:=BH.mpr ⟨BK.mp hzero,BK.mp hlin⟩
         by_cases w:(3/8:W)<=j
         . have h3:¬ (j<3/8):=BK.mpr w;simp[c,d,hlin,l,w,h3]
         . have v:j<3/8:=lt_of_not_ge w;simp[c,d,hlin,l,w,v]
   . simp[c,d]
 . simp[c]
lemma ZD {h:ℕ} (c d:U4 h) (s t:W) (e:Zk (Z1 s c) (Z1 t d)) :-Zl c d<=s/\t<Zl c d:=by
 rcases e with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
 dsimp only[Z1] at hi hj;rw[Gb] at hi;rw[decide_eq_false_iff_not,BJ] at hj;have g:=Y3 c d i;have k:=ZX c d j;exact⟨by linarith[(abs_lt.mp g).1],by linarith[(abs_lt.mp k).2]⟩
lemma ZY {p:W} (_hp:1<=p) {h:ℕ} (k l:U4 h) {F:W->W->W} (n:B0 (GA F)) {C:W} (_hC:0<=C) (d:∀ s t,|F s t| <= C) (c:∀ s t,¬ Zk (Z1 s k) (Z1 t l)->F s t=0) :(p=1->Integrable (fun t:W=>F t t))/\(1<p->IntegrableOn (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)*F z.1 z.2) {z:W×W | z.1<z.2}):=by
 let A:=Zl k l;have x:0<A:=ZW k l;constructor
 . intro _
   have j:∀ t:W,t ∉ Ico (-A) A->F t t=0:=fun t o=>by
    refine c t t (fun e=>o ?_)
    exact ZD k l t t e
   have g:Integrable ((Ico (-A) A).indicator fun _:W=>C):=(TN (hs:=TP.ne)).integrable_indicator G3;refine g.mono' (n.comp (Jr.prodMk Jr)).aestronglyMeasurable (Uv fun t=>?_)
   rw[Gl]
   by_cases o:t∈Ico (-A) A
   . rw[Tq o];exact d t t
   . rw[UU o,j t o,Bg]
 . intro w
   let S:Set (W×W):={z:W×W | -A<=z.1/\z.1<z.2/\z.2<A};have q:Ji S:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have v:IntegrableOn (fun z:W×W=>C*(p*(p-1)*(z.2-z.1)^(p-2))) S:=(ZG w x).1.const_mul C;have g:IntegrableOn (S.indicator fun z:W×W=>C*(p*(p-1)*(z.2-z.1)^(p-2)))
    {z:W×W | z.1<z.2}:=
    (v.integrable_indicator q).integrableOn
   have y:B0 (fun z:W×W=>p*(p-1)*(z.2-z.1)^(p-2)*F z.1 z.2):=(Gm.mul ((J1.sub J0).pow_const _)).mul n;refine g.mono' y.aestronglyMeasurable ?_
   filter_upwards [GN (Gn J0 J1)] with z hz
   rw[Gl]
   by_cases i:z∈S
   . rw[Tq i,Bz,
      Js (B1 (B1 (by linarith) (by linarith))
        (Gj (by linarith[hz]) _))]
     calc p*(p-1)*(z.2-z.1)^(p-2) * |F z.1 z.2|
         <= p*(p-1)*(z.2-z.1)^(p-2)*C:=UF (d z.1 z.2)
             (B1 (B1 (by linarith) (by linarith))
               (Gj (by linarith[hz]) _))
       _=C*(p*(p-1)*(z.2-z.1)^(p-2)):=Bl _ _
   . rw[UU i];have h0:F z.1 z.2=0:=c z.1 z.2 fun e=>i ⟨(ZD k l z.1 z.2 e).1,hz,(ZD k l z.1 z.2 e).2⟩;rw[h0,Bs,Bg]
lemma ZO {N:ℕ} (E:W->W->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->W) (g:∀ a1 b1 a2 b2,B0 (fun pq:W×W=>E pq.1 pq.2 a1 b1 a2 b2)) :B0 (fun q:(W×W)×(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))))=>E q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2):=by
 have d:(fun q:(W×W)×(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))))=>E q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)=fun q=>∑ c:((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N))),if q.2=c then E q.1.1 q.1.2 c.1.1 c.1.2 c.2.1 c.2.2 else 0:=by
  ext q;rw[sum_eq_single q.2]
  . simp
  . intro c _ e;simp[Ne.symm e]
  . intro h;exact absurd (GP _) h
 rw[d];refine T7 _ fun c _=>?_
 refine J3 ?_ ((g c.1.1 c.1.2 c.2.1 c.2.2).comp J0) Gm
 exact (UR c).preimage J1
lemma ZI (N:ℕ) (g i:U3 (Z8 N)) :Ji {pq:W×W | Zo N pq.1 pq.2 g i}:=by
 have c:B0 (fun p:W=>YU N p):=by unfold YU;exact (Gm.mul (Uk.comp (((Jr.mul (Gm.sub Jr)).mul Gm).div_const _))).add Gm
 have d:Ji {pq:W×W | ZC N pq.1 g}:=Gn (UE.comp (Gm.sub J0)) (c.comp J0)
 have e:Ji {pq:W×W | ZC N pq.2 i}:=Gn (UE.comp (Gm.sub J1)) (c.comp J1);exact d.inter e
lemma YQ {h:ℕ} (s t:W) (F:(U3 h)->(U3 h)->W) :B0 (fun z:U5 h=>F (Z1 s z.1) (Z1 t z.2)):=(UQ (fun c:(U3 h)×(U3 h)=>F c.1 c.2)).comp (((Zz s).comp J0).prodMk ((Zz t).comp J1))
set_option maxHeartbeats 800000 in
lemma Yj {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) (E:W->W->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->W) (hi:∀ a1 b1 a2 b2,B0 (fun pq:W×W=>E pq.1 pq.2 a1 b1 a2 b2)) {c1 c2 c3:W} (he:0<=c1) (hf:0<=c2) (hg:0<=c3) (hj:∀ ps qt:W,0<=ps->ps<=1->0<=qt->qt<=1->∑ a1:U3 (Z8 N),∑ b1:U3 (Z8 N),Z0 ps a1*Z0 qt b1*(∑ a2:U3 (Z8 N),∑ b2:U3 (Z8 N),Z0 ps a2*Z0 qt b2 * |E ps qt a1 b1 a2 b2|)<=min (Zg (Z8 N) c1 c2 c3 ps) (Zg (Z8 N) c1 c2 c3 (1-qt))) :
 let h:=Z8 N
 let c:=U7 h P Q
 let i:(U5 h)->(U5 h)->W:=fun d e=>if p=1 then ∫ t:W,E (Z3 P t) (Z3 Q t) (Z1 t d.1) (Z1 t d.2) (Z1 t e.1) (Z1 t e.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 d.1) (Z1 w.2 d.2) (Z1 w.1 e.1) (Z1 w.2 e.2)
 ∫⁻ d,∫⁻ e,ofReal |i d e| ∂c ∂c<=ofReal ((p*(1+(p-1)*2^p))*(c1*(2/(p*sqrt (h:W)))+c2*(2*sqrt (log (h:W)))+c3*(4*sqrt (h:W)/p))*(Z5 p P+Z5 p Q)):=by
 intro h c i;have o:=ZO E hi;have l:∀ s t:W,∫⁻ d,∫⁻ e,ofReal
  |E (Z3 P s) (Z3 Q t) (Z1 s d.1) (Z1 t d.2) (Z1 s e.1) (Z1 t e.2)|
  ∂c ∂c <=
  ofReal (min (Zg h c1 c2 c3 (Z3 P s)) (Zg h c1 c2 c3 (ZV Q t))):=by
  intro s t;have h3:∀ d:U5 h,∫⁻ e,ofReal
   |E (Z3 P s) (Z3 Q t) (Z1 s d.1) (Z1 t d.2) (Z1 s e.1) (Z1 t e.2)| ∂c =
   ofReal (∑ a2:U3 h,∑ b2:U3 h,Z0 (Z3 P s) a2*Z0 (Z3 Q t) b2* |E (Z3 P s) (Z3 Q t) (Z1 s d.1) (Z1 t d.2) a2 b2|):=by
   intro d;let F2:(U3 h)->(U3 h)->W:=fun a2 b2=> |E (Z3 P s) (Z3 Q t) (Z1 s d.1) (Z1 t d.2) a2 b2|;have h8:B0 (fun e:U5 h=>F2 (Z1 s e.1) (Z1 t e.2)):=YQ s t F2;have v:Integrable (fun e:U5 h=>F2 (Z1 s e.1) (Z1 t e.2)) c:=by
    let B:=∑ a2:U3 h,∑ b2:U3 h,F2 a2 b2;refine Ty h8.aestronglyMeasurable B (Uv fun e=>?_)
    rw[Gl,Js (B5 _)];refine Bh (Tn (f:=fun b2=>F2 (Z1 s e.1) b2) (fun _ _=>B5 _) (GP (Z1 t e.2))) ?_
    exact Tn (f:=fun a2=>∑ b2,F2 a2 b2) (fun _ _=>G9 fun _ _=>B5 _) (GP (Z1 s e.1))
   rw[<- Ue v (Uv fun _=>B5 _),Zq P Q s t F2];rfl
  simp_rw[h3];let F1:(U3 h)->(U3 h)->W:=fun a1 b1=>∑ a2:U3 h,∑ b2:U3 h,Z0 (Z3 P s) a2*Z0 (Z3 Q t) b2 * |E (Z3 P s) (Z3 Q t) a1 b1 a2 b2|;have j:∀ a1 b1,0<=F1 a1 b1:=fun a1 b1=>G9 fun a2 _=>G9 fun b2 _=>B1 (B1 (Z6 (Zf P s) (Zj P s) a2) (Z6 (Zf Q t) (Zj Q t) b2)) (B5 _);have h9:B0 (fun d:U5 h=>F1 (Z1 s d.1) (Z1 t d.2)):=YQ s t F1;have z:Integrable (fun d:U5 h=>F1 (Z1 s d.1) (Z1 t d.2)) c:=by
   let B:=∑ a1:U3 h,∑ b1:U3 h,F1 a1 b1;refine Ty h9.aestronglyMeasurable B (Uv fun d=>?_)
   rw[Gl,Js (j _ _)];refine Bh (Tn (f:=fun b1=>F1 (Z1 s d.1) b1) (fun _ _=>j _ _) (GP (Z1 t d.2))) ?_
   exact Tn (f:=fun a1=>∑ b1,F1 a1 b1) (fun _ _=>G9 fun _ _=>j _ _) (GP (Z1 s d.1))
  rw[<- Ue z (Uv fun _=>j _ _),Zq P Q s t F1];refine UL ?_
  rw[ZP Q t];exact hj (Z3 P s) (Z3 Q t) (Zf P s) (Zj P s) (Zf Q t) (Zj Q t)
 let ZZ:=(U5 h)×(U5 h)
 have h6:∀ {α:Type} [GT α] (μa:Bv α) [SigmaFinite μa] (Φ:ZZ->α->Z) (hΦm:B0 (GA Φ)) (g:α->Z) (htri:∀ d e,ofReal |i d e| <= ∫⁻ a,Φ (d,e) a ∂μa) (hpt_a:∀ᵐ a ∂μa,(∫⁻ z12,Φ z12 a ∂(c.prod c))<=g a),∫⁻ d,∫⁻ e,ofReal |i d e| ∂c ∂c<=∫⁻ a,g a ∂μa:=fun μa _ Φ hΦm g htri hpt_a=>
  calc ∫⁻ d,∫⁻ e,ofReal |i d e| ∂c ∂c
      <= ∫⁻ d,∫⁻ e,∫⁻ a,Φ (d,e) a ∂μa ∂c ∂c:=Jb fun d=>Jb fun e=>htri d e
    _=∫⁻ z12,∫⁻ a,Φ z12 a ∂μa ∂(c.prod c):=(Jc _ (Uh hΦm).aemeasurable).symm
    _=∫⁻ a,∫⁻ z12,Φ z12 a ∂(c.prod c) ∂μa:=UM hΦm.aemeasurable
    _<=∫⁻ a,g a ∂μa:=lintegral_mono_ae hpt_a
 rcases Ja hp with rfl | hp1
 . have ha:∀ d e,i d e=∫ t:W,E (Z3 P t) (Z3 Q t) (Z1 t d.1) (Z1 t d.2) (Z1 t e.1) (Z1 t e.2):=fun d e=>BO rfl
   let Φ:ZZ->W->Z:=fun z12 t=>ofReal
    |E (Z3 P t) (Z3 Q t) (Z1 t z12.1.1) (Z1 t z12.1.2) (Z1 t z12.2.1) (Z1 t z12.2.2)|
   have k:B0 (GA Φ):=by have n:B0 (fun q:ZZ×W=>((Z3 P q.2,Z3 Q q.2),((Z1 q.2 q.1.1.1,Z1 q.2 q.1.1.2),(Z1 q.2 q.1.2.1,Z1 q.2 q.1.2.2)))):=(((Z7 P).comp J1).prodMk ((Z7 Q).comp J1)).prodMk (((Z4.comp ((J0.comp (J0.comp J0)).prodMk J1)).prodMk (Z4.comp ((J1.comp (J0.comp J0)).prodMk J1))).prodMk ((Z4.comp ((J0.comp (J1.comp J0)).prodMk J1)).prodMk (Z4.comp ((J1.comp (J1.comp J0)).prodMk J1))));exact (UE.comp (o.comp n)).ennreal_ofReal
   refine Bh (h6 volume Φ k (fun t=>ofReal (min (Zg h c1 c2 c3 (Z3 P t)) (Zg h c1 c2 c3 (ZV Q t)))) (fun d e=>by
    rw[ha d e,<- UK];refine Bh (Ug _) (Jb fun t=>?_)
    simp only[Φ,UK];exact BI)
    (Uv fun t=>by
     rw[Jc (fun z12=>Φ z12 t) (k.comp (Jr.prodMk Gm)).aemeasurable]
     exact l t t)) ?_
   simpa using W1 P Q hP hQ hU.hh2 he hf hg
 . have ha:∀ d e,i d e=∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 d.1) (Z1 w.2 d.2) (Z1 w.1 e.1) (Z1 w.2 e.2):=fun d e=>BP hp1.ne'
   let T:Set (W×W):={w:W×W | w.1<w.2};let kw:W×W->W:=fun w=>p*(p-1)*(w.2-w.1)^(p-2);have hh:Ji T:=Gn J0 J1;let Φ:ZZ->(W×W)->Z:=fun z12 w=>ofReal (kw w* |E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 z12.1.1) (Z1 w.2 z12.1.2) (Z1 w.1 z12.2.1) (Z1 w.2 z12.2.2)|);have k:B0 (GA Φ):=(by have n:B0 (fun q:ZZ×(W×W)=>((Z3 P q.2.1,Z3 Q q.2.2),((Z1 q.2.1 q.1.1.1,Z1 q.2.2 q.1.1.2),(Z1 q.2.1 q.1.2.1,Z1 q.2.2 q.1.2.2)))):=(((Z7 P).comp (J0.comp J1)).prodMk ((Z7 Q).comp (J1.comp J1))).prodMk (((Z4.comp ((J0.comp (J0.comp J0)).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp (J0.comp J0)).prodMk (J1.comp J1)))).prodMk ((Z4.comp ((J0.comp (J1.comp J0)).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp (J1.comp J0)).prodMk (J1.comp J1)))));have hk:B0 (fun q:ZZ×(W×W)=>kw q.2):=Gm.mul (((J1.comp J1).sub (J0.comp J1)).pow_const _);exact (hk.mul (UE.comp (o.comp n))).ennreal_ofReal)
   refine Bh (h6 (volume.restrict T) Φ k (fun w=>ofReal (kw w*min (Zg h c1 c2 c3 (Z3 P w.1)) (Zg h c1 c2 c3 (ZV Q w.2)))) (fun d e=>by
    rw[ha d e,<- UK];refine Bh (Ug _) (Td hh (Uv fun w hw=>?_))
    have h4:0<=kw w:=B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[show w.1<w.2 from hw]) _)
    rw[UK,Bz,Js h4])
    (by
     filter_upwards [GN hh] with w hw
     have h4:0<=kw w:=B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[show w.1<w.2 from hw]) _);have hb:(∫⁻ z12,Φ z12 w ∂(c.prod c))=ofReal (kw w)*∫⁻ d,∫⁻ e,ofReal |E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 d.1) (Z1 w.2 d.2) (Z1 w.1 e.1) (Z1 w.2 e.2)| ∂c ∂c:=(by rw[Jc (fun z12=>Φ z12 w) (k.comp (Jr.prodMk Gm)).aemeasurable];simp_rw[Φ,TH h4];rw[<- To _ _ T9];exact GR fun d=>To _ _ T9)
     rw[hb,TH h4];exact UF (l w.1 w.2) BQ)) ?_
   exact XB hp1 P Q hP hQ hU.hh2 he hf hg
set_option maxHeartbeats 1200000 in
lemma VB {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let h9:=U7 h P Q
 let k:(U5 h)->(U5 h)->W:=fun z1 z2=>if p=1 then ∫ t:W,YN N (Z3 P t) (Z3 Q t) (Z1 t z1.1) (Z1 t z1.2) (Z1 t z2.1) (Z1 t z2.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*YN N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 z1.1) (Z1 w.2 z1.2) (Z1 w.1 z2.1) (Z1 w.2 z2.2)
 ∫⁻ z1,∫⁻ z2,ofReal |k z1 z2| ∂h9 ∂h9<=ofReal (8*2^p*(Z5 p P+Z5 p Q)*rate N):=by
 intro h h9 k;have hh:0<h:=J9 (by norm_num) hU.hh2;have hf:(0:W)<(h:W):=by exact_mod_cast hh
 let kh:Bv (U4 h):=U6 h P;let ki:Bv (U4 h):=U6 h Q;have kj:∀ z1:U5 h,∫⁻ z2,ofReal |k z1 z2| ∂h9<=ofReal (4*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W)):=by
  intro z1;let x1:=z1.1;let y1:=z1.2;let A:=Zl x1 y1;have hA:0<A:=ZW x1 y1;let e:W->W->Prop:=fun s t=>Zk (Z1 s x1) (Z1 t y1)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s x1) (Z1 t y1)/\YX N (Z1 s x1) (Z1 t y1);have q:∀ s t,e s t->Z3 Q t<Z3 P s:=fun s t ⟨_,hgood,hlin⟩=>by
   have k7:=(YH hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) hgood).1;have hMpos:0<Zv N (Z2 (Z1 s x1)) (Z2 (Z1 t y1)):=(by unfold Zv;have h1:0<=160*sqrt (Zr (Z2 (Z1 s x1)) (Z2 (Z1 t y1))*Zc N/(h:W)):=(by positivity);have h2:0<8000*Zc N/(h:W):=Bx (by linarith[hU.hL_ge]) hf;linarith)
   unfold YX at hlin;linarith[(BH.mp k7).2]
  have n:Ji {w:W×W | e w.1 w.2}:=by
   have k8:=ZO (fun ps qt a1 b1 _ _=>if Zk a1 b1/\Zo N ps qt a1 b1/\YX N a1 b1 then (1:W) else 0) (fun a1 b1 _ _=>by
    by_cases hc:Zk a1 b1/\YX N a1 b1
    . refine J3 ?_ Gm Gm
      convert ZI N a1 b1 using 1;ext pq;simp[hc.1,hc.2]
    . have:(fun pq:W×W=>if Zk a1 b1/\Zo N pq.1 pq.2 a1 b1/\YX N a1 b1 then (1:W) else 0)=fun _=>0:=by
       ext pq;rw[BP];intro h';exact hc ⟨h'.1,h'.2.2⟩
      rw[this];exact Gm)
   have k9:B0 (fun w:W×W=>((Z3 P w.1,Z3 Q w.2),((Z1 w.1 x1,Z1 w.2 y1),(Z1 w.1 x1,Z1 w.2 y1)))):=(((Z7 P).comp J0).prodMk ((Z7 Q).comp J1)).prodMk (((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1))).prodMk ((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1))))
   rw[show {w:W×W | e w.1 w.2}=(fun w:W×W=>if e w.1 w.2 then (1:W) else 0) ⁻¹' {1} by ext w;simp[e]];exact (k8.comp k9) (UR 1)
  let mP:=Zn P (1/2);let mQ:=Zn Q (1/2)
  let T:Set (W×W):={w:W×W | w.1<w.2};let kw:W×W->W:=fun w=>p*(p-1)*(w.2-w.1)^(p-2);let d:W->W->W:=fun a x=>if a<=x then 1 else 0;let mkG:(W×W->W)->W->W->W:=fun c m r=>if p=1 then ∫ t:W,(if e t t then d r (c (t,t))-d m (c (t,t)) else 0)
   else ∫ w in T,kw w*(if e w.1 w.2 then d r (c w)-d m (c w) else 0)
  let gX:=mkG Prod.fst mP;let gY:=mkG Prod.snd mQ;have h4:∀ (c:W×W->W) (m r a b:W),(∀ s t,(p=1->s=t)->(1<p->s<t)->e s t->d r (c (s,t))≠d m (c (s,t))->a<=s/\t<b)-> |mkG c m r| <= (max (b-a) 0)^p:=by
   intro c m r a b jm
   rcases Ja hp with rfl | hp1
   . simp only[mkG,↓reduceIte,Jl];let b':=max a b;have j4:Integrable ((Ico a b').indicator fun _:W=>(1:W)):=(TN (hs:=TP.ne)).integrable_indicator G3
     calc _<=∫ t:W,|(if e t t then d r (c (t,t))-d m (c (t,t)) else 0)|:=Us
       _<=∫ t:W,(Ico a b').indicator (fun _=>(1:W)) t:=by
           refine UT (Uv fun _=>B5 _) j4 (Uv fun t=>?_)
           by_cases ht:t∈Ico a b'
           . rw[Tq ht];dsimp only[d];split_ifs <;> norm_num
           . rw[UU ht];dsimp only
             by_cases hj:e t t
             . by_cases o:d r (c (t,t))=d m (c (t,t))
               . simp[hj,o]
               . exfalso;have ⟨h1,h2⟩:=jm t t (fun _=>rfl) (fun h=>absurd h (lt_irrefl 1)) hj o;exact ht ⟨h1,J9 h2 (JC _ _)⟩
             . simp[hj]
       _=b'-a:=by rw[TM G3,Gd,JS,BF,Gy,GJ,Tc (B9.mpr (JP _ _))]
       _=max (b-a) 0:=by
           dsimp only[b'];rcases Bj a b with h | h
           . rw[JD h,JQ (by linarith)]
           . rw[JQ h,Bn,JD (by linarith)]
   . simp only[mkG,BP hp1.ne']
     rcases le_or_gt b a with hba | hab
     . have kb:∀ w∈T,kw w*(if e w.1 w.2 then d r (c w)-d m (c w) else 0)=0:=by
        intro w hw
        by_cases l:e w.1 w.2
        . by_cases o:d r (c w)=d m (c w)
          . simp[l,o]
          . exfalso;have ⟨h1,h2⟩:=jm w.1 w.2 (fun h=>absurd h hp1.ne') (fun _=>hw) l o;have hl:w.1<w.2:=hw;linarith
        . simp[l]
       rw[setIntegral_eq_zero_of_forall_eq_zero kb,Bg];exact Gj (JC _ _) _
     . rw[JQ (B9.mpr hab.le)]
       let k0:Set (W×W):={w:W×W | a<=w.1/\w.1<w.2/\w.2<b};have hk:Ji k0:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have hz:=YO hp1 hab;have j5:IntegrableOn kw k0:=by
        refine⟨(Gm.mul ((J1.sub J0).pow_const _)).aestronglyMeasurable,?_⟩
        rw[HasFiniteIntegral,T1 hk (fun w hw=>Ts (B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[hw.2.1]) _))),hz];exact Ta
       calc _<=∫ w in T,|kw w*(if e w.1 w.2 then d r (c w)-d m (c w) else 0)|:=Us
         _<=∫ w in T,k0.indicator kw w:=by
             refine UT (Uv fun _=>B5 _) (j5.integrable_indicator hk).integrableOn ?_
             filter_upwards [GN (Gn J0 J1)] with w hw
             by_cases hm:w∈k0
             . have k1:0<=kw w:=B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[show w.1<w.2 from hw]) _);rw[Tq hm,Bz,Js k1]
               exact UZ k1 (by dsimp only[d];split_ifs <;> norm_num)
             . rw[UU hm]
               by_cases l:e w.1 w.2
               . by_cases o:d r (c w)=d m (c w)
                 . simp[l,o]
                 . exfalso;have ⟨h1,h2⟩:=jm w.1 w.2 (fun h=>absurd h hp1.ne') (fun _=>hw) l o;exact hm ⟨h1,hw,h2⟩
               . simp[l]
         _=(b-a)^p:=by
             rw[setIntegral_indicator hk,Set.inter_eq_right.mpr (fun w hw=>hw.2.1)];have js:∀ᵐ w ∂volume.restrict k0,0<=kw w:=by
               filter_upwards [GN hk] with w hw
               exact B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[hw.2.1]) _)
             have k2:=Ue j5 js;rw[hz] at k2;exact (ENNReal.ofReal_eq_ofReal_iff (Tf js) (Gj (B9.mpr hab.le) _)).mp k2
  have h5:∀ c m r,|mkG c m r| <= (2*A)^p:=fun c m r=>by
   have h0:=h4 c m r (-A) A (fun s t _ _ hA _=>ZD x1 y1 s t hA.1);rwa [show max (A - -A) 0=2*A by rw[show A - -A=2*A by ring,JQ (by linarith)]] at h0
  have jn:∀ (c:W×W->W),B0 c->∀ m,B0 (mkG c m):=fun c hc m=>by
   unfold mkG;split_ifs
   . refine Up (Ub (Measurable.stronglyMeasurable ?_))
     have j6:B0 (fun rw:W×W=>c (rw.2,rw.2)):=hc.comp (J1.prodMk J1);exact J3 (n.preimage (J1.prodMk J1)) ((J3 (Go J0 j6) Gm Gm).sub (J3 (Go Gm j6) Gm Gm)) Gm
   . refine Up (Ub (Measurable.stronglyMeasurable ?_))
     have hK:B0 (fun rw:W×(W×W)=>kw rw.2):=Gm.mul (((J1.comp J1).sub (J0.comp J1)).pow_const _);exact hK.mul (J3 (n.preimage J1) ((J3 (Go J0 (hc.comp J1)) Gm Gm).sub (J3 (Go Gm (hc.comp J1)) Gm Gm)) Gm)
  have kc:∀ (μ:Bv W) [Tj μ] (c:W×W->W),B0 c->∀ m,∫ r,mkG c m r ∂μ=if p=1 then ∫ t:W,(if e t t then Z3 μ (c (t,t))-d m (c (t,t)) else 0)
   else ∫ w in T,kw w*(if e w.1 w.2 then Z3 μ (c w)-d m (c w) else 0):=by
   intro μ _ c hc m;have jo:∀ s:W,∫ r,d r s ∂μ=Z3 μ s:=fun s=>by
    rw[show (fun r:W=>d r s)=(Iic s).indicator (fun _=>(1:W)) by ext r;simp[d,indicator],TM G6,Gd,JS,BF,Gy,Z3]
   have jp:∀ s:W,Integrable (fun r:W=>d r s) μ:=fun s=>Ty (J3 (Go Jr Gm) Gm Gm).aestronglyMeasurable
    1 (Uv fun r=>by rw[Gl];dsimp only[d];split_ifs <;> norm_num)
   rcases Ja hp with rfl | hp1
   . simp only[mkG,↓reduceIte]
     have he:Integrable (fun rt:W×W=>if e rt.2 rt.2 then d rt.1 (c (rt.2,rt.2))-d m (c (rt.2,rt.2)) else 0) (μ.prod volume):=by
      have j4:Integrable (fun rt:W×W=>(Ico (-A) A).indicator (fun _=>(1:W)) rt.2) (μ.prod volume):=(by simpa using (Gx (1:W):Integrable _ μ).mul_prod ((TN (hs:=TP.ne)).integrable_indicator G3));have j6:B0 (fun rt:W×W=>c (rt.2,rt.2)):=hc.comp (J1.prodMk J1);refine j4.mono' (J3 (n.preimage (J1.prodMk J1)) ((J3 (Go J0 j6) Gm Gm).sub (J3 (Go Gm j6) Gm Gm)) Gm).aestronglyMeasurable (Uv fun rt=>?_)
      rw[Gl]
      by_cases ht:rt.2∈Ico (-A) A
      . rw[Tq ht];dsimp only[d];split_ifs <;> norm_num
      . rw[UU ht,BP (fun h=>ht (ZD x1 y1 rt.2 rt.2 h.1)),Bg]
     rw[T2 he];refine Gc (Uv fun t=>?_)
     by_cases j7:e t t
     . simp only[BO j7];rw[JG (jp _) (Gx _),jo _,integral_const,Jv,Bu]
     . simp[j7]
   . simp only[mkG,BP hp1.ne']
     let S:Set (W×W):={w:W×W | -A<=w.1/\w.1<w.2/\w.2<A};have kl:Ji S:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have he:Integrable (fun rw:W×(W×W)=>kw rw.2*(if e rw.2.1 rw.2.2 then d rw.1 (c rw.2)-d m (c rw.2) else 0)) (μ.prod (volume.restrict T)):=by
      have j4:Integrable (fun rw:W×(W×W)=>S.indicator kw rw.2) (μ.prod (volume.restrict T)):=(by simpa using (Gx (1:W):Integrable _ μ).mul_prod ((ZG hp1 hA).1.integrable_indicator kl).integrableOn);have hK:B0 (fun rw:W×(W×W)=>kw rw.2):=Gm.mul (((J1.comp J1).sub (J0.comp J1)).pow_const _);refine j4.mono' (hK.mul (J3 (n.preimage J1) ((J3 (Go J0 (hc.comp J1)) Gm Gm).sub (J3 (Go Gm (hc.comp J1)) Gm Gm)) Gm)).aestronglyMeasurable ?_
      have ky:∀ᵐ rw ∂(μ.prod (volume.restrict T)),rw.2∈T:=by rw[UG ((Gn J0 J1).preimage J1)];exact Uv fun _=>GN (Gn J0 J1)
      filter_upwards [ky] with rw hrw
      have km:rw.2.1<rw.2.2:=hrw;rw[Gl]
      by_cases hm:rw.2∈S
      . have k1:0<=kw rw.2:=B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[km]) _);rw[Tq hm,Bz,Js k1]
        exact UZ k1 (by dsimp only[d];split_ifs <;> norm_num)
      . rw[UU hm,BP (fun h=>hm ⟨(ZD x1 y1 rw.2.1 rw.2.2 h.1).1,hrw,(ZD x1 y1 rw.2.1 rw.2.2 h.1).2⟩),Bs,Bg]
     rw[T2 he];refine Gc (Uv fun w=>?_)
     dsimp only;rw[TL];congr 1
     by_cases j8:e w.1 w.2
     . simp only[BO j8];rw[JG (jp _) (Gx _),jo _,integral_const,Jv,Bu]
     . simp[j8]
  have j0:∀ (μ:Bv W) [Tj μ] (c:W×W->W),B0 c->(∀ t,c (t,t)=t)->∀ (m:W) (z:U4 h),(h:W)⁻¹*∑ i:Fin h,(mkG c m (z i)-∫ r,mkG c m r ∂μ)=if p=1 then ∫ t:W,if e t t then Z2 (Z1 t z)-Z3 μ t else 0
   else ∫ w in T,kw w*(if e w.1 w.2 then Z2 (Z1 (c w) z)-Z3 μ (c w) else 0):=by
   intro μ _ c hc j6 m z;have h3:∀ r:W,(p=1->Integrable (fun t:W=>if e t t then d r (c (t,t))-d m (c (t,t)) else 0))/\(1<p->IntegrableOn (fun w:W×W=>kw w*(if e w.1 w.2 then d r (c w)-d m (c w) else 0)) T):=fun r=>ZY hp x1 y1 (F:=fun s t=>if e s t then d r (c (s,t))-d m (c (s,t)) else 0) (J3 n ((J3 (Go Gm hc) Gm Gm).sub (J3 (Go Gm hc) Gm Gm)) Gm)
    JM (fun _ _=>by dsimp only[d];split_ifs <;> norm_num) (fun _ _ hnot=>BP (fun h=>hnot h.1))
   have h6:(p=1->Integrable (fun t:W=>if e t t then Z3 μ (c (t,t))-d m (c (t,t)) else 0))/\(1<p->IntegrableOn (fun w:W×W=>kw w*(if e w.1 w.2 then Z3 μ (c w)-d m (c w) else 0)) T):=ZY hp x1 y1 (F:=fun s t=>if e s t then Z3 μ (c (s,t))-d m (c (s,t)) else 0) (J3 n (((Z7 μ).comp hc).sub (J3 (Go Gm hc) Gm Gm)) Gm)
    JM (fun s t=>by
     by_cases hA:e s t
     . rw[BO hA];have:=Zf μ (c (s,t));have:=Zj μ (c (s,t));dsimp only[d];split_ifs <;> rw[BH] <;> constructor <;> linarith
     . rw[BP hA];simp) (fun _ _ hnot=>BP (fun h=>hnot h.1))
   rw[kc μ c hc m]
   rcases Ja hp with rfl | hp1
   . simp only[mkG,↓reduceIte]
     have h1:∀ i:Fin h,(∫ t:W,if e t t then d (z i) (c (t,t))-d m (c (t,t)) else 0)-(∫ t:W,if e t t then Z3 μ (c (t,t))-d m (c (t,t)) else 0)=∫ t:W,if e t t then d (z i) t-Z3 μ t else 0:=fun i=>by
      rw[<- JG ((h3 (z i)).1 rfl) (h6.1 rfl)]
      exact Gc (Uv fun t=>by dsimp only;rw[j6 t];split_ifs <;> ring)
     simp_rw[h1]
     rw[<- TT _ fun i _=>((h3 (z i)).1 rfl |>.sub (h6.1 rfl)).congr (Uv fun t=>by simp only[Pi.sub_apply,j6 t];split_ifs <;> ring),<- TL]
     refine Gc (Uv fun t=>?_)
     by_cases j7:e t t
     . simp only[BO j7,d,UY,Gq,Gs,Gu,JH,Z2,Z1,Gb];field_simp[hf.ne']
     . simp[j7]
   . simp only[mkG,BP hp1.ne']
     have h1:∀ i:Fin h,(∫ w in T,kw w*(if e w.1 w.2 then d (z i) (c w)-d m (c w) else 0))-(∫ w in T,kw w*(if e w.1 w.2 then Z3 μ (c w)-d m (c w) else 0))=∫ w in T,kw w*(if e w.1 w.2 then d (z i) (c w)-Z3 μ (c w) else 0):=fun i=>by
      rw[<- JG ((h3 (z i)).2 hp1) (h6.2 hp1)]
      exact Gc (Uv fun w=>by dsimp only;split_ifs <;> ring)
     simp_rw[h1]
     rw[<- TT _ fun i _=>((h3 (z i)).2 hp1 |>.sub (h6.2 hp1)).congr (Uv fun w=>by simp only[Pi.sub_apply];split_ifs <;> ring),<- TL]
     refine Gc (Uv fun w=>?_)
     by_cases j8:e w.1 w.2
     . simp only[BO j8,d,<- J4,UY,Gq,Gs,Gu,JH,Z2,Z1,Gb];field_simp[hf.ne']
     . simp[j8]
  have jt:∀ z2:U5 h,k z1 z2=((h:W)⁻¹*∑ i:Fin h,(gX (z2.1 i)-∫ r,gX r ∂P))-((h:W)⁻¹*∑ j:Fin h,(gY (z2.2 j)-∫ r,gY r ∂Q)):=fun z2=>by
   have h7:∀ (μ:Bv W) [Tj μ] (c:W×W->W) (hc:B0 c) (z:U4 h),(p=1->Integrable (fun t:W=>if e t t then Z2 (Z1 (c (t,t)) z)-Z3 μ (c (t,t)) else 0))/\(1<p->IntegrableOn (fun w:W×W=>kw w*(if e w.1 w.2 then Z2 (Z1 (c w) z)-Z3 μ (c w) else 0)) T):=fun μ _ c hc z=>ZY hp x1 y1 (F:=fun s t=>if e s t then Z2 (Z1 (c (s,t)) z)-Z3 μ (c (s,t)) else 0) (J3 n (((UQ (fun a:U3 h=>Z2 a)).comp (Z4.comp (Gm.prodMk hc))).sub ((Z7 μ).comp hc)) Gm)
    JM (fun s t=>by
     by_cases hA:e s t
     . rw[BO hA];have:=Zh (Z1 (c (s,t)) z);have:=Zm (Z1 (c (s,t)) z)
       have:=Zf μ (c (s,t));have:=Zj μ (c (s,t));rw[BH];constructor <;> linarith
     . rw[BP hA];simp) (fun _ _ hnot=>BP (fun h=>hnot h.1))
   rw[j0 P Prod.fst J0 (fun _=>rfl) mP z2.1,j0 Q Prod.snd J1 (fun _=>rfl) mQ z2.2]
   rcases Ja hp with rfl | hp1
   . simp only[k,↓reduceIte];rw[<- JG ((h7 P Prod.fst J0 z2.1).1 rfl) ((h7 Q Prod.snd J1 z2.2).1 rfl)];refine Gc (Uv fun t=>?_)
     unfold YN;dsimp only;by_cases hj:e t t
     . rw[BO hj,BO hj];dsimp only[e] at hj;rw[BO hj];ring
     . rw[BP hj,BP hj];dsimp only[e] at hj;rw[BP hj];ring
   . simp only[k,BP hp1.ne'];rw[<- JG ((h7 P Prod.fst J0 z2.1).2 hp1) ((h7 Q Prod.snd J1 z2.2).2 hp1)];refine Gc (Uv fun w=>?_)
     unfold YN;dsimp only;by_cases l:e w.1 w.2
     . rw[BO l,BO l];dsimp only[e] at l;rw[BO l];ring
     . rw[BP l,BP l];dsimp only[e] at l;rw[BP l];ring
  let hg:W->W:=fun u=>2^(2*p)*(|Zn P u| ^ (2*p) + |Zn Q u| ^ (2*p) + |mP| ^ (2*p) + |mQ| ^ (2*p));have hn:∀ (a b:W),0<=a->0<=b->((a+b)^p)^2<=2^(2*p)*(a^(2*p)+b^(2*p)):=by
   intro a b ha hb;rw[<- G0 ((a+b)^p) 2,<- Jj (by linarith),show p*(2:ℕ)=2*p by ring]
   calc (a+b)^(2*p)<=(2*max a b)^(2*p):=
         TZ (by linarith) (by linarith[JP a b,JC a b]) (by linarith)
     _=2^(2*p)*(max a b)^(2*p):=Jn JN (Gi ha)
     _<=2^(2*p)*(a^(2*p)+b^(2*p)):=UF (by
         rcases Bj a b with hle | hle
         . rw[JD hle];linarith[Gj ha (2*p)]
         . rw[JQ hle];linarith[Gj hb (2*p)]) (Gj JN _)
  have hi:∀ {v u:W},|v| <= (if u<1/2 then (|mQ| + |Zn P u|)^p else (|Zn Q u| + |mP|)^p)->v^2<=hg u:=by
   intro v u hv;rw[<- BL v]
   by_cases hl:u<1/2
   . rw[BO hl] at hv;have kz:=Bh (Gw (B5 _) hv 2) (hn |mQ| |Zn P u| (B5 _) (B5 _));have js:0 <= |Zn Q u| ^ (2*p) + |mP| ^ (2*p):=B2 (Gj (B5 _) _) (Gj (B5 _) _);dsimp only[hg];nlinarith[Gj JN (2*p)]
   . rw[BP hl] at hv;have kz:=Bh (Gw (B5 _) hv 2) (hn |Zn Q u| |mP| (B5 _) (B5 _));have js:0 <= |Zn P u| ^ (2*p) + |mQ| ^ (2*p):=B2 (Gj (B5 _) _) (Gj (B5 _) _);dsimp only[hg];nlinarith[Gj JN (2*p)]
  have h8:∀ {x y z:W},x<=y->d x z≠d y z->x<=z/\¬ (y<=z):=by
   intro x y z q5 o;dsimp only[d] at o
   by_cases hx:x<=z
   . by_cases hy:y<=z;· exact absurd (by rw[BO hx,BO hy]) o
     . exact⟨hx,hy⟩
   . exact absurd (by rw[BP hx,BP (fun hy=>hx (q5.trans hy))]) o
  have je:∀ u∈Ioo (0:W) 1,(gX (Zn P u))^2<=hg u:=by
   intro u hu;refine hi ?_;split_ifs with hl
   . have ho:Zn P u<=mP:=YA P hu ⟨by norm_num,by norm_num⟩ hl.le;refine Bh (h4 Prod.fst mP (Zn P u) (Zn P u) mQ fun s t _ _ l o=>?_) (TZ (JC _ _) (BN (Bh (JL _) (By _ _)) (by positivity)) (by linarith))
     have ⟨h1,h2⟩:=h8 ho o;have jf:Z3 P s<1/2:=(by by_contra hge;push Not at hge;exact h2 ((ZM P ⟨by norm_num,by norm_num⟩ s).mpr hge));have kn:t < mQ:=(by by_contra hge;push Not at hge;exact (BJ.mpr (lt_trans (q s t l) jf)) ((ZM Q ⟨by norm_num,by norm_num⟩ t).mp hge));exact⟨h1,kn⟩
   . push Not at hl;have ho:mP<=Zn P u:=YA P ⟨by norm_num,by norm_num⟩ hu hl;refine Bh (h4 Prod.fst mP (Zn P u) mP (Zn Q u) fun s t _ _ l o=>?_) (TZ (JC _ _) (BN (Bh (JL _) (By _ _)) (by positivity)) (by linarith))
     have ⟨h1,h2⟩:=h8 ho (Ne.symm o);have jf:Z3 P s<u:=(by by_contra hge;push Not at hge;exact h2 ((ZM P hu s).mpr hge));have ko:t<Zn Q u:=(by by_contra hge;push Not at hge;exact (BJ.mpr (lt_trans (q s t l) jf)) ((ZM Q hu t).mp hge));exact⟨h1,ko⟩
  have jg:∀ u∈Ioo (0:W) 1,(gY (Zn Q u))^2<=hg u:=by
   intro u hu;refine hi ?_;split_ifs with hl
   . have ho:Zn Q u<=mQ:=YA Q hu ⟨by norm_num,by norm_num⟩ hl.le;refine Bh (h4 Prod.snd mQ (Zn Q u) (Zn P u) mQ fun s t _ _ l o=>?_) (TZ (JC _ _) (BN (Bh (JL _) (By _ _)) (by positivity)) (by linarith))
     have ⟨h1,h2⟩:=h8 ho o;exact⟨(ZM P hu s).mpr (Bi (J8 ((ZM Q hu t).mp h1) (q s t l))),lt_of_not_ge h2⟩
   . push Not at hl;have ho:mQ<=Zn Q u:=YA Q ⟨by norm_num,by norm_num⟩ hu hl;refine Bh (h4 Prod.snd mQ (Zn Q u) mP (Zn Q u) fun s t _ _ l o=>?_) (TZ (JC _ _) (BN (Bh (JL _) (By _ _)) (by positivity)) (by linarith))
     have ⟨h1,h2⟩:=h8 ho (Ne.symm o);exact⟨(ZM P ⟨by norm_num,by norm_num⟩ s).mpr (Bi (J8 ((ZM Q ⟨by norm_num,by norm_num⟩ t).mp h1) (q s t l))),lt_of_not_ge h2⟩
  obtain⟨kf,q6⟩:=YC hp P hP;obtain⟨kg,q7⟩:=YC hp Q hQ;have hmP_le:=XG hp P hP;have hmQ_le:=XG hp Q hQ;have ju:IntegrableOn hg (Ioo (0:W) 1):=(((kf.add kg).add (TN (hs:=TO.ne))).add (TN (hs:=TO.ne))).const_mul _;have jv:∫ u in Ioo (0:W) 1,hg u<=3*2^(2*p)*(Z5 p P^2+Z5 p Q^2):=(by have kp:IntegrableOn (fun u:W=>|Zn P u| ^ (2*p) + |Zn Q u| ^ (2*p)) (Ioo (0:W) 1):=kf.add kg;have q0:IntegrableOn (fun u:W=>|Zn P u| ^ (2*p) + |Zn Q u| ^ (2*p) + |mP| ^ (2*p)) (Ioo (0:W) 1):=kp.add (TN (hs:=TO.ne));dsimp only[hg];rw[TL,JF q0 (TN (hs:=TO.ne)),JF kp (TN (hs:=TO.ne)),JF kf kg,q6,q7,Gd,Gd,JS,JS,Gy,GK,Bo,Tc JM,BG,BG];have h2pos:0<=(2:W)^(2*p):=Gj JN _;nlinarith)
  have jq:∀ (μ:Bv W) [Tj μ] (g:W->W),B0 g->(∀ r,|g r| <= (2*A)^p)->(∀ u∈Ioo (0:W) 1,(g (Zn μ u))^2<=hg u)->∫ r,(g r)^2 ∂μ<=3*2^(2*p)*(Z5 p P^2+Z5 p Q^2):=fun μ _ g hgm k7 hgq=>by
   rw[show ∫ r,(g r)^2 ∂μ=∫ u in Ioo (0:W) 1,(g (Zn μ u))^2 by
    symm;rw[<- integral_map (Zx μ).aemeasurable (hgm.pow_const 2).aestronglyMeasurable,Wa μ]]
   refine Bh (Tx (Ty ((hgm.comp (Zx μ)).pow_const 2).aestronglyMeasurable (((2*A)^p)^2) (Uv fun u=>by
    rw[Gl,Js (Bd _),<- BL];exact Gw (B5 _) (k7 _) 2))
    ju G4 hgq) jv
  have jh:=jn Prod.fst J0 mP;have ji:=jn Prod.snd J1 mQ;have jj:=jq P gX jh (h5 Prod.fst mP) je;have jk:=jq Q gY ji (h5 Prod.snd mQ) jg;have kd:=YP hh P jh (Gj (by linarith) _) (h5 Prod.fst mP);have ke:=YP hh Q ji (Gj (by linarith) _) (h5 Prod.snd mQ);have j1:sqrt (3*2^(2*p)*(Z5 p P^2+Z5 p Q^2)/(h:W))<=2*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W):=by
   have h1:3*2^(2*p)*(Z5 p P^2+Z5 p Q^2)<=(2*2^p*(Z5 p P+Z5 p Q))^2:=by have k5:((2:W)^p)^2=2^(2*p):=(by rw[<- G0 ((2:W)^p) 2,<- Jj JN,Bl p];norm_num);rw[BC,BC,k5];have q1:=Zp p P;have q3:=Zp p Q;have k3:0<=(2:W)^(2*p):=Gj JN _;nlinarith[B1 k3 (Bd (Z5 p P)),B1 k3 (Bd (Z5 p Q)),B1 k3 (B1 q1 q3)]
   rw[Jp (by positivity)];refine UA (Bh (G1 h1) (le_of_eq (Jx (B1 (B1 JN (Gj JN _)) (B2 (Zp p P) (Zp p Q)))))) (Gk _)
  have kq:B0 (fun z2:U5 h=>ofReal |((h:W)⁻¹*∑ i:Fin h,(gX (z2.1 i)-∫ r,gX r ∂P))|):=(UE.comp (Gm.mul (T7 _ fun i _=>(jh.comp ((Tv i).comp J0)).sub Gm))).ennreal_ofReal;have q4:B0 (fun z2:U5 h=>ofReal |((h:W)⁻¹*∑ j:Fin h,(gY (z2.2 j)-∫ r,gY r ∂Q))|):=(UE.comp (Gm.mul (T7 _ fun j _=>(ji.comp ((Tv j).comp J1)).sub Gm))).ennreal_ofReal;have j2:0<=2*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W):=B3 (B1 (B1 JN (Gj JN _)) (B2 (Zp p P) (Zp p Q))) (Gk _)
  calc ∫⁻ z2,ofReal |k z1 z2| ∂h9
      <= ∫⁻ z2,(ofReal |((h:W)⁻¹*∑ i:Fin h,(gX (z2.1 i)-∫ r,gX r ∂P))| +ofReal |((h:W)⁻¹*∑ j:Fin h,(gY (z2.2 j)-∫ r,gY r ∂Q))|) ∂h9:=Jb fun z2=>by rw[jt z2,<- TI (B5 _) (B5 _)];exact UL (By _ _)
    _=(∫⁻ x2,ofReal |((h:W)⁻¹*∑ i:Fin h,(gX (x2 i)-∫ r,gX r ∂P))| ∂kh)+(∫⁻ y2,ofReal |((h:W)⁻¹*∑ j:Fin h,(gY (y2 j)-∫ r,gY r ∂Q))| ∂ki):=by rw[TJ kq];dsimp only[h9];rw[Jc _ kq.aemeasurable,Jc _ q4.aemeasurable];simp only[GS,JI,BF];rfl
    _<=ofReal (sqrt ((∫ r,(gX r)^2 ∂P)/(h:W)))+ofReal (sqrt ((∫ r,(gY r)^2 ∂Q)/(h:W))):=Ba kd ke
    _<=ofReal (2*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W))+ofReal (2*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W)):=Ba (UL (Bh (G1 (UA jj hf.le)) j1)) (UL (Bh (G1 (UA jk hf.le)) j1))
    _=ofReal (4*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W)):=by rw[<- TI j2 j2];congr 1;ring
 calc ∫⁻ z1,∫⁻ z2,ofReal |k z1 z2| ∂h9 ∂h9
     <= ∫⁻ _z1,ofReal (4*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W)) ∂h9:=Jb kj
   _=ofReal (4*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W)):=by rw[GS,JI,BF]
   _<=ofReal (8*2^p*(Z5 p P+Z5 p Q)*rate N):=by
       refine UL ?_
       have js:0<=4*2^p*(Z5 p P+Z5 p Q):=B1 (B1 (by norm_num) (Gj JN _)) (B2 (Zp p P) (Zp p Q));have hstep:=UF hU.hsqrt_h_rate js;linarith[show 4*2^p*(Z5 p P+Z5 p Q)*(1/sqrt (h:W))=4*2^p*(Z5 p P+Z5 p Q)/sqrt (h:W) by ring,show 4*2^p*(Z5 p P+Z5 p Q)*(2*rate N)=8*2^p*(Z5 p P+Z5 p Q)*rate N by ring]
end U4b2a
section U4b2b
open scoped Classical
lemma Yq (N:ℕ) (k l:U3 (Z8 N)) :B0 (fun pq:W×W=>Vp N pq.1 pq.2 k l):=by
 unfold Vp;refine T7 _ fun e _=>T7 _ fun g _=>?_
 have c:B0 (fun pq:W×W=>Z0 pq.1 e):=Finset.measurable_prod _ fun i _=>by cases e i <;> [exact Gm.sub J0;exact J0]
 have d:B0 (fun pq:W×W=>Z0 pq.2 g):=Finset.measurable_prod _ fun j _=>by cases g j <;> [exact Gm.sub J1;exact J1]
 exact (c.mul d).mul Gm
lemma XV (N:ℕ) (d e g i:U3 (Z8 N)) :B0 (fun pq:W×W=>Yx N pq.1 pq.2 d e g i):=by
 unfold Yx;by_cases c:Zk d e
 . simp[c]
 . simp[c];exact Gm.sub ((J0.sub J1).max Gm)
lemma Xb (N:ℕ) (d e g i:U3 (Z8 N)) :B0 (fun pq:W×W=>Yy N pq.1 pq.2 d e g i):=by
 unfold Yy;by_cases c:Zk d e
 . refine J3 ?_ (Gm.sub ((J0.sub J1).max Gm)) Gm
   convert (ZI N d e).compl using 1;ext pq;simp[c]
 . have:(fun pq:W×W=>if Zk d e/\¬ Zo N pq.1 pq.2 d e then Ze N d e g i-max (pq.1-pq.2) 0 else 0)=fun _=>0:=(by ext pq;simp[c]);rw[this];exact Gm
lemma XW (N:ℕ) (c d g i:U3 (Z8 N)) :B0 (fun pq:W×W=>YN N pq.1 pq.2 c d g i):=by
 unfold YN;by_cases e:Zk c d/\YX N c d
 . refine J3 ?_ (Gm.sub (J0.sub J1)) Gm
   convert ZI N c d using 1;ext pq;simp[e.1,e.2]
 . have:(fun pq:W×W=>if Zk c d/\Zo N pq.1 pq.2 c d/\YX N c d then Z2 g-Z2 i-(pq.1-pq.2) else 0)=fun _=>0:=by
    ext pq;rw[BP];intro j;exact e ⟨j.1,j.2.2⟩
   rw[this];exact Gm
lemma X0 (N:ℕ) (c d:U3 (Z8 N)) :B0 (fun pq:W×W=>Yp N pq.1 pq.2 c d):=by
 unfold Yp;by_cases e:Zk c d/\Zy N c d
 . refine J3 ?_ ((Yq N c d).sub ((J0.sub J1).max Gm)) Gm
   convert ZI N c d using 1;ext pq;simp[e.1,e.2]
 . have:(fun pq:W×W=>if Zk c d/\Zo N pq.1 pq.2 c d/\Zy N c d then Vp N pq.1 pq.2 c d-max (pq.1-pq.2) 0 else 0)=fun _=>0:=by
    ext pq;rw[BP];intro g;exact e ⟨g.1,g.2.2⟩
   rw[this];exact Gm
lemma XN (N:ℕ) (c d g i:U3 (Z8 N)) :B0 (fun pq:W×W=>YD N pq.1 pq.2 c d g i):=by
 unfold YD;by_cases e:Zk c d/\Zy N c d
 . refine J3 ?_ (Gm.sub (Yq N c d)) Gm
   convert (ZI N c d).inter (Go (Gm (a:=(3/8:W))) J1) using 1;ext pq;simp[e.1,e.2]
 . have:(fun pq:W×W=>if Zk c d/\Zo N pq.1 pq.2 c d/\Zy N c d/\(3/8:W)<=pq.2 then Ze N c d g i-Vp N pq.1 pq.2 c d else 0)=fun _=>0:=by
    ext pq;rw[BP];intro j;exact e ⟨j.1,j.2.2.1⟩
   rw[this];exact Gm
lemma XO (N:ℕ) (c d g i:U3 (Z8 N)) :B0 (fun pq:W×W=>YE N pq.1 pq.2 c d g i):=by
 unfold YE;by_cases e:Zk c d/\Zy N c d
 . refine J3 ?_ (Gm.sub (Yq N c d)) Gm
   convert (ZI N c d).inter (Gn J1 (Gm (a:=(3/8:W)))) using 1;ext pq;simp[e.1,e.2]
 . have:(fun pq:W×W=>if Zk c d/\Zo N pq.1 pq.2 c d/\Zy N c d/\pq.2<(3/8:W) then Ze N c d g i-Vp N pq.1 pq.2 c d else 0)=fun _=>0:=by
    ext pq;rw[BP];intro j;exact e ⟨j.1,j.2.2.1⟩
   rw[this];exact Gm
lemma VC {p:W} (hp:1<=p) {N:ℕ} (o:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let d:=U7 h P Q
 let c:(U5 h)->(U5 h)->W:=fun j k=>if p=1 then ∫ t:W,Yx N (Z3 P t) (Z3 Q t) (Z1 t j.1) (Z1 t j.2) (Z1 t k.1) (Z1 t k.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*Yx N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 j.1) (Z1 w.2 j.2) (Z1 w.1 k.1) (Z1 w.2 k.2)
 ∫⁻ j,∫⁻ k,ofReal |c j k| ∂d ∂d<=ofReal (16*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N):=by
 intro h d c;have q:=XV N;have s:∀ ps qt:W,0<=ps->ps<=1->0<=qt->qt<=1->∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yx N ps qt a1 b1 a2 b2|)<=min (Zg h 4 0 0 ps) (Zg h 4 0 0 (1-qt)):=by
  intro ps qt g h1 h2 h3;have l:∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yx N ps qt a1 b1 a2 b2|)=∑ a1:U3 h,∑ b1:U3 h,(if ¬ Zk a1 b1 then Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2* |Ze N a1 b1 a2 b2-max (ps-qt) 0|) else 0):=by
   refine Gp rfl fun a1 _=>Gp rfl fun b1 _=>?_
   by_cases e:Zk a1 b1
   . simp[Yx,e]
   . simp[Yx,e]
  rw[l];have v:=WA o g h1 h2 h3;unfold Zg;simp only[Br,Bp]
  exact Bh v (BM (UF (JO _ _) (by norm_num))
    (UF (JB _ _) (by norm_num)))
 refine Bh (Yj hp o P Q hP hQ (Yx N) q (by norm_num) BI BI s) ?_
 refine UL ?_
 have g:0<p:=by linarith
 have z:0<=1+(p-1)*2^p:=by have:0<=(p-1)*2^p:=B1 (by linarith) (Gj JN p);linarith
 have h0:0<=Z5 p P+Z5 p Q:=B2 Tb Tb;have n:p*(1+(p-1)*2^p)*(4*(2/(p*sqrt (h:W)))+0*(2*sqrt (log (h:W)))+0*(4*sqrt (h:W)/p))<=16*(1+(p-1)*2^p)*rate N:=(by have i:p*(1+(p-1)*2^p)*(4*(2/(p*sqrt (h:W)))+0*(2*sqrt (log (h:W)))+0*(4*sqrt (h:W)/p))=8*(1+(p-1)*2^p)*(1/sqrt (h:W)):=(by field_simp[g.ne'];ring);rw[i];have:=UF o.hsqrt_h_rate (B1 (by norm_num:(0:W)<=8) z);linarith)
 have hmul:=Uz n h0;linarith[show 16*(1+(p-1)*2^p)*rate N*(Z5 p P+Z5 p Q)=16*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N by ring]
lemma Vq {p:W} (hp:1<=p) {N:ℕ} (k:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let e:=U7 h P Q
 let c:(U5 h)->(U5 h)->W:=fun s _=>if p=1 then ∫ t:W,Yp N (Z3 P t) (Z3 Q t) (Z1 t s.1) (Z1 t s.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*Yp N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 s.1) (Z1 w.2 s.2)
 ∫⁻ s,∫⁻ z2,ofReal |c s z2| ∂e ∂e<=ofReal (28200000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N):=by
 intro h e c;have i:(0:W)<(h:W):=Zs k.hN3;have v:0<=Zc N:=by linarith[k.hL_ge]
 have hK1:(1:W)<=(YZ N:W):=by exact_mod_cast k.hK_ge
 let o:W:=138000*Zc N/(2*(YZ N:W)+1);let q:W:=3000*sqrt (Zc N/(h:W))/(2*(YZ N:W)+1);have h0:∀ a1 b1 (_a2 _b2:U3 h),B0 (fun pq:W×W=>Yp N pq.1 pq.2 a1 b1):=fun a1 b1 _ _=>X0 N a1 b1;have h3:∀ ps qt:W,0<=ps->ps<=1->0<=qt->qt<=1->∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yp N ps qt a1 b1|)<=min (Zg h o q 0 ps) (Zg h o q 0 (1-qt)):=by
  intro ps qt g h6 h7 h8;have z:∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yp N ps qt a1 b1|)=∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\Zo N ps qt a1 b1/\Zy N a1 b1 then Z0 ps a1*Z0 qt b1 * |Vp N ps qt a1 b1-max (ps-qt) 0| else 0):=by
   refine Gp rfl fun a1 _=>Gp rfl fun b1 _=>?_
   rw[ZN]
   by_cases hc:Zk a1 b1/\Zo N ps qt a1 b1/\Zy N a1 b1
   . simp[Yp,hc]
   . simp[Yp,hc]
  rw[z];exact W5 k g h6 h7 h8
 refine Bh (Yj hp k P Q hP hQ (fun ps qt a1 b1 _ _=>Yp N ps qt a1 b1) h0 (by positivity) (by positivity) BI h3) ?_
 refine UL ?_
 have g:0<p:=by linarith
 have l:(0:W)<2*(YZ N:W)+1:=by linarith
 have h4:0<=1+(p-1)*2^p:=by have:0<=(p-1)*2^p:=B1 (by linarith) (Gj JN p);linarith
 have h5:0<=Z5 p P+Z5 p Q:=B2 Tb Tb;have hterm1:o*(2/(p*sqrt (h:W)))<=27600000*rate N:=by
  have d:Zc N/sqrt (h:W)<=sqrt (Zc N/(h:W))*sqrt (log (h:W)):=by
   rw[Jp v,<- mul_div_right_comm];refine UA ?_ (Gk _)
   calc Zc N=sqrt (Zc N)*sqrt (Zc N):=(TC v).symm
     _<=sqrt (Zc N)*sqrt (log (h:W)):=UF (G1 k.hL_le_logh) (Gk _)
  have j:(1:W)/p<=1:=by rw[Bc g];exact hp
  calc o*(2/(p*sqrt (h:W)))
      = (276000/p)*((Zc N/sqrt (h:W))/(2*(YZ N:W)+1)):=by simp only[o];field_simp[g.ne',l.ne',(Jq.mpr i).ne'];ring
    _<=276000*((sqrt (Zc N/(h:W))*sqrt (log (h:W)))/(2*(YZ N:W)+1)):=by
          refine Bb ?_ (UA d l.le) (by positivity) (by norm_num)
          have:=UF j (by norm_num:(0:W)<=276000);linarith[show 276000*(1/p)=276000/p by ring]
    _<=276000*(100*rate N):=UF k.hbias_rate (by norm_num)
    _=27600000*rate N:=by ring
 have hterm2:q*(2*sqrt (log (h:W)))<=600000*rate N:=by
  calc q*(2*sqrt (log (h:W)))
      = 6000*(sqrt (Zc N/(h:W))*sqrt (log (h:W))/(2*(YZ N:W)+1)):=by simp only[q];ring
    _<=6000*(100*rate N):=UF k.hbias_rate (by norm_num)
    _=600000*rate N:=by ring
 have n:o*(2/(p*sqrt (h:W)))+q*(2*sqrt (log (h:W)))+0*(4*sqrt (h:W)/p)<=28200000*rate N:=by linarith
 have h1:=UF n (B1 g.le h4);have h2:=Uz h1 h5;linarith[show p*(1+(p-1)*2^p)*(28200000*rate N)*(Z5 p P+Z5 p Q)=28200000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N by ring]
lemma VD {p:W} (hp:1<=p) {N:ℕ} (k:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let j:=U7 h P Q
 let d:(U5 h)->(U5 h)->W:=fun z1 z2=>if p=1 then ∫ t:W,Yy N (Z3 P t) (Z3 Q t) (Z1 t z1.1) (Z1 t z1.2) (Z1 t z2.1) (Z1 t z2.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*Yy N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 z1.1) (Z1 w.2 z1.2) (Z1 w.1 z2.1) (Z1 w.2 z2.2)
 ∫⁻ z1,∫⁻ z2,ofReal |d z1 z2| ∂j ∂j<=ofReal (37000000000000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N):=by
 intro h j d;have c:(0:W)<(h:W):=Zs k.hN3;have e:0<log (N:W):=by linarith[k.hlog_ge]
 have h5:1<=Zc N:=by linarith[k.hL_ge]
 have hLH1:1<=log (h:W):=Bh h5 k.hL_le_logh;let s:W:=8010;let v:W:=25000000*(log (N:W))^(-12:W)*sqrt (log (h:W)/(h:W))+920*(log (N:W))^(-5:W)*sqrt (Zc N/(h:W));let z:W:=4500000000000/(h:W);have h6:=Xb N;have h7:∀ ps qt:W,0<=ps->ps<=1->0<=qt->qt<=1->∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yy N ps qt a1 b1 a2 b2|)<=min (Zg h s v z ps) (Zg h s v z (1-qt)):=by
  intro ps qt i he hf hg;have h4:∑ a1:U3 h,∑ b1:U3 h,Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2 * |Yy N ps qt a1 b1 a2 b2|)=∑ a1:U3 h,∑ b1:U3 h,(if Zk a1 b1/\¬ Zo N ps qt a1 b1 then Z0 ps a1*Z0 qt b1*(∑ a2:U3 h,∑ b2:U3 h,Z0 ps a2*Z0 qt b2* |Ze N a1 b1 a2 b2-max (ps-qt) 0|) else 0):=by
   refine Gp rfl fun a1 _=>Gp rfl fun b1 _=>?_
   by_cases hc:Zk a1 b1/\¬ Zo N ps qt a1 b1
   . simp[Yy,hc]
   . simp[Yy,hc]
  rw[h4];exact WB k i he hf hg
 refine Bh (Yj hp k P Q hP hQ (Yy N) h6 (by norm_num) (by positivity) (by positivity) h7) ?_
 refine UL ?_
 have i:0<p:=by linarith
 have h8:0<=1+(p-1)*2^p:=by have:0<=(p-1)*2^p:=B1 (by linarith) (Gj JN p);linarith
 have h9:0<=Z5 p P+Z5 p Q:=B2 Tb Tb;have g:(1:W)/p<=1:=by rw[Bc i];exact hp
 have ht1:s*(2/(p*sqrt (h:W)))<=32040*rate N:=by
  calc s*(2/(p*sqrt (h:W)))
      = (16020/p)*(1/sqrt (h:W)):=by simp only[s];field_simp[i.ne',(Jq.mpr c).ne'];ring
    _<=16020*(2*rate N):=by
        refine Bb ?_ k.hsqrt_h_rate (by positivity) (by norm_num)
        have:=UF g (by norm_num:(0:W)<=16020);linarith[show 16020*(1/p)=16020/p by ring]
    _=32040*rate N:=by ring
 have ht2:v*(2*sqrt (log (h:W)))<=50002000*rate N:=by
  have ha:50000000*(log (N:W))^(-12:W)*(sqrt (log (h:W)/(h:W))*sqrt (log (h:W)))<=50000000*rate N:=by
   have l:sqrt (log (h:W)/(h:W))*sqrt (log (h:W))=log (h:W)/sqrt (h:W):=(by rw[Jp (by linarith),TR,TC (by linarith)]);rw[l];have hd:log (h:W)<=(log (h:W))^2:=by nlinarith
   calc 50000000*(log (N:W))^(-12:W)*(log (h:W)/sqrt (h:W))
       <= 50000000*(log (N:W))^(-12:W)*((log (h:W))^2/sqrt (h:W)):=UF (UA hd (Gk _)) (B1 (by norm_num) (Gj e.le _))
     _=50000000*((log (N:W))^(-12:W)*(log (h:W))^2/sqrt (h:W)):=by ring
     _<=50000000*rate N:=UF k.hbad_rate (by norm_num)
  have hb:1840*(log (N:W))^(-5:W)*(sqrt (Zc N/(h:W))*sqrt (log (h:W)))<=1840*rate N:=by
   have l:sqrt (Zc N/(h:W))*sqrt (log (h:W))<=Zc N*sqrt (log (h:W))/sqrt (h:W):=by
    rw[Jp (by linarith),TR];refine UA (Uz ?_ (Gk _)) (Gk _)
    have:=Jw (show 0<=Zc N by linarith);nlinarith[Gk (Zc N)]
   calc 1840*(log (N:W))^(-5:W)*(sqrt (Zc N/(h:W))*sqrt (log (h:W)))
       <= 1840*((log (N:W))^(-5:W)*Zc N*sqrt (log (h:W))/sqrt (h:W)):=by have:=UF l (B1 (by norm_num:(0:W)<=1840) (Gj e.le (-5:W)));linarith[show 1840*(log (N:W))^(-5:W)*(Zc N*sqrt (log (h:W))/sqrt (h:W))=1840*((log (N:W))^(-5:W)*Zc N*sqrt (log (h:W))/sqrt (h:W)) by ring]
     _<=1840*rate N:=UF k.hbad_R_rate (by norm_num)
  have n:0<=rate N:=Gk _;have o:v*(2*sqrt (log (h:W)))=50000000*(log (N:W))^(-12:W)*(sqrt (log (h:W)/(h:W))*sqrt (log (h:W)))+1840*(log (N:W))^(-5:W)*(sqrt (Zc N/(h:W))*sqrt (log (h:W))):=(by simp only[v];ring);linarith
 have ht3:z*(4*sqrt (h:W)/p)<=36000000000000*rate N:=by
  have o:z*(4*sqrt (h:W)/p)=(18000000000000/p)*(1/sqrt (h:W)):=by simp only[z];have l:sqrt (h:W)*sqrt (h:W)=(h:W):=TC c.le;field_simp[i.ne',c.ne',(Jq.mpr c).ne'];linarith
  rw[o]
  calc (18000000000000/p)*(1/sqrt (h:W))
      <= 18000000000000*(2*rate N):=by
        refine Bb ?_ k.hsqrt_h_rate (by positivity) (by norm_num)
        have:=UF g (by norm_num:(0:W)<=18000000000000);linarith[show 18000000000000*(1/p)=18000000000000/p by ring]
    _=36000000000000*rate N:=by ring
 have n:0<=rate N:=Gk _;have q:s*(2/(p*sqrt (h:W)))+v*(2*sqrt (log (h:W)))+z*(4*sqrt (h:W)/p)<=37000000000000*rate N:=by linarith
 have h1:=UF q (B1 i.le h8);have h2:=Uz h1 h9;linarith[show p*(1+(p-1)*2^p)*(37000000000000*rate N)*(Z5 p P+Z5 p Q)=37000000000000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N by ring]
lemma Wc {p a b:W} (hp:1<p) (n:a<b) :(∫⁻ s in Ioo a b,ofReal (p*(p-1)*(b-s)^(p-2))=ofReal (p*(b-a)^(p-1)))/\(∫⁻ t in Ioo a b,ofReal (p*(p-1)*(t-a)^(p-2))=ofReal (p*(b-a)^(p-1))):=by
 have c:∀ L:W,0<L->∫⁻ u in Ioo (0:W) L,ofReal (p*(p-1)*u^(p-2))=ofReal (p*L^(p-1)):=by
  intro L q;have j:(-1:W)<p-2:=(by linarith);have e:IntegrableOn (fun u:W=>u^(p-2)) (Ioc 0 L):=(U9 j).1;have k:IntegrableOn (fun u:W=>p*(p-1)*u^(p-2)) (Ioc 0 L):=e.const_mul (p*(p-1));have g:∫ u in Ioc (0:W) L,p*(p-1)*u^(p-2)=p*L^(p-1):=(by rw[<- Um q.le,Uf,integral_rpow (Or.inl j),show p-2+1=p-1 by ring,GZ (by linarith:p-1≠0),Bo];field_simp[(show p-1≠0 by linarith)])
  rw[UB Ioo_ae_eq_Ioc,
   <- Ue k (by
    filter_upwards [GN G7] with u hu
    exact B1 (B1 (by linarith) (by linarith)) (Gj hu.1.le _)),
   g]
 have l:0<b-a:=BB.mpr n;constructor
 . have i:TY (fun u:W=>b-u) (volume:Bv W) volume:=Measure.measurePreserving_sub_left volume b;have o:B0 (fun s:W=>(Ioo a b).indicator (fun x=>ofReal (p*(p-1)*(b-x)^(p-2))) s):=(Gm.mul ((Gm.sub Jr).pow_const _)).ennreal_ofReal.indicator G4;rw[<- Tw G4,<- i.lintegral_comp o]
   have d:(fun u:W=>(Ioo a b).indicator (fun x=>ofReal (p*(p-1)*(b-x)^(p-2))) (b-u))=(Ioo (0:W) (b-a)).indicator (fun u=>ofReal (p*(p-1)*u^(p-2))):=by
    ext u;simp only[indicator,JT,sub_sub_cancel]
    by_cases hu:0<u/\u<b-a
    . rw[BO ⟨by linarith,by linarith⟩,BO hu]
    . rw[BP (fun h=>hu ⟨by linarith,by linarith⟩),BP hu]
   rw[d,Tw G4];exact c (b-a) l
 . have i:TY (fun u:W=>u+a) (volume:Bv W) volume:=measurePreserving_add_right volume a;have o:B0 (fun t:W=>(Ioo a b).indicator (fun x=>ofReal (p*(p-1)*(x-a)^(p-2))) t):=(Gm.mul ((Jr.sub Gm).pow_const _)).ennreal_ofReal.indicator G4;rw[<- Tw G4,<- i.lintegral_comp o]
   have d:(fun u:W=>(Ioo a b).indicator (fun x=>ofReal (p*(p-1)*(x-a)^(p-2))) (u+a))=(Ioo (0:W) (b-a)).indicator (fun u=>ofReal (p*(p-1)*u^(p-2))):=by
    ext u;simp only[indicator,JT,add_sub_cancel_right]
    by_cases hu:0<u/\u<b-a
    . rw[BO ⟨by linarith,by linarith⟩,BO hu]
    . rw[BP (fun h=>hu ⟨by linarith,by linarith⟩),BP hu]
   rw[d,Tw G4];exact c (b-a) l
lemma ZB :B0 (fun pq:W×W=>Z9 (Za pq.1 pq.2)):=by
 have e:(fun pq:W×W=>Z9 (Za pq.1 pq.2))=fun pq:W×W=>if 0<pq.1*(1-pq.1)/\0<pq.2*(1-pq.2) then (min pq.1 pq.2-pq.1*pq.2)/sqrt (pq.1*(1-pq.1)*(pq.2*(1-pq.2)))
  else 0:=by
  ext ⟨p1,p2⟩;unfold Z9;rw[ZR,ZL];rfl
 rw[e];have c:B0 (fun pq:W×W=>pq.1*(1-pq.1)):=J0.mul (Gm.sub J0);have d:B0 (fun pq:W×W=>pq.2*(1-pq.2)):=J1.mul (Gm.sub J1)
 refine J3 ((Gn Gm c).inter (Gn Gm d)) (((J0.min J1).sub (J0.mul J1)).div (Uk.comp (c.mul d)))
  Gm
set_option maxHeartbeats 1200000 in
lemma Wf {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (E:W->W->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->(U3 (Z8 N))->W) (z:B0 (fun q:((W×W)×(((U3 (Z8 N))×(U3 (Z8 N)))×((U3 (Z8 N))×(U3 (Z8 N)))))=>E q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2)) (R:(U5 (Z8 N))->W->W->Prop) [∀ z1 s t,Decidable (R z1 s t)] (hn:B0 (fun q:((U5 (Z8 N))×(W×W))=>if R q.1 q.2.1 q.2.2 then (1:Z) else 0)) (l:W->W->W) (hu:B0 (GA l)) (hb:∀ z1 s1 t1 s2 t2,|∫ z2,E (Z3 P s1) (Z3 Q t1) (Z1 s1 z1.1) (Z1 t1 z1.2) (Z1 s1 z2.1) (Z1 t1 z2.2)*E (Z3 P s2) (Z3 Q t2) (Z1 s2 z1.1) (Z1 t2 z1.2) (Z1 s2 z2.1) (Z1 t2 z2.2) ∂(U7 (Z8 N) P Q)| <=if R z1 s1 t1/\R z1 s2 t2 then 4*(6:W)^(4*YZ N)*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *l (Z3 P s1) (Z3 Q t1)*l (Z3 P s2) (Z3 Q t2) else 0) {k:Type} [GT k] (ν:Bv k) [SigmaFinite ν] (c d j:k->W) (n:B0 c) (o:B0 d) (hc:B0 j) (h0:Set k) (w:Ji h0) (hd:∀ᵐ ω ∂ν,ω∈h0) (hv:∀ ω∈h0,0<=j ω) (h4:(U5 (Z8 N))->k->W) (B:(U5 (Z8 N))->W) (v:∀ z1,Integrable (h4 z1) ν) (he:∀ z1 ω,0<=h4 z1 ω) (x:∀ z1 (z2:U5 (Z8 N)) ω,ω∈h0-> |j ω*E (Z3 P (c ω)) (Z3 Q (d ω)) (Z1 (c ω) z1.1) (Z1 (d ω) z1.2) (Z1 (c ω) z2.1) (Z1 (d ω) z2.2)| <= h4 z1 ω) (hf:∀ z1,∫ ω,h4 z1 ω ∂ν<=B z1) (h8:(U5 (Z8 N))->(U5 (Z8 N))->W) (h9:∀ z1 z2,h8 z1 z2=∫ ω,j ω*E (Z3 P (c ω)) (Z3 Q (d ω)) (Z1 (c ω) z1.1) (Z1 (d ω) z1.2) (Z1 (c ω) z2.1) (Z1 (d ω) z2.2) ∂ν) :B0 (GA h8)/\(∫⁻ z1,∫⁻ z2,ofReal ((h8 z1 z2)^2) ∂(U7 (Z8 N) P Q) ∂(U7 (Z8 N) P Q)<=∫⁻ ω1,∫⁻ ω2,(∫⁻ z1,(if R z1 (c ω1) (d ω1)/\R z1 (c ω2) (d ω2) then (1:Z) else 0) ∂(U7 (Z8 N) P Q))*ofReal (j ω1*j ω2*(4*(6:W)^(4*YZ N)*max |Z9 (Za (Z3 P (c ω1)) (Z3 P (c ω2)))| |Z9 (Za (Z3 Q (d ω1)) (Z3 Q (d ω2)))| *l (Z3 P (c ω1)) (Z3 Q (d ω1))*l (Z3 P (c ω2)) (Z3 Q (d ω2)))) ∂ν ∂ν):=by
 let h:=Z8 N;let K:=YZ N;let g:=U7 h P Q;let i:(U5 h)->(U5 h)->W:=fun z1 z2=>∫ ω,j ω*E (Z3 P (c ω)) (Z3 Q (d ω)) (Z1 (c ω) z1.1) (Z1 (d ω) z1.2) (Z1 (c ω) z2.1) (Z1 (d ω) z2.2) ∂ν;have hz:h8=i:=funext fun z1=>funext fun z2=>h9 z1 z2;rw[hz];have h5:B0 (fun q:(((U5 h)×(U5 h))×k)=>((Z3 P (c q.2),Z3 Q (d q.2)),((Z1 (c q.2) q.1.1.1,Z1 (d q.2) q.1.1.2),(Z1 (c q.2) q.1.2.1,Z1 (d q.2) q.1.2.2)))):=(((Z7 P).comp (n.comp J1)).prodMk ((Z7 Q).comp (o.comp J1))).prodMk (((Z4.comp ((J0.comp (J0.comp J0)).prodMk (n.comp J1))).prodMk (Z4.comp ((J1.comp (J0.comp J0)).prodMk (o.comp J1)))).prodMk ((Z4.comp ((J0.comp (J1.comp J0)).prodMk (n.comp J1))).prodMk (Z4.comp ((J1.comp (J1.comp J0)).prodMk (o.comp J1)))));have h3:B0 (GA i):=Up (Ub ((hc.comp J1).mul (z.comp h5)).stronglyMeasurable);refine⟨h3,?_⟩
 let Φ:k×k->W:=fun e=>j e.1*j e.2*(4*(6:W)^(4*K)*max |Z9 (Za (Z3 P (c e.1)) (Z3 P (c e.2)))| |Z9 (Za (Z3 Q (d e.1)) (Z3 Q (d e.2)))| *l (Z3 P (c e.1)) (Z3 Q (d e.1))*l (Z3 P (c e.2)) (Z3 Q (d e.2)));have ho:B0 Φ:=(by have hw:B0 (fun e:k×k=>|Z9 (Za (Z3 P (c e.1)) (Z3 P (c e.2)))|):=UE.comp (ZB.comp (((Z7 P).comp (n.comp J0)).prodMk ((Z7 P).comp (n.comp J1))));have hx:B0 (fun e:k×k=>|Z9 (Za (Z3 Q (d e.1)) (Z3 Q (d e.2)))|):=UE.comp (ZB.comp (((Z7 Q).comp (o.comp J0)).prodMk ((Z7 Q).comp (o.comp J1))));have j0:B0 (fun e:k×k=>l (Z3 P (c e.1)) (Z3 Q (d e.1))):=hu.comp (((Z7 P).comp (n.comp J0)).prodMk ((Z7 Q).comp (o.comp J0)));have j1:B0 (fun e:k×k=>l (Z3 P (c e.2)) (Z3 Q (d e.2))):=hu.comp (((Z7 P).comp (n.comp J1)).prodMk ((Z7 Q).comp (o.comp J1)));exact ((hc.comp J0).mul (hc.comp J1)).mul (((Gm.mul (hw.max hx)).mul j0).mul j1))
 have hg:∀ᵐ e ∂(ν.prod ν),e.1∈h0/\e.2∈h0:=(UG ((w.preimage J0).inter (w.preimage J1))).mpr (by
  filter_upwards [hd] with w1 hw1;filter_upwards [hd] with w2 hw2;exact⟨hw1,hw2⟩)
 have hy:∀ z1:U5 h,∫⁻ z2,ofReal ((i z1 z2)^2) ∂g<=∫⁻ e:k×k,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0)*ofReal (Φ e) ∂(ν.prod ν):=by
  intro z1;have h6:∀ z2,|i z1 z2| <= B z1:=fun z2=>
   calc |∫ ω,_ ∂ν| <= ∫ ω,|_| ∂ν:=Us
     _<=∫ ω,h4 z1 ω ∂ν:=UT (Uv fun _=>B5 _) (v z1) (by filter_upwards [hd] with ω hω;exact x z1 z2 ω hω)
     _<=B z1:=hf z1
  have hh:Integrable (fun z2=>(i z1 z2)^2) g:=Ty ((h3.comp (Gm.prodMk Jr)).pow_const 2).aestronglyMeasurable ((B z1)^2) (Uv fun z2=>by
   rw[Gl,Js (Bd _),<- BL]
   exact Gw (B5 _) (h6 z2) 2)
  have hk:∀ z2,(i z1 z2)^2=∫ e:k×k,(j e.1*E (Z3 P (c e.1)) (Z3 Q (d e.1)) (Z1 (c e.1) z1.1) (Z1 (d e.1) z1.2) (Z1 (c e.1) z2.1) (Z1 (d e.1) z2.2))*(j e.2*E (Z3 P (c e.2)) (Z3 Q (d e.2)) (Z1 (c e.2) z1.1) (Z1 (d e.2) z1.2) (Z1 (c e.2) z2.1) (Z1 (d e.2) z2.2))
   ∂(ν.prod ν):=fun z2=>by dsimp only[i];rw[sq,<- integral_prod_mul]
  have h7:Integrable (fun q:(U5 h)×(k×k)=>(j q.2.1*E (Z3 P (c q.2.1)) (Z3 Q (d q.2.1)) (Z1 (c q.2.1) z1.1) (Z1 (d q.2.1) z1.2) (Z1 (c q.2.1) q.1.1) (Z1 (d q.2.1) q.1.2))*(j q.2.2*E (Z3 P (c q.2.2)) (Z3 Q (d q.2.2)) (Z1 (c q.2.2) z1.1) (Z1 (d q.2.2) z1.2) (Z1 (c q.2.2) q.1.1) (Z1 (d q.2.2) q.1.2))) (g.prod (ν.prod ν)):=by
   have hp:Integrable (fun q:(U5 h)×(k×k)=>h4 z1 q.2.1*h4 z1 q.2.2) (g.prod (ν.prod ν)):=(by simpa using (Gx (1:W):Integrable _ g).mul_prod ((v z1).mul_prod (v z1)));have j2:B0 (fun q:(U5 h)×(k×k)=>j q.2.1*E (Z3 P (c q.2.1)) (Z3 Q (d q.2.1)) (Z1 (c q.2.1) z1.1) (Z1 (d q.2.1) z1.2) (Z1 (c q.2.1) q.1.1) (Z1 (d q.2.1) q.1.2)):=(hc.comp (J0.comp J1)).mul (z.comp (h5.comp ((Gm.prodMk J0).prodMk (J0.comp J1))));have j3:B0 (fun q:(U5 h)×(k×k)=>j q.2.2*E (Z3 P (c q.2.2)) (Z3 Q (d q.2.2)) (Z1 (c q.2.2) z1.1) (Z1 (d q.2.2) z1.2) (Z1 (c q.2.2) q.1.1) (Z1 (d q.2.2) q.1.2)):=(hc.comp (J1.comp J1)).mul (z.comp (h5.comp ((Gm.prodMk J0).prodMk (J1.comp J1))));refine hp.mono' (j2.mul j3).aestronglyMeasurable ?_
   have j4:∀ᵐ q ∂(g.prod (ν.prod ν)),q.2.1∈h0/\q.2.2∈h0:=(UG ((w.preimage (J0.comp J1)).inter (w.preimage (J1.comp J1)))).mpr (Uv fun _=>hg)
   filter_upwards [j4] with q ⟨hq1,hq2⟩
   rw[Gl,Bz];exact Bb (x z1 q.1 q.2.1 hq1) (x z1 q.1 q.2.2 hq2) (B5 _) (he z1 q.2.1)
  rw[<- Ue hh (Uv fun _=>Bd _)];have hq:(∫ z2,(i z1 z2)^2 ∂g)=∫ e:k×k,∫ z2,(j e.1*E (Z3 P (c e.1)) (Z3 Q (d e.1)) (Z1 (c e.1) z1.1) (Z1 (d e.1) z1.2) (Z1 (c e.1) z2.1) (Z1 (d e.1) z2.2))*(j e.2*E (Z3 P (c e.2)) (Z3 Q (d e.2)) (Z1 (c e.2) z1.1) (Z1 (d e.2) z1.2) (Z1 (c e.2) z2.1) (Z1 (d e.2) z2.2))
   ∂g ∂(ν.prod ν):=by simp_rw[hk];exact T2 h7
  rw[hq]
  calc ofReal (∫ e,∫ z2,_ ∂g ∂(ν.prod ν))
      <= ofReal |∫ e,∫ z2,_ ∂g ∂(ν.prod ν)|:=UL (JL _)
    _=‖∫ e,∫ z2,_ ∂g ∂(ν.prod ν)‖ₑ:=by rw[UK]
    _<=∫⁻ e,‖∫ z2,_ ∂g‖ₑ ∂(ν.prod ν):=Ug _
    _<=∫⁻ e,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0)*ofReal (Φ e) ∂(ν.prod ν):=by
        refine lintegral_mono_ae ?_
        filter_upwards [hg] with e ⟨hw1,hw2⟩
        rw[UK];have hi:0<=j e.1*j e.2:=B1 (hv e.1 hw1) (hv e.2 hw2);have hr:(∫ z2,(j e.1*E (Z3 P (c e.1)) (Z3 Q (d e.1)) (Z1 (c e.1) z1.1) (Z1 (d e.1) z1.2) (Z1 (c e.1) z2.1) (Z1 (d e.1) z2.2))*(j e.2*E (Z3 P (c e.2)) (Z3 Q (d e.2)) (Z1 (c e.2) z1.1) (Z1 (d e.2) z1.2) (Z1 (c e.2) z2.1) (Z1 (d e.2) z2.2)) ∂g)=(j e.1*j e.2)*∫ z2,E (Z3 P (c e.1)) (Z3 Q (d e.1)) (Z1 (c e.1) z1.1) (Z1 (d e.1) z1.2) (Z1 (c e.1) z2.1) (Z1 (d e.1) z2.2)*E (Z3 P (c e.2)) (Z3 Q (d e.2)) (Z1 (c e.2) z1.1) (Z1 (d e.2) z1.2) (Z1 (c e.2) z2.1) (Z1 (d e.2) z2.2) ∂g:=(by rw[<- TL];refine Gc (Uv fun _=>by ring));rw[hr,Bz,Js hi];have hl:=hb z1 (c e.1) (d e.1) (c e.2) (d e.2)
        by_cases hm:R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2)
        . rw[BO hm,BG];rw[BO hm] at hl;exact UL (UF hl hi)
        . rw[BP hm,Br];rw[BP hm] at hl;have:=UF hl hi;rw[Bs] at this;exact Bh (UL this) (by simp)
 have y:B0 (fun q:(U5 h)×(k×k)=>(if R q.1 (c q.2.1) (d q.2.1)/\R q.1 (c q.2.2) (d q.2.2) then (1:Z) else 0)*ofReal (Φ q.2)):=by
  have j5:B0 (fun q:(U5 h)×(k×k)=>if R q.1 (c q.2.1) (d q.2.1) then (1:Z) else 0):=hn.comp (J0.prodMk ((n.comp (J0.comp J1)).prodMk (o.comp (J0.comp J1))));have j6:B0 (fun q:(U5 h)×(k×k)=>if R q.1 (c q.2.2) (d q.2.2) then (1:Z) else 0):=hn.comp (J0.prodMk ((n.comp (J1.comp J1)).prodMk (o.comp (J1.comp J1))))
  have hj:(fun q:(U5 h)×(k×k)=>(if R q.1 (c q.2.1) (d q.2.1)/\R q.1 (c q.2.2) (d q.2.2) then (1:Z) else 0)*ofReal (Φ q.2))=fun q=>((if R q.1 (c q.2.1) (d q.2.1) then (1:Z) else 0)*(if R q.1 (c q.2.2) (d q.2.2) then (1:Z) else 0))*ofReal (Φ q.2):=by ext q;by_cases h1:R q.1 (c q.2.1) (d q.2.1) <;> by_cases h2:R q.1 (c q.2.2) (d q.2.2) <;> simp[h1,h2]
  rw[hj];exact (j5.mul j6).mul (ho.comp J1).ennreal_ofReal
 calc ∫⁻ z1,∫⁻ z2,ofReal ((i z1 z2)^2) ∂g ∂g
     <= ∫⁻ z1,∫⁻ e,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0)*ofReal (Φ e) ∂(ν.prod ν) ∂g:=Jb hy
   _=∫⁻ e,∫⁻ z1,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0)*ofReal (Φ e) ∂g ∂(ν.prod ν):=UM y.aemeasurable
   _=∫⁻ e,(∫⁻ z1,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0) ∂g)*ofReal (Φ e) ∂(ν.prod ν):=GR fun e=>Tp _ _ T9
   _=∫⁻ ω1,∫⁻ ω2,(∫⁻ z1,(if R z1 (c ω1) (d ω1)/\R z1 (c ω2) (d ω2) then (1:Z) else 0) ∂g)*ofReal (Φ (ω1,ω2)) ∂ν ∂ν:=by have ht:(fun e:k×k=>∫⁻ z1,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0)*ofReal (Φ e) ∂g)=fun e:k×k=>(∫⁻ z1,(if R z1 (c e.1) (d e.1)/\R z1 (c e.2) (d e.2) then (1:Z) else 0) ∂g)*ofReal (Φ e):=funext fun e=>Tp _ _ T9;exact Jc _ (ht ▸ Ul y).aemeasurable
set_option maxHeartbeats 1200000 in
lemma X3 {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (j:W->Prop) (hm:Ji {q:W | j q}) (d:W->W->W) (hn:B0 (GA d)) (j1:∀ a b,0<=d a b) (ho:∀ ps qt a1 b1,0<=ps->ps<=1->0<=qt->qt<=1->Zk a1 b1->Zo N ps qt a1 b1->Zy N a1 b1->j qt->Zv N (Z2 a1) (Z2 b1)<=d ps qt) :
 let h:=Z8 N
 let K:=YZ N
 let e:=U7 h P Q
 let E:W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W:=fun ps qt a1 b1 k l=>if Zk a1 b1/\Zo N ps qt a1 b1/\Zy N a1 b1/\j qt then Ze N a1 b1 k l-Vp N ps qt a1 b1 else 0
 let R:(U5 h)->W->W->Prop:=fun c s t=>Zk (Z1 s c.1) (Z1 t c.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2)/\Zy N (Z1 s c.1) (Z1 t c.2)/\j (Z3 Q t)
 let n:(U5 h)->(U5 h)->W:=fun c i=>if p=1 then ∫ t:W,E (Z3 P t) (Z3 Q t) (Z1 t c.1) (Z1 t c.2) (Z1 t i.1) (Z1 t i.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 i.1) (Z1 w.2 i.2)
 B0 (GA n) /\
 (∫⁻ c,∫⁻ i,ofReal ((n c i)^2) ∂e ∂e<=if p=1 then ∫⁻ t1:W,∫⁻ t2:W,(∫⁻ c,(if R c t1 t1/\R c t2 t2 then (1:Z) else 0) ∂e)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P t1) (Z3 P t2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *d (Z3 P t1) (Z3 Q t1)*d (Z3 P t2) (Z3 Q t2)) else ∫⁻ w1 in {w:W×W | w.1<w.2},∫⁻ w2 in {w:W×W | w.1<w.2},(∫⁻ c,(if R c w1.1 w1.2/\R c w2.1 w2.2 then (1:Z) else 0) ∂e)*ofReal (p*(p-1)*(w1.2-w1.1)^(p-2)*(p*(p-1)*(w2.2-w2.1)^(p-2))*(4*(6:W)^(4*K)*max |Z9 (Za (Z3 P w1.1) (Z3 P w2.1))| |Z9 (Za (Z3 Q w1.2) (Z3 Q w2.2))| *d (Z3 P w1.1) (Z3 Q w1.2)*d (Z3 P w2.1) (Z3 Q w2.2)))):=by
 intro h K e E R n;have j2:∀ a1 b1 k l,B0 (fun y:W×W=>E y.1 y.2 a1 b1 k l):=by
  intro a1 b1 k l;dsimp only[E]
  by_cases hc:Zk a1 b1/\Zy N a1 b1
  . refine J3 ?_ (Gm.sub (Yq N a1 b1)) Gm
    convert (ZI N a1 b1).inter (hm.preimage J1) using 1
    ext y;simp[hc.1,hc.2]
  . have:(fun y:W×W=>if Zk a1 b1/\Zo N y.1 y.2 a1 b1/\Zy N a1 b1/\j y.2 then Ze N a1 b1 k l-Vp N y.1 y.2 a1 b1 else 0)=fun _=>0:=by
     ext y;rw[BP];intro h';exact hc ⟨h'.1,h'.2.2.1⟩
    rw[this];exact Gm
 have z:=ZO E j2;have hd:B0 (fun q:(U5 h)×(W×W)=>if R q.1 q.2.1 q.2.2 then (1:Z) else 0):=by
  have hq:=ZO (fun ps qt a1 b1 _ _=>if Zk a1 b1/\Zo N ps qt a1 b1/\Zy N a1 b1/\j qt then (1:W) else 0) (fun a1 b1 _ _=>by
   by_cases hc:Zk a1 b1/\Zy N a1 b1
   . refine J3 ?_ Gm Gm
     convert (ZI N a1 b1).inter (hm.preimage J1) using 1
     ext y;simp[hc.1,hc.2]
   . have:(fun y:W×W=>if Zk a1 b1/\Zo N y.1 y.2 a1 b1/\Zy N a1 b1/\j y.2 then (1:W) else 0)=fun _=>0:=by ext y;rw[BP];intro h';exact hc ⟨h'.1,h'.2.2.1⟩
     rw[this];exact Gm)
  have hi:B0 (fun q:(U5 h)×(W×W)=>((Z3 P q.2.1,Z3 Q q.2.2),((Z1 q.2.1 q.1.1,Z1 q.2.2 q.1.2),(Z1 q.2.1 q.1.1,Z1 q.2.2 q.1.2)))):=(((Z7 P).comp (J0.comp J1)).prodMk ((Z7 Q).comp (J1.comp J1))).prodMk (((Z4.comp ((J0.comp J0).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp J0).prodMk (J1.comp J1)))).prodMk ((Z4.comp ((J0.comp J0).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp J0).prodMk (J1.comp J1)))))
  have j3:(fun q:(U5 h)×(W×W)=>if R q.1 q.2.1 q.2.2 then (1:Z) else 0)=fun q=>ofReal (if R q.1 q.2.1 q.2.2 then (1:W) else 0):=by ext q;split_ifs <;> simp
  rw[j3];exact (hq.comp hi).ennreal_ofReal
 have h3:∀ s t a1 b1 k l,|E (Z3 P s) (Z3 Q t) a1 b1 k l| <= 2:=fun s t a1 b1 k l=>by
  dsimp only[E];split_ifs
  . have h1:=ZF hU.hN3 a1 b1 k l;have h2:=Xa hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) a1 b1;exact Bh (By _ _) (by linarith)
  . norm_num
 have o:∀ (c:U5 h) (s1 t1 s2 t2:W),|∫ i,E (Z3 P s1) (Z3 Q t1) (Z1 s1 c.1) (Z1 t1 c.2) (Z1 s1 i.1) (Z1 t1 i.2)*E (Z3 P s2) (Z3 Q t2) (Z1 s2 c.1) (Z1 t2 c.2) (Z1 s2 i.1) (Z1 t2 i.2) ∂e| <=if R c s1 t1/\R c s2 t2 then 4*(6:W)^(4*K)*max |Z9 (Za (Z3 P s1) (Z3 P s2))|
  |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *
  d (Z3 P s1) (Z3 Q t1)*d (Z3 P s2) (Z3 Q t2)
  else 0:=by
  intro c s1 t1 s2 t2
  by_cases g:R c s1 t1/\R c s2 t2
  . rw[BO g];let a1:=Z1 s1 c.1;let b1:=Z1 t1 c.2;let ha:=Z1 s2 c.1;let hb:=Z1 t2 c.2;let F1:(U3 h)->(U3 h)->W:=fun k l=>Ze N a1 b1 k l;let F2:(U3 h)->(U3 h)->W:=fun k l=>Ze N ha hb k l;have j5:(∫ i,F1 (Z1 s1 i.1) (Z1 t1 i.2) ∂e)=Vp N (Z3 P s1) (Z3 Q t1) a1 b1:=(by rw[Zq P Q s1 t1 F1];rfl);have j6:(∫ i,F2 (Z1 s2 i.1) (Z1 t2 i.2) ∂e)=Vp N (Z3 P s2) (Z3 Q t2) ha hb:=by rw[Zq P Q s2 t2 F2];rfl
    have h4:(∫ i,E (Z3 P s1) (Z3 Q t1) a1 b1 (Z1 s1 i.1) (Z1 t1 i.2)*E (Z3 P s2) (Z3 Q t2) ha hb (Z1 s2 i.1) (Z1 t2 i.2) ∂e)=∫ i,(F1 (Z1 s1 i.1) (Z1 t1 i.2)-∫ xy,F1 (Z1 s1 xy.1) (Z1 t1 xy.2) ∂e)*(F2 (Z1 s2 i.1) (Z1 t2 i.2)-∫ xy,F2 (Z1 s2 xy.1) (Z1 t2 xy.2) ∂e) ∂e:=by
     refine Gc (Uv fun i=>?_)
     dsimp only[E];rw[BO g.1,BO g.2,j5,j6]
    rw[h4];have hr:=W3 P Q s1 t1 s2 t2 F1 F2;have v:∀ (s t:W) (a b:U3 h) (F:(U3 h)->(U3 h)->W),(∀ k l,F k l=Ze N a b k l)->Zk a b->Zo N (Z3 P s) (Z3 Q t) a b->Zy N a b->j (Z3 Q t)->sqrt (∫ xy,(F (Z1 s xy.1) (Z1 t xy.2)-∫ xy',F (Z1 s xy'.1) (Z1 t xy'.2) ∂e)^2 ∂e)<=2*(6:W)^(2*K)*d (Z3 P s) (Z3 Q t):=by
     intro s t a b F hF hf h7 h8 je;have j7:(∫ xy',F (Z1 s xy'.1) (Z1 t xy'.2) ∂e)=Vp N (Z3 P s) (Z3 Q t) a b:=(by rw[Zq P Q s t F];unfold Vp Z3;exact Gp rfl fun k _=>Gp rfl fun l _=>by rw[hF])
     have hu:(∫ xy,(F (Z1 s xy.1) (Z1 t xy.2)-∫ xy',F (Z1 s xy'.1) (Z1 t xy'.2) ∂e)^2 ∂e)=∑ k,∑ l,Z0 (Z3 P s) k*Z0 (Z3 Q t) l*(Ze N a b k l-Vp N (Z3 P s) (Z3 Q t) a b)^2:=by rw[j7,Zq P Q s t (fun k l=>(F k l-Vp N (Z3 P s) (Z3 Q t) a b)^2)];exact Gp rfl fun k _=>Gp rfl fun l _=>by rw[hF];rfl
     have hv:=(Yh hU (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) hf h7 h8).2;have hM:=ho (Z3 P s) (Z3 Q t) a b (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) hf h7 h8 je;have hM0':0<=Zv N (Z2 a) (Z2 b):=(by have hL0:0<=Zc N:=(by linarith[hU.hL_ge]);have hh0:0<(h:W):=Zs hU.hN3;unfold Zv;positivity)
     rw[hu]
     calc sqrt _<=sqrt ((2*(6:W)^(2*K)*Zv N (Z2 a) (Z2 b))^2):=G1 hv
       _=2*(6:W)^(2*K)*Zv N (Z2 a) (Z2 b):=Jx (by positivity)
       _<=2*(6:W)^(2*K)*d (Z3 P s) (Z3 Q t):=UF hM (by positivity)
    have j8:=v s1 t1 a1 b1 F1 (fun _ _=>rfl) g.1.1 g.1.2.1 g.1.2.2.1 g.1.2.2.2;have j9:=v s2 t2 ha hb F2 (fun _ _=>rfl) g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2;have hx:0<=max |Z9 (Za (Z3 P s1) (Z3 P s2))|
     |Z9 (Za (Z3 Q t1) (Z3 Q t2))|:=Gi (B5 _)
    have h5:=Bb (UF j8 hx) j9 (Gk _) (by positivity[j1 (Z3 P s1) (Z3 Q t1)]);have ja:(6:W)^(2*K)*(6:W)^(2*K)=(6:W)^(4*K):=by rw[<- pow_add];congr 1;ring
    have he:max |Z9 (Za (Z3 P s1) (Z3 P s2))|
     |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *
     (2*(6:W)^(2*K)*d (Z3 P s1) (Z3 Q t1)) *
     (2*(6:W)^(2*K)*d (Z3 P s2) (Z3 Q t2)) =
     4*(6:W)^(4*K)*max |Z9 (Za (Z3 P s1) (Z3 P s2))|
      |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *
      d (Z3 P s1) (Z3 Q t1)*d (Z3 P s2) (Z3 Q t2):=by
     calc _=4*((6:W)^(2*K)*(6:W)^(2*K)) *
           max |Z9 (Za (Z3 P s1) (Z3 P s2))|
               |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *
           d (Z3 P s1) (Z3 Q t1)*d (Z3 P s2) (Z3 Q t2):=by ring
       _=_:=by rw[ja]
    dsimp only[Z3] at h5 he ⊢;exact Bh hr (Bh h5 (le_of_eq he))
  . rw[BP g]
    have h0:∀ i:U5 h,E (Z3 P s1) (Z3 Q t1) (Z1 s1 c.1) (Z1 t1 c.2) (Z1 s1 i.1) (Z1 t1 i.2)*E (Z3 P s2) (Z3 Q t2) (Z1 s2 c.1) (Z1 t2 c.2) (Z1 s2 i.1) (Z1 t2 i.2)=0:=by
     intro i
     by_cases h1:R c s1 t1
     . have h2:¬ R c s2 t2:=fun h2=>g ⟨h1,h2⟩;dsimp only[E];rw[BP h2,Bs]
     . dsimp only[E];rw[BP h1,Br]
    simp_rw[h0,integral_zero,Bg,BI]
 rcases Ja hp with rfl | hp1
 . have x:=Wf P Q E z R hd d hn o (volume:Bv W) id id (fun _=>1) Jr Jr Gm
    Set.univ MeasurableSet.univ (Uv fun _=>trivial) (fun _ _=>JM)
    (fun c=>(Ico (-Zl c.1 c.2) (Zl c.1 c.2)).indicator (fun _=>2))
    (fun c=>4*Zl c.1 c.2)
    (fun _=>(TN (hs:=TP.ne)).integrable_indicator G3)
    (fun _ _=>Set.indicator_nonneg (fun _ _=>by norm_num) _)
    (fun c i t _=>by
     rw[BG];by_cases ht:t∈Ico (-Zl c.1 c.2) (Zl c.1 c.2)
     . rw[Tq ht];exact h3 t t _ _ _ _
     . rw[UU ht];dsimp only[E]
       rw[BP (fun h'=>ht (ZD c.1 c.2 t t h'.1)),Bg])
    (fun c=>by
     have hA:=ZW c.1 c.2
     rw[TM G3,Gd,JS,Gy,GJ,Tc (by linarith)];linarith)
    n (fun c i=>by
     dsimp only[n];rw[BO rfl]
     exact Gc (Uv fun _=>(BG _).symm))
   exact⟨x.1,by rw[BO rfl];simpa only[id_eq,BG] using x.2⟩
 . let T:Set (W×W):={w:W×W | w.1<w.2};have hy:Ji T:=Gn J0 J1;have jc:B0 (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)):=Gm.mul ((J1.sub J0).pow_const _)
   have x:=Wf P Q E z R hd d hn o (volume.restrict T) Prod.fst Prod.snd (fun w=>p*(p-1)*(w.2-w.1)^(p-2))
    J0 J1 jc T hy (GN hy)
    (fun w hw=>B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr (Bi hw)) _))
    (fun c=>{w:W×W | -Zl c.1 c.2<=w.1/\w.1<w.2/\w.2<Zl c.1 c.2}.indicator (fun w=>2*(p*(p-1)*(w.2-w.1)^(p-2))))
    (fun c=>2*(2*Zl c.1 c.2)^p)
    (fun c=>(IntegrableOn.integrable_indicator ((ZG hp1 (ZW c.1 c.2)).1.const_mul 2) ((Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm)))).integrableOn)
    (fun _ _=>Set.indicator_nonneg (fun w hw=>B1 JN (B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[hw.2.1]) _))) _)
    (fun c i w hw=>by
     have hz:0<=p*(p-1)*(w.2-w.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr (Bi hw)) _)
     by_cases h6:w∈({w:W×W | -Zl c.1 c.2<=w.1/\w.1<w.2/\w.2<Zl c.1 c.2}:Set (W×W))
     . rw[Tq h6,Bz,Js hz];linarith[UF (h3 w.1 w.2 (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 i.1) (Z1 w.2 i.2)) hz]
     . rw[UU h6];dsimp only[E]
       rw[BP (fun h'=>h6 ⟨(ZD c.1 c.2 w.1 w.2 h'.1).1,hw,(ZD c.1 c.2 w.1 w.2 h'.1).2⟩),Bs,Bg])
    (fun c=>by
     have jd:Ji {w:W×W | -Zl c.1 c.2<=w.1/\w.1<w.2/\w.2<Zl c.1 c.2}:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm))
     rw[setIntegral_indicator jd,Set.inter_eq_right.mpr (fun _ hw=>hw.2.1),TL,(ZG hp1 (ZW c.1 c.2)).2])
    n (fun c i=>BP hp1.ne')
   exact⟨x.1,by rw[BP hp1.ne'];exact x.2⟩
set_option maxHeartbeats 1200000 in
lemma ZT (u v:W) :|Z9 (Za u v)| = |Z9 (Za v u)|:=by
 unfold Z9;rw[ZR,ZL,ZR,ZL]
 by_cases c:0<u*(1-u)/\0<v*(1-v)
 . rw[BO c,BO ⟨c.2,c.1⟩];congr 1;simp only[Za];rw[min_comm,Bl u v,Bl (u*(1-u))]
 . rw[BP c,BP (fun d=>c ⟨d.2,d.1⟩)]
lemma Yc {d:Type*} [GT d] (μ:Bv d) [SFinite μ] {r:d->d->Prop} [∀ x y,Decidable (r x y)] (j:Ji {p:d×d | r p.1 p.2}) (g:∀ x y,r x y\/r y x) {G:d->d->Z} (l:B0 (GA G)) (e:∀ x y,G x y=G y x) :(∫⁻ x,∫⁻ y,G x y ∂μ ∂μ)<=(∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ)+(∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ):=by
 have n:B0 (fun i:d×d=>if r i.1 i.2 then G i.1 i.2 else 0):=J3 j l Gm;have q:B0 (fun i:d×d=>if r i.2 i.1 then G i.1 i.2 else 0):=J3 (j.preimage GM) l Gm;have c:(∫⁻ x,∫⁻ y,G x y ∂μ ∂μ)<=(∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ)+(∫⁻ x,∫⁻ y,(if r y x then G x y else 0) ∂μ ∂μ):=by
  rw[<- TJ (Uh n)];refine Jb fun x=>?_
  have o:B0 (fun y:d=>if r x y then G x y else 0):=n.comp (Gm.prodMk Jr);rw[<- TJ o];refine Jb fun y=>?_
  rcases g x y with hxy | hyx
  . rw[BO hxy];exact le_self_add
  . rw[BO hyx];exact le_add_self
 have k:(∫⁻ x,∫⁻ y,(if r y x then G x y else 0) ∂μ ∂μ)=∫⁻ x,∫⁻ y,(if r x y then G x y else 0) ∂μ ∂μ:=by rw[UM q.aemeasurable];exact GR fun x=>GR fun y=>by rw[e y x]
 rw[k] at c;exact c
lemma YY {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (c:W->Prop) (k:Ji {q:W | c q}) :
 let h:=Z8 N
 let d:=U7 h P Q
 let R:(U5 h)->W->W->Prop:=fun z1 s t=>Zk (Z1 s z1.1) (Z1 t z1.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s z1.1) (Z1 t z1.2)/\Zy N (Z1 s z1.1) (Z1 t z1.2)/\c (Z3 Q t)
 B0 (fun j:(W×W)×(W×W)=>∫⁻ z1,(if R z1 j.1.1 j.1.2/\R z1 j.2.1 j.2.2 then (1:Z) else 0) ∂d):=by
 intro h d R;refine Ul (μ:=d) (f:=fun q:(U5 h)×((W×W)×(W×W))=>if R q.1 q.2.1.1 q.2.1.2/\R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0) ?_
 have l:=ZO (fun ps qt a1 b1 _ _=>if Zk a1 b1/\Zo N ps qt a1 b1/\Zy N a1 b1/\c qt then (1:W) else 0) (fun a1 b1 _ _=>by
  by_cases n:Zk a1 b1/\Zy N a1 b1
  . refine J3 ?_ Gm Gm
    convert (ZI N a1 b1).inter (k.preimage J1) using 1
    ext pq;simp[n.1,n.2]
  . have:(fun pq:W×W=>if Zk a1 b1/\Zo N pq.1 pq.2 a1 b1/\Zy N a1 b1/\c pq.2 then (1:W) else 0)=fun _=>0:=by ext pq;rw[BP];intro w;exact n ⟨w.1,w.2.2.1⟩
    rw[this];exact Gm)
 have g:B0 (fun q:(U5 h)×((W×W)×(W×W))=>if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0):=by
  have e:B0 (fun q:(U5 h)×((W×W)×(W×W))=>((Z3 P q.2.1.1,Z3 Q q.2.1.2),((Z1 q.2.1.1 q.1.1,Z1 q.2.1.2 q.1.2),(Z1 q.2.1.1 q.1.1,Z1 q.2.1.2 q.1.2)))):=(((Z7 P).comp (J0.comp (J0.comp J1))).prodMk ((Z7 Q).comp (J1.comp (J0.comp J1)))).prodMk (((Z4.comp ((J0.comp J0).prodMk (J0.comp (J0.comp J1)))).prodMk (Z4.comp ((J1.comp J0).prodMk (J1.comp (J0.comp J1))))).prodMk ((Z4.comp ((J0.comp J0).prodMk (J0.comp (J0.comp J1)))).prodMk (Z4.comp ((J1.comp J0).prodMk (J1.comp (J0.comp J1))))))
  have o:(fun q:(U5 h)×((W×W)×(W×W))=>if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0)=fun q=>ofReal (if R q.1 q.2.1.1 q.2.1.2 then (1:W) else 0):=by ext q;split_ifs <;> simp
  rw[o];exact (l.comp e).ennreal_ofReal
 have v:B0 (fun q:(U5 h)×((W×W)×(W×W))=>if R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0):=g.comp (J0.prodMk (GM.comp J1))
 have i:(fun q:(U5 h)×((W×W)×(W×W))=>if R q.1 q.2.1.1 q.2.1.2/\R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0)=fun q=>(if R q.1 q.2.1.1 q.2.1.2 then (1:Z) else 0)*(if R q.1 q.2.2.1 q.2.2.2 then (1:Z) else 0):=by ext q;by_cases x:R q.1 q.2.1.1 q.2.1.2 <;> by_cases y:R q.1 q.2.2.1 q.2.2.2 <;> simp[x,y]
 rw[i];exact g.mul v
lemma W7 {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (e:W->Prop) (o:Ji {q:W | e q}) (c:W->W->W) (j:B0 (GA c)) :
 let h:=Z8 N
 let K:=YZ N
 let g:=U7 h P Q
 let R:(U5 h)->W->W->Prop:=fun z1 s t=>Zk (Z1 s z1.1) (Z1 t z1.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s z1.1) (Z1 t z1.2)/\Zy N (Z1 s z1.1) (Z1 t z1.2)/\e (Z3 Q t)
 let G:W->W->Z:=fun d i=>(∫⁻ z1,(if R z1 d d/\R z1 i i then (1:Z) else 0) ∂g)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P d) (Z3 P i))| |Z9 (Za (Z3 Q d) (Z3 Q i))| *c (Z3 P d) (Z3 Q d)*c (Z3 P i) (Z3 Q i))
 (∀ d i,G d i=G i d)/\B0 (GA G):=by
 intro h K g R G;constructor
 . intro d i;dsimp only[G];have y:(∫⁻ z1,(if R z1 d d/\R z1 i i then (1:Z) else 0) ∂g)=∫⁻ z1,(if R z1 i i/\R z1 d d then (1:Z) else 0) ∂g:=GR fun _=>by simp only[Bt]
   rw[y,ZT (Z3 P d),ZT (Z3 Q d)];congr 2;ring
 . have v:=(YY (N:=N) P Q e o).comp ((J0.prodMk J0).prodMk (J1.prodMk J1));have k:=UE.comp (ZB.comp (((Z7 P).comp J0).prodMk ((Z7 P).comp J1)));have l:=UE.comp (ZB.comp (((Z7 Q).comp J0).prodMk ((Z7 Q).comp J1)));have w:B0 (fun n:W×W=>c (Z3 P n.1) (Z3 Q n.1)):=j.comp (((Z7 P).comp J0).prodMk ((Z7 Q).comp J0));have x:B0 (fun n:W×W=>c (Z3 P n.2) (Z3 Q n.2)):=j.comp (((Z7 P).comp J1).prodMk ((Z7 Q).comp J1));exact v.mul (((Gm.mul (k.max l)).mul w).mul x).ennreal_ofReal
lemma XX {p:W} {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (g:W->Prop) (v:Ji {q:W | g q}) (d:W->W->W) (k:B0 (GA d)) :
 let h:=Z8 N
 let K:=YZ N
 let i:=U7 h P Q
 let R:(U5 h)->W->W->Prop:=fun z1 s t=>Zk (Z1 s z1.1) (Z1 t z1.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s z1.1) (Z1 t z1.2)/\Zy N (Z1 s z1.1) (Z1 t z1.2)/\g (Z3 Q t)
 let G:(W×W)->(W×W)->Z:=fun c e=>(∫⁻ z1,(if R z1 c.1 c.2/\R z1 e.1 e.2 then (1:Z) else 0) ∂i)*ofReal (p*(p-1)*(c.2-c.1)^(p-2)*(p*(p-1)*(e.2-e.1)^(p-2))*(4*(6:W)^(4*K)*max |Z9 (Za (Z3 P c.1) (Z3 P e.1))| |Z9 (Za (Z3 Q c.2) (Z3 Q e.2))| *d (Z3 P c.1) (Z3 Q c.2)*d (Z3 P e.1) (Z3 Q e.2)))
 (∀ c e,G c e=G e c)/\B0 (GA G):=by
 intro h K i R G;constructor
 . intro c e;dsimp only[G];have h1:(∫⁻ z1,(if R z1 c.1 c.2/\R z1 e.1 e.2 then (1:Z) else 0) ∂i)=∫⁻ z1,(if R z1 e.1 e.2/\R z1 c.1 c.2 then (1:Z) else 0) ∂i:=GR fun _=>by simp only[Bt]
   rw[h1,ZT (Z3 P c.1),ZT (Z3 Q c.2)];congr 2;ring
 . have l:B0 (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)):=Gm.mul ((J1.sub J0).pow_const _);have x:=YY (N:=N) P Q g v;have n:B0 (fun j:(W×W)×(W×W)=>|Z9 (Za (Z3 P j.1.1) (Z3 P j.2.1))|):=UE.comp (ZB.comp (((Z7 P).comp (J0.comp J0)).prodMk ((Z7 P).comp (J0.comp J1))));have o:B0 (fun j:(W×W)×(W×W)=>|Z9 (Za (Z3 Q j.1.2) (Z3 Q j.2.2))|):=UE.comp (ZB.comp (((Z7 Q).comp (J1.comp J0)).prodMk ((Z7 Q).comp (J1.comp J1))));have y:B0 (fun j:(W×W)×(W×W)=>d (Z3 P j.1.1) (Z3 Q j.1.2)):=k.comp (((Z7 P).comp (J0.comp J0)).prodMk ((Z7 Q).comp (J1.comp J0)));have z:B0 (fun j:(W×W)×(W×W)=>d (Z3 P j.2.1) (Z3 Q j.2.2)):=k.comp (((Z7 P).comp (J0.comp J1)).prodMk ((Z7 Q).comp (J1.comp J1)));exact x.mul (((l.comp J0).mul (l.comp J1)).mul (((Gm.mul (n.max o)).mul y).mul z)).ennreal_ofReal
lemma Xj {p c M1 M2:W} {N:ℕ} (o:Zt N) (hM1:0<=M1) (hM2:0<=M2) (hc:|c| ^ (2*p)<=4*M1^2) :
 let h:=Z8 N
 let K:=YZ N
 let L:=Zc N
 let i:W:=8000000000000000000*(6:W)^(4*K)*(L^2/(h:W))
 let B:W:=64000000000000000000*((6:W)^(2*K)*L/sqrt (h:W))^2*(2^p*(M1+M2))^2
 ofReal (i*(2^(2*p)*(|c| ^ (2*p)+M2^2)/2))+ofReal (i*(2^(2*p)*(|c| ^ (2*p)+M2^2)/2))<=ofReal B:=by
 intro h K L i B;have e:(0:W)<(h:W):=Zs o.hN3;have hL0:0<=L:=by linarith[o.hL_ge]
 have j:0<=i:=by positivity
 have l:(2^p)^2=(2:W)^(2*p):=by rw[<- G0 (2^p) 2,<- Jj JN];congr 1;ring
 have d:2^(2*p)*(|c| ^ (2*p)+M2^2)<=4*(2^p*(M1+M2))^2:=by
  have k:|c| ^ (2*p)+M2^2<=4*(M1+M2)^2:=by nlinarith
  calc 2^(2*p)*(|c| ^ (2*p)+M2^2)
      <= 2^(2*p)*(4*(M1+M2)^2):=UF k (Gj JN _)
    _=4*(2^p*(M1+M2))^2:=by rw[BC,l];ring
 have g:2*i*(4*(2^p*(M1+M2))^2)=B:=by simp only[i,B,BD,BC,Jw e.le];have n:((6:W)^(2*K))^2=(6:W)^(4*K):=(by rw[<- BE];congr 1;ring);rw[n];ring
 rw[<- TI (by positivity) (by positivity)];refine UL ?_
 have h1:=UF d j;nlinarith[g]
lemma X4 {p:W} {N:ℕ} (l:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (c:(U5 (Z8 N))->(U5 (Z8 N))->W) (d:B0 (GA c)) (k:∫⁻ z1,∫⁻ z2,ofReal ((c z1 z2)^2) ∂(U7 (Z8 N) P Q) ∂(U7 (Z8 N) P Q)<=ofReal (64000000000000000000*((6:W)^(2*YZ N)*Zc N/sqrt (Z8 N:W))^2*(2^p*(Z5 p P+Z5 p Q))^2)) :∫⁻ z1,∫⁻ z2,ofReal |c z1 z2|
 ∂(U7 (Z8 N) P Q)
 ∂(U7 (Z8 N) P Q) <=
 ofReal (8000000000*2^p*(Z5 p P+Z5 p Q)*rate N):=by
 let h:=Z8 N;let K:=YZ N;let L:=Zc N;let e:=U7 h P Q;let B:W:=64000000000000000000*((6:W)^(2*K)*L/sqrt (h:W))^2*(2^p*(Z5 p P+Z5 p Q))^2;have hL0:0<=L:=by linarith[l.hL_ge]
 have i:∫⁻ z12,ofReal ((c z12.1 z12.2)^2) ∂(e.prod e)<=ofReal B:=by rw[Jc (f:=fun z12=>ofReal ((c z12.1 z12.2)^2)) ((d.pow_const 2).ennreal_ofReal).aemeasurable];exact k
 have g:=Yr (e.prod e) d (by positivity) i;change ∫⁻ z12,ofReal |c z12.1 z12.2| ∂(e.prod e)<=_ at g;rw[Jc (f:=fun z12=>ofReal |c z12.1 z12.2|) (UE.comp d).ennreal_ofReal.aemeasurable] at g;refine Bh g (UL ?_)
 have j:sqrt B=8000000000*((6:W)^(2*K)*L/sqrt (h:W))*(2^p*(Z5 p P+Z5 p Q)):=by
  have n:B=(8000000000*((6:W)^(2*K)*L/sqrt (h:W))*(2^p*(Z5 p P+Z5 p Q)))^2:=by simp only[B];ring
  rw[n,Jx (B1 (B1 (by norm_num) (by positivity))
    (B1 (Gj JN p) (B2 (Zp p P) (Zp p Q))))]
 rw[j];have hmul:=Uz (UF l.hvar_rate (by norm_num:(0:W)<=8000000000)) (B1 (Gj JN p) (B2 (Zp p P) (Zp p Q)));linarith[show 8000000000*rate N*(2^p*(Z5 p P+Z5 p Q))=8000000000*2^p*(Z5 p P+Z5 p Q)*rate N by ring]
lemma Wg {N:ℕ} (P Q:Bv W) [Tj P] [Tj Q] (R:(U5 (Z8 N))->W->W->Prop) [∀ z1 s t,Decidable (R z1 s t)] (F:(U3 (Z8 N))->(U3 (Z8 N))->W) (i:∀ a b,0<=F a b) (k:∀ a b,F a b<=1) (l:∀ z1 s t,R z1 s t->F (Z1 s z1.1) (Z1 t z1.2)=1) (n o d e:W) :(∫⁻ z1,(if R z1 n o/\R z1 d e then (1:Z) else 0) ∂(U7 (Z8 N) P Q))<=ofReal (∑ a1:U3 (Z8 N),∑ b1:U3 (Z8 N),Z0 (Z3 P d) a1*Z0 (Z3 Q e) b1*F a1 b1):=by
 let h:=Z8 N;let c:=U7 h P Q;have j:B0 (fun z1:U5 h=>F (Z1 d z1.1) (Z1 e z1.2)):=(UQ (fun v:(U3 h)×(U3 h)=>F v.1 v.2)).comp (((Zz d).comp J0).prodMk ((Zz e).comp J1));have g:Integrable (fun z1:U5 h=>F (Z1 d z1.1) (Z1 e z1.2)) c:=Ty j.aestronglyMeasurable 1 (Uv fun z1=>by
  rw[Gl,Js (i _ _)];exact k _ _)
 calc ∫⁻ z1,(if R z1 n o/\R z1 d e then (1:Z) else 0) ∂c
     <= ∫⁻ z1,ofReal (F (Z1 d z1.1) (Z1 e z1.2)) ∂c:=Jb fun z1=>by
       by_cases q:R z1 n o/\R z1 d e
       . rw[BO q,l z1 d e q.2,ENNReal.ofReal_one]
       . rw[BP q];exact BQ
   _=ofReal (∫ z1,F (Z1 d z1.1) (Z1 e z1.2) ∂c):=(Ue g (Uv fun _=>i _ _)).symm
   _=_:=by unfold Z3;rw[Zq P Q d e F]
lemma Xs {a e:W} (c:0<=e) (g:W->W) (j:B0 g) (k:∀ t,0<=g t) :(∫⁻ t1:W,∫⁻ t2:W,(if a<=t1/\t1<=t2 then ofReal (e*g t2) else 0))=ofReal e*∫⁻ t2 in Ioi a,ofReal ((t2-a)^(2*(1:W)-1)*g t2):=by
 let H:W->W->Z:=fun t1 t2=>if a<=t1/\t1<=t2 then ofReal (e*g t2) else 0;have l:B0 (GA H):=J3 ((Go Gm J0).inter (Go J0 J1)) (Gm.mul (j.comp J1)).ennreal_ofReal Gm
 calc ∫⁻ t1:W,∫⁻ t2:W,H t1 t2
     = ∫⁻ t2:W,∫⁻ t1:W,H t1 t2:=UM l.aemeasurable
   _=∫⁻ t2 in Ioi a,ofReal (e*((t2-a)^(2*(1:W)-1)*g t2)):=by
       rw[<- Tw G5];refine lintegral_congr_ae ?_
       filter_upwards [(ae_iff.mpr (by simp):∀ᵐ t2:W,t2≠a)] with t2 ht2
       by_cases d:t2∈Ioi a
       . rw[Tq d];have i:(fun t1:W=>H t1 t2)=(Set.Icc a t2).indicator (fun _=>ofReal (e*g t2)):=by ext t1;simp only[H,indicator,Set.mem_Icc]
         rw[i,Tw measurableSet_Icc,TK,Real.volume_Icc,
           <- TH (B1 c (k t2))]
         congr 1;norm_num;ring
       . rw[UU d];have hlt:t2<a:=lt_of_le_of_ne (BK.mp d) ht2;simp_rw[show ∀ t1:W,H t1 t2=0 from fun t1=>by dsimp only[H];rw[BP];intro h';linarith,Jd]
   _=_:=by simp_rw[TH c];exact To _ _ T9
lemma XA {p a n:W} (h2:1<p) (x:0<=n) (g:W->W) (h3:B0 g) (h7:∀ t,0<=g t) :
 let T:Set (W×W):={w:W×W | w.1<w.2}
 (∫⁻ w1 in T,∫⁻ w2 in T,if a<=w1.1/\w1.2<=w2.2/\a<=w2.1 then ofReal (p*(p-1)*(w1.2-w1.1)^(p-2))*ofReal (p*(p-1)*(w2.2-w2.1)^(p-2))*ofReal (n*g w2.2) else 0)=ofReal (n*p)*∫⁻ t2 in Ioi a,ofReal ((t2-a)^(2*p-1)*g t2):=by
 intro T;have h4:Ji T:=Gn J0 J1;let H:(W×W)->(W×W)->Z:=fun w1 w2=>if a<=w1.1/\w1.2<=w2.2/\a<=w2.1 then ofReal (p*(p-1)*(w1.2-w1.1)^(p-2))*ofReal (p*(p-1)*(w2.2-w2.1)^(p-2))*ofReal (n*g w2.2) else 0;have h8:B0 (GA H):=by
  have h5:B0 (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)):=Gm.mul ((J1.sub J0).pow_const _)
  exact J3 ((Go Gm (J0.comp J0)).inter ((Go (J1.comp J0) (J1.comp J1)).inter (Go Gm (J0.comp J1)))) (((h5.comp J0).ennreal_ofReal.mul (h5.comp J1).ennreal_ofReal).mul (Gm.mul (h3.comp (J1.comp J1))).ennreal_ofReal)
   Gm
 rw[UM h8.aemeasurable];have e:∀ w2:W×W,w2∈T->∫⁻ w1 in T,H w1 w2=if a<=w2.1 then ofReal ((w2.2-a)^p)*ofReal (p*(p-1)*(w2.2-w2.1)^(p-2))*ofReal (n*g w2.2) else 0:=by
  intro w2 hb;by_cases d:a<=w2.1
  . rw[BO d];have h9:a<w2.2:=J8 d hb
    let S1:Set (W×W):={w1:W×W | a<=w1.1/\w1.1<w1.2/\w1.2<w2.2};have z:Ji S1:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));have k:∀ᵐ w1 ∂(volume:Bv (W×W)),w1.2≠w2.2:=by
     rw[ae_iff,T3 W W,show {w1:W×W | ¬ w1.2≠w2.2}=Set.univ×ˢ {w2.2} by ext w1;simp,Ge,T5,Bs]
    have s:∫⁻ w1 in T,H w1 w2=∫⁻ w1 in S1,ofReal (p*(p-1)*(w1.2-w1.1)^(p-2))*(ofReal (p*(p-1)*(w2.2-w2.1)^(p-2))*ofReal (n*g w2.2)):=by
     rw[<- Tw h4,<- Tw z];refine lintegral_congr_ae ?_
     filter_upwards [k] with w1 hw1_ne
     by_cases c:w1∈T
     . by_cases o:w1∈S1
       . rw[Tq c,Tq o];dsimp only[H];rw[BO ⟨o.1,o.2.2.le,d⟩];ring
       . rw[Tq c,UU o];dsimp only[H];rw[BP];intro l;exact o ⟨l.1,c,lt_of_le_of_ne l.2.1 hw1_ne⟩
     . rw[UU c,UU (fun h=>c h.2.1)]
    rw[s,Tp _ _ (TQ T9 T9),YO h2 h9];ring
  . rw[BP d];simp_rw[show ∀ w1,H w1 w2=0 from fun w1=>by dsimp only[H];rw[BP];intro l;exact d l.2.2,Jd]
 have v:(∫⁻ w2 in T,∫⁻ w1 in T,H w1 w2)=∫⁻ t2 in Ioi a,ofReal ((t2-a)^p)*ofReal (n*g t2)*(∫⁻ s2 in Ioo a t2,ofReal (p*(p-1)*(t2-s2)^(p-2))):=by
  have h0:(∫⁻ w2 in T,∫⁻ w1 in T,H w1 w2)=∫⁻ w2:W×W,if a<w2.2/\a<w2.1/\w2.1<w2.2 then ofReal ((w2.2-a)^p)*ofReal (n*g w2.2)*ofReal (p*(p-1)*(w2.2-w2.1)^(p-2)) else 0:=by
   rw[<- Tw h4];refine lintegral_congr_ae ?_
   have h1:∀ᵐ w2:W×W,w2.1≠a:=by
    rw[ae_iff,T3 W W,show {w2:W×W | ¬ w2.1≠a}={a}×ˢ Set.univ by ext w2;simp,Ge,T5,Br]
   filter_upwards [h1] with w2 hw2_ne
   by_cases c:w2∈T
   . rw[Tq c,e w2 c]
     by_cases d:a<=w2.1
     . have y:a<w2.1:=lt_of_le_of_ne d (Ne.symm hw2_ne);rw[BO d,BO ⟨lt_trans y c,y,c⟩];ring
     . rw[BP d,BP (fun l=>d l.2.1.le)]
   . rw[UU c,BP (fun l=>c l.2.2)]
  rw[h0,T3 W W,lintegral_prod_symm]
  . rw[<- Tw G5];refine GR fun t2=>?_
    by_cases i:t2∈Ioi a
    . rw[Tq i,<- To _ _ (TQ T9 T9),
       <- Tw G4]
      refine GR fun s2=>?_
      by_cases q:s2∈Ioo a t2
      . rw[Tq q,BO ⟨i,q.1,q.2⟩]
      . rw[UU q,BP (fun l=>q ⟨l.2.1,l.2.2⟩)]
    . rw[UU i];exact (GR fun _=>BP (fun l=>i l.1)).trans Jd
  . exact (J3 ((Gn Gm J1).inter ((Gn Gm J0).inter (Gn J0 J1))) (((((J1.sub Gm).pow_const p).ennreal_ofReal).mul (Gm.mul (h3.comp J1)).ennreal_ofReal).mul (Gm.mul ((J1.sub J0).pow_const _)).ennreal_ofReal) Gm).aemeasurable
 rw[v,<- To _ _ T9];refine T1 G5 fun t2 i=>?_
 rw[(Wc h2 i).1];have j:0<t2-a:=BB.mpr i
 rw[<- TH (Gj j.le p),
  <- TH (B1 (Gj j.le p) (B1 x (h7 t2))),
  <- TH (B1 x (by linarith))]
 congr 1;have h6:(t2-a)^p*(t2-a)^(p-1)=(t2-a)^(2*p-1):=by rw[<- Jk j];congr 1;ring
 calc (t2-a)^p*(n*g t2)*(p*(t2-a)^(p-1))
     = n*p*(((t2-a)^p*(t2-a)^(p-1))*g t2):=by ring
   _=n*p*((t2-a)^(2*p-1)*g t2):=by rw[h6]
set_option maxHeartbeats 1200000 in
lemma Vr {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let i:=U7 h P Q
 let z:(U5 h)->(U5 h)->W:=fun c z2=>if p=1 then ∫ t:W,YD N (Z3 P t) (Z3 Q t) (Z1 t c.1) (Z1 t c.2) (Z1 t z2.1) (Z1 t z2.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*YD N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 z2.1) (Z1 w.2 z2.2)
 ∫⁻ c,∫⁻ z2,ofReal |z c z2| ∂i ∂i<=ofReal (8000000000*2^p*(Z5 p P+Z5 p Q)*rate N):=by
 intro h i z;let K:=YZ N;let L:=Zc N;have h7:(0:W)<(h:W):=Zs hU.hN3;have hL0:0<=L:=by linarith[hU.hL_ge]
 have he:B0 (GA (Xh N)):=(Gm.mul ((Uk.comp (((Gm.sub J1).mul Gm).div_const _)).add Gm)).min (Gm.mul ((Uk.comp (((Gm.sub J0).mul Gm).div_const _)).add Gm))
 have hf:Ji {q:W | (3/8:W)<=q}:=Go Gm Jr;obtain⟨h5,hb⟩:=X3 hp hU P Q (fun q=>(3/8:W)<=q) hf (Xh N) he (fun a b=>WS hU.hN3 a b) (fun ps qt a1 b1 hp0 hp1 hq0 hq1 _ hgood hpoly _=>(XL hU.hN3 hp0 hp1 hq0 hq1 hgood hpoly).1);refine X4 hU P Q z h5 (Bh hb ?_)
 let R:(U5 h)->W->W->Prop:=fun c s t=>Zk (Z1 s c.1) (Z1 t c.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2)/\Zy N (Z1 s c.1) (Z1 t c.2)/\(3/8:W)<=Z3 Q t;let v:W:=Zn P (1/4);have n:∀ c s t,R c s t->v<=s:=(by intro c s t ⟨_,hgood,hpoly,hq38⟩;have hM:=(ZQ hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) hgood hpoly).1;have hM18:=(hU.localM_clipR (Zh (Z1 s c.1)) (Zm (Z1 s c.1)) (Zh (Z1 t c.2)) (Zm (Z1 t c.2))).1;exact (ZM P ⟨by norm_num,by norm_num⟩ s).mpr (by linarith[(BH.mp hM).1]))
 have h3:∀ s1 t1 s2 t2,(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂i)<=ofReal (min 1 ((h:W)*ZV Q t2)):=fun s1 t1 s2 t2=>by
  refine Bh (Wg (N:=N) P Q R (fun _ b1=>if ∃ j,b1 j=false then 1 else 0) (fun _ _=>by split_ifs <;> norm_num) (fun _ _=>by split_ifs <;> norm_num) (fun c s t hR=>BO hR.1.2) s1 t1 s2 t2) (UL ?_)
  have hg:∑ a1:U3 h,∑ b1:U3 h,Z0 (Z3 P s2) a1*Z0 (Z3 Q t2) b1*(if ∃ j,b1 j=false then 1 else 0)=(∑ a1:U3 h,Z0 (Z3 P s2) a1)*(∑ b1:U3 h,(if ∃ j,b1 j=false then Z0 (Z3 Q t2) b1 else 0)):=by
   rw[J5];refine Gp rfl fun a1 _=>?_
   rw[J4];refine Gp rfl fun b1 _=>by split_ifs <;> ring
  rw[hg,Zi,BG,ZP];exact YK (Zf Q t2) (Zj Q t2)
 let Ck:W:=8000000000000000000*(6:W)^(4*K)*(L^2/(h:W));have h0:0<=Ck:=by positivity
 have k:∀ s1 t1 s2 t2,(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂i)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *Xh N (Z3 P s1) (Z3 Q t1)*Xh N (Z3 P s2) (Z3 Q t2))<=if v<=s1/\v<=s2 then ofReal (Ck*ZV Q t2) else 0:=by
  intro s1 t1 s2 t2
  by_cases hl:∃ c,R c s1 t1/\R c s2 t2
  . rcases hl with ⟨c,hR1,hR2⟩
    rw[BO ⟨n c s1 t1 hR1,n c s2 t2 hR2⟩];have h8:=(XL hU.hN3 (Zf P s2) (Zj P s2) (Zf Q t2) (Zj Q t2) hR2.2.1 hR2.2.2.1).2;have hh:=Wl hU (Zf P s1) (Zj P s1) (Zf Q t1) (Zj Q t1) (Zf P s2) (Zj P s2) (Zf Q t2) (Zj Q t2) h8;have hi:0<=min 1 ((h:W)*ZV Q t2):=BM JM (B1 h7.le (Ye Q t2))
    calc _<=ofReal (min 1 ((h:W)*ZV Q t2))*_:=Uz (h3 s1 t1 s2 t2) BQ
      _=ofReal (4*(6:W)^(4*K)*(min 1 ((h:W)*(1-Z3 Q t2))*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *Xh N (Z3 P s1) (Z3 Q t1)*Xh N (Z3 P s2) (Z3 Q t2))):=by rw[<- TH hi,ZP];congr 1;ring
      _<=ofReal (4*(6:W)^(4*K)*(2000000000000000000*(L^2/(h:W))*(1-Z3 Q t2))):=UL (UF hh (by positivity))
      _=ofReal (Ck*ZV Q t2):=by rw[ZP];dsimp only[Ck];congr 1;ring
  . have hj:(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂i)=0:=by
     simp_rw[show ∀ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0)=0 from fun c=>BP (fun hc=>hl ⟨c,hc⟩),Jd]
    rw[hj,Br];exact BQ
 have h9:|v| ^ (2*p)<=4*Z5 p P^2:=by have hq:=Xr hp (by norm_num:(0:W)<1/4) (by norm_num:(1/4:W)<1) P hP;rw[show min (1/4:W) (1-1/4)=1/4 by norm_num] at hq;linarith
 have hB:=Xj (M1:=Z5 p P) (M2:=Z5 p Q) hU Tb Tb h9
 rcases Ja hp with rfl | hp1
 . rw[BO rfl];obtain⟨l,h6⟩:=W7 (N:=N) P Q (fun q=>(3/8:W)<=q) hf (Xh N) he
   refine Bh (Yc volume (r:=(·<=·)) (Go J0 J1) Bj h6 l) ?_
   have d:∫⁻ t1:W,∫⁻ t2:W,(if t1<=t2 then (∫⁻ c,(if R c t1 t1/\R c t2 t2 then (1:Z) else 0) ∂i)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P t1) (Z3 P t2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *Xh N (Z3 P t1) (Z3 Q t1)*Xh N (Z3 P t2) (Z3 Q t2)) else 0)<=ofReal (Ck*(2^(2*(1:W))*(|v| ^ (2*(1:W))+Z5 1 Q^2)/2)):=by
    calc _<=∫⁻ t1:W,∫⁻ t2:W,(if v<=t1/\t1<=t2 then ofReal (Ck*ZV Q t2) else 0):=
          Jb fun t1=>Jb fun t2=>by
            split_ifs with h12 ha12
            . have:=k t1 t1 t2 t2;rw[BO ⟨ha12.1,Bh ha12.1 ha12.2⟩] at this;exact this
            . have:=k t1 t1 t2 t2
              by_cases h1:v<=t1
              . exact absurd ⟨h1,h12⟩ ha12
              . rw[BP (fun h'=>h1 h'.1)] at this;exact this
            . exact BQ
            . exact BI
      _=ofReal Ck*∫⁻ t2 in Ioi v,ofReal ((t2-v)^(2*(1:W)-1)*ZV Q t2):=Xs h0 (ZV Q) (Yd Q) (Ye Q)
      _<=ofReal Ck*ofReal (2^(2*(1:W))*(|v| ^ (2*(1:W))+Z5 1 Q^2)/(2*1)):=UF (Ym BI Q hQ) BQ
      _=_:=by rw[<- TH h0,BF]
   exact Bh (Ba d d) hB
 . rw[BP hp1.ne']
   let T:Set (W×W):={w:W×W | w.1<w.2};have hm:Ji T:=Gn J0 J1;obtain⟨l,h6⟩:=XX (p:=p) (N:=N) P Q (fun q=>(3/8:W)<=q) hf (Xh N) he;refine Bh (Yc (volume.restrict T) (r:=fun g e=>g.2<=e.2) (Go (J1.comp J0) (J1.comp J1)) (fun g e=>Bj g.2 e.2) h6 l) ?_
   have d:∫⁻ g in T,∫⁻ e in T,(if g.2<=e.2 then (∫⁻ c,(if R c g.1 g.2/\R c e.1 e.2 then (1:Z) else 0) ∂i)*ofReal (p*(p-1)*(g.2-g.1)^(p-2)*(p*(p-1)*(e.2-e.1)^(p-2))*(4*(6:W)^(4*K)*max |Z9 (Za (Z3 P g.1) (Z3 P e.1))| |Z9 (Za (Z3 Q g.2) (Z3 Q e.2))| *Xh N (Z3 P g.1) (Z3 Q g.2)*Xh N (Z3 P e.1) (Z3 Q e.2))) else 0)<=ofReal (Ck*(2^(2*p)*(|v| ^ (2*p)+Z5 p Q^2)/2)):=by
    refine Bh (?_:_<=∫⁻ g in T,∫⁻ e in T,if v<=g.1/\g.2<=e.2/\v<=e.1 then ofReal (p*(p-1)*(g.2-g.1)^(p-2))*ofReal (p*(p-1)*(e.2-e.1)^(p-2))*ofReal (Ck*ZV Q e.2) else 0) ?_
    . refine Td hm (Uv fun g hw=>Td hm (Uv fun e hx=>?_))
      have hn:0<=p*(p-1)*(g.2-g.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr hw.le) _);have hv:0<=p*(p-1)*(e.2-e.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr hx.le) _)
      by_cases h12:g.2<=e.2
      . rw[BO h12,TH (B1 hn hv),TH hn];have o:=k g.1 g.2 e.1 e.2
        by_cases ha:v<=g.1/\v<=e.1
        . rw[BO ⟨ha.1,h12,ha.2⟩];rw[BO ha] at o
          calc _=ofReal (p*(p-1)*(g.2-g.1)^(p-2)) *
                  ofReal (p*(p-1)*(e.2-e.1)^(p-2)) *
                  ((∫⁻ c,(if R c g.1 g.2/\R c e.1 e.2 then (1:Z) else 0) ∂i)*_):=by ring
            _<=_:=UF o BQ
        . rw[BP (fun h'=>ha ⟨h'.1,h'.2.2⟩)];rw[BP ha] at o
          calc _=ofReal (p*(p-1)*(g.2-g.1)^(p-2)) *
                  ofReal (p*(p-1)*(e.2-e.1)^(p-2)) *
                  ((∫⁻ c,(if R c g.1 g.2/\R c e.1 e.2 then (1:Z) else 0) ∂i)*_):=by ring
            _<=_*_*0:=UF o BQ
            _=0:=by simp
      . rw[BP h12];exact BQ
    rw[XA hp1 h0 (ZV Q) (Yd Q) (Ye Q)]
    calc _<=ofReal (Ck*p)*ofReal (2^(2*p)*(|v| ^ (2*p)+Z5 p Q^2)/(2*p)):=
          UF (Ym hp Q hQ) BQ
      _=_:=by rw[<- TH (B1 h0 (by linarith))];congr 1;field_simp[(show p≠0 by linarith)]
   exact Bh (Ba d d) hB
set_option maxHeartbeats 1200000 in
lemma Vs {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :
 let h:=Z8 N
 let k:=U7 h P Q
 let h4:(U5 h)->(U5 h)->W:=fun c z2=>if p=1 then ∫ t:W,YE N (Z3 P t) (Z3 Q t) (Z1 t c.1) (Z1 t c.2) (Z1 t z2.1) (Z1 t z2.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*YE N (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 z2.1) (Z1 w.2 z2.2)
 ∫⁻ c,∫⁻ z2,ofReal |h4 c z2| ∂k ∂k<=ofReal (8000000000*2^p*(Z5 p P+Z5 p Q)*rate N):=by
 intro h k h4;let K:=YZ N;let L:=Zc N;have hi:(0:W)<(h:W):=Zs hU.hN3;have hL0:0<=L:=by linarith[hU.hL_ge]
 have ht:B0 (GA (Xi N)):=(Gm.mul ((Uk.comp ((J0.mul Gm).div_const _)).add Gm)).min (Gm.mul ((Uk.comp ((J1.mul Gm).div_const _)).add Gm))
 have hv:Ji {q:W | q<(3/8:W)}:=Gn Jr Gm;obtain⟨he,hn⟩:=X3 hp hU P Q (fun q=>q<(3/8:W)) hv (Xi N) ht (fun a b=>WT hU.hN3 a b) (fun ps qt a1 b1 hp0 hp1 hq0 hq1 _ hgood hpoly _=>(XM hU.hN3 hp0 hp1 hq0 hq1 hgood hpoly).1);refine X4 hU P Q h4 he (Bh hn ?_)
 let R:(U5 h)->W->W->Prop:=fun c s t=>Zk (Z1 s c.1) (Z1 t c.2)/\Zo N (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2)/\Zy N (Z1 s c.1) (Z1 t c.2)/\Z3 Q t<(3/8:W);let n:W:=Zn Q (3/4);have v:∀ c s t,R c s t->t<n:=fun c s t ⟨_,_,_,hq38⟩=>by
  by_contra hnot;push Not at hnot
  linarith[(ZM Q ⟨by norm_num,by norm_num⟩ t).mp hnot]
 have h7:∀ s1 t1 s2 t2,(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂k)<=ofReal (min 1 ((h:W)*Z3 P s2)):=fun s1 t1 s2 t2=>by
  refine Bh (Wg (N:=N) P Q R (fun a1 _=>if ∃ i,a1 i=true then 1 else 0) (fun _ _=>by split_ifs <;> norm_num) (fun _ _=>by split_ifs <;> norm_num) (fun c s t hR=>BO hR.1.1) s1 t1 s2 t2) (UL ?_)
  have hw:∑ a1:U3 h,∑ b1:U3 h,Z0 (Z3 P s2) a1*Z0 (Z3 Q t2) b1*(if ∃ i,a1 i=true then 1 else 0)=(∑ a1:U3 h,(if ∃ i,a1 i=true then Z0 (Z3 P s2) a1 else 0))*(∑ b1:U3 h,Z0 (Z3 Q t2) b1):=by
   rw[J5];refine Gp rfl fun a1 _=>?_
   rw[J4];refine Gp rfl fun b1 _=>by split_ifs <;> ring
  rw[hw,Zi,BF];exact Yt (Zf P s2) (Zj P s2)
 let Ck:W:=8000000000000000000*(6:W)^(4*K)*(L^2/(h:W));have h5:0<=Ck:=by positivity
 have l:∀ s1 t1 s2 t2,(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂k)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *Xi N (Z3 P s1) (Z3 Q t1)*Xi N (Z3 P s2) (Z3 Q t2))<=if t1<n/\t2<n then ofReal (Ck*Z3 P s2) else 0:=by
  intro s1 t1 s2 t2
  by_cases j3:∃ c,R c s1 t1/\R c s2 t2
  . rcases j3 with ⟨c,hR1,hR2⟩
    rw[BO ⟨v c s1 t1 hR1,v c s2 t2 hR2⟩];have hj:=(XM hU.hN3 (Zf P s2) (Zj P s2) (Zf Q t2) (Zj Q t2) hR2.2.1 hR2.2.2.1).2;have hx:=Wm hU (Zf P s1) (Zj P s1) (Zf Q t1) (Zj Q t1) (Zf P s2) (Zj P s2) (Zf Q t2) (Zj Q t2) hj;have hy:0<=min 1 ((h:W)*Z3 P s2):=BM JM (B1 hi.le (Zf P s2))
    calc _<=ofReal (min 1 ((h:W)*Z3 P s2))*_:=Uz (h7 s1 t1 s2 t2) BQ
      _=ofReal (4*(6:W)^(4*K)*(min 1 ((h:W)*Z3 P s2)*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q t1) (Z3 Q t2))| *Xi N (Z3 P s1) (Z3 Q t1)*Xi N (Z3 P s2) (Z3 Q t2))):=by rw[<- TH hy];congr 1;ring
      _<=ofReal (4*(6:W)^(4*K)*(2000000000000000000*(L^2/(h:W))*Z3 P s2)):=UL (UF hx (by positivity))
      _=ofReal (Ck*Z3 P s2):=by dsimp only[Ck];congr 1;ring
  . have hz:(∫⁻ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0) ∂k)=0:=by
     simp_rw[show ∀ c,(if R c s1 t1/\R c s2 t2 then (1:Z) else 0)=0 from fun c=>BP (fun hc=>j3 ⟨c,hc⟩),Jd]
    rw[hz,Br];exact BQ
 have hk:|n| ^ (2*p)<=4*Z5 p Q^2:=by have hq:=Xr hp (by norm_num:(0:W)<3/4) (by norm_num:(3/4:W)<1) Q hQ;rw[show min (3/4:W) (1-3/4)=1/4 by norm_num] at hq;linarith
 have hB:ofReal (Ck*(2^(2*p)*(|n| ^ (2*p)+Z5 p P^2)/2))+ofReal (Ck*(2^(2*p)*(|n| ^ (2*p)+Z5 p P^2)/2))<=ofReal (64000000000000000000*((6:W)^(2*K)*L/sqrt (h:W))^2*(2^p*(Z5 p P+Z5 p Q))^2):=by have h0:=Xj (M1:=Z5 p Q) (M2:=Z5 p P) hU Tb Tb hk;rwa [Bm (Z5 p Q) (Z5 p P)] at h0
 have g:=Y9 (a:=-n) hp (fun u=>Z3 P (-u)) (fun u=>Zf P (-u)) (fun u=>Zj P (-u)) (Y1 hp P hP);rw[BA n] at g
 rcases Ja hp with rfl | hp1
 . rw[BO rfl];obtain⟨o,hg⟩:=W7 (N:=N) P Q (fun q=>q<(3/8:W)) hv (Xi N) ht
   refine Bh (Yc volume (r:=fun s1 s2=>s2<=s1) (Go J1 J0) (fun s1 s2=>Bj s2 s1) hg o) ?_
   have d:∫⁻ s1:W,∫⁻ s2:W,(if s2<=s1 then (∫⁻ c,(if R c s1 s1/\R c s2 s2 then (1:Z) else 0) ∂k)*ofReal (4*(6:W)^(4*K)*max |Z9 (Za (Z3 P s1) (Z3 P s2))| |Z9 (Za (Z3 Q s1) (Z3 Q s2))| *Xi N (Z3 P s1) (Z3 Q s1)*Xi N (Z3 P s2) (Z3 Q s2)) else 0)<=ofReal (Ck*(2^(2*(1:W))*(|n| ^ (2*(1:W))+Z5 1 P^2)/2)):=by
    let H:W->W->Z:=fun s1 s2=>if s2<=s1/\s1<n then ofReal (Ck*Z3 P s2) else 0;have h8:B0 (GA H):=J3 ((Go J1 J0).inter (Gn J0 Gm)) (Gm.mul ((Z7 P).comp J1)).ennreal_ofReal Gm;have hr:TY Neg.neg (volume:Bv W) volume:=Ur volume
    calc _<=∫⁻ s1:W,∫⁻ s2:W,H s1 s2:=Jb fun s1=>Jb fun s2=>by
          dsimp only[H];split_ifs with h21 hb1
          . have:=l s1 s1 s2 s2;rw[BO ⟨hb1.2,J8 hb1.1 hb1.2⟩] at this;exact this
          . have:=l s1 s1 s2 s2
            by_cases h1:s1<n
            . exact absurd ⟨h21,h1⟩ hb1
            . rw[BP (fun h'=>h1 h'.1)] at this;exact this
          . exact BQ
          . exact BI
      _=∫⁻ t1:W,∫⁻ t2:W,H (-t1) (-t2):=by have h9:B0 (fun s1:W=>∫⁻ s2:W,H s1 s2):=Uh h8;rw[<- hr.lintegral_comp h9];exact GR fun t1=>(hr.lintegral_comp (h8.comp (Gm.prodMk Jr))).symm
      _<=∫⁻ t1:W,∫⁻ t2:W,(if -n<=t1/\t1<=t2 then ofReal (Ck*Z3 P (-t2)) else 0):=Jb fun t1=>Jb fun t2=>by
            dsimp only[H];split_ifs with h1 h2
            . exact BI
            . exact absurd ⟨by linarith[h1.2],by linarith[h1.1]⟩ h2
            . exact BQ
            . exact BI
      _=ofReal Ck*∫⁻ t2 in Ioi (-n),ofReal ((t2-(-n))^(2*(1:W)-1)*Z3 P (-t2)):=Xs h5 (fun u=>Z3 P (-u)) ((Z7 P).comp J2) (fun u=>Zf P (-u))
      _<=ofReal Ck*ofReal (2^(2*(1:W))*(|n| ^ (2*(1:W))+Z5 1 P^2)/(2*1)):=UF g BQ
      _=_:=by rw[<- TH h5,BF]
   exact Bh (Ba d d) hB
 . rw[BP hp1.ne']
   let T:Set (W×W):={w:W×W | w.1<w.2};have h6:Ji T:=Gn J0 J1;obtain⟨o,hg⟩:=XX (p:=p) (N:=N) P Q (fun q=>q<(3/8:W)) hv (Xi N) ht;refine Bh (Yc (volume.restrict T) (r:=fun j e=>e.1<=j.1) (Go (J0.comp J1) (J0.comp J0)) (fun j e=>Bj e.1 j.1) hg o) ?_
   have d:∫⁻ j in T,∫⁻ e in T,(if e.1<=j.1 then (∫⁻ c,(if R c j.1 j.2/\R c e.1 e.2 then (1:Z) else 0) ∂k)*ofReal (p*(p-1)*(j.2-j.1)^(p-2)*(p*(p-1)*(e.2-e.1)^(p-2))*(4*(6:W)^(4*K)*max |Z9 (Za (Z3 P j.1) (Z3 P e.1))| |Z9 (Za (Z3 Q j.2) (Z3 Q e.2))| *Xi N (Z3 P j.1) (Z3 Q j.2)*Xi N (Z3 P e.1) (Z3 Q e.2))) else 0)<=ofReal (Ck*(2^(2*p)*(|n| ^ (2*p)+Z5 p P^2)/2)):=by
    let H:(W×W)->(W×W)->Z:=fun j e=>if e.1<=j.1/\j.2<n/\e.2<n then ofReal (p*(p-1)*(j.2-j.1)^(p-2))*ofReal (p*(p-1)*(e.2-e.1)^(p-2))*ofReal (Ck*Z3 P e.1) else 0;have h8:B0 (GA H):=by
     have j4:B0 (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)):=Gm.mul ((J1.sub J0).pow_const _)
     exact J3 ((Go (J0.comp J1) (J0.comp J0)).inter ((Gn (J1.comp J0) Gm).inter (Gn (J1.comp J1) Gm))) (((j4.comp J0).ennreal_ofReal.mul (j4.comp J1).ennreal_ofReal).mul (Gm.mul ((Z7 P).comp (J0.comp J1))).ennreal_ofReal)
      Gm
    let ψ:W×W->W×W:=fun w=>(-w.2,-w.1);have hm:TY ψ volume volume:=(by rw[T3];exact ((Ur volume).prod (Ur volume)).comp Un)
    have ha:∀ f:W×W->Z,B0 f->(∫⁻ w in T,f w)=∫⁻ u in T,f (ψ u):=fun f hf=>by
     rw[<- Tw h6,<- hm.lintegral_comp (hf.indicator h6),<- Tw h6];refine GR fun u=>?_
     by_cases hu:u∈T
     . have hd:ψ u∈T:=(by change u.1<u.2 at hu;change -u.2 < -u.1;linarith);rw[Tq hd,Tq hu]
     . have hd:ψ u ∉ T:=fun h=>hu (by change -u.2 < -u.1 at h;change u.1<u.2;linarith);rw[UU hd,UU hu]
    refine Bh (?_:_<=∫⁻ j in T,∫⁻ e in T,H j e) ?_
    . refine Td h6 (Uv fun j jb=>Td h6 (Uv fun e jc=>?_))
      have j5:0<=p*(p-1)*(j.2-j.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr jb.le) _);have ja:0<=p*(p-1)*(e.2-e.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (B9.mpr jc.le) _);dsimp only[H]
      by_cases h21:e.1<=j.1
      . rw[BO h21,TH (B1 j5 ja),TH j5];have z:=l j.1 j.2 e.1 e.2
        by_cases hb:j.2<n/\e.2<n
        . rw[BO ⟨h21,hb.1,hb.2⟩];rw[BO hb] at z
          calc _=ofReal (p*(p-1)*(j.2-j.1)^(p-2)) *
                  ofReal (p*(p-1)*(e.2-e.1)^(p-2)) *
                  ((∫⁻ c,(if R c j.1 j.2/\R c e.1 e.2 then (1:Z) else 0) ∂k)*_):=by ring
            _<=_:=UF z BQ
        . rw[BP (fun h'=>hb ⟨h'.2.1,h'.2.2⟩)];rw[BP hb] at z
          calc _=ofReal (p*(p-1)*(j.2-j.1)^(p-2)) *
                  ofReal (p*(p-1)*(e.2-e.1)^(p-2)) *
                  ((∫⁻ c,(if R c j.1 j.2/\R c e.1 e.2 then (1:Z) else 0) ∂k)*_):=by ring
            _<=_*_*0:=UF z BQ
            _=0:=by simp
      . rw[BP h21];exact BQ
    calc ∫⁻ j in T,∫⁻ e in T,H j e
        = ∫⁻ u1 in T,∫⁻ u2 in T,H (ψ u1) (ψ u2):=by have h9:B0 (fun j:W×W=>∫⁻ e in T,H j e):=Uh h8;rw[ha _ h9];exact T1 h6 fun u1 _=>ha _ (h8.comp (Gm.prodMk Jr))
      _<=∫⁻ u1 in T,∫⁻ u2 in T,if -n<=u1.1/\u1.2<=u2.2/\-n<=u2.1 then ofReal (p*(p-1)*(u1.2-u1.1)^(p-2))*ofReal (p*(p-1)*(u2.2-u2.1)^(p-2))*ofReal (Ck*Z3 P (-u2.2)) else 0:=Jb fun u1=>Jb fun u2=>by
            dsimp only[H,ψ];split_ifs with h1 h2
            . rw[show -u1.1 - -u1.2=u1.2-u1.1 by ring,show -u2.1 - -u2.2=u2.2-u2.1 by ring]
            . exact absurd ⟨by linarith[h1.2.1],by linarith[h1.1],by linarith[h1.2.2]⟩ h2
            . exact BQ
            . exact BI
      _=ofReal (Ck*p)*∫⁻ t2 in Ioi (-n),ofReal ((t2-(-n))^(2*p-1)*Z3 P (-t2)):=XA hp1 h5 (fun u=>Z3 P (-u)) ((Z7 P).comp J2) (fun u=>Zf P (-u))
      _<=ofReal (Ck*p)*ofReal (2^(2*p)*(|n| ^ (2*p)+Z5 p P^2)/(2*p)):=UF g BQ
      _=_:=by rw[<- TH (B1 h5 (by linarith))];congr 1;field_simp[(show p≠0 by linarith)]
   exact Bh (Ba d d) hB
def Wd (p:W):W:=38000000000000*p*(1+(p-1)*2^p)+17000000000*2^p
lemma WU {p:W} (hp:1<=p):0<Wd p:=by unfold Wd;have c:(0:W)<2^p:=Real.rpow_pos_of_pos zero_lt_two p;have h2:0<=(p-1)*2^p:=B1 (by linarith) c.le;nlinarith
lemma WE {o:Type*} [GT o] {μ:Bv o} {g i j k n q:o->W} (s:Integrable g μ) (t:Integrable i μ) (v:Integrable j μ) (w:Integrable k μ) (y:Integrable n μ) (z:Integrable q μ) :∫ x,(g x+i x+j x+k x+n x+q x) ∂μ=(∫ x,g x ∂μ)+(∫ x,i x ∂μ)+(∫ x,j x ∂μ)+(∫ x,k x ∂μ)+(∫ x,n x ∂μ)+(∫ x,q x ∂μ):=by have l:Integrable (fun x=>g x+i x) μ:=s.add t;have e:Integrable (fun x=>g x+i x+j x) μ:=l.add v;have c:Integrable (fun x=>g x+i x+j x+k x) μ:=e.add w;have d:Integrable (fun x=>g x+i x+j x+k x+n x) μ:=c.add y;rw[JF d z,JF c y,JF e w,JF l v,JF s t]
lemma Ve {o:Type*} [GT o] {μ:Bv o} {g i j k n q:o->Z} (s:B0 g) (t:B0 i) (v:B0 j) (w:B0 k) (y:B0 n) :∫⁻ x,(g x+i x+j x+k x+n x+q x) ∂μ=(∫⁻ x,g x ∂μ)+(∫⁻ x,i x ∂μ)+(∫⁻ x,j x ∂μ)+(∫⁻ x,k x ∂μ)+(∫⁻ x,n x ∂μ)+(∫⁻ x,q x ∂μ):=by have l:B0 (fun x=>g x+i x):=s.add t;have e:B0 (fun x=>g x+i x+j x):=l.add v;have c:B0 (fun x=>g x+i x+j x+k x):=e.add w;have d:B0 (fun x=>g x+i x+j x+k x+n x):=c.add y;rw[TJ d,TJ c,TJ e,TJ l,TJ s]
set_option maxHeartbeats 1200000 in
lemma W8 {p:W} (hp:1<=p) {N:ℕ} (hU:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (hP:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (hQ:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :∫⁻ xy:U5 N,ofReal |ZS p N xy.1 xy.2-XC p P Q|
 ∂(U7 N P Q) <=
 ofReal (Wd p*(Z5 p P+Z5 p Q)*rate N):=by
 let h:=Z8 N;let g:=U7 h P Q;let e:(W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W)->(U5 h)->(U5 h)->W:=fun E c d=>if p=1 then ∫ t:W,E (Z3 P t) (Z3 Q t) (Z1 t c.1) (Z1 t c.2) (Z1 t d.1) (Z1 t d.2)
  else ∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 d.1) (Z1 w.2 d.2)
 let o:=e (Yx N);let v:=e (Yy N);let h0:=e (YN N);let l:=e (fun ps qt a1 b1 _ _=>Yp N ps qt a1 b1);let z:=e (YD N);let h5:=e (YE N);have ha:∀ (E:W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W),(∀ a1 b1 a2 b2,B0 (fun pq:W×W=>E pq.1 pq.2 a1 b1 a2 b2))->B0 (GA (e E)):=by
  intro E j2;have hE:=ZO E j2
  rcases Ja hp with rfl | hp1
  . have:GA (e E)=fun k=>∫ t:W,E (Z3 P t) (Z3 Q t) (Z1 t k.1.1) (Z1 t k.1.2) (Z1 t k.2.1) (Z1 t k.2.2):=by
     ext ⟨c,d⟩;exact BO rfl
    rw[this];refine Up (Ub ?_)
    have hl:B0 (fun q:(((U5 h)×(U5 h))×W)=>((Z3 P q.2,Z3 Q q.2),((Z1 q.2 q.1.1.1,Z1 q.2 q.1.1.2),(Z1 q.2 q.1.2.1,Z1 q.2 q.1.2.2)))):=(((Z7 P).comp J1).prodMk ((Z7 Q).comp J1)).prodMk (((Z4.comp ((J0.comp (J0.comp J0)).prodMk J1)).prodMk (Z4.comp ((J1.comp (J0.comp J0)).prodMk J1))).prodMk ((Z4.comp ((J0.comp (J1.comp J0)).prodMk J1)).prodMk (Z4.comp ((J1.comp (J1.comp J0)).prodMk J1))));exact (hE.comp hl).stronglyMeasurable
  . have:GA (e E)=fun k=>∫ w in {w:W×W | w.1<w.2},p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 k.1.1) (Z1 w.2 k.1.2) (Z1 w.1 k.2.1) (Z1 w.2 k.2.2):=by
     ext ⟨c,d⟩;exact BP hp1.ne'
    rw[this];refine Up (Ub ?_)
    have hK:B0 (fun q:(((U5 h)×(U5 h))×(W×W))=>p*(p-1)*(q.2.2-q.2.1)^(p-2)):=Gm.mul (((J1.comp J1).sub (J0.comp J1)).pow_const _);have hl:B0 (fun q:(((U5 h)×(U5 h))×(W×W))=>((Z3 P q.2.1,Z3 Q q.2.2),((Z1 q.2.1 q.1.1.1,Z1 q.2.2 q.1.1.2),(Z1 q.2.1 q.1.2.1,Z1 q.2.2 q.1.2.2)))):=(((Z7 P).comp (J0.comp J1)).prodMk ((Z7 Q).comp (J1.comp J1))).prodMk (((Z4.comp ((J0.comp (J0.comp J0)).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp (J0.comp J0)).prodMk (J1.comp J1)))).prodMk ((Z4.comp ((J0.comp (J1.comp J0)).prodMk (J0.comp J1))).prodMk (Z4.comp ((J1.comp (J1.comp J0)).prodMk (J1.comp J1)))));exact (hK.mul (hE.comp hl)).stronglyMeasurable
 let h3:=e (fun _ _ a1 b1 a2 b2=>Ze N a1 b1 a2 b2);have hg:B0 (GA h3):=ha (fun _ _ a1 b1 a2 b2=>Ze N a1 b1 a2 b2) (fun _ _ _ _=>Gm);have hu:∀ xy:U5 N,ZS p N xy.1 xy.2=h3 (ZA xy.1,ZA xy.2) (Zu xy.1,Zu xy.2):=fun _=>rfl;have hx:∀ c d,h3 c d-XC p P Q=o c d+v c d+h0 c d+l c d+z c d+h5 c d:=by
  intro c d
  have n:∀ (E:W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W),(∀ a1 b1 a2 b2,B0 (fun pq:W×W=>E pq.1 pq.2 a1 b1 a2 b2))->(∀ s t,|E (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2)| <= 2)->(∀ s t,¬ Zk (Z1 s c.1) (Z1 t c.2)->E (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2)=0)->(p=1->Integrable (fun t:W=>E (Z3 P t) (Z3 Q t) (Z1 t c.1) (Z1 t c.2) (Z1 t d.1) (Z1 t d.2)))/\(1<p->IntegrableOn (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)*E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 d.1) (Z1 w.2 d.2)) {w:W×W | w.1<w.2}):=by
   intro E j2 js jh;have jt:B0 (fun w:W×W=>E (Z3 P w.1) (Z3 Q w.2) (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 d.1) (Z1 w.2 d.2)):=(ZO E j2).comp ((((Z7 P).comp J0).prodMk ((Z7 Q).comp J1)).prodMk (((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1))).prodMk ((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1)))))
   exact ZY hp c.1 c.2 (F:=fun s t=>E (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2))
    jt (by norm_num) js jh
  have h7:(p=1->Integrable (fun t:W=>Ze N (Z1 t c.1) (Z1 t c.2) (Z1 t d.1) (Z1 t d.2)))/\(1<p->IntegrableOn (fun w:W×W=>p*(p-1)*(w.2-w.1)^(p-2)*Ze N (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 d.1) (Z1 w.2 d.2)) {w:W×W | w.1<w.2}):=by
   let A:=max (Zl c.1 c.2) (Zl d.1 d.2);have hA:0<A:=J9 (ZW c.1 c.2) (JP _ _);have hq:∀ s t,s < -A\/A<=t->Ze N (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2)=0:=by
    intro s t je;have h1:∀ i,s < -A->(Z1 s c.1 i=false/\Z1 s d.1 i=false):=fun i hs=>by
     dsimp only[Z1];rw[decide_eq_false_iff_not,decide_eq_false_iff_not,BJ,BJ];have ha1:=(abs_lt.mp (Y3 c.1 c.2 i)).1;have ha2:=(abs_lt.mp (Y3 d.1 d.2 i)).1
     exact⟨by linarith[JP (Zl c.1 c.2) (Zl d.1 d.2)],
      by linarith[JC (Zl c.1 c.2) (Zl d.1 d.2)]⟩
    have h2:∀ j,A<=t->(Z1 t c.2 j=true/\Z1 t d.2 j=true):=fun j ht=>by
     dsimp only[Z1];rw[Gb,Gb];have ji:=(abs_lt.mp (ZX c.1 c.2 j)).2;have jj:=(abs_lt.mp (ZX d.1 d.2 j)).2
     exact⟨by linarith[JP (Zl c.1 c.2) (Zl d.1 d.2)],
      by linarith[JC (Zl c.1 c.2) (Zl d.1 d.2)]⟩
    rcases je with hs | ht
    . have jc:¬ (∃ i,Z1 s c.1 i=true):=fun ⟨i,hi⟩=>by simp[(h1 i hs).1] at hi
      have jd:Z2 (Z1 s d.1)=0:=(by unfold Z2;simp[(fun i=>(h1 i hs).2)]);dsimp only[Ze];rw[BP (fun h'=>jc h'.1),jd];exact JD (by linarith[Zh (Z1 t d.2)])
    . have jc:¬ (∃ j,Z1 t c.2 j=false):=fun ⟨j,hj⟩=>by simp[(h2 j ht).1] at hj
      have jd:Z2 (Z1 t d.2)=1:=by unfold Z2;simp only[(fun j=>(h2 j ht).2),↓reduceIte,Gq,Gs,Gu,JH,BF];exact GD (Zs hU.hN3).ne'
      dsimp only[Ze];rw[BP (fun h'=>jc h'.2),jd];exact JD (by linarith[Zm (Z1 s d.1)])
   have jk:B0 (fun w:W×W=>Ze N (Z1 w.1 c.1) (Z1 w.2 c.2) (Z1 w.1 d.1) (Z1 w.2 d.2)):=(ZO (fun _ _ a1 b1 a2 b2=>Ze N a1 b1 a2 b2) (fun _ _ _ _=>Gm)).comp (((Gm (a:=(0:W))).prodMk (Gm (a:=(0:W)))).prodMk (((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1))).prodMk ((Z4.comp (Gm.prodMk J0)).prodMk (Z4.comp (Gm.prodMk J1)))));constructor
   . intro _;have jl:Integrable ((Ico (-A) A).indicator fun _:W=>(1:W)):=(TN (hs:=TP.ne)).integrable_indicator G3;refine jl.mono' (jk.comp (Jr.prodMk Jr)).aestronglyMeasurable (Uv fun t=>?_)
     rw[Gl];by_cases ht:t∈Ico (-A) A
     . rw[Tq ht];exact ZF hU.hN3 _ _ _ _
     . rw[UU ht];simp only[Set.mem_Ico,not_and_or,BJ,BK] at ht;rw[hq t t ht,Bg]
   . intro hp1
     let S:Set (W×W):={w:W×W | -A<=w.1/\w.1<w.2/\w.2<A};have jm:Ji S:=(Go Gm J0).inter ((Gn J0 J1).inter (Gn J1 Gm));refine ((ZG hp1 hA).1.integrable_indicator jm).integrableOn.mono' ((Gm.mul ((J1.sub J0).pow_const _)).mul jk).aestronglyMeasurable ?_
     filter_upwards [GN (Gn J0 J1)] with w hw
     rw[Gl];have jn:0<=p*(p-1)*(w.2-w.1)^(p-2):=B1 (B1 (by linarith) (by linarith)) (Gj (by linarith[hw]) _)
     by_cases hm:w∈S
     . rw[Tq hm,Bz,Js jn];exact UZ jn (ZF hU.hN3 _ _ _ _)
     . rw[UU hm];have je:w.1 < -A\/A<=w.2:=(by by_contra hno;push Not at hno;exact hm ⟨hno.1,hw,hno.2⟩);rw[hq w.1 w.2 je,Bs,Bg]
  have h8:=n (Yy N) (Xb N) (fun s t=>by
   unfold Yy;split_ifs
   . have h1:=ZF hU.hN3 (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2);have h2:|max (Z3 P s-Z3 Q t) 0| <= 1:=(by rw[Js (JC _ _)];exact BN (by linarith[Zj P s,Zf Q t]) JM);exact Bh (By _ _) (by linarith)
   . norm_num) (fun _ _ hn=>BP (fun h'=>hn h'.1))
  have h9:=n (YN N) (XW N) (fun s t=>by
   unfold YN;split_ifs
   . have h1:|Z2 (Z1 s d.1)-Z2 (Z1 t d.2)| <= 1:=BH.mpr ⟨by linarith[Zh (Z1 s d.1),Zm (Z1 t d.2)],
      by linarith[Zm (Z1 s d.1),Zh (Z1 t d.2)]⟩
     have h2:|Z3 P s-Z3 Q t| <= 1:=BH.mpr ⟨by linarith[Zf P s,Zj Q t],by linarith[Zj P s,Zf Q t]⟩;exact Bh (By _ _) (by linarith)
   . norm_num) (fun _ _ hn=>BP (fun h'=>hn h'.1))
  have h4:=n (fun ps qt a1 b1 _ _=>Yp N ps qt a1 b1) (fun a1 b1 _ _=>X0 N a1 b1) (fun s t=>by
   dsimp only[Yp];split_ifs
   . have h1:=Xa hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) (Z1 s c.1) (Z1 t c.2);have h2:|max (Z3 P s-Z3 Q t) 0| <= 1:=(by rw[Js (JC _ _)];exact BN (by linarith[Zj P s,Zf Q t]) JM);exact Bh (By _ _) (by linarith)
   . norm_num) (fun _ _ hn=>BP (fun h'=>hn h'.1))
  have hc:=n (YD N) (XN N) (fun s t=>by
   unfold YD;split_ifs
   . have h1:=ZF hU.hN3 (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2);have h2:=Xa hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) (Z1 s c.1) (Z1 t c.2);exact Bh (By _ _) (by linarith)
   . norm_num) (fun _ _ hn=>BP (fun h'=>hn h'.1))
  have hd:=n (YE N) (XO N) (fun s t=>by
   unfold YE;split_ifs
   . have h1:=ZF hU.hN3 (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2);have h2:=Xa hU.hN3 (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) (Z1 s c.1) (Z1 t c.2);exact Bh (By _ _) (by linarith)
   . norm_num) (fun _ _ hn=>BP (fun h'=>hn h'.1))
  let ev:(W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W)->W->W->W:=fun E s t=>E (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2);let eB:W->W->W:=fun s t=>Yp N (Z3 P s) (Z3 Q t) (Z1 s c.1) (Z1 t c.2);let eK:W->W->W:=fun s t=>Ze N (Z1 s c.1) (Z1 t c.2) (Z1 s d.1) (Z1 t d.2);let eW:W->W->W:=fun s t=>max (Z3 P s-Z3 Q t) 0;have j4:∀ s t,eK s t-eW s t=ev (Yx N) s t+ev (Yy N) s t+ev (YN N) s t+eB s t+ev (YD N) s t+ev (YE N) s t:=fun s t=>Vh hU (Zf P s) (Zj P s) (Zf Q t) (Zj Q t) _ _ _ _
  rcases Ja hp with rfl | hp1
  . simp only[h3,XC,o,v,h0,l,z,h5,e,↓reduceIte];have hh:=YB P Q hP hQ
    have he:Integrable (fun t:W=>ev (Yx N) t t):=by have hy:(fun t:W=>ev (Yx N) t t)=fun t:W=>(eK t t-eW t t)-(ev (Yy N) t t+ev (YN N) t t+eB t t+ev (YD N) t t+ev (YE N) t t):=(by ext t;linarith[j4 t t]);rw[hy];exact ((h7.1 rfl).sub hh).sub (((((h8.1 rfl).add (h9.1 rfl)).add (h4.1 rfl)).add (hc.1 rfl)).add (hd.1 rfl))
    rw[<- JG (h7.1 rfl) hh,show (fun t:W=>eK t t-eW t t)=fun t:W=>ev (Yx N) t t+ev (Yy N) t t+ev (YN N) t t+eB t t+ev (YD N) t t+ev (YE N) t t from funext fun t=>j4 t t];exact WE he (h8.1 rfl) (h9.1 rfl) (h4.1 rfl) (hc.1 rfl) (hd.1 rfl)
  . simp only[h3,XC,o,v,h0,l,z,h5,e,BP hp1.ne'];have hh:=Yg P Q hp1 hP hQ;let kw:W×W->W:=fun w=>p*(p-1)*(w.2-w.1)^(p-2)
    have he:IntegrableOn (fun w:W×W=>kw w*ev (Yx N) w.1 w.2) {w:W×W | w.1<w.2}:=by have hy:(fun w:W×W=>kw w*ev (Yx N) w.1 w.2)=fun w:W×W=>(kw w*eK w.1 w.2-kw w*eW w.1 w.2)-(kw w*ev (Yy N) w.1 w.2+kw w*ev (YN N) w.1 w.2+kw w*eB w.1 w.2+kw w*ev (YD N) w.1 w.2+kw w*ev (YE N) w.1 w.2):=(by ext w;have:=congrArg (fun x=>kw w*x) (j4 w.1 w.2);linarith);rw[hy];exact ((h7.2 hp1).sub hh).sub (((((h8.2 hp1).add (h9.2 hp1)).add (h4.2 hp1)).add (hc.2 hp1)).add (hd.2 hp1))
    rw[<- JG (h7.2 hp1) hh,show (fun w:W×W=>kw w*eK w.1 w.2-kw w*eW w.1 w.2)=fun w:W×W=>kw w*ev (Yx N) w.1 w.2+kw w*ev (Yy N) w.1 w.2+kw w*ev (YN N) w.1 w.2+kw w*eB w.1 w.2+kw w*ev (YD N) w.1 w.2+kw w*ev (YE N) w.1 w.2 from funext fun w=>by have:=congrArg (fun x=>kw w*x) (j4 w.1 w.2);linarith];exact WE he (h8.2 hp1) (h9.2 hp1) (h4.2 hp1) (hc.2 hp1) (hd.2 hp1)
 simp_rw[hu];rw[Wk P Q (fun c d=>ofReal |h3 c d-XC p P Q|) (UE.comp (hg.sub Gm)).ennreal_ofReal];have hb:∀ (E:W->W->(U3 h)->(U3 h)->(U3 h)->(U3 h)->W),(∀ a1 b1 a2 b2,B0 (fun pq:W×W=>E pq.1 pq.2 a1 b1 a2 b2))->B0 (fun k:((U5 h)×(U5 h))=>ofReal |e E k.1 k.2|):=fun E j2=>(UE.comp (ha E j2)).ennreal_ofReal;have hz:=hb (Yx N) (XV N);have j0:=hb (Yy N) (Xb N);have j1:=hb (YN N) (XW N);have hr:=hb (fun ps qt a1 b1 _ _=>Yp N ps qt a1 b1) (fun a1 b1 _ _=>X0 N a1 b1);have j8:=hb (YD N) (XN N);have jr:=hb (YE N) (XO N);have jf:∀ c d,ofReal |h3 c d-XC p P Q| <=ofReal |o c d| + ofReal |v c d| + ofReal |h0 c d| +ofReal |l c d| + ofReal |z c d| + ofReal |h5 c d|:=fun c d=>by
  rw[hx c d,<- TI (B5 _) (B5 _),
   <- TI (by positivity) (B5 _),<- TI (by positivity) (B5 _),
   <- TI (by positivity) (B5 _),<- TI (by positivity) (B5 _)]
  refine UL ?_
  linarith[B7 (o c d+v c d+h0 c d+l c d+z c d) (h5 c d),B7 (o c d+v c d+h0 c d+l c d) (z c d),B7 (o c d+v c d+h0 c d) (l c d),B7 (o c d+v c d) (h0 c d),B7 (o c d) (v c d)]
 have ho:(∫⁻ c,∫⁻ d,ofReal |h3 c d-XC p P Q| ∂g ∂g)<=(∫⁻ c,∫⁻ d,ofReal |o c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,ofReal |v c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,ofReal |h0 c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,ofReal |l c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,ofReal |z c d| ∂g ∂g)+(∫⁻ c,∫⁻ d,ofReal |h5 c d| ∂g ∂g):=by
  rw[<- Jc (f:=fun k=>ofReal |h3 k.1 k.2-XC p P Q|) (UE.comp (hg.sub Gm)).ennreal_ofReal.aemeasurable,
   <- Jc _ hz.aemeasurable,<- Jc _ j0.aemeasurable,
   <- Jc _ j1.aemeasurable,<- Jc _ hr.aemeasurable,
   <- Jc _ j8.aemeasurable,<- Jc _ jr.aemeasurable,
   <- Ve hz j0 j1 hr j8]
  exact Jb fun k=>jf k.1 k.2
 refine Bh ho ?_
 have ji:=VC hp hU P Q hP hQ;have jj:=VD hp hU P Q hP hQ;have jv:=VB hp hU P Q hP hQ;have jw:=Vq hp hU P Q hP hQ;have jx:=Vr hp hU P Q hP hQ;have jy:=Vs hp hU P Q hP hQ;have h1p:0<=1+(p-1)*2^p:=by have:0<=(p-1)*2^p:=B1 (by linarith) (Gj JN p);linarith
 have jz:0<=Z5 p P+Z5 p Q:=B2 Tb Tb;have k0:0<=rate N:=Gk _;have h2p0:(0:W)<=2^p:=Gj JN p
 calc _<=ofReal (16*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N) +
         ofReal (37000000000000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N) +
         ofReal (8*2^p*(Z5 p P+Z5 p Q)*rate N) +
         ofReal (28200000*p*(1+(p-1)*2^p)*(Z5 p P+Z5 p Q)*rate N) +
         ofReal (8000000000*2^p*(Z5 p P+Z5 p Q)*rate N) +
         ofReal (8000000000*2^p*(Z5 p P+Z5 p Q)*rate N):=
       Ba (Ba (Ba (Ba (Ba ji jj) jv) jw) jx) jy
   _<=ofReal (Wd p*(Z5 p P+Z5 p Q)*rate N):=by
       rw[<- TI (by positivity) (by positivity),
         <- TI (by positivity) (by positivity),
         <- TI (by positivity) (by positivity),
         <- TI (by positivity) (by positivity),
         <- TI (by positivity) (by positivity)]
       refine UL ?_
       have jg:16*(1+(p-1)*2^p)+37000000000000*p*(1+(p-1)*2^p)+8*2^p+28200000*p*(1+(p-1)*2^p)+8000000000*2^p+8000000000*2^p<=Wd p:=(by unfold Wd;nlinarith);have hmul:=Uz (Uz jg jz) k0;linarith
lemma Vi {p:W} (j:1<=p) {N:ℕ} (v:Zt N) (P Q:Bv W) [Tj P] [Tj Q] (k:∫⁻ x,(ofReal |x|)^(2*p) ∂P<⊤) (l:∫⁻ y,(ofReal |y|)^(2*p) ∂Q<⊤) :∫⁻ xy:U5 N,ofReal |W4 p N xy.1 xy.2-(transportPower p P Q).toReal|
 ∂(U7 N P Q) <=
 ofReal (2*Wd p*(Z5 p P+Z5 p Q)*rate N):=by
 have e:(transportPower p P Q).toReal=XC p P Q+XC p Q P:=by
  rcases Ja j with rfl | hp1
  . simp only[XC,↓reduceIte];exact Xv P Q k l
  . simp only[XC,BP hp1.ne'];exact Xc P Q hp1 k l
 let c:Bv (U4 N):=U6 N P;let d:Bv (U4 N):=U6 N Q;have n:B0 (fun xy:U5 N=>ofReal |ZS p N xy.1 xy.2-XC p P Q|):=(UE.comp ((ZE p N).sub Gm)).ennreal_ofReal;have hm2:B0 (fun xy:U5 N=>ofReal |ZS p N xy.2 xy.1-XC p Q P|):=(UE.comp (((ZE p N).comp GM).sub Gm)).ennreal_ofReal;have g:∫⁻ xy:U5 N,ofReal |ZS p N xy.2 xy.1-XC p Q P| ∂(c.prod d)=∫⁻ yx:U5 N,ofReal |ZS p N yx.1 yx.2-XC p Q P| ∂(d.prod c):=(by have o:TY Prod.swap (c.prod d) (d.prod c):=Un;exact o.lintegral_comp ((UE.comp ((ZE p N).sub Gm)).ennreal_ofReal))
 calc ∫⁻ xy,ofReal |W4 p N xy.1 xy.2-(transportPower p P Q).toReal| ∂(c.prod d)
     <= ∫⁻ xy,(ofReal |ZS p N xy.1 xy.2-XC p P Q| +ofReal |ZS p N xy.2 xy.1-XC p Q P|) ∂(c.prod d):=by
       refine Jb fun xy=>?_
       rw[e,W4,<- TI (B5 _) (B5 _)];refine UL ?_
       have i:ZS p N xy.1 xy.2+ZS p N xy.2 xy.1-(XC p P Q+XC p Q P)=(ZS p N xy.1 xy.2-XC p P Q)+(ZS p N xy.2 xy.1-XC p Q P):=(by ring);rw[i];exact B7 _ _
   _=(∫⁻ xy,ofReal |ZS p N xy.1 xy.2-XC p P Q| ∂(c.prod d))+(∫⁻ yx,ofReal |ZS p N yx.1 yx.2-XC p Q P| ∂(d.prod c)):=by rw[TJ n,g]
   _<=ofReal (Wd p*(Z5 p P+Z5 p Q)*rate N)+ofReal (Wd p*(Z5 p Q+Z5 p P)*rate N):=Ba (W8 j v P Q k l) (W8 j v Q P l k)
   _=ofReal (2*Wd p*(Z5 p P+Z5 p Q)*rate N):=by have q:0<=Wd p:=(WU j).le;have s:0<=Z5 p P+Z5 p Q:=B2 Tb Tb;have t:0<=rate N:=Gk _;rw[<- TI (by positivity) (by nlinarith[B1 q s,t])];congr 1;ring
lemma ZH {d:ℕ} :Continuous (fun θx:Bf d×Point d=>project θx.1 θx.2):=Continuous.inner (continuous_subtype_val.comp continuous_fst) continuous_snd
lemma YJ {d:ℕ} (μ:TB (Point d)) :B0 (fun θt:Bf d×W=>Z3 ((μ:Bv (Point d)).map (project θt.1)) θt.2):=by
 have g:(fun θt:Bf d×W=>Z3 ((μ:Bv (Point d)).map (project θt.1)) θt.2)=fun θt=>(∫⁻ x,(if project θt.1 x<=θt.2 then (1:Z) else 0) ∂(μ:Bv (Point d))).toReal:=by ext ⟨θ,t⟩;unfold Z3;have c:B0 (project θ):=(ZH.comp (continuous_const.prodMk continuous_id)).measurable;rw[Gf c G6];congr 1;have e:(fun x=>if project θ x<=t then (1:Z) else 0)=(project θ ⁻¹' Iic t).indicator (fun _=>(1:Z)):=(by ext x;simp[indicator]);rw[e,Tw (c G6),TK,BG]
 rw[g];refine UJ.comp (Uh (f:=fun q:(Bf d×W)×Point d=>if project q.1.1 q.2<=q.1.2 then (1:Z) else 0) ?_)
 refine J3 ?_ Gm Gm
 exact Go (ZH.measurable.comp ((J0.comp J0).prodMk J1)) (J1.comp J0)
lemma Xl {d:ℕ} {p:W} (j:1<=p) (μ ν:TB (Point d)) :B0 (fun θ:Bf d=>transportPower p ((μ:Bv (Point d)).map (project θ)) ((ν:Bv (Point d)).map (project θ))):=by
 have e:=YJ μ;have g:=YJ ν;have c:∀ (ρ:TB (Point d)) (θ:Bf d),Tj ((ρ:Bv (Point d)).map (project θ)):=fun ρ θ=>Ui (ZH.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
 rcases Ja j with rfl | hp1
 . have i:(fun θ:Bf d=>transportPower 1 ((μ:Bv (Point d)).map (project θ)) ((ν:Bv (Point d)).map (project θ)))=fun θ=>∫⁻ t:W,ofReal
    |Z3 ((μ:Bv (Point d)).map (project θ)) t-Z3 ((ν:Bv (Point d)).map (project θ)) t|:=by
    ext θ;have:=c μ θ;have:=c ν θ;exact Yn _ _
   rw[i];exact Uh (UE.comp (e.sub g)).ennreal_ofReal
 . have i:(fun θ:Bf d=>transportPower p ((μ:Bv (Point d)).map (project θ)) ((ν:Bv (Point d)).map (project θ)))=fun θ=>∫⁻ s:W,∫⁻ t:W,if s<t then ofReal (p*(p-1)*(t-s)^(p-2)*(max (Z3 ((μ:Bv (Point d)).map (project θ)) s-Z3 ((ν:Bv (Point d)).map (project θ)) t) 0+max (Z3 ((ν:Bv (Point d)).map (project θ)) s-Z3 ((μ:Bv (Point d)).map (project θ)) t) 0))
    else 0:=by
    ext θ;have:=c μ θ;have:=c ν θ;rw[Xu _ _ hp1];refine GR fun s=>?_
    rw[<- Tw G5];refine GR fun t=>?_
    simp[indicator]
   rw[i];refine Uh (ν:=(volume:Bv W)) (f:=fun q:Bf d×W=>∫⁻ t:W,if q.2<t then ofReal (p*(p-1)*(t-q.2)^(p-2)*(max (Z3 ((μ:Bv (Point d)).map (project q.1)) q.2-Z3 ((ν:Bv (Point d)).map (project q.1)) t) 0+max (Z3 ((ν:Bv (Point d)).map (project q.1)) q.2-Z3 ((μ:Bv (Point d)).map (project q.1)) t) 0)) else 0) (Uh (ν:=(volume:Bv W)) (f:=fun q:(Bf d×W)×W=>if q.1.2<q.2 then ofReal (p*(p-1)*(q.2-q.1.2)^(p-2)*(max (Z3 ((μ:Bv (Point d)).map (project q.1.1)) q.1.2-Z3 ((ν:Bv (Point d)).map (project q.1.1)) q.2) 0+max (Z3 ((ν:Bv (Point d)).map (project q.1.1)) q.1.2-Z3 ((μ:Bv (Point d)).map (project q.1.1)) q.2) 0)) else 0) ?_)
   refine J3 (Gn (J1.comp J0) J1) ?_ Gm
   have k:B0 (fun q:(Bf d×W)×W=>p*(p-1)*(q.2-q.1.2)^(p-2)):=Gm.mul ((J1.sub (J1.comp J0)).pow_const _);have l:B0 (fun q:(Bf d×W)×W=>Z3 ((μ:Bv (Point d)).map (project q.1.1)) q.1.2):=e.comp J0;have n:B0 (fun q:(Bf d×W)×W=>Z3 ((ν:Bv (Point d)).map (project q.1.1)) q.2):=g.comp ((J0.comp J0).prodMk J1);have o:B0 (fun q:(Bf d×W)×W=>Z3 ((ν:Bv (Point d)).map (project q.1.1)) q.1.2):=g.comp J0;have v:B0 (fun q:(Bf d×W)×W=>Z3 ((μ:Bv (Point d)).map (project q.1.1)) q.2):=e.comp ((J0.comp J0).prodMk J1);exact (k.mul (((l.sub n).max Gm).add ((o.sub v).max Gm))).ennreal_ofReal
lemma XT {p:W} (hp:1<=p) (P Q:Bv W) [Tj P] [Tj Q] :transportPower p P Q<=ofReal (2^p)*((∫⁻ x,(ofReal |x|)^(2*p) ∂P)^(1/2:W)+(∫⁻ y,(ofReal |y|)^(2*p) ∂Q)^(1/2:W)):=by
 have c:∀ (μ:Bv W) [Tj μ],∫⁻ x,(ofReal |x|)^p ∂μ<=(∫⁻ x,(ofReal |x|)^(2*p) ∂μ)^(1/2:W):=by
  intro μ _;set M:=∫⁻ x,(ofReal |x|)^(2*p) ∂μ
  by_cases i:M=⊤
  . rw[i,ENNReal.top_rpow_of_pos (by norm_num:(0:W)<1/2)];exact le_top
  . have hM_lt:M<⊤:=lt_top_iff_ne_top.mpr i
    have j:∫⁻ x,ofReal ((|x| ^ p)^2) ∂μ<=ofReal M.toReal:=by
     rw[Te i];refine le_of_eq (GR fun x=>?_)
     rw[<- G0 (|x| ^ p) 2,<- Jj (B5 x),show p*(2:ℕ)=2*p by push_cast;ring,Uq (B5 x) (by linarith)]
    have k:=Yr μ (UE.pow_const p) Tb j;have d:∫⁻ x,(ofReal |x|)^p ∂μ=∫⁻ x,ofReal |(|x| ^ p)| ∂μ:=GR fun x=>by
     rw[Js (Gj (B5 x) p),Uq (B5 x) (by linarith)]
    have e:ofReal (sqrt M.toReal)=M^(1/2:W):=(by rw[G2,<- Uq Tb (by norm_num),Te i]);rw[d,<- e];exact k
 refine Bh (iInf_le_of_le ⟨P.prod Q,Measure.fst_prod,Measure.snd_prod⟩ BI) ?_
 have l:∀ z:W×W,(ofReal |z.1-z.2|)^p<=ofReal (2^p)*((ofReal |z.1|)^p+(ofReal |z.2|)^p):=by
  intro ⟨x,y⟩;dsimp only
  rw[Uq (B5 _) (by linarith),Uq (B5 _) (by linarith),Uq (B5 _) (by linarith),
   <- TI (Gj (B5 _) p) (Gj (B5 _) p),
   <- TH (Gj JN p)]
  refine UL ?_
  have o:|x-y| <= 2*max |x| |y|:=by have:=By x y;linarith[JP |x| |y|,JC |x| |y|]
  have q:|x-y| ^ p<=2^p*(max |x| |y|)^p:=by rw[<- Jn JN (Gi (B5 x))];exact TZ (B5 _) o (by linarith)
  have s:(max |x| |y|)^p <= |x| ^ p + |y| ^ p:=by
   rcases Bj |x| |y| with hxy | hyx
   . rw[JD hxy];linarith[Gj (B5 x) p]
   . rw[JQ hyx];linarith[Gj (B5 y) p]
  exact Bh q (UF s (Gj JN p))
 calc ∫⁻ z,(ofReal |z.1-z.2|)^p ∂(P.prod Q)
     <= ∫⁻ z,ofReal (2^p)*((ofReal |z.1|)^p+(ofReal |z.2|)^p) ∂(P.prod Q):=Jb l
   _=ofReal (2^p)*((∫⁻ x,(ofReal |x|)^p ∂P)+(∫⁻ y,(ofReal |y|)^p ∂Q)):=by rw[To _ _ T9];congr 1;have g:B0 (fun z:W×W=>(ofReal |z.1|)^p):=(UE.comp J0).ennreal_ofReal.pow_const p;have n:B0 (fun z:W×W=>(ofReal |z.2|)^p):=(UE.comp J1).ennreal_ofReal.pow_const p;rw[TJ g,Jc _ g.aemeasurable,Jc _ n.aemeasurable];simp only[GS,JI,BF]
   _<=ofReal (2^p)*((∫⁻ x,(ofReal |x|)^(2*p) ∂P)^(1/2:W)+(∫⁻ y,(ofReal |y|)^(2*p) ∂Q)^(1/2:W)):=UF (Ba (c P) (c Q)) BQ
def Xm {d n m:ℕ} (x:Fin n->Point d) :Fin (min n m)->Point d:=fun i=>x ⟨i.1,J9 i.2 (Nat.min_le_left n m)⟩
def Xn {d n m:ℕ} (y:Fin m->Point d) :Fin (min n m)->Point d:=fun j=>y ⟨j.1,J9 j.2 (Nat.min_le_right n m)⟩
def VP (d n m:ℕ) (p:W) (z:Sample d n m):W:=∫ θ:Bf d,W4 p (min n m) (fun i=>project θ (Xm z.1 i)) (fun j=>project θ (Xn z.2 j))
 ∂directionLaw d
lemma V7 (d n m:ℕ) (p:W) (k:0<d):B0 (VP d n m p):=by
 have:Tj (directionLaw d):=Yk k;unfold VP;refine Up (Ub ?_)
 have c:B0 (fun g:(Fin (min n m)->W)×(Fin (min n m)->W)=>W4 p (min n m) g.1 g.2):=(ZE p (min n m)).add ((ZE p (min n m)).comp GM);have e:B0 (fun q:Sample d n m×Bf d=>((fun i:Fin (min n m)=>project q.2 (Xm q.1.1 i)),(fun j:Fin (min n m)=>project q.2 (Xn q.1.2 j)))):=by
  refine (Tl _ fun i=>?_).prodMk (Tl _ fun j=>?_)
  . exact ZH.measurable.comp (J1.prodMk ((Tv (⟨i.1,J9 i.2 (Nat.min_le_left n m)⟩:Fin n)).comp (J0.comp J0)))
  . exact ZH.measurable.comp (J1.prodMk ((Tv (⟨j.1,J9 j.2 (Nat.min_le_right n m)⟩:Fin m)).comp (J1.comp J0)))
 exact (c.comp e).stronglyMeasurable
set_option maxHeartbeats 1200000 in
theorem upper_bound :∀ p:W,1<=p->∃ C:W,0<C/\∃ N₀:ℕ,∀ d n m:ℕ,0<d->3<=min n m->N₀<=min n m->∀ b:W,0<b->minimaxRisk d n m p b<=ofReal (C*b*rate (min n m)):=by
 intro p hp;obtain⟨N₀,_,hr⟩:=Wz;refine⟨4*Wd p,by linarith[WU hp],N₀,?_⟩
 intro d n m hd h3 hN b hb;set N:=min n m;have hU:Zt N:=hr N hN;have:Tj (directionLaw d):=Yk hd;unfold minimaxRisk;refine iInf_le_of_le ⟨VP d n m p,V7 d n m p hd⟩ ?_
 refine iSup_le fun ⟨μ,hμ⟩=>iSup_le fun ⟨ν,hν⟩=>?_
 let c:Bf d->Bv W:=fun θ=>(μ:Bv (Point d)).map (project θ);let e:Bf d->Bv W:=fun θ=>(ν:Bv (Point d)).map (project θ);have k:∀ θ:Bf d,B0 (project θ):=fun θ=>(ZH.comp (continuous_const.prodMk continuous_id)).measurable;have t:∀ θ,Tj (c θ):=fun θ=>Ui (k θ).aemeasurable;have w:∀ θ,Tj (e θ):=fun θ=>Ui (k θ).aemeasurable;have h0:B0 (fun θ=>transportPower p (c θ) (e θ)):=Xl hp μ ν;have s:∀ (ρ:TB (Point d)),B0 (fun θ:Bf d=>(∫⁻ x,(ofReal |project θ x|)^(2*p) ∂(ρ:Bv (Point d)))^(1/2:W)):=fun ρ=>(Uh ((UE.comp ZH.measurable).ennreal_ofReal.pow_const (2*p))).pow_const _;have g:∀ (ρ:TB (Point d)) (θ:Bf d),∫⁻ r,(ofReal |r|)^(2*p) ∂((ρ:Bv (Point d)).map (project θ))=∫⁻ x,(ofReal |project θ x|)^(2*p) ∂(ρ:Bv (Point d)):=fun ρ θ=>lintegral_map ((UE.ennreal_ofReal).pow_const (2*p)) (k θ);have o:slicedPower p μ ν<⊤:=by
  have hz:slicedPower p μ ν<=ofReal (2^p)*(criticalMoment p μ+criticalMoment p ν):=by
   unfold slicedPower criticalMoment;rw[<- TJ (s μ),<- To _ _ T9];refine Jb fun θ=>?_
   have:=t θ;have:=w θ;simpa only[c,e,g] using XT hp (c θ) (e θ)
  refine J8 hz (J8 (UF (Ba hμ hν) BQ) ?_)
  exact ENNReal.mul_lt_top Ta (ENNReal.add_lt_top.mpr ⟨Ta,Ta⟩)
 have h6:∀ᵐ θ ∂directionLaw d,transportPower p (c θ) (e θ)<⊤:=ae_lt_top h0 o.ne;have ha:Integrable (fun θ=>(transportPower p (c θ) (e θ)).toReal) (directionLaw d):=by
  refine⟨(UJ.comp h0).aestronglyMeasurable,?_⟩
  rw[Ux];refine J8 (Jb fun θ=>?_) o
  rw[Ts Tb];exact ENNReal.ofReal_toReal_le
 have h4:(slicedPower p μ ν).toReal=∫ θ,(transportPower p (c θ) (e θ)).toReal ∂directionLaw d:=by rw[integral_toReal h0.aemeasurable h6];rfl
 have h7:∀ z:Sample d n m,Integrable (fun θ:Bf d=>W4 p N (fun i=>project θ (Xm z.1 i)) (fun j=>project θ (Xn z.2 j))) (directionLaw d):=by
  intro z;let Rz:W:=(∑ i:Fin N,‖Xm z.1 i‖)+(∑ j:Fin N,‖Xn z.2 j‖)+1;have hRz:0<=Rz:=(by have h1:0<=∑ i:Fin N,‖Xm z.1 i‖:=G9 fun _ _=>norm_nonneg _;have h2:0<=∑ j:Fin N,‖Xn z.2 j‖:=G9 fun _ _=>norm_nonneg _;linarith)
  have hu:B0 (fun θ:Bf d=>W4 p N (fun i=>project θ (Xm z.1 i)) (fun j=>project θ (Xn z.2 j))):=by have hl:B0 (fun xy:U5 N=>W4 p N xy.1 xy.2):=(ZE p N).add ((ZE p N).comp GM);have j0:B0 (fun θ:Bf d=>((fun i:Fin N=>project θ (Xm z.1 i)),(fun j:Fin N=>project θ (Xn z.2 j)))):=(Tl _ fun i=>(ZH.comp (continuous_id.prodMk continuous_const)).measurable).prodMk (Tl _ fun j=>(ZH.comp (continuous_id.prodMk continuous_const)).measurable);exact hl.comp j0
  refine Ty hu.aestronglyMeasurable (2*(2*Rz)^p) (Uv fun θ=>?_)
  rw[Gl,W4];have hc:‖(θ:Point d)‖=1:=UN.mp θ.2;have l:∀ v:Point d,|project θ v| <= ‖v‖:=fun v=>by
   unfold project
   calc |inner W (θ:Point d) v| <= ‖(θ:Point d)‖*‖v‖:=
         abs_real_inner_le_norm _ _
     _=‖v‖:=by rw[hc,BG]
  let px:U4 N:=fun i=>project θ (Xm z.1 i);let py:U4 N:=fun j=>project θ (Xn z.2 j);have hrad1:Zl px py<=Rz:=(by unfold Zl;have hx:=G8 fun i (_:i∈(univ:Finset (Fin N)))=>l (Xm z.1 i);have hy:=G8 fun j (_:j∈(univ:Finset (Fin N)))=>l (Xn z.2 j);linarith)
  have hrad2:Zl py px<=Rz:=by unfold Zl;have hx:=G8 fun i (_:i∈(univ:Finset (Fin N)))=>l (Xm z.1 i);have hy:=G8 fun j (_:j∈(univ:Finset (Fin N)))=>l (Xn z.2 j);linarith
  have hr1:=ZW px py;have hr2:=ZW py px;have hb1:|ZS p N px py| <= (2*Rz)^p:=Bh (We hp h3 px py) (TZ (by linarith) (by linarith:2*Zl px py<=2*Rz) (by linarith));have hb2:|ZS p N py px| <= (2*Rz)^p:=Bh (We hp h3 py px) (TZ (by linarith) (by linarith:2*Zl py px<=2*Rz) (by linarith));change |ZS p N px py+ZS p N py px| <= _;exact Bh (B7 _ _) (by linarith)
 have h5:∀ θ:Bf d,TY (fun z:Sample d n m=>((fun i:Fin N=>project θ (Xm z.1 i)),(fun j:Fin N=>project θ (Xn z.2 j)))) (sampleLaw n m μ ν) ((Measure.pi fun _:Fin N=>c θ).prod (Measure.pi fun _:Fin N=>e θ)):=by intro θ;let j1:Fin N ↪ Fin n:=⟨fun i=>⟨i.1,J9 i.2 (Nat.min_le_left n m)⟩,fun i j hij=>Fin.ext (by simpa using congrArg Fin.val hij)⟩;let j2:Fin N ↪ Fin m:=⟨fun j=>⟨j.1,J9 j.2 (Nat.min_le_right n m)⟩,fun i j hij=>Fin.ext (by simpa using congrArg Fin.val hij)⟩;have j3:=Y8 (μ:Bv (Point d)) j1;have j4:=YG (μ:Bv (Point d)) (N:=N) (k θ);have j5:=Y8 (ν:Bv (Point d)) j2;have j6:=YG (ν:Bv (Point d)) (N:=N) (k θ);exact (j4.comp j3).prod (j6.comp j5)
 have hf:∀ᵐ θ ∂directionLaw d,(∫⁻ x,(ofReal |project θ x|)^(2*p) ∂(μ:Bv (Point d)))^(1/2:W)<⊤:=ae_lt_top (s μ) (J8 hμ Ta).ne;have hg:∀ᵐ θ ∂directionLaw d,(∫⁻ y,(ofReal |project θ y|)^(2*p) ∂(ν:Bv (Point d)))^(1/2:W)<⊤:=ae_lt_top (s ν) (J8 hν Ta).ne;let Ψ:Sample d n m->Bf d->Z:=fun z θ=>ofReal |W4 p N (fun i=>project θ (Xm z.1 i)) (fun j=>project θ (Xn z.2 j))-(transportPower p (c θ) (e θ)).toReal|;have hm:B0 (GA Ψ):=(by have hl:B0 (fun xy:U5 N=>W4 p N xy.1 xy.2):=(ZE p N).add ((ZE p N).comp GM);have hh:B0 (fun q:Sample d n m×Bf d=>((fun i:Fin N=>project q.2 (Xm q.1.1 i)),(fun j:Fin N=>project q.2 (Xn q.1.2 j)))):=(Tl _ fun i=>ZH.measurable.comp (J1.prodMk ((Tv (⟨i.1,J9 i.2 (Nat.min_le_left n m)⟩:Fin n)).comp (J0.comp J0)))).prodMk (Tl _ fun j=>ZH.measurable.comp (J1.prodMk ((Tv (⟨j.1,J9 j.2 (Nat.min_le_right n m)⟩:Fin m)).comp (J1.comp J0))));exact (UE.comp ((hl.comp hh).sub ((UJ.comp h0).comp J1))).ennreal_ofReal)
 have hi:∀ z:Sample d n m,ofReal |VP d n m p z-(slicedPower p μ ν).toReal| <=∫⁻ θ,Ψ z θ ∂directionLaw d:=by
  intro z
  rw[VP,h4,<- JG (h7 z) ha,
   <- UK]
  refine Bh (Ug _) (Jb fun θ=>?_)
  simp only[Ψ,UK];exact BI
 have:Tj (sampleLaw n m μ ν):=by unfold sampleLaw;infer_instance
 calc ∫⁻ z,ofReal |VP d n m p z-(slicedPower p μ ν).toReal|
         ∂sampleLaw n m μ ν
     <= ∫⁻ z,∫⁻ θ,Ψ z θ ∂directionLaw d
         ∂sampleLaw n m μ ν:=Jb hi
   _=∫⁻ θ,∫⁻ z,Ψ z θ ∂sampleLaw n m μ ν
         ∂directionLaw d:=UM hm.aemeasurable
   _<=∫⁻ θ,ofReal (2*Wd p*rate N)*((∫⁻ x,(ofReal |project θ x|)^(2*p) ∂(μ:Bv (Point d)))^(1/2:W)+(∫⁻ y,(ofReal |project θ y|)^(2*p) ∂(ν:Bv (Point d)))^(1/2:W))
         ∂directionLaw d:=by
       refine lintegral_mono_ae ?_
       filter_upwards [hf,hg] with θ hμθ hνθ
       have:=t θ;have:=w θ;have hn:∫⁻ r,(ofReal |r|)^(2*p) ∂(c θ)<⊤:=by
         rw[g]
         by_contra htop;rw[BK,top_le_iff] at htop
         rw[htop,ENNReal.top_rpow_of_pos (by norm_num:(0:W)<1/2)] at hμθ;exact lt_irrefl ⊤ hμθ
       have ho:∫⁻ r,(ofReal |r|)^(2*p) ∂(e θ)<⊤:=by
         rw[g]
         by_contra htop;rw[BK,top_le_iff] at htop
         rw[htop,ENNReal.top_rpow_of_pos (by norm_num:(0:W)<1/2)] at hνθ;exact lt_irrefl ⊤ hνθ
       have hq:∫⁻ z,Ψ z θ ∂sampleLaw n m μ ν=∫⁻ xy:U5 N,ofReal |W4 p N xy.1 xy.2-(transportPower p (c θ) (e θ)).toReal|
             ∂((Measure.pi fun _:Fin N=>c θ).prod (Measure.pi fun _:Fin N=>e θ)):=by
         have hv:B0 (fun xy:U5 N=>ofReal |W4 p N xy.1 xy.2-(transportPower p (c θ) (e θ)).toReal|):=(UE.comp (((ZE p N).add ((ZE p N).comp GM)).sub Gm)).ennreal_ofReal;exact (h5 θ).lintegral_comp hv
       rw[hq];refine Bh (Vi hp hU (c θ) (e θ) hn ho) ?_
       have j7:0<=2*Wd p*rate N:=B1 (B1 JN (WU hp).le) (Gk _);have hw:2*Wd p*(Z5 p (c θ)+Z5 p (e θ))*rate N=(2*Wd p*rate N)*(Z5 p (c θ)+Z5 p (e θ)):=(by ring);rw[hw,TH j7];unfold Z5;rw[TI Tb Tb,g μ θ,g ν θ,Te hμθ.ne,Te hνθ.ne]
   _=ofReal (2*Wd p*rate N)*(criticalMoment p μ+criticalMoment p ν):=by rw[To _ _ T9,TJ (s μ)];rfl
   _<=ofReal (2*Wd p*rate N)*(ofReal b+ofReal b):=UF (Ba hμ hν) BQ
   _=ofReal (4*Wd p*b*rate N):=by
       rw[<- TI hb.le hb.le,
         <- TH (B1 (B1 JN (WU hp).le) (show 0<=rate N from Gk _))]
       congr 1;ring
end U4b2b
end
end P_U
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12740.main := by
 intro p hp
 obtain ⟨c,hc,N1,h1⟩:=P_L.lower_bound p hp
 obtain ⟨C,hC,N2,h2⟩:=P_U.upper_bound p hp
 exact ⟨c,C,hc,hC,max N1 N2,fun d n m hd h3 hN b hb=>⟨h1 d n m hd h3 (le_trans (le_max_left _ _) hN) b hb,h2 d n m hd h3 (le_trans (le_max_right _ _) hN) b hb⟩⟩
