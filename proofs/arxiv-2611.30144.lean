import OMAStatements.S_arxiv_2611_30144
section
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Matrix FourierTransform
open OMA.S_arxiv_2611_30144
open _root_ renaming Real->a3,Nat->a4,mul_le_mul_of_nonneg_left->b5,mul_nonneg->c7,HasDerivAt->c9,sq_nonneg->d2,Continuous->d7,real_inner_smul_left->d9,lt_of_lt_of_le->e8,abs_nonneg->f4,hasDerivAt_id->f6,le_trans->f8,mul_pos->g1,mul_one_div_cancel->g2,real_inner_self_eq_norm_sq->g6,abs_of_pos->g8,mul_le_mul_of_nonneg_right->i4,hasDerivAt_pow->i5,continuous_id->i8,real_inner_comm->j3,ofReal_integral_eq_lintegral_ofReal->j4,abs_of_nonneg->j7,inner_smul_right->j8,hasDerivAt_const->j9,one_div_le_one_div_of_le->k6,lt_of_le_of_ne->k7,smul_eq_mul->l3,norm_pos_iff->l6,mul_one->m2,norm_nonneg->n6,mul_le_mul->n7,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within->o6,mul_zero->p7,volume_preserving_piFinSuccAbove->q5,abs_real_inner_le_norm->q6,lt_of_le_of_lt->r4,finSumFinEquiv->r5,mul_comm->s4,div_le_div_of_nonneg_right->s8,mul_pow->t7,continuous_finset_sum->t9,sq_abs->v1,lt_trans->v2,measure_mono->v5,reduceIte->v6,sq_pos_of_pos->v8,MeasurableSet->v9,div_le_div_of_nonneg_left->w3,measurable_const->w4,continuous_snd->w5,MeasurePreserving->w6,IntervalIntegrable->w7,inv_pos->x3,measurable_pi_apply->x9,monotoneOn_of_deriv_nonneg->y4,abs_mul->y9,if_neg->A0,interior_subset->A6,zero_le_one->B1,setIntegral_congr_fun->B2,two_ne_zero->C4,le_antisymm->C5,continuous_abs->C6,congrArg->C7,mul_lt_mul_of_pos_left->D6,min_eq_right->D7,if_pos->E4,div_nonneg->E5,mul_ne_zero->E8,le_max_left->E9,smul_smul->F1,not_lt->F3,continuous_fst->F4,conj_trivial->F9,integral_indicator->G3,norm_smul->G4,mul_self_le_mul_self->G5,min_le_left->G6,min_eq_left->G7,continuous_iff_continuousAt->H2,measurableSet_Icc->H7,dotProduct->H8,inner_add_right->I1,dist_zero_right->I2,sub_pos->I7,measure_closedBall_lt_top->I8,sub_self->J0,integrable_finset_sum->J1,Disjoint->J2,tendsto_const_nhds->J6,nsmul_eq_mul->K2,zero_le_two->K7,HasFDerivAt->K8,two_pos->L3,mul_lt_mul_of_pos_right->L4,measurableSet_Iic->L5,sub_nonneg->L9,inner_sub_right->M3,hasFiniteIntegral_iff_ofReal->M4,div_lt_one->M5,abs_le->M6,zero_mul->N0,add_zero->N3,one_pow->O0,lt_of_mul_lt_mul_right->O1,div_le_div_iff_of_pos_right->O2,isClosed_le->O3,norm_sub_sq_real->O4,sq_eq_zero_iff->O7,measurable_snd->O8,isClosed_iInter->Q6,min_le_right->R2,self_mem_nhdsWithin->S9,div_pow->T0,zero_pow->T5,mul_nonpos_of_nonneg_of_nonpos->T6,inner_add_left->T7,one_div_pos->V4,nhdsWithin_le_nhds->V9,continuous_finset_prod->W0,tendsto_integral_of_dominated_convergence->W8,one_smul->W9,mul_left_comm->X6,real_inner_smul_right->Y2,abs_lt->Y3,norm_indicator_le_norm_self->Y9,measurable_fst->Z9,map_smul->aA,exists_hasDerivAt_eq_slope->aB,add_nonneg->aD,norm_eq_zero->aP,le_max_right->aQ,abs_sub_comm->aR,Subtype->aS,OrthonormalBasis->aT,setIntegral_mono_on->bC,measure_empty->bJ,measurable_id->bK,integral_mono->bL,IsClosed->bM,lintegral_congr->bW,sub_nonpos->cA,integral_mul_const->cB,integrableOn_const->cD,convex_Icc->cE,abs_of_neg->cF,lt_mem_nhds->cP,isOpen_lt->cQ,ae_of_all->cR,setIntegral_const->dH,one_div->dI,max_eq_right->dJ,interior_Icc->dK,inner_sub_left->dL,mul_neg_of_pos_of_neg->eK,exists_nat_one_div_lt->eL,sq_le_sq'->eS,norm_add_sq_real->eT,continuous_apply->eU,zero_lt_one->fE,zero_div->fF,zero_add->fG,sub_eq_zero->fH,max_eq_left->fI,lintegral_const_mul'->fJ,gt_mem_nhds->fK,ne_iff_lt_or_gt->fW,innerSL->gJ,IntegrableOn->gK,true_and->hE,inv_nonneg->hG,integral_prod_symm->hH,finrank_euclideanSpace_fin->hI,div_mul_eq_mul_div->hO,antitoneOn_of_deriv_nonpos->hV,add_sub_cancel->hW,add_le_add->hZ,tendsto_integral_filter_of_dominated_convergence->iL,strictMonoOn_of_deriv_pos->iM,integrable_exp_neg_mul_sq->iN,setIntegral_union->iZ,pow_pos->jA,inv_ne_zero->jB,integral_gaussian->jC,decide_eq_true_eq->jD,pi_norm_le_iff_of_nonneg->jL,one_div_lt_one_div_of_lt->jM,integrable_indicator_iff->jN,add_pos_of_nonneg_of_pos->jO,sum_inner->kB,setIntegral_le_integral->kC,norm_zero->kD,neg_zero->kE,one_le_div->lC,lt_of_not_ge->lD,le_rfl->lE,le_refl->lF,le_of_not_ge->lG,integral_sub->lH,integral_div->lI,div_le_one->lJ,StrictMonoOn->lK,dotProduct_smul->lX,lintegral_mono->nM,dotProduct_add->nN,congrFun->nO,absurd->nP,measure_iUnion_null->oP,lintegral_prod_symm->oQ,isCompact_Icc->pH,pow_nonneg->pO,measure_union_null->pP,isUnit_iff_ne_zero->pQ,continuousAt_const->pR,beq_iff_eq->pS,integral_prod_mul->qM,add_comm->qO,abs_div->qP,mul_nonneg_of_nonpos_of_nonpos->sM,div_nonpos_of_nonpos_of_nonneg->sN,compl_mem_ae_iff->sO,beq_self_eq_true->sP,IsOpen->sQ,inner_zero_left->tC,decide_eq_false->tD,continuous_norm->tE,tendsto_natCast_atTop_atTop->tN,integrableOn_Ioi_rpow_of_lt->tO,not_forall->tT,nonneg_of_mul_nonneg_right->tU,convex_Ici->tV,continuous_pow->tW,Ioo_mem_nhdsGT->tX,exists_hasDerivAt_eq_zero->uM,eventually_nhdsWithin_iff->uN,intervalIntegrable_const->uU,continuousWithinAt_const->uV,add_pos_of_pos_of_nonneg->uW
open _root_.AddHom renaming coe_mk->dC
open _root_.Bool renaming and_eq_true->n9
open _root_.Complex renaming exp->p3,I->s3,ofRealCLM->fV,continuous_ofReal->qL,ofReal_injective->qR,ofReal_zero->tS,ofReal_mul->uF,exp_mul_I->uS,I_ne_zero->uT,exp_zero->vG
open _root_.Continuous renaming intervalIntegrable->n0,integrableOn_Icc->E6,abs->uR
open _root_.ContinuousLinearMap renaming smulRight->u3
open _root_.ENNReal renaming ofReal->a9,ofReal_mul->l1,toReal_ofReal->m1,ofReal_le_ofReal->n4,ofReal_ne_top->D4,ofReal_lt_top->H4,toReal_mono->K4,ofReal_eq_ofReal_iff->S6,toReal_mul->aF,ofReal_prod_of_nonneg->dB,ofReal_le_ofReal_iff->dP,ofReal_one->lO,ofReal_add->lP,ofReal_toReal->tA,ofReal_zero->tR,toReal_pos->uE
open _root_.Equiv renaming Perm->S5,piCongrLeft->nT
open _root_.EuclideanSpace renaming single->e7,real_norm_sq_eq->f1,inner_single_left->f2,proj->B4,basisFun->eN,norm_single->mE
open _root_.Filter renaming eventually_ge_atTop->W7,eventually_lt_atBot->fD,Tendsto->jZ,eventuallyEq_iff_exists_mem->mD
open _root_.Filter.Eventually renaming of_forall->a8
open _root_.Fin renaming cons->e9,cons_zero->dX,sum_univ_succ->hD,elim0->pW
open _root_.Finset renaming univ->b4,sum_congr->b6,mem_univ->c6,mem_filter->c8,mul_sum->f3,sum_add_distrib->g4,sum_le_sum->j5,sum_nonneg->k9,sum_sub_distrib->n1,mem_erase->p5,sum_mul->q1,single_le_sum->u6,sum_comm->u8,sum_const->x4,prod_congr->x7,add_sum_erase->y3,subset_univ->y7,prod_pos->z5,sum_eq_zero_iff_of_nonneg->A5,sum_apply->B8,prod_le_prod->C8,mem_image->F2,univ_inter->J8,sum_subset->J9,mem_image_of_mem->K1,card_univ->L6,sum_bij->M8,le_sup'->M9,mul_prod_erase->N4,sum_filter->O6,sum_ite_mem->R8,sum_eq_zero->R9,disjoint_filter->S3,prod_const->U9,inf'_le->W5,disjoint_left->W6,mem_union->Y1,not_nonempty_iff_eq_empty->bI,measurable_sum->cJ,sum_union->cW,prod_eq_zero->dZ,mem_Icc->fC,prod_mul_distrib->gY,not_disjoint_iff->gZ,sum_neg_distrib->iK,sum_const_zero->jH,sum_biUnion->mB,prod_nonneg->mC,sum_lt_sum->nJ,mem_toList->nK,card_compl->nL,prod_bij->pK,Nonempty->pL,card_eq_of_bijective->pV,filter_mem_eq_inter->qK,prod_biUnion->uD,prod_subset->uO,mem_biUnion->uP,lt_inf'_iff->uQ,sum_insert->vE,filter_eq'->vF
open _root_.Fintype renaming card_fin->s6,card_subtype->O5
open _root_.Function renaming update_of_ne->C9,comp_apply->P6,update_self->cV,update_eq_self->gE,update->iB,comp_def->mA
open _root_.Int renaming lt_floor_add_one->vD
open _root_.LinearIsometry renaming mk->jF,id->jG
open _root_.LinearIsometryEquiv renaming apply_symm_apply->fO,ofSurjective->gL
open _root_.LinearMap renaming coe_mk->W1,det->fN,toMatrix_apply->pU,det_toMatrix->qQ,det_smul->tH,det_id->uB
open _root_.Matrix renaming conjTranspose_eq_transpose_of_trivial->p4,of_apply->p6,smul_apply->s7,of->t8,mul_apply->v7,diagonal->w8,star_eq_conjTranspose->z4,sum_apply->z9,posDef_iff_dotProduct_mulVec->E0,mulVec->K9,mul_assoc->Q7,add_apply->Q8,one_mulVec->U8,dotProduct_mulVec->Z8,trace_smul->bG,det_mul->bH,trace_sum->cT,one_apply->cU,smul_mul->dW,smul_mulVec->fA,det_one->fB,fromBlocks->fY,add_mulVec->fZ,isHermitian_one->iJ,mul_smul->iR,mul_one->jX,mulVec_mulVec->jY,one_apply_eq->lB,mulVec_smul->lZ,trace->nH,mulVec_add->nI,diag->oX,diagonal_mul_diagonal->pJ,one_mul->qG,mul_sub->qH,fromBlocks_multiply->qI,conjTranspose_apply->qJ,inv_eq_right_inv->sS,transpose_apply->sY,mul_nonsing_inv->sZ,vecMul_mulVec->tQ,diagonal_one->uA
open _root_.MeasurableEquiv renaming piFinSuccAbove->m6,toLp->p9
open _root_.Measure renaming volume_eq_prod->y5,real_def->Q5,restrict_univ->T9,pi->iA,measurePreserving_neg->oO,pi_univ->oW,prod_apply->tZ
open _root_.MeasureTheory renaming Integrable->d8,integral_const_mul->f7,integral_Icc_eq_integral_Ioc->t5,lintegral_image_eq_lintegral_abs_det_fderiv_mul->F5,integral_image_eq_integral_abs_det_fderiv_smul->aE
open _root_.Metric renaming mem_closedBall->A1,isBounded_iff_subset_closedBall->B3,closedBall->J7,tendsto_atTop->W3,isCompact_of_isClosed_isBounded->W4,continuousAt_iff->gX,isClosed_closedBall->qE,eventually_nhds_iff->qF
open _root_.Nat renaming cast_pos->i3,one_pos->k4,cast_nonneg->p8,cast_ne_zero->A2,le_div_iff_mul_le->A7,div_add_mod->B7,div_lt_iff_lt_mul->I0,card_eq_fintype_card->J3,mul_le_mul_right->Y4,add_le_add_right->Y5,mul_pos->gV,div_pos->gW,succ_pos->jS,sub_add_cancel->nQ,mul_div_cancel->nR,mod_lt->nS,mul_mod_left->pT,cast_le->qD,div_self->tY
open _root_.OMA.S_arxiv_2611_30144 renaming sectionVolume->d5,balancedVolume->l7,IsBalanced->R6
open _root_.PiLp renaming inner_apply->q4,volume_preserving_toLp->u5,smul_apply->w0,volume_preserving_ofLp->A8,single_apply->H3,continuous_toLp->P4,norm_single->Z1,add_apply->fU,continuous_ofLp->lA
open _root_.RCLike renaming inner_apply->o1
open _root_.Real renaming sqrt->a5,exp->a7,pi->b3,log->b7,norm_eq_abs->d3,sinc->d4,sqrt_pos->e5,exp_pos->f9,sqrt_nonneg->g9,sq_sqrt->i7,rpow_pos_of_pos->k8,exp_le_one_iff->m3,pi_ne_zero->n3,sinc_of_ne_zero->q8,pi_pos->q9,sin->r1,cos->r2,log_mul->r9,rpow_mul->v3,continuous_exp->v4,log_inv->z0,sqrt_sq->B9,rpow_nonneg->C0,exp_add->C3,hasDerivAt_sin->D3,sqrt_eq_rpow->D8,rpow_le_rpow->D9,sqrt_mul->E2,rpow_neg->E3,exp_nat_mul->I3,log_exp->I9,rpow_natCast->K3,exp_le_exp->O9,sqrt_div->Q1,hasDerivAt_exp->R3,hasDerivAt_cos->R4,add_one_le_exp->R5,mul_self_sqrt->T4,zero_rpow->X7,sin_nonneg_of_mem_Icc->X8,rpow_def_of_pos->X9,continuous_sinc->Y0,sinc_neg->aM,inv_rpow->aN,exp_zero->aO,sqrt_le_sqrt->bX,log_pow->bY,log_div->bZ,sqrt_one->dN,rpow_two->dO,rpow_sum_of_pos->dV,sin_pos_of_pos_of_lt_pi->eM,log_le_sub_one_of_pos->fT,log_rpow->gT,log_prod->gU,exp_log->jE,sin_two_pi->jQ,log_nonneg->jR,pi_gt_d4->mQ,sqrt_lt_sqrt->oK,sqrt_le_left->oL,log_one->oM,dist_eq->oN,cos_two_mul->pI,volume_Ioc->qC,sqrt_prod->sK,sinc_zero->sL,rpow_one->sU,rpow_add->sV,mul_rpow->sW,log_sqrt->sX,cos_sq'->tP,log_le_log_iff->vB,fourierInv_eq'->vC
open _root_.Set renaming mem_setOf_eq->l5,indicator_of_mem->l9,indicator_of_notMem->m7,Icc->r0,mem_univ->z3,univ->A9,uIcc_subset_uIcc->G0,mem_preimage->I4,Ioo->M7,Ioi->P5,mem_uIcc->T8,mem_Ioi->bE,mem_Ico->bF,right_mem_Icc->cG,mem_iUnion->cH,disjoint_left->cI,inter_subset_left->dG,left_mem_Icc->dM,Iio->fL,Iic->fM,right_mem_uIcc->fX,mem_inter_iff->gR,Ioc->gS,uIcc->iO,self_mem_Ici->iP,mem_empty_iff_false->iQ,mem_Iio->lN,Ici->lY,mem_union->nG,left_mem_uIcc->oU,EqOn->oV,mem_Icc->qB,Ico->sJ,uIcc_of_le->sR,disjoint_iUnion_right->sT,Iic_union_Ioc_eq_Iic->tF,Icc_subset_Icc_right->tG,indicator_nonneg->uY,PairwiseDisjoint->uZ,Iic_disjoint_Ioc->vA
open _root_.Submodule renaming smul_mem->Z6,subset_span->bD,sum_mem->lL,span_le->lM,span->uX
open _root_.Subsingleton renaming elim->dY
open _root_.Sum renaming inr->oS,inl->oT
open _root_.WithLp renaming toLp->e4,ofLp_toLp->cS,ofLp->oR
open _root_.intervalIntegral renaming integral_of_le->g3,integral_eq_sub_of_hasDerivAt->l4,integral_add_adjacent_intervals->q0,integral_finset_sum->T3,integral_const_mul->U5,integral_mono_on->W2,integral_congr->Z0,integral_congr_ae->gP,integral_comp_neg->gQ,integral_add->jP
namespace CubeProof
noncomputable section
lemma eV {k:a4} (r:Fin k->a3) (hr:∀ j,0<= r j) :
  volume {x:E k | ∀ j,|x j| ≤ r j}=∏ j:Fin k,a9 (2*r j):=by
 have h0:{x:E k | ∀ j,|x j| ≤ r j} =
   (oR:E k->(Fin k->a3)) ⁻¹' A9.pi (fun j=>r0 (-r j) (r j)):=by
  ext x;simp only[l5,I4,Set.mem_univ_pi,qB,M6]
 rw[h0,(A8 (Fin k)).measure_preimage
  (v9.univ_pi fun j=>H7).nullMeasurableSet]
 change (iA fun _:Fin k=>(volume:Measure a3)) (A9.pi fun j=>r0 (-r j) (r j))=_
 rw[Measure.pi_pi]
 refine x7 rfl fun j _=>?_
 rw[Real.volume_Icc];congr 1;ring
lemma bO {ι:Type*} {k:a4} (s:Finset ι) (g:ι->E k) (j:Fin k) :
  (∑ i∈s,g i) j=∑ i∈s,g i j:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih=>rw[vE ha,vE ha,fU,ih]
lemma s9 {k:a4} (U:E k ≃ₗᵢ[a3] E k) :
  w6 U volume volume:=by
 let b:=(eN (Fin k) a3).map U
 have h0:(b.repr:E k->E k)=U.symm:=by
  ext x j
  simp only[b,aT.repr_apply_apply,aT.map_apply,
   EuclideanSpace.basisFun_apply,LinearIsometryEquiv.inner_map_eq_flip,
   f2,one_mul,starRingEnd_apply,star_trivial]
 have hmp:w6 U.symm volume volume:=by
  simpa only[h0] using b.measurePreserving_repr
 have h1:=hmp.symm (U.symm.toHomeomorph.toMeasurableEquiv)
 simpa using h1
lemma U6 (n:a4):bM (cube n):=by
 have:cube n=⋂ i:Fin n,{x:E n | |x i| ≤ (1/2:a3)}:=by ext x;simp[cube]
 rw[this]
 exact Q6 fun i=>O3 (C6.comp (B4 i).continuous) continuous_const
lemma F8 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  v9 (f ⁻¹' cube n) :=
 ((U6 n).preimage f.continuous).measurableSet
lemma aH {n k:a4} (f:E k →ₗᵢ[a3] E n) (U:E k ≃ₗᵢ[a3] E k) :
  d5 (f.comp U.toLinearIsometry)=d5 f:=by
 unfold d5
 have h0:(f.comp U.toLinearIsometry) ⁻¹' cube n=U ⁻¹' (f ⁻¹' cube n):=rfl
 rw[h0]
 exact (s9 U).measure_preimage
  (F8 f).nullMeasurableSet
lemma eE {n k:a4} (f g:E k →ₗᵢ[a3] E n)
  (hr:f.toLinearMap.range=g.toLinearMap.range) :
  d5 f=d5 g:=by
 let ef:E k ≃ₗᵢ[a3] f.toLinearMap.range:=f.equivRange
 let eg:E k ≃ₗᵢ[a3] g.toLinearMap.range:=g.equivRange
 let er:f.toLinearMap.range ≃ₗᵢ[a3] g.toLinearMap.range:=LinearIsometryEquiv.ofEq _ _ hr
 let U:E k ≃ₗᵢ[a3] E k:=ef.trans (er.trans eg.symm)
 have h0:g.comp U.toLinearIsometry=f:=by
  apply LinearIsometry.ext;intro x
  change (eg (U x):E n)=f x
  simp[U,er,ef,eg]
 rw[<-h0,aH]
lemma u7 {n k:a4} (b:Fin n->Fin k) (j:Fin k) :
  blockSize b j=(b4.filter fun i:Fin n=>b i=j).card:=by
 unfold blockSize
 rw[J3,O5]
lemma iI {n k:a4} (b:Fin n->Fin k)
  (hsz:∀ j,blockSize b j=n/k∨blockSize b j=n/k+1)
  (h0:Nat.card {j // blockSize b j=n/k+1}=n % k) :
  ∏ j:Fin k,(blockSize b j:a3) =
   ((n/k:a4):a3)^(k-n % k)*((n/k+1:a4):a3)^(n % k):=by
 let S:Finset (Fin k):=b4.filter fun j=>blockSize b j=n/k+1
 have h1:S.card=n % k:=by
  rw[<-h0,J3,O5]
 have h2:Sᶜ.card=k-n % k:=by
  rw[nL,s6,h1]
 rw[<-Finset.prod_compl_mul_prod S]
 congr 1
 ·calc
   ∏ j∈Sᶜ,(blockSize b j:a3)
    = ∏ _j∈Sᶜ,((n/k:a4):a3):=by
     refine x7 rfl fun j hj=>?_
     have hne:blockSize b j≠n/k+1:=by simpa[S] using hj
     rcases hsz j with h | h
     ·exact_mod_cast h
     ·exact nP h hne
   _=((n/k:a4):a3)^(k-n % k):=by rw[U9,h2]
 ·calc
   ∏ j∈S,(blockSize b j:a3)
    = ∏ _j∈S,((n/k+1:a4):a3):=by
     refine x7 rfl fun j hj=>?_
     have heq:blockSize b j=n/k+1:=by simpa[S] using hj
     exact_mod_cast heq
   _=((n/k+1:a4):a3)^(n % k):=by rw[U9,h1]
def U7 {n k:a4} (b:Fin n->Fin k) (sign:Fin n->a3)
  (hsign:∀ i,sign i=1∨sign i=-1) (hpos:∀ j,0<blockSize b j) :
  E k →ₗᵢ[a3] E n:=by
 let T:E k →ₗ[a3] E n :=
  {toFun:=fun x=>e4 2 fun i=>sign i/a5 (blockSize b (b i):a3)*x (b i)
   map_add':=fun x y=>by ext i;simp[mul_add]
   map_smul':=fun c x=>by ext i;simp[X6] }
 refine T.isometryOfInner fun x y=>?_
 simp only[q4,o1,F9,T,W1,dC]
 have h1:∀ i:Fin n,
   (sign i/a5 (blockSize b (b i):a3)*y (b i)) *
    (sign i/a5 (blockSize b (b i):a3)*x (b i)) =
   (1/(blockSize b (b i):a3))*(y (b i)*x (b i)):=by
  intro i
  have hs2:sign i^2=1:=by rcases hsign i with h | h <;> rw[h] <;> norm_num
  have hbp:(0:a3)<(blockSize b (b i):a3):=i3.mpr (hpos (b i))
  have hsq:a5 (blockSize b (b i):a3)^2=(blockSize b (b i):a3):=i7 hbp.le
  field_simp[hbp.ne',(e5.mpr hbp).ne']
  rw[hs2,hsq];ring
 simp_rw[h1]
 rw[<-Finset.sum_fiberwise_of_maps_to (g:=b) (t:=b4) (fun _ _=>c6 _)]
 refine b6 rfl fun j _=>?_
 have h0:∑ i∈b4.filter (fun i:Fin n=>b i=j),
   (1/(blockSize b (b i):a3))*(y (b i)*x (b i)) =
   ∑ _i∈b4.filter (fun i:Fin n=>b i=j),
    (1/(blockSize b j:a3))*(y j*x j) :=
  b6 rfl fun i hi=>by rw[(c8.mp hi).2]
 rw[h0,x4,K2,<-u7]
 have hbp:(0:a3)<(blockSize b j:a3):=i3.mpr (hpos j)
 field_simp[hbp.ne']
lemma X4 {k:a4} (x:E k) :
  x=∑ j:Fin k,x j • e7 j (1:a3):=by
 ext j
 rw[bO]
 simp[e7,H3]
lemma eR {n k:a4} (b:Fin n->Fin k) (sign:Fin n->a3)
  (h0:∀ i,sign i=1∨sign i=-1) (h1:∀ j,0<blockSize b j) :
  (U7 b sign h0 h1).toLinearMap.range =
   uX a3 (Set.range fun j:Fin k =>
    (e4 2 (fun i=>if b i=j then sign i else 0):E n)):=by
 apply C5
 ·rintro _ ⟨x,rfl⟩
  rw[X4 x,map_sum]
  refine lL _ fun j _=>?_
  rw[aA]
  refine Z6 _ _ ?_
  have heq:(U7 b sign h0 h1).toLinearMap (e7 j (1:a3)) =
    (a5 (blockSize b j:a3))⁻¹ •
     (e4 2 (fun i=>if b i=j then sign i else 0):E n):=by
   ext i
   change sign i/a5 (blockSize b (b i):a3)*(e7 j (1:a3) (b i)) =
    (a5 (blockSize b j:a3))⁻¹*(if b i=j then sign i else 0)
   simp only[e7,H3]
   by_cases hij:b i=j
   ·subst hij;simp[div_eq_mul_inv,s4]
   ·simp[hij]
  rw[heq]
  exact Z6 _ _ (bD ⟨j,rfl⟩)
 ·rw[lM]
  rintro _ ⟨j,rfl⟩
  refine ⟨a5 (blockSize b j:a3) • e7 j (1:a3),?_⟩
  ext i
  change sign i/a5 (blockSize b (b i):a3) *
    ((a5 (blockSize b j:a3) • e7 j (1:a3)) (b i)) =
   if b i=j then sign i else 0
  simp only[w0,l3,e7,H3]
  have hbp:(0:a3)<(blockSize b j:a3):=i3.mpr (h1 j)
  by_cases hij:b i=j
  ·subst hij
   simp only[↓v6,m2]
   have hs:a5 (blockSize b (b i):a3)≠0:=(e5.mpr hbp).ne'
   field_simp[hs]
  ·simp[hij]
lemma eY {n k:a4} (b:Fin n->Fin k) (sign:Fin n->a3)
  (h0:∀ i,sign i=1∨sign i=-1) (h1:∀ j,0<blockSize b j) :
  d5 (U7 b sign h0 h1) =
   a9 (a5 (∏ j:Fin k,(blockSize b j:a3))):=by
 unfold d5
 have h3:(U7 b sign h0 h1) ⁻¹' cube n =
   {x:E k | ∀ j:Fin k,|x j| ≤ a5 (blockSize b j:a3)/2}:=by
  ext x
  change (∀ i:Fin n,|sign i/a5 (blockSize b (b i):a3)*x (b i)| ≤ 1/2)↔_
  constructor
  ·intro h j
   have hne:(b4.filter fun i:Fin n=>b i=j).Nonempty:=by
    rw[<-Finset.card_pos,<-u7];exact h1 j
   obtain ⟨i,hi⟩:=hne
   have hbi:b i=j:=(c8.mp hi).2
   have hi':=h i
   rw[hbi] at hi'
   have hs1:|sign i|=1:=by rcases h0 i with h' | h' <;> rw[h'] <;> norm_num
   have hsq:0<a5 (blockSize b j:a3):=e5.mpr (i3.mpr (h1 j))
   rw[y9,qP,hs1,g8 hsq] at hi'
   rw[dI,inv_mul_le_iff₀ hsq] at hi';linarith
  ·intro h i
   have hs1:|sign i|=1:=by rcases h0 i with h' | h' <;> rw[h'] <;> norm_num
   have hsq:0<a5 (blockSize b (b i):a3):=e5.mpr (i3.mpr (h1 (b i)))
   rw[y9,qP,hs1,g8 hsq,dI,inv_mul_le_iff₀ hsq]
   linarith [h (b i)]
 rw[h3,eV _ (fun j=>by positivity)]
 have h2:∀ j:Fin k,2*(a5 (blockSize b j:a3)/2)=a5 (blockSize b j:a3) :=
  fun j=>by ring
 simp_rw[h2]
 rw[<-dB (fun j _=>g9 _),
  sK _ (fun j _=>p8 _)]
lemma n2 {n k:a4} (hk:1<=k) (hkn:k<=n)
  (f:E k →ₗᵢ[a3] E n) (h0:R6 k f.toLinearMap.range) :
  d5 f=l7 n k:=by
 obtain ⟨b,h5,h2,hsz,h3,h1⟩:=h0
 have h4:∀ j,0<blockSize b j:=fun j=>by
  have hq:0<n/k:=gW hkn (by omega)
  rcases hsz j with h | h <;> omega
 let g:=U7 b h5 h2 h4
 have hrg:f.toLinearMap.range=g.toLinearMap.range:=by
  rw[h1,eR]
 rw[eE f g hrg,eY,
  iI b hsz h3]
 rfl
lemma P9 {n k:a4} (hk:1<=k) (hkn:k<=n) :
  ∃ f:E k →ₗᵢ[a3] E n,R6 k f.toLinearMap.range∧d5 f=l7 n k:=by
 have hk0:0<k:=by omega
 let b:Fin n->Fin k:=fun i=>⟨i.val % k,nS _ hk0⟩
 have h0:∀ j:Fin k,blockSize b j=n/k+if j.val<n % k then 1 else 0:=by
  intro j
  rw[u7]
  let m:=n/k+if j.val<n % k then 1 else 0
  refine pV (fun t ht=>⟨t*k+j.val,?_⟩) ?_ ?_ ?_
  ·have hdiv:(n/k)*k+n % k=n:=by linarith [B7 n k,s4 k (n/k)]
   by_cases hj:j.val<n % k
   ·simp only[hj,↓v6] at ht
    have h1:t*k<=(n/k)*k:=Y4 k (by omega)
    omega
   ·simp only[hj,↓v6,N3] at ht
    have h1:(t+1)*k<=(n/k)*k:=Y4 k (by omega)
    have h2:t*k+k=(t+1)*k:=by ring
    have hjk:j.val<k:=j.isLt
    omega
  ·intro i hi
   have hbi:i.val % k=j.val:=C7 Fin.val (c8.mp hi).2
   have h8:(i.val/k)*k+i.val % k=i.val:=by
    linarith [B7 i.val k,s4 k (i.val/k)]
   have h9:(n/k)*k+n % k=n:=by
    linarith [B7 n k,s4 k (n/k)]
   refine ⟨i.val/k,?_,?_⟩
   ·by_cases hj:j.val<n % k
    ·simp only[m,hj,↓v6]
     by_contra hge
     have h1:(n/k+1)*k<=(i.val/k)*k:=Y4 k (by omega)
     have hmod:n % k<k:=nS n hk0
     have h7:i.val<n:=i.isLt
     nlinarith
    ·simp only[m,hj,↓v6,N3]
     by_contra hge
     have h1:(n/k)*k<=(i.val/k)*k:=Y4 k (by omega)
     have h7:i.val<n:=i.isLt
     nlinarith
   ·ext;dsimp only;omega
  ·intro t ht
   simp only[c8,c6,hE]
   ext;simp[b,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  ·intro t1 t2 _ _ heq
   have h1:t1*k+j.val=t2*k+j.val:=C7 Fin.val heq
   exact Nat.eq_of_mul_eq_mul_right hk0 (by omega)
 have hsz:∀ j,blockSize b j=n/k∨blockSize b j=n/k+1:=fun j=>by
  rw[h0 j];split_ifs <;> simp
 have h6:Nat.card {j // blockSize b j=n/k+1}=n % k:=by
  rw[J3,O5]
  have h3:(b4.filter fun j:Fin k=>blockSize b j=n/k+1) =
    b4.filter fun j:Fin k=>j.val<n % k:=by
   ext j;simp only[c8,c6,hE,h0 j]
   split_ifs with h <;> simp[h]
  rw[h3]
  refine pV
   (fun t ht=>⟨t,v2 ht (nS n hk0)⟩) ?_ ?_ ?_
  ·intro j hj;exact ⟨j.val,(c8.mp hj).2,rfl⟩
  ·intro t ht;simp[ht]
  ·intro t1 t2 _ _ h;exact C7 Fin.val h
 have h5:∀ j,0<blockSize b j:=fun j=>by
  have hq:0<n/k:=gW hkn hk0
  rcases hsz j with h | h <;> omega
 let f:=U7 b (fun _=>1) (fun _=>Or.inl rfl) h5
 have h4:R6 k f.toLinearMap.range :=
  ⟨b,fun _=>1,fun _=>Or.inl rfl,hsz,h6,eR _ _ _ _⟩
 exact ⟨f,h4,n2 hk hkn f h4⟩
def b8 {n k:a4} (f:E k →ₗᵢ[a3] E n) (i:Fin n):E k :=
 e4 2 fun j=>f (e7 j 1) i
lemma w9 {n k:a4} (f:E k →ₗᵢ[a3] E n) (i:Fin n) (x:E k) :
  ⟪b8 f i,x⟫=f x i:=by
 conv_rhs=>rw[X4 x,map_sum]
 simp only[q4,o1,F9,b8,aA]
 rw[bO]
 refine b6 rfl fun j _=>by simp[w0,s4]
lemma q2 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  f ⁻¹' cube n={x:E k | ∀ i:Fin n,|⟪b8 f i,x⟫| ≤ (1/2:a3)}:=by
 ext x;simp only[I4,cube,l5,w9]
lemma X3 {n k:a4} (f:E k →ₗᵢ[a3] E n) (x y:E k) :
  ∑ i:Fin n,⟪b8 f i,x⟫*⟪b8 f i,y⟫=⟪x,y⟫:=by
 have h:=f.inner_map_map x y
 rw[q4] at h
 simpa only[w9,o1,F9,s4] using h
lemma F0 {n k:a4} (f:E k →ₗᵢ[a3] E n) (x:E k) :
  ∑ i:Fin n,⟪b8 f i,x⟫^2=‖x‖^2:=by
 have h:=X3 f x x
 simp_rw[<-sq] at h
 rw[h,g6]
lemma G9 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  ∑ i:Fin n,‖b8 f i‖^2=(k:a3):=by
 have h1:∀ i:Fin n,‖b8 f i‖^2=∑ j:Fin k,(f (e7 j 1) i)^2:=by
  intro i;rw[f1];rfl
 simp_rw[h1]
 rw[u8]
 have h2:∀ j:Fin k,∑ i:Fin n,(f (e7 j 1) i)^2=1:=by
  intro j
  have:=F0 f (e7 j (1:a3))
  simp only[w9,mE,d3,abs_one,O0] at this
  exact this
 simp[h2]
lemma kL {n k:a4} (f:E k →ₗᵢ[a3] E n) (i:Fin n) :
  ‖b8 f i‖^2<=1:=by
 by_cases h0:b8 f i=0
 ·simp[h0]
 ·have hpos:0<‖b8 f i‖^2:=v8 (l6.mpr h0)
  have h1:=F0 f (b8 f i)
  have hle:⟪b8 f i,b8 f i⟫^2<=∑ j:Fin n,⟪b8 f j,b8 f i⟫^2 :=
   u6 (f:=fun j=>⟪b8 f j,b8 f i⟫^2) (fun j _=>d2 _) (c6 i)
  rw[h1,g6] at hle
  nlinarith
lemma cN {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  J7 (0:E k) (1/2)⊆f ⁻¹' cube n:=by
 intro x hx
 rw[A1,I2] at hx
 rw[q2]
 intro i
 calc
  |⟪b8 f i,x⟫| ≤ ‖b8 f i‖*‖x‖:=q6 _ _
  _<=1*(1/2):=by
    have h1:‖b8 f i‖<=1:=by
     have:=kL f i;nlinarith [n6 (b8 f i)]
    exact n7 h1 hx (n6 _) B1
  _=1/2:=one_mul _
lemma Q2 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  f ⁻¹' cube n⊆J7 (0:E k) (a5 n/2):=by
 intro x hx
 rw[A1,I2]
 rw[q2] at hx
 have hsq:‖x‖^2<=(a5 n/2)^2:=by
  rw[<-F0 f x]
  calc
   ∑ i:Fin n,⟪b8 f i,x⟫^2
    ≤ ∑ _i:Fin n,((1/2:a3)^2):=j5 fun i _ =>
      sq_le_sq.mpr (by simpa[j7 (by norm_num:(0:a3)<=1/2)] using hx i)
   _=(n:a3)/4:=by simp[x4];ring
   _=(a5 n/2)^2:=by rw[T0,i7 (p8 n)];ring
 nlinarith [n6 x,g9 n]
lemma nW {n k:a4} (f:E k →ₗᵢ[a3] E n):0<d5 f:=by
 refine e8 ?_ (v5 (cN f))
 exact Metric.measure_closedBall_pos volume 0 (by norm_num)
lemma B5 {n k:a4} (f:E k →ₗᵢ[a3] E n):d5 f<⊤ :=
 r4 (v5 (Q2 f)) I8
def d6 {n k:a4} (f:E k →ₗᵢ[a3] E n):a3 :=
 (d5 f).toReal
lemma J4 {n k:a4} (f:E k →ₗᵢ[a3] E n):0<d6 f :=
 uE (nW f).ne' (B5 f).ne
lemma r3 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  a9 (d6 f)=d5 f :=
 tA (B5 f).ne
lemma mV {n:a4} (hn:1<=n) (f:E 1 →ₗᵢ[a3] E n) :
  d5 f<=l7 n 1 ∧
  (d5 f=l7 n 1↔R6 1 f.toLinearMap.range):=by
 let a:Fin n->a3:=fun i=>f (e7 0 1) i
 have hB:∑ i:Fin n,(a i)^2=1:=by
  have:=F0 f (e7 0 (1:a3))
  simp only[w9,mE,d3,abs_one,O0] at this
  exact this
 have hne:(b4:Finset (Fin n)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩
 let M:a3:=b4.sup' hne (fun i=>|a i|)
 have h6:1/a5 n<=M:=by
  have hM2:1/(n:a3)<=M^2:=by
   have h1:(1:a3)<=(n:a3)*M^2:=by
    calc
     (1:a3)=∑ i:Fin n,(a i)^2:=hB.symm
     _<=∑ _i:Fin n,M^2:=j5 fun i _=>by
       have hi:|a i| ≤ M:=M9 (fun j=>|a j|) (c6 i)
       rw[<-v1 (a i)]
       exact eS (by linarith [f4 (a i)]) hi
     _=(n:a3)*M^2:=by simp
   have hn0:(0:a3)<n:=i3.mpr hn
   rwa[div_le_iff₀ hn0,s4]
  have hM0:0<=M:=f8 (f4 (a ⟨0,hn⟩)) (M9 (fun j=>|a j|) (c6 _))
  have hsn:0<a5 n:=e5.mpr (i3.mpr hn)
  have hsq:(1/a5 n)^2<=M^2:=by
   rwa[T0,O0,i7 (p8 n)]
  nlinarith
 have h0:0<M:=e8 (by positivity) h6
 have hC:f ⁻¹' cube n={x:E 1 | ∀ j:Fin 1,|x j| ≤ 1/(2*M)}:=by
  ext x
  simp only[I4,cube,l5,Fin.forall_fin_one]
  have hfx:∀ i:Fin n,f x i=a i*x 0:=fun i=>by
   rw[<-w9 f i x,q4,Fin.sum_univ_one]
   simp[b8,a,o1,s4]
  simp_rw[hfx,y9]
  constructor
  ·intro h
   obtain ⟨i0,_,hi0⟩:=Finset.exists_mem_eq_sup' hne (fun i=>|a i|)
   have:=h i0
   rw[<-hi0] at this
   rw[le_div_iff₀ (by positivity:0<2*M)]
   linarith
  ·intro h i
   have hi:|a i| ≤ M:=M9 (fun j=>|a j|) (c6 i)
   calc
    |a i| * |x 0| ≤ M*(1/(2*M)):=n7 hi h (f4 _) h0.le
    _=1/2:=by field_simp[h0.ne']
 have h8:d5 f=a9 (1/M):=by
  unfold d5
  rw[hC,eV _ (fun _=>by positivity),Fin.prod_univ_one]
  congr 1;field_simp[h0.ne']
 have h5:l7 n 1=a9 (a5 n):=by
  unfold l7;rw[Nat.div_one,Nat.mod_one];simp
 have hle:d5 f<=l7 n 1:=by
  rw[h8,h5]
  apply n4
  have hsn:0<a5 n:=e5.mpr (i3.mpr hn)
  rw[div_le_iff₀ h0]
  linarith [(div_le_iff₀ hsn).mp h6]
 refine ⟨hle,⟨fun heq=>?_,n2 lE hn f⟩⟩
 rw[h8,h5] at heq
 have h9:M=1/a5 n:=by
  have hsn:0<a5 n:=e5.mpr (i3.mpr hn)
  have h1:1/M=a5 n:=(S6 (by positivity) hsn.le).mp heq
  field_simp[h0.ne',hsn.ne'] at h1 ⊢
  linarith
 have h3:∀ i:Fin n,|a i|=1/a5 n:=by
  have h4:∀ i:Fin n,(a i)^2<=1/(n:a3):=fun i=>by
   have hi:|a i| ≤ 1/a5 n:=h9 ▸ M9 (fun j=>|a j|) (c6 i)
   rw[<-v1 (a i)]
   calc
    |a i|^2<=(1/a5 n)^2:=eS (by linarith [f4 (a i)]) hi
    _=1/(n:a3):=by rw[T0,O0,i7 (p8 n)]
  have h7:∀ i:Fin n,(a i)^2=1/(n:a3):=by
   intro i
   by_contra hne_i
   have hlt:(a i)^2<1/(n:a3):=k7 (h4 i) hne_i
   have h2:∑ j:Fin n,(a j)^2<∑ _j:Fin n,(1/(n:a3)) :=
    nJ (fun j _=>h4 j) ⟨i,c6 i,hlt⟩
   have hn0:(n:a3)≠0:=A2.mpr (by omega)
   simp[x4,hn0] at h2
   linarith
  intro i
  have hsn:0<a5 n:=e5.mpr (i3.mpr hn)
  have:|a i|^2=(1/a5 n)^2:=by
   rw[v1,h7 i,T0,O0,i7 (p8 n)]
  nlinarith [f4 (a i)]
 refine ⟨fun _=>0,fun i=>if 0<=a i then 1 else -1,fun i=>by dsimp only;split_ifs <;> simp,
  fun j=>Or.inl (by
   rw[Fin.eq_zero j,u7];simp),
  by
    simp[Nat.div_one,Nat.mod_one,J3,O5,
    u7],?_⟩
 have hA:f.toLinearMap (e7 0 1) =
   (1/a5 n) • (e4 2 (fun i=>if 0<=a i then (1:a3) else -1):E n):=by
  ext i
  change a i=(1/a5 n)*(if 0<=a i then (1:a3) else -1)
  have hi:=h3 i
  by_cases h:0<=a i
  ·rw[E4 h,m2,<-hi,j7 h]
  ·rw[A0 h,<-hi,cF (lD h)];ring
 have hsn:0<a5 n:=e5.mpr (i3.mpr hn)
 apply C5
 ·rintro _ ⟨x,rfl⟩
  have hx:x=x 0 • e7 0 (1:a3):=by
   conv_lhs=>rw[X4 x,Fin.sum_univ_one]
  rw[hx,aA,hA,F1]
  refine Z6 _ _ (bD ?_)
  exact ⟨0,by ext i;simp⟩
 ·rw[lM]
  rintro _ ⟨j,rfl⟩
  rw[Fin.eq_zero j]
  refine ⟨a5 n • e7 0 (1:a3),?_⟩
  rw[aA,hA,F1,g2 hsn.ne',W9]
  ext i;simp
lemma pB {k:a4} (hk:1<=k) (f:E k →ₗᵢ[a3] E k) :
  d5 f<=l7 k k ∧
  (d5 f=l7 k k↔R6 k f.toLinearMap.range):=by
 have h2:Function.Bijective f :=
  (LinearMap.injective_iff_surjective.mp f.injective) |> fun h=>⟨f.injective,h⟩
 let U:E k ≃ₗᵢ[a3] E k:=gL f h2.2
 have h1:(jG:E k →ₗᵢ[a3] E k).comp U.toLinearIsometry=f:=by
  apply LinearIsometry.ext;intro x;rfl
 have h5:d5 f=1:=by
  have:d5 f=d5 (jG:E k →ₗᵢ[a3] E k):=by
   rw[<-h1,aH]
  rw[this];unfold d5
  have h6:(jG:E k →ₗᵢ[a3] E k) ⁻¹' cube k={x:E k | ∀ j:Fin k,|x j| ≤ 1/2}:=rfl
  rw[h6,eV _ (fun _=>by norm_num)]
  simp
 have h3:l7 k k=1:=by
  unfold l7;rw[tY (by omega),Nat.mod_self];simp
 have h0:f.toLinearMap.range=⊤:=LinearMap.range_eq_top.mpr h2.2
 have h4:R6 k f.toLinearMap.range:=by
  rw[h0]
  refine ⟨id,fun _=>1,fun _=>Or.inl rfl,
   fun j=>Or.inl (by
    rw[u7,tY (by omega)]
    simp[vF]),
   by
    rw[Nat.mod_self,tY (by omega),J3,O5]
    simp[u7,vF],?_⟩
  symm;rw[eq_top_iff];intro x _
  have hx:x=∑ j:Fin k,x j • (e4 2 (fun i:Fin k=>if i=j then (1:a3) else 0):E k):=by
   ext i
   rw[bO];simp[w0]
  rw[hx]
  exact lL _ fun j _=>Z6 _ _ (bD ⟨j,rfl⟩)
 rw[h5,h3]
 exact ⟨lE,⟨fun _=>h4,fun _=>rfl⟩⟩
def I5 {k:a4} {M:Matrix (Fin k) (Fin k) a3} (hM:M.PosDef) :
  Matrix (Fin k) (Fin k) a3 :=
 let U:Matrix (Fin k) (Fin k) a3:=hM.1.eigenvectorUnitary
 U*w8 (fun i=>(a5 (hM.1.eigenvalues i))⁻¹)*Uᵀ
lemma mU {k:a4} {M:Matrix (Fin k) (Fin k) a3} (hM:M.PosDef) :
  (I5 hM)ᵀ=I5 hM:=by
 unfold I5
 simp[Q7]
lemma fQ {k:a4} {M:Matrix (Fin k) (Fin k) a3} (hM:M.PosDef) :
  I5 hM*M*I5 hM=1:=by
 let U:Matrix (Fin k) (Fin k) a3:=hM.1.eigenvectorUnitary
 let D1:Matrix (Fin k) (Fin k) a3:=w8 (fun i=>(a5 (hM.1.eigenvalues i))⁻¹)
 let D2:Matrix (Fin k) (Fin k) a3:=w8 hM.1.eigenvalues
 have hU1:Uᵀ*U=1:=by
  have:=Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  simpa[U,z4,p4] using this
 have hU2:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  simpa[U,z4,p4] using this
 have h0:M=U*D2*Uᵀ:=by
  have h:=hM.1.spectral_theorem
  simpa[U,D2,Unitary.conjStarAlgAut_apply,z4,
   p4,mA] using h
 change (U*D1*Uᵀ)*M*(U*D1*Uᵀ)=1
 rw[h0]
 have h2 :
   (U*D1*Uᵀ)*(U*D2*Uᵀ)*(U*D1*Uᵀ)=U*(D1*D2*D1)*Uᵀ:=by
  simp only[Q7]
  have hA:∀ X:Matrix (Fin k) (Fin k) a3,Uᵀ*(U*X)=X:=fun X=>by
   rw[<-Q7,hU1,qG]
  rw[hA,hA]
 rw[h2]
 have h1:D1*D2*D1=1:=by
  simp only[D1,D2,pJ]
  rw[<-uA];congr 1;ext i
  have h3:=hM.eigenvalues_pos i
  have hs:=(e5.mpr h3).ne'
  have hsq:=i7 h3.le
  field_simp[hs];linarith
 rw[h1,jX,hU2]
lemma nX {k:a4} {M:Matrix (Fin k) (Fin k) a3} (hM:M.PosDef) :
  (I5 hM).det=(a5 M.det)⁻¹:=by
 let U:Matrix (Fin k) (Fin k) a3:=hM.1.eigenvectorUnitary
 have hU2:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  simpa[U,z4,p4] using this
 have h0:U.det*Uᵀ.det=1:=by rw[<-bH,hU2,fB]
 unfold I5
 rw[bH,bH,Matrix.det_diagonal]
 have:U.det*(∏ i,(a5 (hM.1.eigenvalues i))⁻¹)*Uᵀ.det =
   (U.det*Uᵀ.det)*∏ i,(a5 (hM.1.eigenvalues i))⁻¹:=by ring
 rw[this,h0,one_mul,Finset.prod_inv_distrib,
  <-sK _ (fun i _=>(hM.eigenvalues_pos i).le)]
 congr 2
 simpa using hM.1.det_eq_prod_eigenvalues.symm
lemma x8 {m k:a4} (a:Fin m->E k)
  (M:Matrix (Fin k) (Fin k) a3)
  (h0:∀ j l,M j l=∑ i:Fin m,a i j*a i l)
  (hM:M.PosDef) :
  ∃ f:E k →ₗᵢ[a3] E m,
   (∀ i,b8 f i=e4 2 (I5 hM *ᵥ (a i:Fin k->a3))) ∧
   d5 f=a9 (a5 M.det) *
    volume {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ (1/2:a3)}:=by
 let S:=I5 hM
 have h5:Sᵀ=S:=mU hM
 have hC:S*M*S=1:=fQ hM
 have h9:S.det=(a5 M.det)⁻¹:=nX hM
 have h6:0<S.det:=by rw[h9];exact x3.mpr (e5.mpr hM.det_pos)
 let T:E k →ₗ[a3] E k :=
  {toFun:=fun x=>e4 2 (S *ᵥ (x:Fin k->a3))
   map_add':=fun x y=>by ext j;simp[nI]
   map_smul':=fun c x=>by ext j;simp[lZ] }
 let A:E k →ₗ[a3] E m :=
  {toFun:=fun x=>e4 2 (fun i=>⟪a i,x⟫)
   map_add':=fun x y=>by ext i;simp[I1]
   map_smul':=fun c x=>by ext i;simp[j8] }
 let h8:E k →ₗ[a3] E m:=A.comp T
 have hB:∀ x y:E k,⟪h8 x,h8 y⟫=⟪x,y⟫:=by
  intro x y
  simp only[h8,LinearMap.comp_apply,A,T,W1,dC,
   q4,o1,F9]
  have hJ:∀ u v:E k,
    ∑ i:Fin m,⟪a i,u⟫*⟪a i,v⟫=(u:Fin k->a3) ⬝ᵥ (M *ᵥ (v:Fin k->a3)):=by
   intro u v
   simp only[q4,o1,F9,H8,K9,h0]
   calc
    ∑ i:Fin m,(∑ j:Fin k,u j*a i j)*(∑ l:Fin k,v l*a i l)
     = ∑ i:Fin m,∑ j:Fin k,∑ l:Fin k,u j*(a i j*a i l)*v l:=by
      refine b6 rfl fun i _=>?_
      rw[q1];refine b6 rfl fun j _=>?_
      rw[f3];refine b6 rfl fun l _=>by ring
    _=∑ j:Fin k,u j*∑ l:Fin k,(∑ i:Fin m,a i j*a i l)*v l:=by
      rw[u8];refine b6 rfl fun j _=>?_
      rw[u8,f3];refine b6 rfl fun l _=>?_
      rw[q1,f3];refine b6 rfl fun i _=>by ring
  have h1:=hJ (e4 2 (S *ᵥ (y:Fin k->a3))) (e4 2 (S *ᵥ (x:Fin k->a3)))
  have h2:(S *ᵥ (y:Fin k->a3)) ⬝ᵥ (M *ᵥ (S *ᵥ (x:Fin k->a3)))=(y:Fin k->a3) ⬝ᵥ (x:Fin k->a3):=by
   rw[Z8,tQ,h5,<-Z8,
    jY,hC,U8]
  have h3:(y:Fin k->a3) ⬝ᵥ (x:Fin k->a3)=∑ j:Fin k,y j*x j:=rfl
  have h4:∑ i:Fin m,⟪a i,e4 2 (S *ᵥ (y:Fin k->a3))⟫ *
    ⟪a i,e4 2 (S *ᵥ (x:Fin k->a3))⟫=∑ j:Fin k,y j*x j:=by
   rw[h1,h2,h3]
  simpa only[q4,o1,F9] using h4
 let f:E k →ₗᵢ[a3] E m:=h8.isometryOfInner hB
 refine ⟨f,fun i=>?_,?_⟩
 ·ext j
  change ⟪a i,e4 2 (S *ᵥ (e7 j (1:a3):Fin k->a3))⟫ =
   (S *ᵥ (a i:Fin k->a3)) j
  simp only[q4,o1,F9,K9,H8]
  have hSj:∀ l:Fin k,(∑ r:Fin k,S l r*(e7 j (1:a3):Fin k->a3) r)=S l j:=by
   intro l;simp[e7,H3]
  simp_rw[hSj]
  refine b6 rfl fun l _=>?_
  have:S l j=S j l:=nO (nO h5 j) l
  rw[this]
 ·unfold d5
  have hF:f ⁻¹' cube m=T ⁻¹' {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ (1/2:a3)}:=by
   ext x;rfl
  rw[hF]
  have hA:fN T=S.det:=by
   let b:=(eN (Fin k) a3).toBasis
   rw[<-qQ b]
   congr 1;ext j l
   simp[pU,b,T,K9,H8,e7,H3]
  have h7:fN T≠0:=by rw[hA];exact h6.ne'
  rw[Measure.addHaar_preimage_linearMap volume h7]
  congr 1
  rw[hA,h9,inv_inv,g8 (e5.mpr hM.det_pos)]
def Y8 (n k:a4):Set (Fin n->Fin k->a3) :=
 {A | (t8 A)ᵀ*t8 A=1}
lemma nV (n k:a4):IsCompact (Y8 n k):=by
 have hcl:bM (Y8 n k):=by
  have h1:d7 (fun A:Fin n->Fin k->a3 =>
    fun j l:Fin k=>∑ i:Fin n,A i j*A i l):=by
   fun_prop
  have heq:Y8 n k={A:Fin n->Fin k->a3 |
    (fun j l:Fin k=>∑ i:Fin n,A i j*A i l)=fun j l=>if j=l then 1 else 0}:=by
   ext A;simp only[Y8,l5]
   constructor
   ·intro h;ext j l
    have:=nO (nO h j) l
    simpa[v7,cU] using this
   ·intro h;ext j l
    have:=nO (nO h j) l
    simpa[v7,cU] using this
  rw[heq]
  exact isClosed_eq h1 continuous_const
 have hbd:Bornology.IsBounded (Y8 n k):=by
  rw[B3 0]
  refine ⟨1,fun A hA=>?_⟩
  rw[A1,I2,jL B1]
  intro i
  rw[jL B1]
  intro j
  have h0:((t8 A)ᵀ*t8 A) j j=1:=by rw[hA];simp
  simp only[v7,sY,p6] at h0
  have hle:A i j*A i j<=∑ r:Fin n,A r j*A r j :=
   u6 (f:=fun r=>A r j*A r j) (fun r _=>mul_self_nonneg _) (c6 i)
  rw[h0,<-sq] at hle
  have:|A i j| ≤ 1:=by rw[<-v1] at hle;nlinarith [f4 (A i j)]
  simpa[d3] using this
 exact W4 hcl hbd
def P3 {n k:a4} (A:Fin n->Fin k->a3) (hA:A∈Y8 n k) :
  E k →ₗᵢ[a3] E n:=by
 let M:Matrix (Fin n) (Fin k) a3:=t8 A
 let L:E k →ₗ[a3] E n :=
  {toFun:=fun x=>e4 2 (M *ᵥ (x:Fin k->a3))
   map_add':=fun x y=>by ext i;simp[nI]
   map_smul':=fun c x=>by ext i;simp[lZ] }
 refine L.isometryOfInner fun x y=>?_
 simp only[L,W1,dC,q4,o1,F9]
 change (M *ᵥ (y:Fin k->a3)) ⬝ᵥ (M *ᵥ (x:Fin k->a3))=(y:Fin k->a3) ⬝ᵥ (x:Fin k->a3)
 rw[Z8,tQ,show Mᵀ*M=1 from hA,Matrix.vecMul_one]
def F7 {n k:a4} (f:E k →ₗᵢ[a3] E n):Fin n->Fin k->a3 :=
 fun i j=>f (e7 j 1) i
lemma E7 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  F7 f∈Y8 n k:=by
 ext j l
 simp only[v7,sY,F7,p6,
  cU]
 have h:=X3 f (e7 j (1:a3)) (e7 l (1:a3))
 simp only[w9,f2,e7,H3,
  one_mul,starRingEnd_apply,star_trivial] at h
 exact h
lemma aV {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  P3 (F7 f) (E7 f)=f:=by
 apply LinearIsometry.ext;intro x;ext i
 change ((t8 (F7 f)) *ᵥ (x:Fin k->a3)) i=f x i
 rw[<-w9 f i x,q4]
 simp only[K9,H8,p6,F7,b8,
  PiLp.toLp_apply,o1,F9]
 refine b6 rfl fun j _=>s4 _ _
lemma y8 {k:a4} (a:E k) (ha:a≠0) (c:a3) :
  volume {x:E k | ⟪a,x⟫=c}=0:=by
 let S:Submodule a3 (E k):=LinearMap.ker (gJ a3 a).toLinearMap
 have hne:S≠⊤:=by
  intro h2
  have h3:a∈S:=h2 ▸ Submodule.mem_top
  have h0:⟪a,a⟫=0:=h3
  rw[g6] at h0
  exact ha (aP.mp (O7.mp h0))
 have h0:volume (S:Set (E k))=0:=Measure.addHaar_submodule volume S hne
 let x0:E k:=(c / ‖a‖^2) • a
 have h1:{x:E k | ⟪a,x⟫=c}=(fun x=>-x0+x) ⁻¹' (S:Set (E k)):=by
  ext x
  change ⟪a,x⟫=c↔⟪a,-x0+x⟫=0
  have hna:‖a‖^2≠0:=(v8 (l6.mpr ha)).ne'
  have hx0:⟪a,x0⟫=c:=by
   dsimp only[x0];rw[j8,g6];field_simp[hna]
  rw[I1,inner_neg_right,hx0]
  constructor <;> intro h <;> linarith
 rw[h1,measure_preimage_add,h0]
lemma cM (n k:a4) :
  ContinuousOn (fun A:Fin n->Fin k->a3 =>
   (volume {x:E k | ∀ i:Fin n,|(t8 A *ᵥ (x:Fin k->a3)) i| ≤ (1/2:a3)}).toReal)
   (Y8 n k):=by
 rw[Metric.continuousOn_iff]
 intro A hA ε hε
 by_contra hnot
 push_neg at hnot
 have hP:∀ m:a4,∃ B∈Y8 n k,dist B A<(1:a3)/(m+1) ∧
   ε<=dist ((volume {x:E k | ∀ i:Fin n,|(t8 B *ᵥ (x:Fin k->a3)) i| ≤ 1/2}).toReal)
       ((volume {x:E k | ∀ i:Fin n,|(t8 A *ᵥ (x:Fin k->a3)) i| ≤ 1/2}).toReal):=by
  intro m;exact hnot (1/(m+1)) (by positivity)
 choose B hB_mem hB_dist hB_far using hP
 have h6:Tendsto B atTop (𝓝 A):=by
  rw[W3]
  intro δ hδ
  obtain ⟨M,hM⟩:=eL hδ
  exact ⟨M,fun m hm=>e8 (hB_dist m)
   (f8 (k6 (by positivity) (by exact_mod_cast Y5 hm 1)) hM.le)⟩
 let h2:(Fin n->Fin k->a3)->Set (E k):=fun M =>
  {x:E k | ∀ i:Fin n,|(t8 M *ᵥ (x:Fin k->a3)) i| ≤ (1/2:a3)}
 let R:a3:=a5 n/2
 let h8:Set (E k):=J7 (0:E k) R
 have hR:∀ M∈Y8 n k,h2 M⊆h8:=fun M hM=>by
  have h:=Q2 (P3 M hM)
  simpa[h2,h8,R,P3,cube] using h
 have hB:∀ M:Fin n->Fin k->a3,v9 (h2 M):=fun M=>by
  have:h2 M=⋂ i:Fin n,{x:E k | |(t8 M *ᵥ (x:Fin k->a3)) i| ≤ 1/2}:=by
   ext x;simp[h2]
  rw[this]
  refine v9.iInter fun i=>(O3 ?_ continuous_const).measurableSet
  have hQ:d7 (fun x:E k=>∑ j:Fin k,M i j*x j):=by
   refine t9 _ fun j _=>continuous_const.mul (B4 j).continuous
  simpa[K9,H8] using hQ.abs
 have h3:∀ M∈Y8 n k,
   (volume (h2 M)).toReal=∫ x:E k,(h2 M).indicator (fun _=>(1:a3)) x:=by
  intro M hM
  rw[G3 (hB M),dH,l3,m2,Q5]
 let bdy:Set (E k):=⋃ i:Fin n,{x:E k | |(t8 A *ᵥ (x:Fin k->a3)) i|=1/2}
 have hC:volume bdy=0:=by
  refine oP fun i=>?_
  let h7:E k:=e4 2 (fun j=>A i j)
  have h4:∀ x:E k,(t8 A *ᵥ (x:Fin k->a3)) i=⟪h7,x⟫:=fun x=>by
   simp[K9,H8,q4,h7,o1,s4]
  by_cases h0:h7=0
  ·have hS:{x:E k | |(t8 A *ᵥ (x:Fin k->a3)) i|=1/2}=∅:=by
    ext x;simp[h4,h0]
   rw[hS,bJ]
  ·have hL:{x:E k | |(t8 A *ᵥ (x:Fin k->a3)) i|=1/2} =
     {x:E k | ⟪h7,x⟫=1/2}∪{x:E k | ⟪h7,x⟫=-(1/2)}:=by
    ext x;simp only[l5,nG,h4]
    exact abs_eq (by norm_num:(0:a3)<=1/2)
   rw[hL]
   exact pP (y8 h7 h0 (1/2))
    (y8 h7 h0 (-(1/2)))
 have hF:∀ᵐ x ∂(volume:Measure (E k)),
   Tendsto (fun m=>(h2 (B m)).indicator (fun _=>(1:a3)) x) atTop
    (𝓝 ((h2 A).indicator (fun _=>(1:a3)) x)):=by
  have h5:∀ᵐ x ∂(volume:Measure (E k)),x ∉ bdy:=by
   rw[ae_iff];simpa using hC
  filter_upwards [h5] with x hx
  have h9:∀ i:Fin n,Tendsto (fun m=>|(t8 (B m) *ᵥ (x:Fin k->a3)) i|) atTop
    (𝓝 |(t8 A *ᵥ (x:Fin k->a3)) i|):=fun i=>by
   have hc:d7 (fun M:Fin n->Fin k->a3=>|(t8 M *ᵥ (x:Fin k->a3)) i|):=by
    have:(fun M:Fin n->Fin k->a3=>|(t8 M *ᵥ (x:Fin k->a3)) i|) =
      fun M=>|∑ j:Fin k,M i j*x j|:=by ext M;simp[K9,H8]
    rw[this];fun_prop
   exact (hc.tendsto A).comp h6
  by_cases hK:x∈h2 A
  ·have hJ:∀ i:Fin n,|(t8 A *ᵥ (x:Fin k->a3)) i| < 1/2:=fun i=>by
    refine k7 (hK i) ?_
    intro heq;exact hx (cH.mpr ⟨i,heq⟩)
   have hev:∀ᶠ m in atTop,x∈h2 (B m):=by
    have h1:∀ i:Fin n,∀ᶠ m in atTop,|(t8 (B m) *ᵥ (x:Fin k->a3)) i| ≤ 1/2:=fun i =>
     ((h9 i).eventually (fK (hJ i))).mono fun _ h=>h.le
    exact Filter.eventually_all.mpr h1
   rw[l9 hK]
   exact J6.congr' (hev.mono fun m hm=>(l9 hm _).symm)
  ·have hmem':∃ i:Fin n,(1/2:a3) < |(t8 A *ᵥ (x:Fin k->a3)) i|:=by
    simpa[h2] using hK
   obtain ⟨i,hi⟩:=hmem'
   have hev:∀ᶠ m in atTop,x ∉ h2 (B m):=by
    exact ((h9 i).eventually (cP hi)).mono fun m hm hKm=>F3.mpr (hKm i) hm
   rw[m7 hK]
   exact J6.congr' (hev.mono fun m hm=>(m7 hm _).symm)
 have hT:d8 (h8.indicator (fun _=>(1:a3))) (volume:Measure (E k)) :=
  (cD (hs:=I8.ne)).integrable_indicator
   qE.measurableSet
 have hN:Tendsto (fun m=>(volume (h2 (B m))).toReal) atTop (𝓝 ((volume (h2 A)).toReal)):=by
  simp_rw[fun m=>h3 (B m) (hB_mem m),h3 A hA]
  refine W8 (h8.indicator (fun _=>(1:a3)))
   (fun m=>(w4.indicator (hB (B m))).aestronglyMeasurable)
   hT (fun m=>a8 fun x=>?_) hF
  rw[d3]
  by_cases hx:x∈h2 (B m)
  ·rw[l9 hx,l9 (hR (B m) (hB_mem m) hx),abs_one]
  ·rw[m7 hx,abs_zero]
   exact uY (fun _ _=>B1) x
 obtain ⟨m,hm⟩:=W3.mp hN ε hε
 exact F3.mpr (hB_far m) (hm m lE)
lemma I6 {n k:a4} (hk:1<=k) (hkn:k<=n) :
  ∃ f_max:E k →ₗᵢ[a3] E n,∀ f:E k →ₗᵢ[a3] E n,d5 f<=d5 f_max:=by
 obtain ⟨f0,_,_⟩:=P9 hk hkn
 have hne:(Y8 n k).Nonempty:=⟨F7 f0,E7 f0⟩
 obtain ⟨h3,h0,h6⟩ :=
  (nV n k).exists_isMaxOn hne (cM n k)
 let h4:=P3 h3 h0
 refine ⟨h4,fun f=>?_⟩
 rw[<-r3 f,<-r3 h4]
 apply n4
 have h5:∀ (A:Fin n->Fin k->a3) (hA:A∈Y8 n k),
   d6 (P3 A hA) =
    (volume {x:E k | ∀ i:Fin n,|(t8 A *ᵥ (x:Fin k->a3)) i| ≤ 1/2}).toReal :=
  fun _ _=>rfl
 have h1:d6 f =
   (volume {x:E k | ∀ i:Fin n,|(t8 (F7 f) *ᵥ (x:Fin k->a3)) i| ≤ 1/2}).toReal:=by
  rw[<-h5 (F7 f) (E7 f),aV]
 have h2:d6 h4 =
   (volume {x:E k | ∀ i:Fin n,|(t8 h3 *ᵥ (x:Fin k->a3)) i| ≤ 1/2}).toReal :=
  h5 h3 h0
 rw[h1,h2]
 exact h6 (E7 f)
end
end CubeProof
namespace BrunnMinkowski
structure Box (k:a4) where
 lo:Fin k->a3
 hi:Fin k->a3
def Box.set {k:a4} (B:Box k):Set (Fin k->a3) :=
 A9.pi fun j=>sJ (B.lo j) (B.hi j)
def Box.Nonempty {k:a4} (B:Box k):Prop :=
 ∀ j,B.lo j<B.hi j
def Box.vol {k:a4} (B:Box k):a3 :=
 ∏ j:Fin k,max 0 (B.hi j-B.lo j)
lemma Box.vol_pos {k:a4} {B:Box k} (hB:B.Nonempty):0<B.vol :=
 z5 fun j _=>lt_max_of_lt_right (I7.mpr (hB j))
lemma Box.vol_nonneg {k:a4} (B:Box k):0<=B.vol :=
 mC fun j _=>E9 _ _
lemma Box.measurableSet {k:a4} (B:Box k):v9 B.set :=
 v9.univ_pi fun _=>measurableSet_Ico
lemma Box.volume_eq {k:a4} (B:Box k) :
  (volume:Measure (Fin k->a3)) B.set=a9 B.vol:=by
 change (iA fun _:Fin k=>(volume:Measure a3)) (A9.pi fun j=>sJ (B.lo j) (B.hi j))=_
 rw[Measure.pi_pi]
 simp_rw[Real.volume_Ico]
 rw[Box.vol,dB (fun j _=>E9 _ _)]
 refine x7 rfl fun j _=>?_
 by_cases h:B.lo j<=B.hi j
 ·rw[dJ (L9.mpr h)]
 ·push_neg at h
  rw[fI (cA.mpr h.le),ENNReal.ofReal_of_nonpos (cA.mpr h.le),tR]
def L1 {k:a4} (A B:Set (Fin k->a3)):Set (Fin k->a3) :=
 {z | ∃ x∈A,∃ y∈B,∀ j,z j=(x j+y j)/2}
lemma Box.midSum_subset {k:a4} (P Q:Box k) (hP:P.Nonempty) (hQ:Q.Nonempty) :
  Box.set ⟨fun j=>(P.lo j+Q.lo j)/2,fun j=>(P.hi j+Q.hi j)/2⟩ ⊆
   L1 P.set Q.set:=by
 intro z hz
 simp only[Box.set,Set.mem_pi,z3,bF,true_implies] at hz
 have ht:∀ j,∃ x∈sJ (P.lo j) (P.hi j),∃ y∈sJ (Q.lo j) (Q.hi j),
   z j=(x+y)/2:=by
  intro j
  have hα:0<P.hi j-P.lo j:=I7.mpr (hP j)
  have hβ:0<Q.hi j-Q.lo j:=I7.mpr (hQ j)
  let t:a3:=(2*z j-(P.lo j+Q.lo j))/((P.hi j-P.lo j)+(Q.hi j-Q.lo j))
  have ht0:0<=t:=E5 (by linarith [(hz j).1]) (by linarith)
  have ht1:t<1:=(M5 (by linarith)).mpr (by linarith [(hz j).2])
  refine ⟨P.lo j+t*(P.hi j-P.lo j),⟨by nlinarith,by nlinarith⟩,
      Q.lo j+t*(Q.hi j-Q.lo j),⟨by nlinarith,by nlinarith⟩,?_⟩
  have h0:(P.hi j-P.lo j)+(Q.hi j-Q.lo j)≠0:=by linarith
  dsimp only[t]
  field_simp[h0];ring
 choose x hx y hy hxy using ht
 exact ⟨x,fun j _=>hx j,y,fun j _=>hy j,hxy⟩
lemma Box.vol_midSum_ge {k:a4} (P Q:Box k) (hP:P.Nonempty) (hQ:Q.Nonempty) :
  a9 (a5 (P.vol*Q.vol))<=volume (L1 P.set Q.set):=by
 let M:Box k:=⟨fun j=>(P.lo j+Q.lo j)/2,fun j=>(P.hi j+Q.hi j)/2⟩
 calc
  a9 (a5 (P.vol*Q.vol))
   ≤ a9 M.vol:=by
    apply n4
    have h1:a5 (P.vol*Q.vol) =
      ∏ j:Fin k,a5 (max 0 (P.hi j-P.lo j)*max 0 (Q.hi j-Q.lo j)):=by
     rw[Box.vol,Box.vol,<-gY,
      sK _ (fun j _=>c7 (E9 _ _) (E9 _ _))]
    rw[h1,Box.vol]
    refine C8 (fun j _=>g9 _) fun j _=>?_
    have hα:0<=P.hi j-P.lo j:=(I7.mpr (hP j)).le
    have hβ:0<=Q.hi j-Q.lo j:=(I7.mpr (hQ j)).le
    rw[dJ hα,dJ hβ]
    have hM:M.hi j-M.lo j=((P.hi j-P.lo j)+(Q.hi j-Q.lo j))/2:=by
     dsimp only[M];ring
    rw[hM,dJ (by linarith)]
    have hsq:(a5 ((P.hi j-P.lo j)*(Q.hi j-Q.lo j)))^2 ≤
      (((P.hi j-P.lo j)+(Q.hi j-Q.lo j))/2)^2:=by
     rw[i7 (c7 hα hβ)]
     nlinarith [d2 ((P.hi j-P.lo j)-(Q.hi j-Q.lo j))]
    nlinarith [g9 ((P.hi j-P.lo j)*(Q.hi j-Q.lo j))]
  _=volume M.set:=(Box.volume_eq M).symm
  _<=volume (L1 P.set Q.set):=v5 (Box.midSum_subset P Q hP hQ)
def Box.splitL {k:a4} (j:Fin k) (c:a3) (B:Box k):Box k :=
 ⟨B.lo,iB B.hi j (min (B.hi j) c)⟩
def Box.splitR {k:a4} (j:Fin k) (c:a3) (B:Box k):Box k :=
 ⟨iB B.lo j (max (B.lo j) c),B.hi⟩
lemma Box.splitL_set {k:a4} (j:Fin k) (c:a3) (B:Box k) :
  (B.splitL j c).set=B.set∩{x | x j<c}:=by
 ext x;simp only[Box.set,Box.splitL,gR,Set.mem_pi,z3,
  bF,true_implies,l5]
 constructor
 ·intro h
  refine ⟨fun i=>?_,?_⟩
  ·by_cases hi:i=j
   ·subst hi;have:=h i;simp at this;exact ⟨this.1,this.2.1⟩
   ·have:=h i;simpa[C9 hi] using this
  ·have:=h j;simp at this;exact this.2.2
 ·rintro ⟨hB,hxc⟩ i
  by_cases hi:i=j
  ·subst hi;simp[(hB i).1,(hB i).2,hxc]
  ·simp[C9 hi,hB i]
lemma Box.splitR_set {k:a4} (j:Fin k) (c:a3) (B:Box k) :
  (B.splitR j c).set=B.set∩{x | c<=x j}:=by
 ext x;simp only[Box.set,Box.splitR,gR,Set.mem_pi,z3,
  bF,true_implies,l5]
 constructor
 ·intro h
  refine ⟨fun i=>?_,?_⟩
  ·by_cases hi:i=j
   ·subst hi;have:=h i;simp at this;exact ⟨this.1.1,this.2⟩
   ·have:=h i;simpa[C9 hi] using this
  ·have:=h j;simp at this;exact this.1.2
 ·rintro ⟨hB,hxc⟩ i
  by_cases hi:i=j
  ·subst hi;simp[(hB i).1,(hB i).2,hxc]
  ·simp[C9 hi,hB i]
lemma Box.splitL_vol_add_splitR_vol {k:a4} (j:Fin k) (c:a3) (B:Box k) :
  (B.splitL j c).vol+(B.splitR j c).vol=B.vol:=by
 have h1:a9 ((B.splitL j c).vol+(B.splitR j c).vol)=a9 B.vol:=by
  rw[lP (Box.vol_nonneg _) (Box.vol_nonneg _),<-Box.volume_eq,<-Box.volume_eq,
   <-Box.volume_eq,Box.splitL_set,Box.splitR_set]
  rw[<-measure_union]
  ·congr 1;ext x;simp only[nG,gR,l5]
   rcases lt_or_ge (x j) c with h | h <;> simp[h,F3.mpr,not_le.mpr]
  ·rw[cI];intro x hx1 hx2
   exact F3.mpr (show c<=x j from hx2.2) (show x j<c from hx1.2)
  ·exact B.measurableSet.inter (measurableSet_le w4 (x9 j))
 exact (S6 (aD (Box.vol_nonneg _) (Box.vol_nonneg _))
  (Box.vol_nonneg _)).mp h1
lemma Box.splitL_vol_continuous {k:a4} (j:Fin k) (B:Box k) :
  d7 (fun c:a3=>(B.splitL j c).vol):=by
 unfold Box.vol Box.splitL
 refine W0 _ fun i _=>?_
 by_cases hi:i=j
 ·subst hi;simp only[cV]
  exact continuous_const.max ((continuous_const.min i8).sub continuous_const)
 ·simp only[C9 hi];exact continuous_const
def N8 {k:a4} (S:List (Box k)):Prop :=
 S≠[]∧(∀ B∈S,B.Nonempty)∧S.Pairwise (fun A B=>J2 A.set B.set)
def k2 {k:a4} (S:List (Box k)):Set (Fin k->a3) :=
 ⋃ B∈S,B.set
def f5 {k:a4} (S:List (Box k)):a3 :=
 (S.map Box.vol).sum
lemma iW {k:a4} {S:List (Box k)} (hS:N8 S):0<f5 S:=by
 rcases S with _ | ⟨B,rest⟩
 ·exact nP rfl hS.1
 ·unfold f5;simp only[List.map_cons,List.sum_cons]
  have hB:=Box.vol_pos (hS.2.1 B List.mem_cons_self)
  have hr:0<=(rest.map Box.vol).sum :=
   List.sum_nonneg (fun x hx=>by obtain ⟨C,_,rfl⟩:=List.mem_map.mp hx;exact Box.vol_nonneg C)
  linarith
lemma dA {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  f5 (S.map (Box.splitL j c))+f5 (S.map (Box.splitR j c))=f5 S:=by
 induction S with
 | nil=>simp[f5]
 | cons B rest ih =>
  simp only[f5,List.map_cons,List.sum_cons] at ih ⊢
  linarith [Box.splitL_vol_add_splitR_vol j c B]
noncomputable def A4 {k:a4} (j:Fin k) (c:a3) (S:List (Box k)):List (Box k) :=
 letI:=Classical.decPred (fun B:Box k=>B.Nonempty)
 (S.map (Box.splitL j c)).filter (fun B=>decide B.Nonempty)
noncomputable def A3 {k:a4} (j:Fin k) (c:a3) (S:List (Box k)):List (Box k) :=
 letI:=Classical.decPred (fun B:Box k=>B.Nonempty)
 (S.map (Box.splitR j c)).filter (fun B=>decide B.Nonempty)
lemma aL {k:a4} (L:List (Box k)) :
  letI:=Classical.decPred (fun B:Box k=>B.Nonempty)
  f5 (L.filter (fun B=>decide B.Nonempty))=f5 L:=by
 classical
 induction L with
 | nil=>simp[f5]
 | cons B rest ih =>
  simp only[List.filter_cons,f5,List.map_cons,List.sum_cons] at ih ⊢
  by_cases hB:B.Nonempty
  ·rw[jD.mpr hB];simp only[↓v6,List.map_cons,List.sum_cons]
   rw[<-ih]
  ·rw[tD hB];simp only[Bool.false_eq_true,↓v6]
   have h0:B.vol=0:=by
    simp only[Box.Nonempty,tT,F3] at hB
    obtain ⟨j,hj⟩:=hB
    exact dZ (c6 j) (fI (cA.mpr hj))
   rw[h0,fG];exact ih
lemma R1 {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  f5 (A4 j c S)=f5 (S.map (Box.splitL j c)) :=
 aL _
lemma Z7 {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  f5 (A3 j c S)=f5 (S.map (Box.splitR j c)) :=
 aL _
lemma fR {k:a4} (j:Fin k) (L:List (Box k)) :
  d7 (fun d:a3=>f5 (L.map (Box.splitL j d))):=by
 induction L with
 | nil=>simp only[List.map_nil,f5,List.sum_nil];exact continuous_const
 | cons B r ihr =>
  have:(fun d:a3=>f5 ((B :: r).map (Box.splitL j d))) =
    fun d=>(B.splitL j d).vol+f5 (r.map (Box.splitL j d)):=by
   ext d;simp[f5]
  rw[this];exact (Box.splitL_vol_continuous j B).add ihr
lemma tK {k:a4} (j:Fin k) (L:List (Box k)) :
  ∃ d0:a3,∀ B∈L,d0<=B.lo j:=by
 induction L with
 | nil=>exact ⟨0,fun _ h=>by simp at h⟩
 | cons B r ihr =>
  obtain ⟨d0,hd0⟩:=ihr
  exact ⟨min d0 (B.lo j),fun C hC=>by
   rcases List.mem_cons.mp hC with rfl | hCr
   ·exact R2 _ _
   ·exact f8 (G6 _ _) (hd0 C hCr)⟩
lemma tL {k:a4} (j:Fin k) (L:List (Box k)) :
  ∃ d1:a3,∀ B∈L,B.hi j<=d1:=by
 induction L with
 | nil=>exact ⟨0,fun _ h=>by simp at h⟩
 | cons B r ihr =>
  obtain ⟨d1,hd1⟩:=ihr
  exact ⟨max d1 (B.hi j),fun C hC=>by
   rcases List.mem_cons.mp hC with rfl | hCr
   ·exact aQ _ _
   ·exact f8 (hd1 C hCr) (E9 _ _)⟩
lemma iX {k:a4} (L:List (Box k)):v9 (k2 L):=by
 induction L with
 | nil=>simp[k2]
 | cons B rest ih =>
  have h0:k2 (B :: rest)=B.set∪k2 rest:=by ext x;simp[k2]
  rw[h0];exact B.measurableSet.union ih
lemma kJ {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  (A4 j c S).length<=S.length:=by
 unfold A4;exact f8 (List.length_filter_le _ _) (by simp)
lemma kI {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  (A3 j c S).length<=S.length:=by
 unfold A3;exact f8 (List.length_filter_le _ _) (by simp)
lemma iF {k:a4} (j:Fin k) (c:a3) {S:List (Box k)}
  (hS:N8 S) (h0:0<f5 (A4 j c S)) :
  N8 (A4 j c S):=by
 refine ⟨?_,?_,?_⟩
 ·intro h1;rw[h1] at h0;simp[f5] at h0
 ·intro B hB;unfold A4 at hB
  simpa[List.mem_filter] using (List.mem_filter.mp hB).2
 ·unfold A4
  refine List.Pairwise.filter _ ?_
  rw[List.pairwise_map]
  refine hS.2.2.imp fun {A B} hAB=>?_
  rw[Box.splitL_set,Box.splitL_set]
  exact hAB.mono dG dG
lemma iE {k:a4} (j:Fin k) (c:a3) {S:List (Box k)}
  (hS:N8 S) (h0:0<f5 (A3 j c S)) :
  N8 (A3 j c S):=by
 refine ⟨?_,?_,?_⟩
 ·intro h1;rw[h1] at h0;simp[f5] at h0
 ·intro B hB;unfold A3 at hB
  simpa[List.mem_filter] using (List.mem_filter.mp hB).2
 ·unfold A3
  refine List.Pairwise.filter _ ?_
  rw[List.pairwise_map]
  refine hS.2.2.imp fun {A B} hAB=>?_
  rw[Box.splitR_set,Box.splitR_set]
  exact hAB.mono dG dG
lemma cY {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  k2 (A4 j c S)⊆k2 S∩{x | x j<c}:=by
 intro x hx
 simp only[k2,cH,exists_prop] at hx
 obtain ⟨B,hB,hxB⟩:=hx
 unfold A4 at hB
 obtain ⟨hBm,_⟩:=List.mem_filter.mp hB
 obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hBm
 rw[Box.splitL_set] at hxB
 exact ⟨Set.mem_iUnion₂.mpr ⟨A,hA,hxB.1⟩,hxB.2⟩
lemma cX {k:a4} (j:Fin k) (c:a3) (S:List (Box k)) :
  k2 (A3 j c S)⊆k2 S∩{x | c<=x j}:=by
 intro x hx
 simp only[k2,cH,exists_prop] at hx
 obtain ⟨B,hB,hxB⟩:=hx
 unfold A3 at hB
 obtain ⟨hBm,_⟩:=List.mem_filter.mp hB
 obtain ⟨A,hA,rfl⟩:=List.mem_map.mp hBm
 rw[Box.splitR_set] at hxB
 exact ⟨Set.mem_iUnion₂.mpr ⟨A,hA,hxB.1⟩,hxB.2⟩
lemma jJ {L:List a3} {x:a3} (hx:x∈L) (hnn:∀ y∈L,0<=y) :
  x<=L.sum:=by
 induction L with
 | nil=>simp at hx
 | cons a rest ih =>
  simp only[List.sum_cons]
  rcases List.mem_cons.mp hx with rfl | hr
  ·have h0:0<= rest.sum:=List.sum_nonneg fun y hy=>hnn y (List.mem_cons_of_mem _ hy)
   linarith
  ·have ha:0<=a:=hnn a List.mem_cons_self
   linarith [ih hr fun y hy=>hnn y (List.mem_cons_of_mem _ hy)]
lemma jW {k:a4} :
  ∀ m:a4,∀ S T:List (Box k),S.length+T.length<= m →
   N8 S->N8 T →
   a9 (a5 (f5 S*f5 T))<=volume (L1 (k2 S) (k2 T)):=by
 intro m
 induction m with
 | zero =>
  intro S _ hR hS _
  rcases S with _ | ⟨_,_⟩
  ·exact nP rfl hS.1
  ·simp at hR
 | succ m ih =>
  intro S T hR hS hT
  have h5:∀ (S1 T1:List (Box k)),S1.length+T1.length<= m+1 →
    N8 S1->N8 T1->2<=S1.length →
    a9 (a5 (f5 S1*f5 T1)) ≤
     volume (L1 (k2 S1) (k2 T1)):=by
   intro S1 T1 vN hS1 hT1 s0
   rcases S1 with _ | ⟨P1,_ | ⟨P2,rest⟩⟩
   ·simp at s0
   ·simp at s0
   ·have hP1:P1.Nonempty:=hS1.2.1 P1 List.mem_cons_self
    have hP2:P2.Nonempty:=hS1.2.1 P2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have o9:J2 P1.set P2.set:=(List.pairwise_cons.mp hS1.2.2).1 P2 List.mem_cons_self
    have vK:∃ j:Fin k,P1.hi j<=P2.lo j∨P2.hi j<=P1.lo j:=by
     by_contra hall
     push_neg at hall
     let x:Fin k->a3:=fun j=>max (P1.lo j) (P2.lo j)
     have hx1:x∈P1.set:=fun j _=>⟨E9 _ _,max_lt (hP1 j) (hall j).1⟩
     have hx2:x∈P2.set:=fun j _=>⟨aQ _ _,max_lt (hall j).2 (hP2 j)⟩
     exact cI.mp o9 hx1 hx2
    obtain ⟨j,hj⟩:=vK
    obtain ⟨c,p2,s2,hC,hX⟩ :
      ∃ c:a3,
       (A4 j c (P1 :: P2 :: rest)).length<(P1 :: P2 :: rest).length ∧
       (A3 j c (P1 :: P2 :: rest)).length<(P1 :: P2 :: rest).length ∧
       0<f5 (A4 j c (P1 :: P2 :: rest)) ∧
       0<f5 (A3 j c (P1 :: P2 :: rest)):=by
     have h8:∀ (A B:Box k),A∈(P1 :: P2 :: rest)->B∈(P1 :: P2 :: rest) →
       A.Nonempty->B.Nonempty->A.hi j<=B.lo j →
       (A4 j (A.hi j) (P1 :: P2 :: rest)).length<(P1 :: P2 :: rest).length ∧
       (A3 j (A.hi j) (P1 :: P2 :: rest)).length<(P1 :: P2 :: rest).length ∧
       0<f5 (A4 j (A.hi j) (P1 :: P2 :: rest)) ∧
       0<f5 (A3 j (A.hi j) (P1 :: P2 :: rest)):=by
      intro A B hAm hBm hAn hBn hAB
      let c:=A.hi j
      let h3:=(P1 :: P2 :: rest)
      have uJ:(A.splitL j c)=A:=by
       cases A with | mk lo hi =>
        simp only[Box.splitL,c,min_self,gE]
      have v0:(B.splitR j c)=B:=by
       cases B with | mk lo hi =>
        have vJ:max (lo j) c=lo j:=fI hAB
        simp only[Box.splitR,vJ,gE]
      have hN:¬ (B.splitL j c).Nonempty:=by
       intro h;have:=h j;simp[Box.splitL] at this;linarith
      have hF:¬ (A.splitR j c).Nonempty:=by
       intro h;have:=h j;simp[Box.splitR,c] at this
      have u0:(A4 j c h3).length<h3.length:=by
       unfold A4
       letI:DecidablePred (fun B:Box k=>B.Nonempty):=Classical.decPred _
       have hlt:=(List.length_filter_lt_length_iff_exists (p:=fun B:Box k=>decide B.Nonempty)
        (l:=h3.map (Box.splitL j c))).mpr
        ⟨B.splitL j c,List.mem_map.mpr ⟨B,hBm,rfl⟩,by rw[tD hN];decide⟩
       simpa using hlt
      have u2:(A3 j c h3).length<h3.length:=by
       unfold A3
       letI:DecidablePred (fun B:Box k=>B.Nonempty):=Classical.decPred _
       have hlt:=(List.length_filter_lt_length_iff_exists (p:=fun B:Box k=>decide B.Nonempty)
        (l:=h3.map (Box.splitR j c))).mpr
        ⟨A.splitR j c,List.mem_map.mpr ⟨A,hAm,rfl⟩,by rw[tD hF];decide⟩
       simpa using hlt
      have sH:0<f5 (A4 j c h3):=by
       rw[R1]
       have k3:A.vol∈(h3.map (Box.splitL j c)).map Box.vol :=
        List.mem_map.mpr ⟨A.splitL j c,List.mem_map.mpr ⟨A,hAm,rfl⟩,by rw[uJ]⟩
       exact e8 (Box.vol_pos hAn)
        (jJ k3
         (fun x hx=>by obtain ⟨C,_,rfl⟩:=List.mem_map.mp hx;exact Box.vol_nonneg C))
      have u1:0<f5 (A3 j c h3):=by
       rw[Z7]
       have k3:B.vol∈(h3.map (Box.splitR j c)).map Box.vol :=
        List.mem_map.mpr ⟨B.splitR j c,List.mem_map.mpr ⟨B,hBm,rfl⟩,by rw[v0]⟩
       exact e8 (Box.vol_pos hBn)
        (jJ k3
         (fun x hx=>by obtain ⟨C,_,rfl⟩:=List.mem_map.mp hx;exact Box.vol_nonneg C))
      exact ⟨u0,u2,sH,u1⟩
     rcases hj with h12 | h21
     ·exact ⟨P1.hi j,h8 P1 P2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hP1 hP2 h12⟩
     ·exact ⟨P2.hi j,h8 P2 P1 (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hP2 hP1 h21⟩
    let h0:=P1 :: P2 :: rest
    let SL:=A4 j c h0
    let SR:=A3 j c h0
    have kA:f5 SL+f5 SR=f5 h0:=by
     dsimp only[SL,SR];rw[R1,Z7]
     exact dA j c h0
    have h4:0<f5 h0:=iW hS1
    have kZ:0<f5 T1:=iW hT1
    let lam:a3:=f5 SL/f5 h0
    have rC:0<lam:=div_pos hC h4
    have vL:lam<1:=(M5 h4).mpr (by linarith)
    let g:a3->a3:=fun d=>f5 (T1.map (Box.splitL j d))
    have hK:d7 g:=fR j T1
    obtain ⟨d0,hd0⟩:=tK j T1
    obtain ⟨d1,hd1⟩:=tL j T1
    have uC:d0<=d1:=by
     rcases T1 with _ | ⟨B0,_⟩
     ·exact nP rfl hT1.1
     ·exact f8 (hd0 B0 List.mem_cons_self) (f8 (hT1.2.1 B0 List.mem_cons_self j).le (hd1 B0 List.mem_cons_self))
    have hg0:g d0=0:=by
     unfold g f5
     have sI:∀ B∈T1,(B.splitL j d0).vol=0:=fun B hB =>
      dZ (c6 j) (by
       simp only[Box.splitL,cV]
       exact fI (cA.mpr (f8 (R2 _ _) (hd0 B hB))))
     have:(T1.map (Box.splitL j d0)).map Box.vol=T1.map (fun _=>(0:a3)):=by
      rw[List.map_map];exact List.map_congr_left fun B hB=>sI B hB
     rw[this];simp
    have hg1:g d1=f5 T1:=by
     unfold g f5
     have l0:∀ B∈T1,(B.splitL j d1).vol=B.vol:=fun B hB=>by
      cases B with | mk lo hi =>
       have uK:min (hi j) d1=hi j:=G7 (hd1 ⟨lo,hi⟩ hB)
       simp only[Box.splitL,uK,gE]
     rw[List.map_map];congr 1
     exact List.map_congr_left fun B hB=>l0 B hB
    have hJ:lam*f5 T1∈r0 (g d0) (g d1):=by
     rw[hg0,hg1];exact ⟨by positivity,by nlinarith⟩
    obtain ⟨d,_,hgd⟩:=intermediate_value_Icc uC hK.continuousOn hJ
    let TL:=A4 j d T1
    let TR:=A3 j d T1
    have h9:f5 TL=lam*f5 T1:=by
     dsimp only[TL];rw[R1];exact hgd
    have hA:f5 TR=(1-lam)*f5 T1:=by
     have vM:f5 TL+f5 TR=f5 T1:=by
      dsimp only[TL,TR];rw[R1,Z7]
      exact dA j d T1
     linarith
    have hL:0<f5 TL:=by rw[h9];positivity
    have hM:0<f5 TR:=by rw[hA];nlinarith
    have s1:=iF j c hS1 hC
    have pG:=iE j c hS1 hX
    have oJ:=iF j d hT1 hL
    have t3:=iE j d hT1 hM
    have qN:=ih SL TL (by
     have h1:SL.length<h0.length:=p2
     have h2:TL.length<=T1.length:=kJ j d T1
     dsimp only[h0] at h1;omega) s1 oJ
    have mT:=ih SR TR (by
     have h1:SR.length<h0.length:=s2
     have h2:TR.length<=T1.length:=kI j d T1
     dsimp only[h0] at h1;omega) pG t3
    have p1:L1 (k2 SL) (k2 TL)⊆L1 (k2 h0) (k2 T1)∩{z | z j<(c+d)/2}:=by
     rintro z ⟨x,hx,y,hy,hxy⟩
     have hx':=cY j c h0 hx
     have hy':=cY j d T1 hy
     refine ⟨⟨x,hx'.1,y,hy'.1,hxy⟩,?_⟩
     show z j<(c+d)/2
     rw[hxy j];linarith [show x j<c from hx'.2,show y j<d from hy'.2]
    have rN:L1 (k2 SR) (k2 TR)⊆L1 (k2 h0) (k2 T1)∩{z | (c+d)/2<=z j}:=by
     rintro z ⟨x,hx,y,hy,hxy⟩
     have hx':=cX j c h0 hx
     have hy':=cX j d T1 hy
     refine ⟨⟨x,hx'.1,y,hy'.1,hxy⟩,?_⟩
     show (c+d)/2<=z j
     rw[hxy j];linarith [show c<=x j from hx'.2,show d<=y j from hy'.2]
    have h6:v9 {z:Fin k->a3 | z j<(c+d)/2} :=
     measurableSet_lt (x9 j) w4
    have h7:volume (L1 (k2 h0) (k2 T1)∩{z | z j<(c+d)/2}) +
      volume (L1 (k2 h0) (k2 T1)∩{z | (c+d)/2<=z j}) ≤
      volume (L1 (k2 h0) (k2 T1)):=by
     have t1:L1 (k2 h0) (k2 T1)∩{z:Fin k->a3 | (c+d)/2<=z j} =
       L1 (k2 h0) (k2 T1) \ {z:Fin k->a3 | z j<(c+d)/2}:=by
      ext z;simp[F3]
     rw[t1,measure_inter_add_diff _ h6]
    have uL:a5 (f5 SL*f5 TL)+a5 (f5 SR*f5 TR) =
      a5 (f5 h0*f5 T1):=by
     have hU:f5 SL=lam*f5 h0:=by
      dsimp only[lam];field_simp[h4.ne']
     have hY:f5 SR=(1-lam)*f5 h0:=by linarith
     rw[hU,hY,h9,hA]
     have h1:lam*f5 h0*(lam*f5 T1)=lam^2*(f5 h0*f5 T1):=by ring
     have h2:(1-lam)*f5 h0*((1-lam)*f5 T1)=(1-lam)^2*(f5 h0*f5 T1):=by ring
     rw[h1,h2,E2 (d2 _),E2 (d2 _),
      B9 rC.le,B9 (by linarith)]
     ring
    calc
     a9 (a5 (f5 h0*f5 T1))
      = a9 (a5 (f5 SL*f5 TL)) +
       a9 (a5 (f5 SR*f5 TR)):=by
       rw[<-uL,lP (g9 _) (g9 _)]
     _<=volume (L1 (k2 SL) (k2 TL))+volume (L1 (k2 SR) (k2 TR)) :=
       hZ qN mT
     _<=volume (L1 (k2 h0) (k2 T1)∩{z | z j<(c+d)/2}) +
       volume (L1 (k2 h0) (k2 T1)∩{z | (c+d)/2<=z j}) :=
       hZ (v5 p1) (v5 rN)
     _<=volume (L1 (k2 h0) (k2 T1)):=h7
  by_cases hS2:2<=S.length
  ·exact h5 S T hR hS hT hS2
  ·by_cases hT2:2<=T.length
   ·have t2:L1 (k2 T) (k2 S)=L1 (k2 S) (k2 T):=by
     ext z;simp only[L1,l5]
     exact ⟨fun ⟨y,hy,x,hx,h⟩=>⟨x,hx,y,hy,fun j=>by rw[h j,qO]⟩,
        fun ⟨x,hx,y,hy,h⟩=>⟨y,hy,x,hx,fun j=>by rw[h j,qO]⟩⟩
    rw[s4,<-t2]
    exact h5 T S (by omega) hT hS hT2
   ·
    rcases S with _ | ⟨P,_ | _⟩
    ·exact nP rfl hS.1
    ·rcases T with _ | ⟨Q,_ | _⟩
     ·exact nP rfl hT.1
     ·have hP:=hS.2.1 P List.mem_cons_self
      have hQ:=hT.2.1 Q List.mem_cons_self
      have h1:f5 [P]=P.vol:=by simp[f5]
      have h2:f5 [Q]=Q.vol:=by simp[f5]
      have hs1:k2 [P]=P.set:=by simp[k2]
      have hs2:k2 [Q]=Q.set:=by simp[k2]
      rw[h1,h2,hs1,hs2]
      exact Box.vol_midSum_ge P Q hP hQ
     ·simp at hT2
    ·simp at hS2
lemma volume_translated_slab_le {m k:a4} (a:Fin m->E k) (r:Fin m->a3) (y:Fin m->a3)
  (hbd:∃ R:a3,0<R∧{x:E k | ∀ i,|⟪a i,x⟫| ≤ r i+1}⊆J7 0 R) :
  volume {x:E k | ∀ i:Fin m,|⟪a i,x⟫+y i| ≤ r i} ≤
   volume {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i}:=by
 let Ky:Set (E k):={x:E k | ∀ i:Fin m,|⟪a i,x⟫+y i| ≤ r i}
 let K0:Set (E k):={x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i}
 suffices hM:∀ M:a4,0<M →
   volume (Ky∩{x:E k | ∀ j:Fin k,|x j| ≤ (M:a3)})<=volume K0 by
  have rC:Ky=⋃ M:a4,Ky∩{x:E k | ∀ j:Fin k,|x j| ≤ ((M+1:a4):a3)}:=by
   ext x;simp only[cH,gR,l5]
   constructor
   ·intro hx
    obtain ⟨M,hM⟩:=exists_nat_gt ‖x‖
    refine ⟨M,hx,fun j=>?_⟩
    have hj:|x j| ≤ ‖x‖:=by
     have:=PiLp.norm_apply_le x j;simpa[d3] using this
    have:(M:a3)<=((M+1:a4):a3):=by exact_mod_cast Nat.le_succ M
    linarith
   ·rintro ⟨_,hx,_⟩;exact hx
  change volume Ky<=volume K0
  rw[rC]
  have t1:Monotone (fun M:a4=>Ky∩{x:E k | ∀ j:Fin k,|x j| ≤ ((M+1:a4):a3)}):=by
   intro M1 M2 h12 x ⟨hx,uK⟩
   exact ⟨hx,fun j=>f8 (uK j) (qD.mpr (Y5 h12 1))⟩
  rw[t1.measure_iUnion]
  exact iSup_le fun M=>hM (M+1) (jS M)
 intro M uC
 let A_E:Set (E k):=Ky∩{x:E k | ∀ j:Fin k,|x j| ≤ (M:a3)}
 let A:Set (Fin k->a3):=(e4 2) ⁻¹' A_E
 have p1:volume A_E=(volume:Measure (Fin k->a3)) A:=by
  rw[<-(u5 (Fin k)).measure_preimage]
  have hK:v9 A_E:=by
   have h1:bM Ky:=by
    have:Ky=⋂ i:Fin m,{x:E k | |⟪a i,x⟫+y i| ≤ r i}:=by ext x;simp[Ky]
    rw[this]
    exact Q6 fun i=>O3
     (C6.comp ((continuous_const.inner i8).add continuous_const)) continuous_const
   have h2:bM {x:E k | ∀ j:Fin k,|x j| ≤ (M:a3)}:=by
    have:{x:E k | ∀ j:Fin k,|x j| ≤ (M:a3)}=⋂ j:Fin k,{x:E k | |x j| ≤ (M:a3)}:=by ext x;simp
    rw[this]
    exact Q6 fun j=>O3 (C6.comp (B4 j).continuous) continuous_const
   exact (h1.inter h2).measurableSet
  exact hK.nullMeasurableSet
 let C:a3:=1+∑ i:Fin m,∑ j:Fin k,|a i j|
 have u1:0<C:=by
  have:0<=∑ i:Fin m,∑ j:Fin k,|a i j| :=
   k9 fun _ _=>k9 fun _ _=>f4 _
  linarith
 have pG:∀ i:Fin m,∑ j:Fin k,|a i j| ≤ C:=fun i=>by
  have h1:∑ j:Fin k,|a i j| ≤ ∑ i':Fin m,∑ j:Fin k,|a i' j| :=
   u6 (f:=fun i':Fin m=>∑ j:Fin k,|a i' j|)
    (fun _ _=>k9 fun _ _=>f4 _) (c6 i)
  linarith
 have s2:∀ N:a4,1<=N →
   volume A_E<=volume {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i+1/(N:a3)}:=by
  intro N hN
  by_cases hAne:A.Nonempty
  ·let q:a4:=N*(Nat.ceil C+1)
   have rN:0<q:=gV (by omega) (jS _)
   let δ:a3:=1/(q:a3)
   have hδ_pos:0<δ:=by positivity
   have hδC:δ*C<=1/(N:a3):=by
    have sH:C<=(Nat.ceil C:a3)+1:=by linarith [Nat.le_ceil C]
    have hS:(0:a3)<N:=i3.mpr (by omega)
    have vL:(N:a3)*C<=(q:a3):=by
     dsimp only[q];push_cast
     exact b5 sH hS.le
    rw[show δ*C=C/(q:a3) by dsimp only[δ];ring,div_le_div_iff₀ (i3.mpr rN) hS]
    nlinarith
   let h8:ℤ:=(M:ℤ)*(q:ℤ)+1
   let hA:Finset (Fin k->ℤ):=Fintype.piFinset fun _:Fin k=>Finset.Icc (-h8) h8
   let h5:(Fin k->ℤ)->Box k:=fun z =>
    ⟨fun j=>(z j:a3)*δ,fun j=>((z j+1:ℤ):a3)*δ⟩
   let h4:(Fin k->ℤ)->Box k:=fun z =>
    ⟨fun j=>-(((z j+1:ℤ):a3)*δ),fun j=>-((z j:a3)*δ)⟩
   letI:=Classical.decPred (fun z:Fin k->ℤ=>((h5 z).set∩A).Nonempty)
   let h3:List (Fin k->ℤ):=(hA.filter fun z=>((h5 z).set∩A).Nonempty).toList
   let S:List (Box k):=h3.map h5
   let T:List (Box k):=h3.map h4
   have hT:A⊆k2 S:=by
    intro x hx
    let z:Fin k->ℤ:=fun j=>Int.floor (x j / δ)
    have hxz:x∈(h5 z).set:=by
     intro j _
     simp only[h5,bF]
     have h1:(z j:a3)<=x j / δ:=Int.floor_le (x j / δ)
     have h2:x j / δ<(z j:a3)+1:=vD (x j / δ)
     constructor
     ·rwa[le_div_iff₀ hδ_pos] at h1
     ·push_cast;rwa[div_lt_iff₀ hδ_pos] at h2
    have s0:z∈hA:=by
     simp only[hA,Fintype.mem_piFinset,fC]
     intro j
     have hxj:|x j| ≤ (M:a3):=hx.2 j
     have s1:|x j / δ| ≤ (M:a3)*(q:a3):=by
      rw[qP,g8 hδ_pos]
      have:|x j| / δ=|x j| * (q:a3):=by dsimp only[δ];field_simp
      rw[this];exact i4 hxj (p8 q)
     have t2:-(h8:a3)<=(z j:a3):=by
      have:(z j:a3)>x j / δ - 1:=by linarith [vD (x j / δ)]
      have:-(M:a3)*(q:a3)<=x j / δ:=by linarith [(M6.mp s1).1]
      dsimp only[h8];push_cast;linarith
     have t3:(z j:a3)<=(h8:a3):=by
      have:(z j:a3)<=x j / δ:=Int.floor_le (x j / δ)
      have:x j / δ<=(M:a3)*(q:a3):=(M6.mp s1).2
      dsimp only[h8];push_cast;linarith
     exact ⟨by exact_mod_cast t2,by exact_mod_cast t3⟩
    have p2:z∈h3:=by
     simp only[h3,nK,c8]
     exact ⟨s0,⟨x,hxz,hx⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨h5 z,List.mem_map.mpr ⟨z,p2,rfl⟩,hxz⟩
   have hF:h3≠[]:=by
    obtain ⟨x0,hx0⟩:=hAne
    intro vJ
    have h0:=hT hx0
    simp[S,vJ,k2] at h0
   have hX:h3.Nodup:=Finset.nodup_toList _
   have hJ:∀ z1 z2:Fin k->ℤ,z1≠z2->J2 (h5 z1).set (h5 z2).set:=by
    intro z1 z2 hne
    rw[cI];intro x hx1 hx2
    apply hne;ext j
    have h1:=hx1 j (z3 j);have h2:=hx2 j (z3 j)
    simp only[h5,bF] at h1 h2
    have hl1:(z1 j:a3)<(z2 j:a3)+1:=by
     have:(z1 j:a3)*δ<((z2 j+1:ℤ):a3)*δ:=r4 h1.1 h2.2
     have:=O1 this hδ_pos.le;push_cast at this;linarith
    have hl2:(z2 j:a3)<(z1 j:a3)+1:=by
     have:(z2 j:a3)*δ<((z1 j+1:ℤ):a3)*δ:=r4 h2.1 h1.2
     have:=O1 this hδ_pos.le;push_cast at this;linarith
    have hi1:z1 j<z2 j+1:=by exact_mod_cast hl1
    have hi2:z2 j<z1 j+1:=by exact_mod_cast hl2
    omega
   have h9:∀ z1 z2:Fin k->ℤ,z1≠z2->J2 (h4 z1).set (h4 z2).set:=by
    intro z1 z2 hne
    rw[cI];intro x hx1 hx2
    apply hne;ext j
    have h1:=hx1 j (z3 j);have h2:=hx2 j (z3 j)
    simp only[h4,bF] at h1 h2
    have hl1:-(((z1 j+1:ℤ):a3)*δ) < -((z2 j:a3)*δ):=r4 h1.1 h2.2
    have hl2:-(((z2 j+1:ℤ):a3)*δ) < -((z1 j:a3)*δ):=r4 h2.1 h1.2
    have h1':(z2 j:a3)<(z1 j:a3)+1:=by
     have:(z2 j:a3)*δ<((z1 j+1:ℤ):a3)*δ:=by linarith
     have:=O1 this hδ_pos.le;push_cast at this;linarith
    have h2':(z1 j:a3)<(z2 j:a3)+1:=by
     have:(z1 j:a3)*δ<((z2 j+1:ℤ):a3)*δ:=by linarith
     have:=O1 this hδ_pos.le;push_cast at this;linarith
    have hi1:z2 j<z1 j+1:=by exact_mod_cast h1'
    have hi2:z1 j<z2 j+1:=by exact_mod_cast h2'
    omega
   have h7:N8 S:=by
    refine ⟨by simp[S,hF],fun B hB=>?_,?_⟩
    ·obtain ⟨z,_,rfl⟩:=List.mem_map.mp hB
     intro j;simp only[h5];push_cast;linarith
    ·rw[List.pairwise_map]
     exact hX.imp fun {z1 z2} hne=>hJ z1 z2 hne
   have hU:N8 T:=by
    refine ⟨by simp[T,hF],fun B hB=>?_,?_⟩
    ·obtain ⟨z,_,rfl⟩:=List.mem_map.mp hB
     intro j;simp only[h4];push_cast;linarith
    ·rw[List.pairwise_map]
     exact hX.imp fun {z1 z2} hne=>h9 z1 z2 hne
   have kA:f5 T=f5 S:=by
    unfold f5 S T
    rw[List.map_map,List.map_map]
    congr 1;refine List.map_congr_left fun z _=>?_
    unfold Box.vol h5 h4
    refine x7 rfl fun j _=>by congr 1;ring
   have qN:(volume:Measure (Fin k->a3)) (k2 S)=a9 (f5 S):=by
    have uL:∀ L:List (Box k),L.Pairwise (fun A B=>J2 A.set B.set) →
      (volume:Measure (Fin k->a3)) (k2 L)=a9 (f5 L):=by
     intro L hL
     induction L with
     | nil=>simp[k2,f5]
     | cons B rest ih =>
      have sI:k2 (B :: rest)=B.set∪k2 rest:=by
       ext x;simp[k2]
      rw[sI,measure_union]
      ·rw[Box.volume_eq,ih (List.pairwise_cons.mp hL).2]
       simp only[f5,List.map_cons,List.sum_cons]
       rw[<-lP (Box.vol_nonneg B)
        (List.sum_nonneg fun x hx=>by obtain ⟨C,_,rfl⟩:=List.mem_map.mp hx;exact Box.vol_nonneg C)]
      ·unfold k2
       rw[sT]
       intro C;rw[sT];intro hC
       exact (List.pairwise_cons.mp hL).1 C hC
      ·exact iX rest
    exact uL S h7.2.2
   have hQ:L1 (k2 S) (k2 T) ⊆
     (e4 2) ⁻¹' {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i+1/(N:a3)}:=by
    rintro w ⟨u,hu,v,hv,hw⟩
    obtain ⟨_,hSu,huB⟩:=Set.mem_iUnion₂.mp hu
    obtain ⟨z1,hz1,rfl⟩:=List.mem_map.mp hSu
    obtain ⟨_,hTv,hvB⟩:=Set.mem_iUnion₂.mp hv
    obtain ⟨z2,hz2,rfl⟩:=List.mem_map.mp hTv
    have k3:=(c8.mp (nK.mp hz1)).2
    have kZ:=(c8.mp (nK.mp hz2)).2
    obtain ⟨x1,vK,u0⟩:=k3
    obtain ⟨x2,u2,uJ⟩:=kZ
    have hY:∀ j:Fin k,|w j-(x1 j-x2 j)/2| ≤ δ:=by
     intro j
     have hu1:=huB j (z3 j);have hx1:=vK j (z3 j)
     have hv1:=hvB j (z3 j);have hx2:=u2 j (z3 j)
     simp only[h5,h4,bF] at hu1 hx1 hv1 hx2
     have h1:|u j-x1 j| ≤ δ:=by
      rw[M6];push_cast at hu1 hx1;constructor <;> linarith
     have h2:|v j+x2 j| ≤ δ:=by
      rw[M6];push_cast at hv1 hx2;constructor <;> linarith
     rw[hw j]
     have:(u j+v j)/2-(x1 j-x2 j)/2=((u j-x1 j)+(v j+x2 j))/2:=by ring
     rw[this,qP,g8 (by norm_num:(0:a3)<2)]
     linarith [abs_add_le (u j-x1 j) (v j+x2 j)]
    intro i
    let h6:E k:=(1/2:a3) • (e4 2 x1-e4 2 x2)
    have v0:|⟪a i,h6⟫| ≤ r i:=by
     have h1:|⟪a i,e4 2 x1⟫+y i| ≤ r i:=u0.1 i
     have h2:|⟪a i,e4 2 x2⟫+y i| ≤ r i:=uJ.1 i
     have heq:⟪a i,h6⟫=((⟪a i,e4 2 x1⟫+y i)-(⟪a i,e4 2 x2⟫+y i))/2:=by
      dsimp only[h6];rw[j8,M3];ring
     rw[heq,qP,g8 (by norm_num:(0:a3)<2)]
     linarith [abs_sub (⟪a i,e4 2 x1⟫+y i) (⟪a i,e4 2 x2⟫+y i)]
    have herr:|⟪a i,e4 2 w⟫ - ⟪a i,h6⟫| ≤ δ*C:=by
     rw[<-M3,q4]
     calc
      |∑ j:Fin k,(e4 2 w-h6) j*a i j|
       ≤ ∑ j:Fin k,|(e4 2 w-h6) j*a i j|:=Finset.abs_sum_le_sum_abs _ _
      _<=∑ j:Fin k,δ * |a i j|:=j5 fun j _=>by
        rw[y9]
        have hj:(e4 2 w-h6) j=w j-(x1 j-x2 j)/2:=by
         simp only[h6,PiLp.sub_apply,w0,l3,PiLp.toLp_apply];ring
        rw[hj];exact i4 (hY j) (f4 _)
      _=δ*∑ j:Fin k,|a i j|:=(f3 _ _ _).symm
      _<=δ*C:=b5 (pG i) hδ_pos.le
    linarith [abs_sub_abs_le_abs_sub ⟪a i,e4 2 w⟫ ⟪a i,h6⟫]
   have hHO:=jW (S.length+T.length) S T lE h7 hU
   rw[kA,Real.sqrt_mul_self (iW h7).le,<-qN] at hHO
   calc
    volume A_E=(volume:Measure (Fin k->a3)) A:=p1
    _<=(volume:Measure (Fin k->a3)) (k2 S):=v5 hT
    _<=(volume:Measure (Fin k->a3)) (L1 (k2 S) (k2 T)):=hHO
    _<=(volume:Measure (Fin k->a3)) ((e4 2) ⁻¹' {x:E k | ∀ i,|⟪a i,x⟫| ≤ r i+1/(N:a3)}) :=
      v5 hQ
    _=volume {x:E k | ∀ i,|⟪a i,x⟫| ≤ r i+1/(N:a3)}:=by
      rw[(u5 (Fin k)).measure_preimage]
      have hcl:bM {x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i+1/(N:a3)}:=by
       have:{x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i+1/(N:a3)} =
         ⋂ i:Fin m,{x:E k | |⟪a i,x⟫| ≤ r i+1/(N:a3)}:=by ext x;simp
       rw[this]
       exact Q6 fun i=>O3 (C6.comp (continuous_const.inner i8)) continuous_const
      exact hcl.measurableSet.nullMeasurableSet
  ·rw[Set.not_nonempty_iff_eq_empty] at hAne
   rw[p1,hAne,bJ];exact bot_le
 let Kn:a4->Set (E k):=fun N=>{x:E k | ∀ i:Fin m,|⟪a i,x⟫| ≤ r i+1/((N+1:a4):a3)}
 have hP:(⋂ N:a4,Kn N)=K0:=by
  ext x;simp only[Set.mem_iInter,Kn,K0,l5]
  constructor
  ·intro h i
   by_contra hlt;push_neg at hlt
   obtain ⟨N,hN⟩:=eL (I7.mpr hlt)
   have:=h N i
   push_cast at this
   linarith
  ·intro h N i;linarith [h i,show (0:a3)<1/((N+1:a4):a3) by positivity]
 have o9:Antitone Kn:=fun N1 N2 h12 x hx i=>by
  have s1:1/((N2+1:a4):a3)<=1/((N1+1:a4):a3) :=
   k6 (by positivity:(0:a3)<((N1+1:a4):a3))
    (qD.mpr (Y5 h12 1))
  linarith [hx i]
 have mT:∀ N,NullMeasurableSet (Kn N) volume:=fun N=>by
  have hcl:bM (Kn N):=by
   have:Kn N=⋂ i:Fin m,{x:E k | |⟪a i,x⟫| ≤ r i+1/((N+1:a4):a3)}:=by ext x;simp[Kn]
   rw[this]
   exact Q6 fun i=>O3 (C6.comp (continuous_const.inner i8)) continuous_const
  exact hcl.measurableSet.nullMeasurableSet
 have l0:volume (Kn 0)≠⊤:=by
  obtain ⟨R,_,hR⟩:=hbd
  refine ne_of_lt (r4 (v5 (t:=J7 (0:E k) R) ?_) I8)
  intro x hx;exact hR (fun i=>by simpa[Kn] using hx i)
 have oJ:=tendsto_measure_iInter_atTop mT o9 ⟨0,l0⟩
 rw[hP] at oJ
 exact ge_of_tendsto oJ (a8 fun N=>s2 (N+1) (jS N))
end BrunnMinkowski
namespace CubeProof
noncomputable section
def k0 {k:a4} (v:E k):Matrix (Fin k) (Fin k) a3 :=
 t8 fun j l=>v j*v l
lemma R0 {k:a4} (v:E k):(k0 v).IsHermitian:=by
 ext j l;simp[k0,s4]
lemma t6 {k:a4} (v x:E k) :
  (x:Fin k->a3) ⬝ᵥ (k0 v *ᵥ (x:Fin k->a3))=⟪v,x⟫^2:=by
 simp only[H8,K9,k0,p6,q4,
  o1,F9,sq]
 calc
  ∑ j:Fin k,x j*∑ l:Fin k,(v j*v l)*x l
   = ∑ j:Fin k,∑ l:Fin k,(x j*v j)*(x l*v l):=by
    refine b6 rfl fun j _=>?_
    rw[f3];refine b6 rfl fun l _=>by ring
  _=(∑ j:Fin k,x j*v j)*(∑ l:Fin k,x l*v l):=by
    rw[q1];refine b6 rfl fun j _=>(f3 _ _ _).symm
lemma gF {k:a4} (v:E k) (M:Matrix (Fin k) (Fin k) a3) :
  (k0 v*M).trace=(v:Fin k->a3) ⬝ᵥ (M *ᵥ (v:Fin k->a3)):=by
 simp only[nH,oX,v7,k0,p6,
  H8,K9]
 rw[u8]
 refine b6 rfl fun l _=>?_
 rw[f3]
 refine b6 rfl fun j _=>by ring
lemma gA {k:a4} (u v:E k) :
  (k0 u*k0 v).trace=⟪u,v⟫^2:=by
 rw[gF,t6,j3]
def m8 {m k:a4} (a:Fin m->a3) (u:Fin m->E k) (w:Fin m->a3) :
  Matrix (Fin k) (Fin k) a3 :=
 ∑ i:Fin m,(a i*w i) • k0 (u i)
def l2 {m k:a4} (a:Fin m->a3) (u:Fin m->E k):Prop :=
 (∀ i,0<a i)∧(∀ i,‖u i‖=1)∧m8 a u (fun _=>1)=1
lemma kM {m k:a4} (a:Fin m->a3) (u:Fin m->E k) (w:Fin m->a3) :
  (m8 a u w).IsHermitian:=by
 unfold m8
 ext j l
 simp only[qJ,star_trivial,z9,s7,
  l3,k0,p6]
 refine b6 rfl fun i _=>by ring
lemma X5 {m k:a4} (a:Fin m->a3) (u:Fin m->E k) (w:Fin m->a3)
  (x:E k) :
  (x:Fin k->a3) ⬝ᵥ (m8 a u w *ᵥ (x:Fin k->a3)) =
   ∑ i:Fin m,a i*w i*⟪u i,x⟫^2:=by
 unfold m8
 simp only[Matrix.sum_mulVec,fA,dotProduct_sum,lX,l3]
 refine b6 rfl fun i _=>?_
 rw[t6]
lemma l2.sum_sq_inner {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (x:E k) :
  ∑ i:Fin m,a i*⟪u i,x⟫^2=‖x‖^2:=by
 have h:=X5 a u (fun _=>1) x
 rw[hF.2.2,U8] at h
 have h0:(x:Fin k->a3) ⬝ᵥ (x:Fin k->a3)=‖x‖^2:=by
  rw[f1];simp[H8,sq]
 rw[h0] at h
 simpa using h.symm
lemma l2.sum_weights {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) :
  ∑ i:Fin m,a i=(k:a3):=by
 have htr:(m8 a u (fun _=>1)).trace=(1:Matrix (Fin k) (Fin k) a3).trace:=by
  rw[hF.2.2]
 simp only[Matrix.trace_one,s6] at htr
 rw[<-htr]
 unfold m8
 rw[cT]
 refine b6 rfl fun i _=>?_
 rw[bG,l3,m2]
 have h0:(k0 (u i)).trace=‖u i‖^2:=by
  rw[f1];simp[nH,oX,k0,sq]
 rw[h0,hF.2.1 i,O0,m2]
lemma l2.frameMat_posDef {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) {w:Fin m->a3} (hw:∀ i,0<w i) :
  (m8 a u w).PosDef:=by
 rw[E0]
 refine ⟨kM a u w,fun x hx=>?_⟩
 let xE:E k:=e4 2 x
 have hxE:xE≠0:=fun h=>hx (by ext j;exact C7 (fun v:E k=>v j) h)
 have hxn:0<‖xE‖^2:=v8 (l6.mpr hxE)
 have h3:star x ⬝ᵥ (m8 a u w *ᵥ x)=∑ i:Fin m,a i*w i*⟪u i,xE⟫^2:=by
  simpa[xE] using X5 a u w xE
 rw[h3]
 by_cases hm:(b4:Finset (Fin m)).Nonempty
 ·let h2:a3:=b4.inf' hm w
  have h1:0<h2:=(uQ hm).mpr fun i _=>hw i
  calc
   0<h2*‖xE‖^2:=g1 h1 hxn
   _=h2*∑ i:Fin m,a i*⟪u i,xE⟫^2:=by rw[hF.sum_sq_inner]
   _=∑ i:Fin m,a i*h2*⟪u i,xE⟫^2:=by
     rw[f3];refine b6 rfl fun i _=>by ring
   _<=∑ i:Fin m,a i*w i*⟪u i,xE⟫^2:=by
     refine j5 fun i _=>?_
     have hle:h2<=w i:=W5 w (c6 i)
     have hnn:0<=a i*⟪u i,xE⟫^2:=c7 (hF.1 i).le (d2 _)
     nlinarith
 ·rw[bI] at hm
  have h0:=hF.sum_sq_inner xE
  rw[hm,Finset.sum_empty] at h0
  linarith
lemma b2 {f:a3->a3} {a b x:a3} (h:c9 f a x) (hab:a=b) :
  c9 f b x:=hab ▸ h
lemma b1 {f g:a3->a3} {a x:a3} (h:c9 f a x) (hfg:f=g) :
  c9 g a x:=hfg ▸ h
lemma V2 {k:a4} {α:Type*} [TopologicalSpace α]
  {M:α->Matrix (Fin k) (Fin k) a3} (hM:∀ i j,d7 fun t=>M t i j) :
  d7 fun t=>(M t).det:=by
 have hfn:(fun t=>(M t).det) =
   fun t=>∑ σ:S5 (Fin k),(S5.sign σ:a3)*∏ j:Fin k,M t (σ j) j:=by
  ext t;simp[Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
 rw[hfn]
 exact t9 _ fun σ _ =>
  continuous_const.mul (W0 _ fun j _=>hM (σ j) j)
lemma jV {k:a4} (M:a3->Matrix (Fin k) (Fin k) a3)
  (B:Matrix (Fin k) (Fin k) a3) (t₀:a3)
  (hM0:M t₀=1) (hM':∀ i j,c9 (fun t=>M t i j) (B i j) t₀) :
  c9 (fun t=>(M t).det) B.trace t₀:=by
 have h0:(fun t=>(M t).det) =
   fun t=>∑ σ:S5 (Fin k),(S5.sign σ:a3)*∏ j:Fin k,M t (σ j) j:=by
  ext t;simp[Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
 rw[h0]
 have h2:∀ σ:S5 (Fin k),
   c9 (fun t=>(S5.sign σ:a3)*∏ j:Fin k,M t (σ j) j)
    (if σ=1 then B.trace else 0) t₀:=by
  intro σ
  have h3:=c9.finset_prod (u:=b4)
   (f:=fun j t=>M t (σ j) j) (f':=fun j=>B (σ j) j) (fun j _=>hM' (σ j) j)
  have h5:c9 (fun t=>(S5.sign σ:a3)*∏ j:Fin k,M t (σ j) j)
    ((S5.sign σ:a3)*∑ j:Fin k,(∏ r∈b4.erase j,M t₀ (σ r) r)*B (σ j) j) t₀ :=
   b1 (b2 (h3.const_mul (S5.sign σ:a3))
    (by simp[l3])) (by ext t;simp[Finset.prod_apply])
  refine b2 h5 ?_
  by_cases hσ:σ=1
  ·subst hσ
   simp only[↓v6,S5.sign_one,Units.val_one,Int.cast_one,one_mul,
    S5.coe_one,id_eq,nH,oX]
   refine b6 rfl fun j _=>?_
   have h1:∀ r∈b4.erase j,M t₀ r r=1:=fun r _=>by rw[hM0];simp
   rw[Finset.prod_eq_one h1,one_mul]
  ·simp only[A0 hσ]
   refine mul_eq_zero_of_right _ (R9 fun j _=>?_)
   have hex:∃ r:Fin k,r≠j∧σ r≠r:=by
    by_cases hjj:σ j=j
    ·obtain ⟨r,hr⟩:∃ r,σ r≠r:=by
      by_contra hall;push_neg at hall;exact hσ (Equiv.ext hall)
     exact ⟨r,fun heq=>hr (heq ▸ hjj),hr⟩
    ·refine ⟨σ j,hjj,fun heq=>hjj (σ.injective heq)⟩
   obtain ⟨r,hrj,hσr⟩:=hex
   refine mul_eq_zero_of_left (dZ (p5.mpr ⟨hrj,c6 r⟩) ?_) _
   rw[hM0,Matrix.one_apply_ne hσr]
 have h4:=c9.sum (u:=b4) (fun σ _=>h2 σ)
 refine b1 (b2 h4 (by simp)) (by ext t;simp[B8])
lemma gC {k:a4} (A:a3->Matrix (Fin k) (Fin k) a3)
  (A':Matrix (Fin k) (Fin k) a3) (t₀:a3)
  (hA0:(A t₀).PosDef) (hA':∀ i j,c9 (fun t=>A t i j) (A' i j) t₀) :
  c9 (fun t=>b7 (A t).det) ((A t₀)⁻¹*A').trace t₀:=by
 let M:a3->Matrix (Fin k) (Fin k) a3:=fun t=>(A t₀)⁻¹*A t
 have h0:(A t₀).det≠0:=hA0.det_pos.ne'
 have hM0:M t₀=1:=Matrix.nonsing_inv_mul (A t₀) (pQ.mpr h0)
 have hM':∀ i j,c9 (fun t=>M t i j) (((A t₀)⁻¹*A') i j) t₀:=fun i j=>by
  have hfn:(fun t=>M t i j)=fun t=>∑ r:Fin k,(A t₀)⁻¹ i r*A t r j:=by
   ext t;simp[M,v7]
  rw[hfn]
  have h4:=c9.sum (u:=b4) fun r _=>(hA' r j).const_mul ((A t₀)⁻¹ i r)
  exact b1 (b2 h4 (by simp[v7]))
   (by ext t;simp[B8])
 have h2:=jV M ((A t₀)⁻¹*A') t₀ hM0 hM'
 have h3:c9 (fun t=>(A t).det) ((A t₀).det*((A t₀)⁻¹*A').trace) t₀:=by
  have heq:(fun t=>(A t).det)=fun t=>(A t₀).det*(M t).det:=by
   ext t
   have h1:A t=A t₀*M t:=by
    dsimp only[M]
    rw[<-Q7,sZ (A t₀) (pQ.mpr h0),qG]
   conv_lhs=>rw[h1]
   rw[bH]
  rw[heq]
  exact h2.const_mul (A t₀).det
 exact b2 (h3.log h0) (by field_simp[h0])
lemma eW {m k:a4} (X:Matrix (Fin k) (Fin k) a3) (hX:X.PosDef)
  (a:Fin m->a3) (ha:∀ i,0<=a i) (u:Fin m->E k) (s:Finset (Fin m)) :
  let S:=∑ i∈s,a i • k0 (u i)
  (S*(1-X)).trace<=(S*(X⁻¹ - 1)).trace:=by
 intro S
 have h5:(S*(X⁻¹ - 1)).trace-(S*(1-X)).trace =
   (S*(X⁻¹ - (2:a3) • (1:Matrix (Fin k) (Fin k) a3)+X)).trace:=by
  rw[<-Matrix.trace_sub,<-qH];congr 2;ext i j;simp;ring
 rw[<-L9,h5]
 dsimp only[S]
 rw[q1,cT]
 refine k9 fun i _=>?_
 rw[dW,bG,l3]
 refine c7 (ha i) ?_
 rw[gF]
 let U:Matrix (Fin k) (Fin k) a3:=hX.1.eigenvectorUnitary
 let ev:Fin k->a3:=hX.1.eigenvalues
 have hU1:Uᵀ*U=1:=by
  have:=Unitary.coe_star_mul_self hX.1.eigenvectorUnitary
  simpa[U,z4,p4] using this
 have hU2:U*Uᵀ=1:=by
  have:=Unitary.coe_mul_star_self hX.1.eigenvectorUnitary
  simpa[U,z4,p4] using this
 have h0:X=U*w8 ev*Uᵀ:=by
  have h:=hX.1.spectral_theorem
  simpa[U,ev,Unitary.conjStarAlgAut_apply,z4,
   p4,mA] using h
 have h7:X⁻¹=U*w8 (fun r=>(ev r)⁻¹)*Uᵀ:=by
  refine sS ?_
  rw[h0]
  have h2:(U*w8 ev*Uᵀ)*(U*w8 (fun r=>(ev r)⁻¹)*Uᵀ) =
    U*(w8 ev*w8 (fun r=>(ev r)⁻¹))*Uᵀ:=by
   simp only[Q7]
   have hA:∀ Y:Matrix (Fin k) (Fin k) a3,Uᵀ*(U*Y)=Y:=fun Y=>by
    rw[<-Q7,hU1,qG]
   rw[hA]
  rw[h2,pJ]
  have hd:w8 (fun r=>ev r*(ev r)⁻¹)=1:=by
   rw[<-uA];congr 1;ext r;exact mul_inv_cancel₀ (hX.eigenvalues_pos r).ne'
  rw[hd,jX,hU2]
 have h4:X⁻¹ - (2:a3) • (1:Matrix (Fin k) (Fin k) a3)+X =
   U*w8 (fun r=>(ev r)⁻¹ - 2+ev r)*Uᵀ:=by
  rw[h7,h0]
  have h1:(2:a3) • (1:Matrix (Fin k) (Fin k) a3)=U*w8 (fun _=>(2:a3))*Uᵀ:=by
   rw[<-Matrix.smul_one_eq_diagonal,iR,dW,jX,hU2]
  rw[h1,<-Matrix.sub_mul,<-Matrix.add_mul,<-qH,<-Matrix.mul_add]
  congr 2;ext r c;by_cases hrc:r=c <;> simp[hrc]
 rw[h4]
 let w:Fin k->a3:=Uᵀ *ᵥ (u i:Fin k->a3)
 have h6:(u i:Fin k->a3) ⬝ᵥ ((U*w8 (fun r=>(ev r)⁻¹ - 2+ev r)*Uᵀ) *ᵥ (u i:Fin k->a3)) =
   ∑ r:Fin k,((ev r)⁻¹ - 2+ev r)*(w r)^2:=by
  rw[Q7,<-jY,<-jY,
   Z8,<-Matrix.mulVec_transpose]
  change w ⬝ᵥ (w8 (fun r=>(ev r)⁻¹ - 2+ev r) *ᵥ w)=_
  simp only[H8,Matrix.mulVec_diagonal,sq]
  refine b6 rfl fun r _=>by ring
 rw[h6]
 refine k9 fun r _=>c7 ?_ (d2 _)
 have h3:0<ev r:=hX.eigenvalues_pos r
 have hsq:0<=(ev r-1)^2:=d2 _
 have:(ev r)⁻¹ - 2+ev r=(ev r-1)^2/ev r:=by field_simp[h3.ne'];ring
 rw[this];exact E5 hsq h3.le
def u9 {m k:a4} (a:Fin m->a3) (u:Fin m->E k) (z:Fin m->a3):a3 :=
 b7 (m8 a u (fun i=>a7 (z i))).det - ∑ i:Fin m,a i*z i
def r6 (t:a3):a3:=t-1+a7 (-t)
lemma pM:r6 0=0:=by simp[r6]
lemma mG {t:a3} (ht:0<=t):0<= r6 t:=by
 unfold r6
 have:=R5 (-t)
 linarith
lemma bT (t:a3):c9 r6 (1-a7 (-t)) t:=by
 unfold r6
 have h1:c9 (fun s=>s-1) 1 t:=(f6 t).sub_const 1
 have h2:c9 (fun s=>a7 (-s)) (-a7 (-t)) t :=
  b1 (b2 ((R3 (-t)).comp t (f6 t).neg) (by ring))
   (by ext s;rfl)
 exact b1 (b2 (h1.add h2) (by ring)) (by ext s;rfl)
lemma aX {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (z:Fin m->a3) :
  ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   a i*a j*⟪u i,u j⟫^2*r6 |z i-z j| ≤ u9 a u z:=by
 by_cases hm:(b4:Finset (Fin m)).Nonempty
 ·
  let zc:a3->Fin m->a3:=fun t i=>min (z i) t
  let G:a3->a3:=fun t =>
   u9 a u (zc t) -
    ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*r6 |zc t i-zc t j|
  let h7:a3:=b4.inf' hm z
  let hS:a3:=b4.sup' hm z
  have kA:G h7=0:=by
   have hzc:∀ i,zc h7 i=h7:=fun i=>D7 (W5 z (c6 i))
   dsimp only[G,u9]
   simp_rw[hzc,J0,abs_zero,pM,p7,jH,sub_zero]
   have u1:m8 a u (fun _=>a7 h7)=a7 h7 • (1:Matrix (Fin k) (Fin k) a3):=by
    rw[<-hF.2.2];unfold m8;rw[Finset.smul_sum]
    refine b6 rfl fun i _=>by rw[F1];ring_nf
   rw[u1,Matrix.det_smul,fB,m2,s6,
    bY,I9,<-q1,hF.sum_weights,J0]
  have kZ:G hS=u9 a u z -
    ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*r6 |z i-z j|:=by
   have hzc:∀ i,zc hS i=z i:=fun i=>G7 (M9 z (c6 i))
   dsimp only[G,u9];simp_rw[hzc]
  have hK:d7 G:=by
   have h5:∀ i,d7 (fun t=>zc t i):=fun i=>continuous_const.min i8
   have hL:d7 (fun t=>(m8 a u (fun i=>a7 (zc t i))).det) :=
    V2 fun r c=>by
     have hfn:(fun t=>m8 a u (fun i=>a7 (zc t i)) r c) =
       fun t=>∑ i:Fin m,a i*a7 (zc t i)*k0 (u i) r c:=by
      ext t;simp[m8,z9,s7]
     rw[hfn]
     exact t9 _ fun i _ =>
      (continuous_const.mul (v4.comp (h5 i))).mul continuous_const
   have hQ:∀ t,(m8 a u (fun i=>a7 (zc t i))).det≠0:=fun t =>
    (hF.frameMat_posDef (fun i=>f9 _)).det_pos.ne'
   have h1:d7 (fun t=>b7 (m8 a u (fun i=>a7 (zc t i))).det) :=
    hL.log hQ
   have h2:d7 (fun t=>∑ i:Fin m,a i*zc t i) :=
    t9 _ fun i _=>continuous_const.mul (h5 i)
   have h3:d7 (fun t=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*r6 |zc t i-zc t j|):=by
    refine t9 _ fun i _=>t9 _ fun j _=>?_
    have t1:d7 r6:=by unfold r6;fun_prop
    exact continuous_const.mul (t1.comp (C6.comp ((h5 i).sub (h5 j))))
   exact (h1.sub h2).sub h3
  have hT:∀ t:a3,(∀ i:Fin m,t≠z i)->∃ d:a3,0<=d∧c9 G d t:=by
   intro t ht
   let h4:Finset (Fin m):=b4.filter fun i=>t<z i
   let S:Matrix (Fin k) (Fin k) a3:=∑ i∈h4,a i • k0 (u i)
   let X:Matrix (Fin k) (Fin k) a3:=m8 a u (fun i=>a7 (zc t i-t))
   have k3:X.PosDef:=hF.frameMat_posDef (fun i=>f9 _)
   have s1:m8 a u (fun i=>a7 (zc t i))=a7 t • X:=by
    dsimp only[X];unfold m8;rw[Finset.smul_sum]
    refine b6 rfl fun i _=>?_
    rw[F1];congr 1
    have:a7 t*(a i*a7 (zc t i-t))=a i*(a7 t*a7 (zc t i-t)):=by ring
    rw[this,<-C3,hW]
   have h6:∀ i:Fin m,c9 (fun s=>zc s i) (if i∈h4 then 1 else 0) t:=by
    intro i
    by_cases hi:t<z i
    ·have p2:i∈h4:=c8.mpr ⟨c6 i,hi⟩
     rw[E4 p2]
     have hev:(fun s=>zc s i) =ᶠ[𝓝 t] id:=by
      filter_upwards [fK hi] with s hs
      exact D7 hs.le
     exact (f6 t).congr_of_eventuallyEq hev
    ·have hlt:z i<t:=k7 (F3.mp hi) (ht i).symm
     have p2:i ∉ h4:=fun h=>hi (c8.mp h).2
     rw[A0 p2]
     have hev:(fun s=>zc s i) =ᶠ[𝓝 t] fun _=>z i:=by
      filter_upwards [cP hlt] with s hs
      exact G7 hs.le
     exact (j9 t (z i)).congr_of_eventuallyEq hev
   have hP:∀ r c,c9 (fun s=>m8 a u (fun i=>a7 (zc s i)) r c)
     ((a7 t • S) r c) t:=by
    intro r c
    have u0:(fun s=>m8 a u (fun i=>a7 (zc s i)) r c) =
      fun s=>∑ i:Fin m,a i*a7 (zc s i)*k0 (u i) r c:=by
     ext s;simp[m8,z9,s7]
    rw[u0]
    have pG:∀ i:Fin m,c9 (fun s=>a i*a7 (zc s i)*k0 (u i) r c)
      (if i∈h4 then a7 t*a i*k0 (u i) r c else 0) t:=by
     intro i
     have u2:=(R3 (zc t i)).comp t (h6 i)
     have hm:=(u2.const_mul (a i)).mul_const (k0 (u i) r c)
     refine b1 (b2 hm ?_) (by ext s;rfl)
     by_cases hi:i∈h4
     ·have hti:zc t i=t:=D7 (c8.mp hi).2.le
      rw[E4 hi,E4 hi,hti];ring
     ·rw[A0 hi,A0 hi];ring
    have hM:=c9.sum (u:=b4) (fun i _=>pG i)
    refine b1 (b2 hM ?_) (by ext s;simp[B8])
    simp only[S,s7,z9,l3,f3]
    rw[R8,J8]
    refine b6 rfl fun i _=>by ring
   have hC:c9 (fun s=>b7 (m8 a u (fun i=>a7 (zc s i))).det)
     (X⁻¹*S).trace t:=by
    have hd:=gC (fun s=>m8 a u (fun i=>a7 (zc s i)))
     (a7 t • S) t (hF.frameMat_posDef (fun _=>f9 _)) hP
    refine b2 hd ?_
    have hY:(m8 a u (fun i=>a7 (zc t i)))⁻¹=(a7 t)⁻¹ • X⁻¹:=by
     rw[s1]
     refine sS ?_
     rw[dW,iR,F1,mul_inv_cancel₀ (f9 t).ne',W9]
     exact sZ X (pQ.mpr k3.det_pos.ne')
    rw[hY,dW,iR,F1,inv_mul_cancel₀ (f9 t).ne',W9]
   have hJ:c9 (fun s=>∑ i:Fin m,a i*zc s i) S.trace t:=by
    have hM:=c9.sum (u:=b4) fun i _=>(h6 i).const_mul (a i)
    refine b1 (b2 hM ?_) (by ext s;simp[B8])
    simp only[S,cT,bG,l3]
    have sH:∀ i:Fin m,(k0 (u i)).trace=1:=fun i=>by
     have:(k0 (u i)).trace=‖u i‖^2:=by
      rw[f1];simp[nH,oX,k0,sq]
     rw[this,hF.2.1 i,O0]
    simp_rw[sH,m2,mul_ite,m2,p7,R8,J8]
   have hR:c9 (fun s=>u9 a u (zc s)) (S*(X⁻¹ - 1)).trace t:=by
    refine b1 (b2 (hC.sub hJ) ?_) (by ext s;rfl)
    rw[qH,jX,Matrix.trace_sub,Matrix.trace_mul_comm]
   have hB:∀ i j:Fin m,
     c9 (fun s=>r6 |zc s i-zc s j|)
      (if i∈h4∧j ∉ h4 then 1-a7 (z j-t)
      else if j∈h4∧i ∉ h4 then 1-a7 (z i-t)
      else 0) t:=by
    intro i j
    by_cases hi:i∈h4 <;> by_cases hj:j∈h4
    ·
     simp only[hi,hj,not_true_eq_false,and_false,↓v6]
     have hti:t<z i:=(c8.mp hi).2
     have htj:t<z j:=(c8.mp hj).2
     have hev:(fun s=>r6 |zc s i-zc s j|) =ᶠ[𝓝 t] fun _=>0:=by
      filter_upwards [(fK hti).and (fK htj)] with s ⟨hsi,hsj⟩
      simp[zc,D7 hsi.le,D7 hsj.le,pM]
     exact (j9 t 0).congr_of_eventuallyEq hev
    ·
     simp only[hi,hj,not_false_eq_true,and_self,↓v6]
     have hti:t<z i:=(c8.mp hi).2
     have htj:z j<t:=k7 (F3.mp fun h=>hj (c8.mpr ⟨c6 j,h⟩)) (ht j).symm
     have hev:(fun s=>r6 |zc s i-zc s j|) =ᶠ[𝓝 t] fun s=>r6 (s-z j):=by
      filter_upwards [(fK hti).and (cP htj)] with s ⟨hsi,hsj⟩
      rw[show zc s i=s from D7 hsi.le,show zc s j=z j from G7 hsj.le,
       g8 (I7.mpr hsj)]
     have hd:=(bT (t-z j)).comp t ((f6 t).sub_const (z j))
     simpa[neg_sub] using hd.congr_of_eventuallyEq hev
    ·
     simp only[hi,hj,false_and,↓v6,not_false_eq_true,and_self]
     have hti:z i<t:=k7 (F3.mp fun h=>hi (c8.mpr ⟨c6 i,h⟩)) (ht i).symm
     have htj:t<z j:=(c8.mp hj).2
     have hev:(fun s=>r6 |zc s i-zc s j|) =ᶠ[𝓝 t] fun s=>r6 (s-z i):=by
      filter_upwards [(cP hti).and (fK htj)] with s ⟨hsi,hsj⟩
      rw[show zc s i=z i from G7 hsi.le,show zc s j=s from D7 hsj.le,
       aR,g8 (I7.mpr hsi)]
     have hd:=(bT (t-z i)).comp t ((f6 t).sub_const (z i))
     simpa[neg_sub] using hd.congr_of_eventuallyEq hev
    ·
     simp only[hi,hj,false_and,↓v6]
     have hti:z i<t:=k7 (F3.mp fun h=>hi (c8.mpr ⟨c6 i,h⟩)) (ht i).symm
     have htj:z j<t:=k7 (F3.mp fun h=>hj (c8.mpr ⟨c6 j,h⟩)) (ht j).symm
     have hev:(fun s=>r6 |zc s i-zc s j|) =ᶠ[𝓝 t] fun _=>r6 |z i-z j|:=by
      filter_upwards [(cP hti).and (cP htj)] with s ⟨hsi,hsj⟩
      simp[zc,G7 hsi.le,G7 hsj.le]
     exact (j9 t _).congr_of_eventuallyEq hev
   have h8:c9
     (fun s=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      a i*a j*⟪u i,u j⟫^2*r6 |zc s i-zc s j|)
     (S*(1-X)).trace t:=by
    have hM:=c9.sum (u:=b4) fun i _ =>
     c9.sum (u:=b4.filter fun j:Fin m=>i<j) fun j _ =>
      (hB i j).const_mul (a i*a j*⟪u i,u j⟫^2)
    refine b1 (b2 hM ?_) (by ext s;simp[B8])
    symm
    have h1X:1-X=m8 a u (fun j=>1-a7 (zc t j-t)):=by
     dsimp only[X];rw[<-hF.2.2];unfold m8;rw[<-n1]
     refine b6 rfl fun j _=>?_
     rw[<-sub_smul];congr 1;ring
    have oJ:(S*(1-X)).trace =
      ∑ i∈h4,∑ j∈h4ᶜ,a i*a j*⟪u i,u j⟫^2*(1-a7 (z j-t)):=by
     rw[h1X];dsimp only[S];unfold m8
     rw[q1,cT]
     refine b6 rfl fun i _=>?_
     rw[f3,cT]
     have o9:∑ j:Fin m,(a i • k0 (u i)*(a j*(1-a7 (zc t j-t))) • k0 (u j)).trace =
       ∑ j∈h4ᶜ,(a i • k0 (u i)*(a j*(1-a7 (zc t j-t))) • k0 (u j)).trace:=by
      rw[<-J9 (y7 h4ᶜ)]
      intro j _ hj
      have hjA:j∈h4:=by simpa using hj
      have hzj:zc t j=t:=D7 (c8.mp hjA).2.le
      simp[hzj]
     rw[o9]
     refine b6 rfl fun j hj=>?_
     have qN:j ∉ h4:=Finset.mem_compl.mp hj
     have hzj:zc t j=z j:=G7 (F3.mp fun h=>qN (c8.mpr ⟨c6 j,h⟩))
     rw[hzj,dW,iR,bG,bG,
      gA,l3,l3];ring
    rw[oJ]
    let f:Fin m->Fin m->a3:=fun i j =>
     if i∈h4∧j ∉ h4 then a i*a j*⟪u i,u j⟫^2*(1-a7 (z j-t)) else 0
    have sI:∑ i∈h4,∑ j∈h4ᶜ,a i*a j*⟪u i,u j⟫^2*(1-a7 (z j-t)) =
      ∑ i:Fin m,∑ j:Fin m,f i j:=by
     calc
      _=∑ i∈h4,∑ j:Fin m,(if j∈h4ᶜ then a i*a j*⟪u i,u j⟫^2*(1-a7 (z j-t)) else 0):=by
        refine b6 rfl fun i _=>by rw[<-O6,qK,J8]
      _=∑ i:Fin m,(if i∈h4 then ∑ j:Fin m,(if j∈h4ᶜ then a i*a j*⟪u i,u j⟫^2*(1-a7 (z j-t)) else 0) else 0):=by
        rw[<-O6,qK,J8]
      _=∑ i:Fin m,∑ j:Fin m,f i j:=by
        refine b6 rfl fun i _=>?_
        by_cases hi:i∈h4 <;> simp[hi,f]
    rw[sI]
    have p1:∀ i:Fin m,f i i=0:=fun i=>by simp[f]
    have s0:∑ i:Fin m,∑ j:Fin m,f i j =
      ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),(f i j+f j i):=by
     have h1:∀ i:Fin m,∑ j:Fin m,f i j =
       (∑ j∈b4.filter (fun j:Fin m=>i<j),f i j) +
       (∑ j∈b4.filter (fun j:Fin m=>j< i),f i j):=by
      intro i
      have rC:J2 (b4.filter fun j:Fin m=>i<j)
        (b4.filter fun j:Fin m=>j< i):=by
       rw[S3];intro j _ h1 h2;exact lt_asymm h1 h2
      rw[<-cW rC]
      have t3:(b4.filter fun j:Fin m=>i<j) ∪
        (b4.filter fun j:Fin m=>j< i)=b4.erase i:=by
       ext j;simp only[Y1,c8,c6,hE,
        p5,and_true,fW,or_comm]
      rw[t3,<-y3 _ _ (c6 i),p1,fG]
     simp_rw[h1,g4]
     have s2:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>j< i),f i j =
       ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),f j i:=by
      simp_rw[O6]
      rw[u8]
     rw[s2,<-g4]
    rw[s0]
    refine b6 rfl fun i _=>b6 rfl fun j _=>?_
    dsimp only[f]
    by_cases hi:i∈h4 <;> by_cases hj:j∈h4
    ·simp[hi,hj]
    ·rw[E4 ⟨hi,hj⟩,A0 (fun h=>hj h.1),E4 ⟨hi,hj⟩,N3]
    ·rw[A0 (fun h=>hi h.1),E4 ⟨hj,hi⟩,A0 (fun h=>hi h.1),E4 ⟨hj,hi⟩,
      fG,j3 (u j) (u i)]
     ring
    ·simp[hi,hj]
   refine ⟨(S*(X⁻¹ - 1)).trace-(S*(1-X)).trace,?_,hR.sub h8⟩
   exact L9.mpr (eW X k3 a (fun i=>(hF.1 i).le) u h4)
  have hX:G h7<=G hS:=by
   have l0:∀ (B:Finset a3) (a0 b0:a3),a0<=b0 →
     (∀ t∈M7 a0 b0,t ∉ B->∃ d:a3,0<=d∧c9 G d t) →
     G a0<=G b0:=by
    intro B
    induction B using Finset.strongInduction with
    | H B ih =>
     intro a0 b0 hab hU
     let h9:=B.filter fun x=>a0<x∧x<b0
     by_cases hne:h9.Nonempty
     ·let c:=h9.min' hne
      have hA:c∈h9:=Finset.min'_mem h9 hne
      have hcB:c∈B:=(c8.mp hA).1
      have hac:a0<c:=(c8.mp hA).2.1
      have hcb:c<b0:=(c8.mp hA).2.2
      have rN:G a0<=G c:=by
       refine y4 (cE a0 c) hK.continuousOn ?_ ?_
        (dM.mpr hac.le) (cG.mpr hac.le) hac.le
       ·intro t ht
        rw[dK] at ht
        have htB:t ∉ B:=fun h=>by
         have hN:t∈h9:=c8.mpr ⟨h,ht.1,v2 ht.2 hcb⟩
         exact F3.mpr (Finset.min'_le h9 t hN) ht.2
        obtain ⟨d,_,hd⟩:=hU t ⟨ht.1,v2 ht.2 hcb⟩ htB
        exact hd.differentiableAt.differentiableWithinAt
       ·intro t ht
        rw[dK] at ht
        have htB:t ∉ B:=fun h=>by
         have hN:t∈h9:=c8.mpr ⟨h,ht.1,v2 ht.2 hcb⟩
         exact F3.mpr (Finset.min'_le h9 t hN) ht.2
        obtain ⟨d,hd0,hd⟩:=hU t ⟨ht.1,v2 ht.2 hcb⟩ htB
        rw[hd.deriv];exact hd0
      have mT:G c<=G b0:=by
       refine ih (B.erase c) (Finset.erase_ssubset hcB) c b0 hcb.le fun t ht htB=>?_
       have htB':t ∉ B:=fun h=>htB (p5.mpr ⟨ht.1.ne',h⟩)
       exact hU t ⟨v2 hac ht.1,ht.2⟩ htB'
      exact f8 rN mT
     ·refine y4 (cE a0 b0) hK.continuousOn ?_ ?_
       (dM.mpr hab) (cG.mpr hab) hab
      ·intro t ht
       rw[dK] at ht
       have htB:t ∉ B:=fun h=>hne ⟨t,c8.mpr ⟨h,ht.1,ht.2⟩⟩
       obtain ⟨d,_,hd⟩:=hU t ht htB
       exact hd.differentiableAt.differentiableWithinAt
      ·intro t ht
       rw[dK] at ht
       have htB:t ∉ B:=fun h=>hne ⟨t,c8.mpr ⟨h,ht.1,ht.2⟩⟩
       obtain ⟨d,hd0,hd⟩:=hU t ht htB
       rw[hd.deriv];exact hd0
   have t2:h7<=hS:=by
    obtain ⟨i0,hi0⟩:=hm
    exact f8 (W5 z hi0) (M9 z hi0)
   refine l0 (b4.image z) h7 hS t2 fun t _ htB=>?_
   refine hT t fun i heq=>htB (F2.mpr ⟨i,c6 i,heq.symm⟩)
  rw[kA,kZ] at hX
  linarith
 ·rw[bI] at hm
  have h0:m8 a u (fun i=>a7 (z i))=1:=by
   have:m8 a u (fun i=>a7 (z i))=m8 a u (fun _=>1):=by
    unfold m8;rw[hm];simp
   rw[this,hF.2.2]
  unfold u9
  rw[h0,fB,oM,hm];simp
lemma Q0 {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (z:Fin m->a3) :
  0<=u9 a u z:=by
 refine f8 ?_ (aX hF z)
 refine k9 fun i _=>k9 fun j _=>?_
 exact c7 (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
  (mG (f4 _))
lemma aI {t:a3} (ht:0<=t) :
  (9/2:a3)*(1-a7 (-t/3))^2<= r6 t:=by
 let g:a3->a3:=fun s=>r6 s-(9/2:a3)*(1-a7 (-s/3))^2
 have hg0:g 0=0:=by simp[g,r6]
 have h0:∀ s:a3,c9 g ((1-a7 (-s/3))^3) s:=by
  intro s
  have h1:=bT s
  have h2:c9 (fun x=>1-a7 (-x/3)) (a7 (-s/3)/3) s:=by
   have he:c9 (fun x=>-x/3) (-(1/3)) s :=
    b1 (b2 (((f6 s).neg).div_const 3) (by ring)) (by ext x;rfl)
   have h6:=(R3 (-s/3)).comp s he
   exact b1 (b2 ((j9 s (1:a3)).sub h6) (by ring)) (by ext x;rfl)
  have h3:=(h2.pow 2).const_mul (9/2:a3)
  refine b1 (b2 (h1.sub h3) ?_) (by ext x;rfl)
  have h4:a7 (-s)=(a7 (-s/3))^3:=by
   rw[<-I3];congr 1;ring
  rw[h4];ring
 have h5:MonotoneOn g (lY 0):=by
  refine y4 (tV 0)
   (fun s _=>(h0 s).continuousAt.continuousWithinAt)
   (fun s _=>(h0 s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw[interior_Ici] at hs
  rw[(h0 s).deriv]
  refine pO ?_ 3
  have:a7 (-s/3)<=1:=m3.mpr (by linarith [bE.mp hs])
  linarith
 have h0t:=h5 iP ht ht
 rw[hg0] at h0t
 dsimp only[g] at h0t
 linarith
lemma fS {s t:a3} (hs:0<=s) (ht:0<=t) :
  |a7 (-s/3)-a7 (-t/3)| ≤ 1-a7 (-|s-t| / 3):=by
 wlog hst:s<=t generalizing s t
 ·rw[aR,aR s t];exact this ht hs (lG hst)
 have h1:a7 (-t/3)<=a7 (-s/3):=O9.mpr (by linarith)
 rw[j7 (L9.mpr h1),abs_of_nonpos (cA.mpr hst),neg_sub]
 have h0:a7 (-s/3)-a7 (-t/3) =
   a7 (-s/3)*(1-a7 (-(t-s)/3)):=by
  rw[mul_sub,m2,<-C3];congr 2;ring
 rw[h0]
 have hle1:a7 (-s/3)<=1:=m3.mpr (by linarith)
 have hnn:0<=1-a7 (-(t-s)/3):=by
  linarith [m3.mpr (show -(t-s)/3<=0 by linarith)]
 nlinarith
lemma cO (y:a3) :
  |-(y/3)*a7 (-(y^2)/6)| ≤ 1/a5 (3*a7 1):=by
 have h0:0<3*a7 1:=by positivity
 have hsq:(|-(y/3)*a7 (-(y^2)/6)|)^2<=(1/a5 (3*a7 1))^2:=by
  rw[v1,T0,O0,i7 h0.le]
  have h1:(-(y/3)*a7 (-(y^2)/6))^2=(y^2/9)*a7 (-(y^2)/3):=by
   rw[t7,<-I3];ring_nf
  rw[h1,le_div_iff₀ h0]
  have he:y^2/3<=a7 (y^2/3-1):=by
   have:=R5 (y^2/3-1);linarith
  have h3:a7 (-(y^2)/3)*a7 1*(y^2/3)<=1:=by
   calc
    a7 (-(y^2)/3)*a7 1*(y^2/3)
     ≤ a7 (-(y^2)/3)*a7 1*a7 (y^2/3-1) :=
      b5 he (by positivity)
    _=a7 (-(y^2)/3+1+(y^2/3-1)):=by rw[<-C3,<-C3]
    _=1:=by ring_nf;exact aO
  linarith
 have h2:0<=1/a5 (3*a7 1):=by positivity
 nlinarith [f4 (-(y/3)*a7 (-(y^2)/6))]
lemma K5 (y1 y2:a3) :
  |a7 (-(y1^2)/6)-a7 (-(y2^2)/6)| ≤
   (1/a5 (3*a7 1)) * |y1-y2|:=by
 let h:a3->a3:=fun y=>a7 (-(y^2)/6)
 have h0:∀ y,c9 h (-(y/3)*a7 (-(y^2)/6)) y:=fun y=>by
  have h1:c9 (fun x=>-(x^2)/6) (-(y/3)) y :=
   b1 (b2 (((i5 2 y).neg).div_const 6) (by ring)) (by ext x;rfl)
  exact b1 (b2 ((R3 (-(y^2)/6)).comp y h1) (by ring))
   (by ext x;rfl)
 wlog hle:y1<=y2 generalizing y1 y2
 ·rw[aR,aR y1 y2];exact this y2 y1 (lG hle)
 rcases eq_or_lt_of_le hle with rfl | hlt
 ·simp
 ·obtain ⟨c,_,hc⟩:=aB h (fun y=>-(y/3)*a7 (-(y^2)/6))
   hlt (fun y _=>(h0 y).continuousAt.continuousWithinAt) (fun y _=>h0 y)
  have h2:h y2-h y1=(-(c/3)*a7 (-(c^2)/6))*(y2-y1):=by
   rw[hc,div_mul_cancel₀ _ (I7.mpr hlt).ne']
  rw[aR,aR y1 y2,h2,y9]
  exact i4 (cO c) (f4 _)
def a6 (y:a3):a3 :=
 (a5 (2*b3))⁻¹*a7 (-(y^2)/2)
lemma e6 (y:a3):0<a6 y:=by
 unfold a6;positivity
lemma u4:∫ y:a3,a6 y=1:=by
 unfold a6
 rw[f7]
 have h:∫ y:a3,a7 (-(y^2)/2)=a5 (2*b3):=by
  have:=jC (1/2:a3)
  have heq:(fun y:a3=>a7 (-(y^2)/2))=fun y=>a7 (-(1/2:a3)*y^2):=by
   ext y;congr 1;ring
  rw[heq,this];congr 1;ring
 rw[h,inv_mul_cancel₀ (e5.mpr (by positivity)).ne']
lemma L7 {c:a3} (hc:0<c) :
  ∫ y:a3,a7 (-c*y^2)*a6 y=1/a5 (1+2*c):=by
 unfold a6
 have heq:(fun y:a3=>a7 (-c*y^2)*((a5 (2*b3))⁻¹*a7 (-(y^2)/2))) =
   fun y=>(a5 (2*b3))⁻¹*a7 (-((1+2*c)/2)*y^2):=by
  ext y;rw[<-mul_assoc,s4 (a7 (-c*y^2)),mul_assoc,<-C3];congr 2;ring
 rw[heq,f7,jC ((1+2*c)/2)]
 have h1:b3/((1+2*c)/2)=(2*b3)/(1+2*c):=by
  field_simp[(by linarith:1+2*c≠0)]
 rw[h1,Q1 (by positivity),dI]
 field_simp[(e5.mpr (by positivity:(0:a3)<2*b3)).ne',
  (e5.mpr (by linarith:(0:a3)<1+2*c)).ne']
lemma cK {ρ:a3} (hρ:ρ^2<=1) :
  ∫ x:a3,(∫ y:a3,a7 (-(x^2+(ρ*x+a5 (1 - ρ^2)*y)^2)/6) *
   a6 y)*a6 x=3/a5 (16 - ρ^2):=by
 let s:a3:=a5 (1 - ρ^2)
 have hs2:s^2=1 - ρ^2:=i7 (by linarith)
 have h0:0<3+s^2:=by nlinarith [d2 s]
 have h4:∀ x:a3,
   ∫ y:a3,a7 (-(x^2+(ρ*x+s*y)^2)/6)*a6 y =
    (a5 (3/(3+s^2))) *
     a7 (-((1/6+ρ^2/(2*(3+s^2)))*x^2)):=by
  intro x
  let a:a3:=(3+s^2)/6
  let h1:a3:=ρ*s*x/(3+s^2)
  have hA:0<a:=by positivity
  have h5:∀ y:a3,
    -(x^2+(ρ*x+s*y)^2)/6-y^2/2 =
     -(a*(y+h1)^2)-(1/6+ρ^2/(2*(3+s^2)))*x^2:=by
   intro y;dsimp only[a,h1];field_simp[h0.ne'];ring
  have hB:(fun y:a3=>a7 (-(x^2+(ρ*x+s*y)^2)/6)*a6 y) =
    fun y=>(a5 (2*b3))⁻¹*a7 (-((1/6+ρ^2/(2*(3+s^2)))*x^2)) *
     a7 (-a*(y+h1)^2):=by
   ext y;unfold a6
   rw[show a7 (-(x^2+(ρ*x+s*y)^2)/6)*((a5 (2*b3))⁻¹*a7 (-(y^2)/2)) =
     (a5 (2*b3))⁻¹*a7 (-(x^2+(ρ*x+s*y)^2)/6-y^2/2) by
      rw[<-mul_assoc,s4 (a7 _),mul_assoc,<-C3];congr 2;ring]
   rw[h5 y,sub_eq_add_neg,C3];ring
  rw[hB,f7]
  have h6:∫ y:a3,a7 (-a*(y+h1)^2)=a5 (b3/a):=by
   rw[MeasureTheory.integral_add_right_eq_self (fun y=>a7 (-a*y^2)) h1]
   exact jC a
  rw[h6]
  have h3:(a5 (2*b3))⁻¹*a5 (b3/a)=a5 (3/(3+s^2)):=by
   have h7:b3/a=(2*b3)*(3/(3+s^2)):=by
    dsimp only[a];field_simp[h0.ne'];ring
   have h2:(0:a3)<2*b3:=by positivity
   conv_lhs=>arg 2;rw[h7,E2 h2.le]
   exact inv_mul_cancel_left₀ (e5.mpr h2).ne' _
  calc
   (a5 (2*b3))⁻¹*a7 (-((1/6+ρ^2/(2*(3+s^2)))*x^2))*a5 (b3/a)
    = ((a5 (2*b3))⁻¹*a5 (b3/a))*a7 (-((1/6+ρ^2/(2*(3+s^2)))*x^2)):=by ring
   _=_:=by rw[h3]
 change ∫ x:a3,(∫ y:a3,a7 (-(x^2+(ρ*x+s*y)^2)/6)*a6 y)*a6 x=_
 simp_rw[h4]
 have h9:(fun x:a3=>a5 (3/(3+s^2)) *
   a7 (-((1/6+ρ^2/(2*(3+s^2)))*x^2))*a6 x) =
   fun x=>a5 (3/(3+s^2)) *
    (a7 (-(1/6+ρ^2/(2*(3+s^2)))*x^2)*a6 x):=by
  ext x;ring
 rw[h9,f7,L7 (by positivity)]
 have h8:(3+s^2)*(1+2*(1/6+ρ^2/(2*(3+s^2))))=(16 - ρ^2)/3:=by
  have:3+s^2=4 - ρ^2:=by linarith
  field_simp[h0.ne'];linarith
 have h16:0<16 - ρ^2:=by linarith
 have hC:0<1+2*(1/6+ρ^2/(2*(3+s^2))):=by positivity
 rw[Q1 (by norm_num:(0:a3)<=3),mul_one_div,div_div,
  <-E2 h0.le,h8,Q1 h16.le]
 have hs3:a5 3≠0:=(e5.mpr (by norm_num)).ne'
 have hs16:a5 (16 - ρ^2)≠0:=(e5.mpr h16).ne'
 rw[div_div_eq_mul_div,T4 (by norm_num:(0:a3)<=3)]
lemma dT {k r:a4} (U:Matrix (Fin k) (Fin r) a3) (V:Matrix (Fin r) (Fin k) a3) :
  (1+U*V).det=(1+V*U).det:=by
 let M1:Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) a3:=fY 1 (-U) 0 1
 let M2:Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) a3:=fY 1 U (-V) 1
 have h12:M1*M2=fY (1+U*V) 0 (-V) 1:=by
  dsimp only[M1,M2]
  rw[qI]
  congr 1 <;> simp[Matrix.neg_mul,sub_eq_add_neg]
 have h21:M2*M1=fY 1 0 (-V) (1+V*U):=by
  dsimp only[M1,M2]
  rw[qI]
  congr 1 <;> simp[Matrix.mul_neg,qO]
 have h0:(M1*M2).det=(1+U*V).det:=by
  rw[h12,Matrix.det_fromBlocks_zero₁₂,fB,m2]
 have h1:(M2*M1).det=(1+V*U).det:=by
  rw[h21,Matrix.det_fromBlocks_zero₁₂,fB,one_mul]
 rw[<-h0,<-h1,bH,bH,s4]
lemma aK {k:a4} (α:a3) (v:E k) :
  (1+α • k0 v).det=1+α*‖v‖^2:=by
 let U:Matrix (Fin k) (Fin 1) a3:=t8 fun j _=>α*v j
 let V:Matrix (Fin 1) (Fin k) a3:=t8 fun _ l=>v l
 have hUV:U*V=α • k0 v:=by
  ext j l;simp[U,V,k0,v7,mul_assoc]
 have hVU:((1:Matrix (Fin 1) (Fin 1) a3)+V*U) 0 0=1+α*‖v‖^2:=by
  simp only[Q8,lB,v7,U,V,p6]
  rw[f1]
  congr 1
  rw[f3];refine b6 rfl fun j _=>by ring
 rw[<-hUV,dT,Matrix.det_fin_one,hVU]
lemma eQ {k:a4} (α β:a3) (p q:E k) :
  (1+α • k0 p+β • k0 q).det =
   (1+α*‖p‖^2)*(1+β*‖q‖^2) - α*β*⟪p,q⟫^2:=by
 let U:Matrix (Fin k) (Fin 2) a3:=t8 fun j r=>if r=0 then α*p j else β*q j
 let V:Matrix (Fin 2) (Fin k) a3:=t8 fun r l=>if r=0 then p l else q l
 have hUV:U*V=α • k0 p+β • k0 q:=by
  ext j l
  simp only[U,V,k0,v7,Fin.sum_univ_two,p6,
   ↓v6,Fin.one_eq_zero_iff,Nat.succ_ne_self,Q8,s7,
   l3]
  ring
 rw[add_assoc,<-hUV,dT,Matrix.det_fin_two]
 have h00:((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 0 0=1+α*‖p‖^2:=by
  simp only[Q8,lB,v7,U,V,p6,↓v6]
  rw[f1];congr 1
  rw[f3];refine b6 rfl fun j _=>by ring
 have h11:((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 1 1=1+β*‖q‖^2:=by
  simp only[Q8,lB,v7,U,V,p6,
   Fin.one_eq_zero_iff,Nat.succ_ne_self,↓v6]
  rw[f1];congr 1
  rw[f3];refine b6 rfl fun j _=>by ring
 have h01:((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 0 1=β*⟪p,q⟫:=by
  have h01':((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 0 1=∑ j:Fin k,p j*(β*q j):=by
   simp[v7,U,V]
  rw[h01',q4,f3]
  refine b6 rfl fun j _=>by simp[o1];ring
 have h10:((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 1 0=α*⟪p,q⟫:=by
  have h10':((1:Matrix (Fin 2) (Fin 2) a3)+V*U) 1 0=∑ j:Fin k,q j*(α*p j):=by
   simp[v7,U,V]
  rw[h10',q4,f3]
  refine b6 rfl fun j _=>by simp[o1];ring
 rw[h00,h11,h01,h10];ring
lemma r8 {n k:a4} (f:E k →ₗᵢ[a3] E n) :
  ∑ i:Fin n,k0 (b8 f i)=1:=by
 ext j l
 simp only[z9,k0,p6,cU]
 have h:=X3 f (e7 j (1:a3)) (e7 l (1:a3))
 have h0:∑ i:Fin n,⟪b8 f i,e7 j (1:a3)⟫ *
   ⟪b8 f i,e7 l (1:a3)⟫ =
   ∑ i:Fin n,b8 f i j*b8 f i l:=by
  refine b6 rfl fun i _=>?_
  simp[EuclideanSpace.inner_single_right]
 rw[h0,f2,e7,H3] at h
 simpa[eq_comm] using h
lemma kN {n k:a4} (f:E k →ₗᵢ[a3] E n) (i₀:Fin n) :
  ∃ g:E k →ₗᵢ[a3] E (n+1),
   d5 g=a9 (a5 (1+‖b8 f i₀‖^2))*d5 f:=by
 let a:Fin (n+1)->E k:=Fin.snoc (b8 f) (b8 f i₀)
 let M:Matrix (Fin k) (Fin k) a3:=1+(1:a3) • k0 (b8 f i₀)
 have h2:∀ j l,M j l=∑ i:Fin (n+1),a i j*a i l:=by
  intro j l
  rw[Fin.sum_univ_castSucc]
  have h1:∑ i:Fin n,a i.castSucc j*a i.castSucc l=(1:Matrix (Fin k) (Fin k) a3) j l:=by
   rw[<-r8 f];simp[a,k0,z9]
  simp only[M,Q8,W9,k0,p6,h1,a,Fin.snoc_last]
 have h3:M.PosDef:=by
  rw[E0]
  refine ⟨by simpa[M] using (iJ).add (R0 (b8 f i₀)),
   fun x hx=>?_⟩
  let xE:E k:=e4 2 x
  have hxE:xE≠0:=fun h=>hx (by ext j;exact C7 (fun v:E k=>v j) h)
  have h1:star x ⬝ᵥ (M *ᵥ x)=‖xE‖^2+⟪b8 f i₀,xE⟫^2:=by
   dsimp only[M];rw[W9,fZ,U8,nN]
   have hd:star x ⬝ᵥ x=‖xE‖^2:=by
    rw[f1];simp[H8,sq,xE]
   rw[hd];congr 1
   simpa[xE] using t6 (b8 f i₀) xE
  rw[h1]
  exact uW (v8 (l6.mpr hxE)) (d2 _)
 obtain ⟨g,_,h0⟩:=x8 a M h2 h3
 refine ⟨g,?_⟩
 rw[h0]
 have h4:M.det=1+‖b8 f i₀‖^2:=by
  dsimp only[M];simpa using aK (1:a3) (b8 f i₀)
 have h5:{x:E k | ∀ i:Fin (n+1),|⟪a i,x⟫| ≤ (1/2:a3)}=f ⁻¹' cube n:=by
  rw[q2];ext x;simp only[l5,Fin.forall_fin_succ',a,Fin.snoc_castSucc,Fin.snoc_last]
  exact ⟨fun h=>h.1,fun h=>⟨h,h i₀⟩⟩
 rw[h4,h5];rfl
lemma gH {n k:a4} (f:E k →ₗᵢ[a3] E (n+1)) (i₀:Fin (n+1))
  (hc:‖b8 f i₀‖^2<1) :
  ∃ g:E k →ₗᵢ[a3] E n,
   a9 (a5 (1 - ‖b8 f i₀‖^2))*d5 f<=d5 g:=by
 let a:Fin n->E k:=fun j=>b8 f (i₀.succAbove j)
 let M:Matrix (Fin k) (Fin k) a3:=1+(-1:a3) • k0 (b8 f i₀)
 have h3:∀ j l,M j l=∑ i:Fin n,a i j*a i l:=by
  intro j l
  have h2:(1:Matrix (Fin k) (Fin k) a3) j l=∑ i:Fin (n+1),b8 f i j*b8 f i l:=by
   rw[<-r8 f];simp[k0,z9]
  rw[Fin.sum_univ_succAbove _ i₀] at h2
  simp only[M,Q8,s7,l3,k0,p6,a]
  linarith
 have h4:M.PosDef:=by
  rw[E0]
  refine ⟨by
   have:M=1-k0 (b8 f i₀):=by ext j l;simp[M];ring
   rw[this];exact (iJ).sub (R0 _),fun x hx=>?_⟩
  let xE:E k:=e4 2 x
  have hxE:xE≠0:=fun h=>hx (by ext j;exact C7 (fun v:E k=>v j) h)
  have h1:star x ⬝ᵥ (M *ᵥ x)=‖xE‖^2 - ⟪b8 f i₀,xE⟫^2:=by
   dsimp only[M];rw[fZ,U8,fA,nN,
    lX,l3]
   have hd:star x ⬝ᵥ x=‖xE‖^2:=by
    rw[f1];simp[H8,sq,xE]
   rw[hd];have hr:=t6 (b8 f i₀) xE
   have hr':star x ⬝ᵥ (k0 (b8 f i₀) *ᵥ x)=⟪b8 f i₀,xE⟫^2:=by simpa[xE] using hr
   rw[hr'];ring
  rw[h1]
  have hcs:⟪b8 f i₀,xE⟫^2<=‖b8 f i₀‖^2*‖xE‖^2:=by
   have:=q6 (b8 f i₀) xE
   rw[<-v1,<-t7]
   exact eS (by linarith [f4 ⟪b8 f i₀,xE⟫,c7 (n6 (b8 f i₀)) (n6 xE)]) this
  have h6:0<‖xE‖^2:=v8 (l6.mpr hxE)
  nlinarith
 obtain ⟨g,_,h0⟩:=x8 a M h3 h4
 refine ⟨g,?_⟩
 rw[h0]
 have h5:M.det=1 - ‖b8 f i₀‖^2:=by
  have:=aK (-1:a3) (b8 f i₀);linarith
 rw[h5]
 refine b5 (v5 ?_) bot_le
 intro x hx
 rw[q2] at hx
 intro j;exact hx (i₀.succAbove j)
lemma B6 {n k:a4} (f:E k →ₗᵢ[a3] E n)
  (h3:∀ g:E k →ₗᵢ[a3] E n,d5 g<=d5 f)
  (i₀ j₀:Fin n) (hne:i₀≠j₀) (hc:‖b8 f i₀‖^2<1) :
  ‖b8 f j₀‖^2 - ‖b8 f i₀‖^2 ≤
   ‖b8 f i₀‖^2*‖b8 f j₀‖^2 - ⟪b8 f i₀,b8 f j₀⟫^2:=by
 let a:Fin n->E k:=fun i=>if i=i₀ then b8 f j₀ else b8 f i
 let M:Matrix (Fin k) (Fin k) a3:=1+(-1:a3) • k0 (b8 f i₀)+(1:a3) • k0 (b8 f j₀)
 have h9:∀ r c,M r c=∑ i:Fin n,a i r*a i c:=by
  intro r c
  have h8:(1:Matrix (Fin k) (Fin k) a3) r c=∑ i:Fin n,b8 f i r*b8 f i c:=by
   rw[<-r8 f];simp[k0,z9]
  have h5:∑ i:Fin n,a i r*a i c =
    (∑ i:Fin n,b8 f i r*b8 f i c)-b8 f i₀ r*b8 f i₀ c +
     b8 f j₀ r*b8 f j₀ c:=by
   have h1:=y3 b4 (fun i:Fin n=>a i r*a i c) (c6 i₀)
   have h2:=y3 b4 (fun i:Fin n=>b8 f i r*b8 f i c) (c6 i₀)
   have h6:∑ i∈b4.erase i₀,a i r*a i c =
     ∑ i∈b4.erase i₀,b8 f i r*b8 f i c :=
    b6 rfl fun i hi=>by simp[a,(p5.mp hi).1]
   have hF:a i₀=b8 f j₀:=by simp[a]
   rw[hF,h6] at h1
   linarith
  rw[h5,<-h8]
  simp[M,k0];ring
 have h4:M.PosDef:=by
  rw[E0]
  refine ⟨by
   have:M=(1-k0 (b8 f i₀))+k0 (b8 f j₀):=by ext r c;simp[M];ring
   rw[this];exact ((iJ).sub (R0 _)).add (R0 _),
   fun x hx=>?_⟩
  let xE:E k:=e4 2 x
  have hxE:xE≠0:=fun h=>hx (by ext j;exact C7 (fun v:E k=>v j) h)
  have h1:star x ⬝ᵥ (M *ᵥ x)=‖xE‖^2 - ⟪b8 f i₀,xE⟫^2+⟪b8 f j₀,xE⟫^2:=by
   dsimp only[M]
   simp only[fZ,U8,fA,nN,
    lX,l3,one_mul,neg_one_mul]
   have hd:star x ⬝ᵥ x=‖xE‖^2:=by
    rw[f1];simp[H8,sq,xE]
   have hi:star x ⬝ᵥ (k0 (b8 f i₀) *ᵥ x)=⟪b8 f i₀,xE⟫^2:=by
    simpa[xE] using t6 (b8 f i₀) xE
   have hj:star x ⬝ᵥ (k0 (b8 f j₀) *ᵥ x)=⟪b8 f j₀,xE⟫^2:=by
    simpa[xE] using t6 (b8 f j₀) xE
   rw[hd,hi,hj];ring
  rw[h1]
  have hcs:⟪b8 f i₀,xE⟫^2<=‖b8 f i₀‖^2*‖xE‖^2:=by
   have:=q6 (b8 f i₀) xE
   rw[<-v1,<-t7]
   exact eS (by linarith [f4 ⟪b8 f i₀,xE⟫,c7 (n6 (b8 f i₀)) (n6 xE)]) this
  have hK:0<‖xE‖^2:=v8 (l6.mpr hxE)
  nlinarith [d2 ⟪b8 f j₀,xE⟫]
 obtain ⟨g,_,h7⟩:=x8 a M h9 h4
 have hJ:f ⁻¹' cube n⊆{x:E k | ∀ i:Fin n,|⟪a i,x⟫| ≤ (1/2:a3)}:=by
  intro x hx;rw[q2] at hx;intro i
  dsimp only[a];split_ifs <;> exact hx _
 have hle:a9 (a5 M.det)*d5 f<=d5 f :=
  calc
   a9 (a5 M.det)*d5 f
    ≤ a9 (a5 M.det)*volume {x:E k | ∀ i:Fin n,|⟪a i,x⟫| ≤ 1/2} :=
     b5 (v5 hJ) bot_le
   _=d5 g:=h7.symm
   _<=d5 f:=h3 g
 have hA:a5 M.det<=1:=by
  rw[<-r3 f,<-l1 (g9 _)] at hle
  have h1:=(dP (J4 f).le).mp hle
  nlinarith [J4 f]
 have hB:M.det<=1:=by
  have h0:=h4.det_pos.le
  nlinarith [i7 h0,g9 M.det]
 have hC:M.det=1+‖b8 f j₀‖^2 - ‖b8 f i₀‖^2 -
   ‖b8 f i₀‖^2*‖b8 f j₀‖^2+⟪b8 f i₀,b8 f j₀⟫^2:=by
  have:=eQ (-1:a3) 1 (b8 f i₀) (b8 f j₀)
  dsimp only[M];linarith
 linarith
lemma jT {n:a4} (Y:Fin n->a3) (M S:a3) (q:a4)
  (hM:0<M) (hY0:∀ j,0<=Y j) (hYM:∀ j,Y j<=M)
  (h3:∑ j:Fin n,Y j=S)
  (hlo:(q:a3)*M<=S) (hhi:S<=((q+1:a4):a3)*M) :
  ∑ j:Fin n,(Y j)^2<=(q:a3)*M^2+(S-(q:a3)*M)^2:=by
 let P:Set (Fin n->a3):={y | (∀ j,0<=y j∧y j<=M)∧∑ j,y j=S}
 have hA:IsCompact P:=by
  have hcl:bM P:=by
   have h1:bM {y:Fin n->a3 | ∀ j,0<=y j∧y j<=M}:=by
    have:{y:Fin n->a3 | ∀ j,0<=y j∧y j<=M}=⋂ j,{y | 0<=y j}∩{y | y j<=M}:=by
     ext y;simp
    rw[this]
    exact Q6 fun j=>(O3 continuous_const (eU j)).inter
     (O3 (eU j) continuous_const)
   have h2:bM {y:Fin n->a3 | ∑ j,y j=S} :=
    isClosed_eq (by fun_prop) continuous_const
   exact h1.inter h2
  have hbd:Bornology.IsBounded P:=by
   rw[B3 0]
   refine ⟨M,fun y hy=>?_⟩
   rw[A1,I2,jL hM.le]
   intro j;rw[d3,j7 (hy.1 j).1];exact (hy.1 j).2
  exact W4 hcl hbd
 have hJ:Y∈P:=⟨fun j=>⟨hY0 j,hYM j⟩,h3⟩
 obtain ⟨y,h7,hF⟩ :=
  hA.exists_isMaxOn ⟨Y,hJ⟩ (by fun_prop:d7 (fun y:Fin n->a3=>∑ j,(y j)^2)).continuousOn
 have hS:∀ j1 j2:Fin n,0<y j1->y j1<M->0<y j2->y j2<M->j1=j2:=by
  intro j1 j2 h10 h1M h20 h2M
  by_contra hne
  wlog hle:y j1<=y j2 generalizing j1 j2
  ·exact this j2 j1 h20 h2M h10 h1M (Ne.symm hne) (lG hle)
  let ε:a3:=min (y j1) (M-y j2)
  have hε:0<ε:=lt_min h10 (I7.mpr h2M)
  let y':Fin n->a3:=iB (iB y j1 (y j1 - ε)) j2 (y j2+ε)
  have hN:y'∈P:=by
   refine ⟨fun j=>?_,?_⟩
   ·by_cases h2:j=j2
    ·rw[h2];simp only[y',cV]
     exact ⟨by linarith,by linarith [R2 (y j1) (M-y j2)]⟩
    ·by_cases h1:j=j1
     ·rw[h1];simp only[y',C9 hne,cV]
      exact ⟨by linarith [G6 (y j1) (M-y j2)],by linarith⟩
     ·simp only[y',C9 h2,C9 h1];exact h7.1 j
   ·have hP:∑ j:Fin n,y' j=∑ j:Fin n,y j:=by
     have h1:∀ j,y' j=y j+(if j=j2 then ε else 0)-(if j=j1 then ε else 0):=fun j=>by
      by_cases h2:j=j2
      ·rw[h2];simp[y',Ne.symm hne]
      ·by_cases h1:j=j1
       ·rw[h1];simp[y',hne]
       ·simp[y',h1,h2]
     simp_rw[h1,n1,g4]
     simp
    rw[hP,h7.2]
  have hL:∑ j:Fin n,(y j)^2<∑ j:Fin n,(y' j)^2:=by
   have hX:∑ j:Fin n,((y' j)^2-(y j)^2)=2*ε*(y j2-y j1)+2*ε^2:=by
    have h1:∀ j:Fin n,(y' j)^2-(y j)^2 =
      (if j=j2 then 2*ε*y j2+ε^2 else 0) +
      (if j=j1 then -2*ε*y j1+ε^2 else 0):=fun j=>by
     by_cases h2:j=j2
     ·rw[h2];simp[y',Ne.symm hne];ring
     ·by_cases h1:j=j1
      ·rw[h1];simp[y',hne];ring
      ·simp[y',h1,h2]
    simp_rw[h1,g4];simp;ring
   rw[<-I7,<-n1,hX]
   nlinarith
  exact F3.mpr (hF hN) hL
 let h5:=b4.filter fun j:Fin n=>y j=M
 let h8:=b4.filter fun j:Fin n=>0<y j∧y j<M
 have hC:h8.card<=1:=Finset.card_le_one.mpr fun j1 h1 j2 h2=>by
  have p1:=(c8.mp h1).2;have p2:=(c8.mp h2).2
  exact hS j1 j2 p1.1 p1.2 p2.1 p2.2
 have h6:∑ j:Fin n,y j=(h5.card:a3)*M+∑ j∈h8,y j:=by
  have h1:∀ j:Fin n,y j=(if j∈h5 then M else 0)+(if j∈h8 then y j else 0):=fun j=>by
   have h0:=(h7.1 j).1;have hM':=(h7.1 j).2
   by_cases hf:y j=M
   ·have h1:j∈h5:=c8.mpr ⟨c6 j,hf⟩
    have h2:j ∉ h8:=fun h=>(lt_irrefl M) (hf ▸ (c8.mp h).2.2)
    rw[E4 h1,A0 h2,N3,hf]
   ·by_cases hz:y j=0
    ·have h1:j ∉ h5:=fun h=>hf (c8.mp h).2
     have h2:j ∉ h8:=fun h=>(lt_irrefl (0:a3)) (hz ▸ (c8.mp h).2.1)
     rw[A0 h1,A0 h2,N3,hz]
    ·have hR:0<y j:=k7 h0 (Ne.symm hz)
     have hlt:y j<M:=k7 hM' hf
     have h1:j ∉ h5:=fun h=>hf (c8.mp h).2
     have h2:j∈h8:=c8.mpr ⟨c6 j,hR,hlt⟩
     rw[A0 h1,E4 h2,fG]
  rw[b6 rfl fun j _=>h1 j,g4,R8,J8,
   R8,J8,x4,K2]
 have hU:∑ j:Fin n,(y j)^2=(h5.card:a3)*M^2+∑ j∈h8,(y j)^2:=by
  have h1:∀ j:Fin n,(y j)^2=(if j∈h5 then M^2 else 0)+(if j∈h8 then (y j)^2 else 0):=fun j=>by
   have h0:=(h7.1 j).1;have hM':=(h7.1 j).2
   by_cases hf:y j=M
   ·have h1:j∈h5:=c8.mpr ⟨c6 j,hf⟩
    have h2:j ∉ h8:=fun h=>(lt_irrefl M) (hf ▸ (c8.mp h).2.2)
    rw[E4 h1,A0 h2,N3,hf]
   ·by_cases hz:y j=0
    ·have h1:j ∉ h5:=fun h=>hf (c8.mp h).2
     have h2:j ∉ h8:=fun h=>(lt_irrefl (0:a3)) (hz ▸ (c8.mp h).2.1)
     rw[A0 h1,A0 h2,N3,hz,T5 C4]
    ·have hR:0<y j:=k7 h0 (Ne.symm hz)
     have hlt:y j<M:=k7 hM' hf
     have h1:j ∉ h5:=fun h=>hf (c8.mp h).2
     have h2:j∈h8:=c8.mpr ⟨c6 j,hR,hlt⟩
     rw[A0 h1,E4 h2,fG]
  rw[b6 rfl fun j _=>h1 j,g4,R8,J8,
   R8,J8,x4,K2]
 have h4:∑ j:Fin n,(Y j)^2<=∑ j:Fin n,(y j)^2:=hF hJ
 rw[hU] at h4
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hC with h0 | h1
 ·rw[Finset.card_eq_zero.mp h0,Finset.sum_empty,N3] at h6 h4
  rw[h7.2] at h6
  have hQ:q<=h5.card:=by
   have:(q:a3)<=(h5.card:a3):=by nlinarith
   exact_mod_cast this
  have kZ:h5.card<=q+1:=by
   have:(h5.card:a3)<=((q+1:a4):a3):=by nlinarith
   exact_mod_cast this
  rcases Nat.eq_or_lt_of_le hQ with rfl | hgt
  ·rw[<-h6];linarith
  ·have h9:h5.card=q+1:=by omega
   rw[h9] at h6 h4
   push_cast at h6 h4
   nlinarith
 ·obtain ⟨j0,hj0⟩:=Finset.card_eq_one.mp h1
  rw[hj0,Finset.sum_singleton] at h6 h4
  rw[h7.2] at h6
  have hB:j0∈h8:=hj0 ▸ Finset.mem_singleton_self j0
  have hT:0<y j0:=(c8.mp hB).2.1
  have hY:y j0<M:=(c8.mp hB).2.2
  have h9:h5.card=q:=by
   have k3:(h5.card:a3)*M<((q+1:a4):a3)*M:=by linarith
   have kA:(q:a3)*M<((h5.card+1:a4):a3)*M:=by push_cast;linarith
   have h1':h5.card<q+1:=by exact_mod_cast O1 k3 hM.le
   have h2':q<h5.card+1:=by exact_mod_cast O1 kA hM.le
   omega
  rw[h9] at h6 h4
  have hK:y j0=S-(q:a3)*M:=by linarith
  rw[hK] at h4
  exact h4
lemma lW {n k q:a4} (hq:1<=q)
  (c:Fin n->a3) (P:Fin n->Fin n->a3)
  (h6:∀ i,1/((q+1:a4):a3)<=c i)
  (h5:∀ i,c i<=1/(q:a3))
  (h8:∑ i:Fin n,c i=(k:a3))
  (h0:∀ i j,P i j=P j i)
  (h3:∀ i,P i i=c i)
  (h7:∀ i,∑ j:Fin n,(P i j)^2=c i)
  (h2:∀ i j,i≠j->|c i-c j| ≤ c i*c j-(P i j)^2) :
  ∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1) ≤
   (k:a3) - ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j):=by
 have hB:(0:a3)<q:=i3.mpr hq
 have h9:∀ i,0<c i:=fun i=>e8 (by positivity) (h6 i)
 have hC:∀ i,c i<=1:=fun i=>f8 (h5 i) (div_le_one_of_le₀ (by exact_mod_cast hq) hB.le)
 have hF:∀ i j,(P i j)^2<=(c i)^2:=by
  intro i j
  by_cases hij:i=j
  ·subst hij;rw[h3]
  ·have h1:=h2 i j hij
   by_cases hle:c i<=c j
   ·have:=(M6.mp h1).1
    have:(P i j)^2<=c i*c j+c i-c j:=by linarith
    nlinarith [hC i]
   ·push_neg at hle
    have:=(M6.mp h1).2
    have:(P i j)^2<=c i*c j-c i+c j:=by linarith
    nlinarith [h9 i]
 have hA:∀ i,∑ j:Fin n,(P i j)^4<=(q:a3)*(c i)^4+(c i-(q:a3)*(c i)^2)^2:=by
  intro i
  have h4:∀ j,(P i j)^4=((P i j)^2)^2:=fun j=>by ring
  simp_rw[h4]
  have hK:(q:a3)*(c i)^2<=c i:=by
   have:(q:a3)*c i<=1:=(le_div_iff₀' hB).mp (h5 i)
   nlinarith [h9 i]
  have hJ:c i<=((q+1:a4):a3)*(c i)^2:=by
   have:1<=((q+1:a4):a3)*c i:=(div_le_iff₀' (by positivity:(0:a3)<(q+1:a4))).mp (h6 i)
   nlinarith [h9 i]
  have h:=jT (fun j=>(P i j)^2) ((c i)^2) (c i) q
   (v8 (h9 i)) (fun j=>d2 _) (fun j=>hF i j) (h7 i) hK hJ
  simpa[show ((c i)^2)^2=(c i)^4 by ring] using h
 have hN:∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j) ≤
   ∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4:=by
  have hpt:∀ i j,(P i j)^4/(c i*c j)<=(1/2:a3)*(P i j)^4*((c i)^(-2:ℤ)+(c j)^(-2:ℤ)):=by
   intro i j
   have hci:=h9 i;have hcj:=h9 j
   have hsq:0<=(1/c i-1/c j)^2:=d2 _
   have hM:1/(c i*c j)<=(1/2:a3)*((c i)^(-2:ℤ)+(c j)^(-2:ℤ)):=by
    rw[zpow_neg,zpow_neg,zpow_two,zpow_two]
    have:1/c i-1/c j=(c j-c i)/(c i*c j):=by field_simp[hci.ne',hcj.ne']
    field_simp[hci.ne',hcj.ne'] at hsq ⊢
    nlinarith [d2 (c i-c j)]
   have hp4:0<=(P i j)^4:=by positivity
   calc
    (P i j)^4/(c i*c j)=(P i j)^4*(1/(c i*c j)):=by ring
    _<=(P i j)^4*((1/2:a3)*((c i)^(-2:ℤ)+(c j)^(-2:ℤ))):=b5 hM hp4
    _=_:=by ring
  calc
   ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j)
    ≤ ∑ i:Fin n,∑ j:Fin n,((1/2:a3)*(P i j)^4*(c i)^(-2:ℤ) +
      (1/2:a3)*(P i j)^4*(c j)^(-2:ℤ)) :=
     j5 fun i _=>j5 fun j _=>by linarith [hpt i j]
   _=(∑ i:Fin n,∑ j:Fin n,(1/2:a3)*(P i j)^4*(c i)^(-2:ℤ)) +
     (∑ i:Fin n,∑ j:Fin n,(1/2:a3)*(P i j)^4*(c j)^(-2:ℤ)):=by
     simp_rw[g4]
   _=∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4:=by
     have hL:∑ i:Fin n,∑ j:Fin n,(1/2:a3)*(P i j)^4*(c j)^(-2:ℤ) =
       ∑ i:Fin n,∑ j:Fin n,(1/2:a3)*(P i j)^4*(c i)^(-2:ℤ):=by
      rw[u8]
      refine b6 rfl fun i _=>b6 rfl fun j _=>by rw[h0 j i]
     rw[hL,<-g4]
     refine b6 rfl fun i _=>?_
     rw[<-g4,f3]
     refine b6 rfl fun j _=>by ring
 rw[<-h8]
 calc
  ∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1)
   = ∑ i:Fin n,(c i-(c i)^(-2:ℤ)*((q:a3)*(c i)^4+(c i-(q:a3)*(c i)^2)^2)):=by
    refine b6 rfl fun i _=>?_
    have hci:=(h9 i).ne'
    rw[zpow_neg,zpow_two];push_cast;field_simp[hci];ring
  _<=∑ i:Fin n,(c i-(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4):=by
    refine j5 fun i _=>?_
    have hnn:0<=(c i)^(-2:ℤ):=by rw[zpow_neg,zpow_two];exact hG.mpr (mul_self_nonneg (c i))
    linarith [b5 (hA i) hnn]
  _=(∑ i:Fin n,c i) - ∑ i:Fin n,(c i)^(-2:ℤ)*∑ j:Fin n,(P i j)^4 :=
    n1 _ _
  _<=(∑ i:Fin n,c i) - ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j):=by linarith
def V0 (q:a4) (c:a3):a3 :=
 -c*b7 ((q:a3)*c)-(1-(q:a3)*c)*b7 (1+1/(q:a3))
def H0 (q:a4):a3 :=
 ((q+1:a4):a3)*b7 (1+1/(q:a3))-1
lemma bV {q:a4} (hq:1<=q) :
  H0 q<1/(2*(q:a3)):=by
 have h3:(0:a3)<q:=i3.mpr hq
 let f:a3->a3:=fun u=>2*u/(1-u^2)-b7 ((1+u)/(1-u))
 have hf0:f 0=0:=by simp[f]
 have h2:∀ u∈sJ (0:a3) 1,c9 f (4*u^2/(1-u^2)^2) u:=by
  intro u ⟨hu0,hu1⟩
  have h1u:0<1-u:=by linarith
  have hC:0<1+u:=by linarith
  have h9:0<1-u^2:=by nlinarith
  have hd1:c9 (fun x=>2*x/(1-x^2)) ((2*(1-u^2)-2*u*(-2*u))/(1-u^2)^2) u:=by
   have ha:c9 (fun x=>2*x) 2 u :=
    b1 (b2 ((f6 u).const_mul 2) (by ring)) (by ext x;rfl)
   have hb:c9 (fun x=>1-x^2) (-2*u) u :=
    b1 (b2 ((j9 u (1:a3)).sub (i5 2 u)) (by ring)) (by ext x;rfl)
   exact b1 (ha.div hb h9.ne') (by ext x;rfl)
  have hd2:c9 (fun x=>b7 ((1+x)/(1-x))) (2/(1-u^2)) u:=by
   have hq':c9 (fun x=>(1+x)/(1-x)) (2/(1-u)^2) u:=by
    have hF:c9 (fun x=>1+x) 1 u :=
     b1 (b2 ((j9 u (1:a3)).add (f6 u)) (by ring)) (by ext x;rfl)
    have h8:c9 (fun x=>1-x) (-1) u :=
     b1 (b2 ((j9 u (1:a3)).sub (f6 u)) (by ring)) (by ext x;rfl)
    exact b1 (b2 (hF.div h8 h1u.ne') (by ring)) (by ext x;rfl)
   have hK:=hq'.log (div_pos hC h1u).ne'
   refine b1 (b2 hK ?_) (by ext x;rfl)
   have h4:1-u^2=(1-u)*(1+u):=by ring
   rw[h4];field_simp[h1u.ne',hC.ne']
  refine b1 (b2 (hd1.sub hd2) ?_) (by ext x;rfl)
  field_simp[h9.ne'];ring
 let u0:a3:=1/(2*(q:a3)+1)
 have h1:0<u0:=by positivity
 have h0:u0<1:=(M5 (by linarith)).mpr (by linarith)
 have h5:0<f u0:=by
  have h7:lK f (r0 0 u0):=by
   refine iM (cE 0 u0) ?_ ?_
   ·exact fun u hu=>(h2 u ⟨hu.1,r4 hu.2 h0⟩).continuousAt.continuousWithinAt
   ·intro u hu;rw[dK] at hu
    rw[(h2 u ⟨hu.1.le,v2 hu.2 h0⟩).deriv]
    have h9:0<1-u^2:=by nlinarith [v2 hu.2 h0,hu.1]
    have hJ:0<u:=hu.1
    positivity
  rw[<-hf0]
  exact h7 (dM.mpr h1.le) (cG.mpr h1.le) h1
 have hA:(1+u0)/(1-u0)=1+1/(q:a3):=by
  dsimp only[u0];field_simp[h3.ne',(show 2*(q:a3)+1≠0 by linarith)];ring
 have hB:2*u0/(1-u0^2)=(2*(q:a3)+1)/(2*(q:a3)*((q:a3)+1)):=by
  have h8:1-u0^2=(4*(q:a3)*((q:a3)+1))/(2*(q:a3)+1)^2:=by
   dsimp only[u0];field_simp[(show 2*(q:a3)+1≠0 by linarith)];ring
  rw[h8];dsimp only[u0]
  field_simp[h3.ne',(show (q:a3)+1≠0 by linarith),
   (show 2*(q:a3)+1≠0 by linarith)];ring
 dsimp only[f] at h5
 rw[hA,hB] at h5
 unfold H0
 have h6:b7 (1+1/(q:a3))<(2*(q:a3)+1)/(2*(q:a3)*((q:a3)+1)):=by linarith
 have hmul:=D6 h6 (show (0:a3)<(q+1:a4) by positivity)
 have hrhs:((q+1:a4):a3)*((2*(q:a3)+1)/(2*(q:a3)*((q:a3)+1)))-1=1/(2*(q:a3)):=by
  push_cast;field_simp[h3.ne',(show (q:a3)+1≠0 by linarith)];ring
 linarith
lemma bA {q:a4} (hq:1<=q) {c:a3}
  (hcl:1/((q+1:a4):a3)<=c) (hch:c<=1/(q:a3)) :
  0<=V0 q c∧V0 q c<=H0 q*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1)):=by
 have h0:(0:a3)<q:=i3.mpr hq
 have hL:(0:a3)<((q+1:a4):a3):=by positivity
 let a:a3:=1/((q+1:a4):a3)
 let b:a3:=1/(q:a3)
 have hab:a<b:=jM h0 (by push_cast;linarith)
 have hN:V0 q a=0:=by
  unfold V0;dsimp only[a]
  have h1:(q:a3)*(1/((q+1:a4):a3))=(1+1/(q:a3))⁻¹:=by
   push_cast;field_simp[h0.ne',(show (q:a3)+1≠0 by linarith)]
  have h2:1-(q:a3)*(1/((q+1:a4):a3))=1/((q+1:a4):a3):=by
   push_cast;field_simp[(show (q:a3)+1≠0 by linarith)];ring
  rw[h2,h1,z0];ring
 have k3:V0 q b=0:=by
  unfold V0;dsimp only[b];rw[g2 h0.ne',oM];ring
 have h5:∀ x:a3,0<x →
   c9 (V0 q) (-b7 ((q:a3)*x)-1+(q:a3)*b7 (1+1/(q:a3))) x:=by
  intro x hx
  unfold V0
  have hd1:c9 (fun t=>-t*b7 ((q:a3)*t)) (-b7 ((q:a3)*x)-1) x:=by
   have p1:c9 (fun t=>b7 ((q:a3)*t)) (1/x) x:=by
    have hm:c9 (fun t=>(q:a3)*t) (q:a3) x :=
     b1 (b2 ((f6 x).const_mul (q:a3)) (by ring)) (by ext t;rfl)
    exact b1 (b2 (hm.log (g1 h0 hx).ne')
     (by field_simp[h0.ne',hx.ne'])) (by ext t;rfl)
   exact b1 (b2 ((f6 x).neg.mul p1)
    (by dsimp only[Pi.neg_apply,id_eq];field_simp[hx.ne'];ring)) (by ext t;rfl)
  have hd2:c9 (fun t=>(1-(q:a3)*t)*b7 (1+1/(q:a3)))
    (-(q:a3)*b7 (1+1/(q:a3))) x:=by
   have t1:c9 (fun t=>1-(q:a3)*t) (-(q:a3)) x :=
    b1 (b2
     ((j9 x (1:a3)).sub ((f6 x).const_mul (q:a3))) (by ring)) (by ext t;rfl)
   exact b1 (t1.mul_const _) (by ext t;rfl)
  exact b1 (b2 (hd1.sub hd2) (by ring)) (by ext t;rfl)
 have hK:0<=V0 q c:=by
  by_contra hlt;push_neg at hlt
  have mT:ContinuousOn (V0 q) (r0 a b) :=
   fun x hx=>(h5 x (e8 (by positivity) hx.1)).continuousAt.continuousWithinAt
  obtain ⟨c0,hC,hR⟩:=pH.exists_isMinOn ⟨c,hcl,hch⟩ mT
  have hU:V0 q c0<0:=r4 (hR ⟨hcl,hch⟩) hlt
  have hJ:a<c0:=k7 hC.1 (fun heq=>by rw[<-heq,hN] at hU;linarith)
  have pG:c0<b:=k7 hC.2 (fun heq=>by rw[heq,k3] at hU;linarith)
  have sH:-b7 ((q:a3)*c0)-1+(q:a3)*b7 (1+1/(q:a3))=0 :=
   (hR.isLocalMin (Icc_mem_nhds hJ pG)).hasDerivAt_eq_zero
    (h5 c0 (v2 (by positivity) hJ))
  have hsm:lK (V0 q) (r0 a c0):=by
   refine iM (cE a c0)
    (mT.mono (tG hC.2)) ?_
   intro x hx;rw[dK] at hx
   have l0:0<x:=v2 (by positivity) hx.1
   rw[(h5 x l0).deriv]
   have s1:b7 ((q:a3)*x)<b7 ((q:a3)*c0) :=
    Real.log_lt_log (g1 h0 l0) (D6 hx.2 h0)
   linarith
  have hgt0:V0 q a<V0 q c0 :=
   hsm (dM.mpr hJ.le) (cG.mpr hJ.le) hJ
  linarith [hN]
 refine ⟨hK,?_⟩
 let h:a3->a3:=fun x=>H0 q*((1-(q:a3)*x)*(((q+1:a4):a3)*x-1))-V0 q x
 let h':a3->a3:=fun x =>
  H0 q*(-(q:a3)*(((q+1:a4):a3)*x-1)+(1-(q:a3)*x)*((q+1:a4):a3)) -
  (-b7 ((q:a3)*x)-1+(q:a3)*b7 (1+1/(q:a3)))
 have h6:∀ x:a3,0<x->c9 h (h' x) x:=fun x hx=>by
  have hT:c9 (fun t=>(1-(q:a3)*t)*(((q+1:a4):a3)*t-1))
    (-(q:a3)*(((q+1:a4):a3)*x-1)+(1-(q:a3)*x)*((q+1:a4):a3)) x:=by
   have ha':c9 (fun t=>1-(q:a3)*t) (-(q:a3)) x :=
    b1 (b2
     ((j9 x (1:a3)).sub ((f6 x).const_mul (q:a3))) (by ring)) (by ext t;rfl)
   have hb':c9 (fun t=>((q+1:a4):a3)*t-1) ((q+1:a4):a3) x :=
    b1 (b2
     (((f6 x).const_mul ((q+1:a4):a3)).sub_const 1) (by ring)) (by ext t;rfl)
   exact b1 (ha'.mul hb') (by ext t;rfl)
  exact b1 ((hT.const_mul (H0 q)).sub (h5 x hx)) (by ext t;rfl)
 have h4:∀ x:a3,0<x->c9 h' (1/x-2*(q:a3)*((q+1:a4):a3)*H0 q) x:=fun x hx=>by
  have h1:c9 (fun t=>H0 q*(-(q:a3)*(((q+1:a4):a3)*t-1)+(1-(q:a3)*t)*((q+1:a4):a3)))
    (-(2*(q:a3)*((q+1:a4):a3)*H0 q)) x:=by
   have heq:(fun t=>H0 q*(-(q:a3)*(((q+1:a4):a3)*t-1)+(1-(q:a3)*t)*((q+1:a4):a3))) =
     fun t=>-(2*(q:a3)*((q+1:a4):a3)*H0 q)*t+H0 q*((q:a3)+((q+1:a4):a3)):=by
    ext t;ring
   rw[heq]
   exact b1 (b2
    (((f6 x).const_mul (-(2*(q:a3)*((q+1:a4):a3)*H0 q))).add_const _) (by ring))
    (by ext t;rfl)
  have h2:c9 (fun t=>-b7 ((q:a3)*t)-1+(q:a3)*b7 (1+1/(q:a3))) (-(1/x)) x:=by
   have p1:c9 (fun t=>b7 ((q:a3)*t)) (1/x) x:=by
    have hm:c9 (fun t=>(q:a3)*t) (q:a3) x :=
     b1 (b2 ((f6 x).const_mul (q:a3)) (by ring)) (by ext t;rfl)
    exact b1 (b2 (hm.log (g1 h0 hx).ne')
     (by field_simp[h0.ne',hx.ne'])) (by ext t;rfl)
   exact b1 ((p1.neg.sub_const 1).add_const _) (by ext t;rfl)
  exact b1 (b2 (h1.sub h2) (by ring)) (by ext t;rfl)
 have hha:h a=0:=by
  dsimp only[h,a];rw[hN,g2 hL.ne',J0,p7,p7,sub_zero]
 have hhb:h b=0:=by
  dsimp only[h,b];rw[k3,g2 h0.ne',J0,N0,p7,sub_zero]
 have qN:h' a=0:=by
  dsimp only[h',a,H0]
  have h1:(q:a3)*(1/((q+1:a4):a3))=(1+1/(q:a3))⁻¹:=by
   push_cast;field_simp[h0.ne',(show (q:a3)+1≠0 by linarith)]
  have h2:((q+1:a4):a3)*(1/((q+1:a4):a3))=1:=g2 hL.ne'
  have h3:(1-(q:a3)*(1/((q+1:a4):a3)))*((q+1:a4):a3)=1:=by
   push_cast;field_simp[(show (q:a3)+1≠0 by linarith)];ring
  rw[h2,h3,h1,z0];push_cast;ring
 have hY:0<1/a-2*(q:a3)*((q+1:a4):a3)*H0 q:=by
  have haq:H0 q<1/(2*(q:a3)):=bV hq
  have h1a:1/a=((q+1:a4):a3):=by dsimp only[a];rw[one_div_one_div]
  rw[h1a]
  have:2*(q:a3)*H0 q<1:=(lt_div_iff₀' (by positivity:(0:a3)<2*(q:a3))).mp haq
  nlinarith
 suffices hnn:0<=h c by linarith
 by_contra hlt;push_neg at hlt
 have hca:a<c:=k7 hcl (fun heq=>by rw[<-heq,hha] at hlt;linarith)
 have hcb:c<b:=k7 hch (fun heq=>by rw[heq,hhb] at hlt;linarith)
 have hF:∃ δ:a3,0<δ∧∀ x:a3,a<x->x<a+δ->0<h' x:=by
  have rC:=(h4 a (by positivity)).tendsto_slope_zero_right
  rw[qN] at rC
  have hev:=rC.eventually (cP hY)
  rw[uN,qF] at hev
  obtain ⟨δ,hδ,s0⟩:=hev
  refine ⟨δ,hδ,fun x hax hxd=>?_⟩
  have hM:0<x-a:=I7.mpr hax
  have rN:dist (x-a) 0<δ:=by
   rw[I2,d3,g8 hM];linarith
  have kA:=s0 rN hM
  simp only[sub_zero,hW,l3] at kA
  exact (mul_pos_iff_of_pos_left (x3.mpr hM)).mp kA
 obtain ⟨δ,hδ,hδ_pos⟩:=hF
 let x1:a3:=a+min (δ / 2) ((c-a)/2)
 have hP:a<x1:=by dsimp only[x1];linarith [lt_min (half_pos hδ) (half_pos (I7.mpr hca))]
 have kZ:x1<c:=by dsimp only[x1];linarith [R2 (δ / 2) ((c-a)/2)]
 have s2:0<h x1:=by
  have hsm:lK h (r0 a x1):=by
   refine iM (cE a x1)
    (fun x hx=>(h6 x (e8 (by positivity) hx.1)).continuousAt.continuousWithinAt) ?_
   intro x hx;rw[dK] at hx
   rw[(h6 x (v2 (by positivity) hx.1)).deriv]
   have:x1-a<=δ / 2:=by dsimp only[x1];linarith [G6 (δ / 2) ((c-a)/2)]
   exact hδ_pos x hx.1 (by linarith [hx.2])
  rw[<-hha];exact hsm (dM.mpr hP.le) (cG.mpr hP.le) hP
 have hS:ContinuousOn h (r0 a b) :=
  fun x hx=>(h6 x (e8 (by positivity) hx.1)).continuousAt.continuousWithinAt
 obtain ⟨c1,h8,h7⟩:=pH.exists_isMaxOn ⟨x1,hP.le,kZ.le⟩ (hS.mono (tG hcb.le))
 have h9:a<c1:=k7 h8.1 (fun heq=>by
  have hle:h x1<=h c1:=h7 ⟨hP.le,kZ.le⟩;rw[<-heq,hha] at hle;linarith)
 have hB:c1<c:=k7 h8.2 (fun heq=>by
  have hle:h x1<=h c1:=h7 ⟨hP.le,kZ.le⟩;rw[heq] at hle;linarith)
 have o9:h' c1=0 :=
  (h7.isLocalMax (Icc_mem_nhds h9 hB)).hasDerivAt_eq_zero (h6 c1 (v2 (by positivity) h9))
 obtain ⟨c2,hX,hA⟩:=pH.exists_isMinOn ⟨c,hB.le,hcb.le⟩ (hS.mono (Set.Icc_subset_Icc_left h8.1))
 have hQ:c1<c2:=k7 hX.1 (fun heq=>by
  have sI:h c2<=h c:=hA ⟨hB.le,hcb.le⟩
  have hle2:h x1<=h c1:=h7 ⟨hP.le,kZ.le⟩
  rw[<-heq] at sI;linarith)
 have oJ:c2<b:=k7 hX.2 (fun heq=>by
  have hle:h c2<=h c:=hA ⟨hB.le,hcb.le⟩;rw[heq,hhb] at hle;linarith)
 have p2:h' c2=0 :=
  (hA.isLocalMin (Icc_mem_nhds hQ oJ)).hasDerivAt_eq_zero (h6 c2 (v2 (by positivity) (v2 h9 hQ)))
 obtain ⟨ξ1,hξ1_mem,hξ1⟩:=uM h9
  (fun x hx=>(h4 x (e8 (by positivity) hx.1)).continuousAt.continuousWithinAt)
  (by rw[qN,o9])
  (fun x hx=>h4 x (v2 (by positivity) hx.1))
 obtain ⟨ξ2,hξ2_mem,hξ2⟩:=uM hQ
  (fun x hx=>(h4 x (e8 (by positivity) (f8 h8.1 hx.1))).continuousAt.continuousWithinAt)
  (by rw[o9,p2])
  (fun x hx=>h4 x (v2 (by positivity) (v2 h9 hx.1)))
 have hξ_lt:ξ1<ξ2:=v2 hξ1_mem.2 hξ2_mem.1
 have h1:1 / ξ1=1 / ξ2:=by linarith
 have hξ1_pos:0<ξ1:=v2 (by positivity) hξ1_mem.1
 have hξ2_pos:0<ξ2:=v2 hξ1_pos hξ_lt
 have:1 / ξ2<1 / ξ1:=jM hξ1_pos hξ_lt
 linarith
lemma Z2 {n k q:a4} (hk:1<=k) (hq:1<=q)
  (h3:q*k<=n) (h4:n<(q+1)*k)
  (c:Fin n->a3) (h0:∀ i,0<c i) (h2:∑ i:Fin n,c i=(k:a3)) :
  ∑ i:Fin n,V0 q (c i) =
   2*(b7 (∏ i:Fin n,(c i)^(-(c i)/2)) -
    b7 (a5 (((q:a3)^(k-(n-q*k)))*(((q+1:a4):a3)^(n-q*k))))):=by
 have h5:(0:a3)<q:=i3.mpr hq
 have h6:(0:a3)<((q+1:a4):a3):=by positivity
 have h9:b7 (∏ i:Fin n,(c i)^(-(c i)/2)) =
   (1/2:a3)*∑ i:Fin n,-(c i*b7 (c i)):=by
  rw[gU (fun i _=>(k8 (h0 i) _).ne')]
  rw[f3]
  refine b6 rfl fun i _=>?_
  rw[gT (h0 i)];ring
 have h8:2*b7 (a5 (((q:a3)^(k-(n-q*k)))*(((q+1:a4):a3)^(n-q*k)))) =
   (k:a3)*b7 q+((n-q*k:a4):a3)*b7 (1+1/(q:a3)):=by
  rw[sX (by positivity),mul_div_cancel₀ _ (by norm_num:(2:a3)≠0),
   r9 (jA h5 _).ne' (jA h6 _).ne',
   bY,bY]
  have h1:b7 (1+1/(q:a3))=b7 ((q+1:a4):a3)-b7 q:=by
   have:1+1/(q:a3)=((q+1:a4):a3)/(q:a3):=by push_cast;field_simp[h5.ne']
   rw[this,bZ h6.ne' h5.ne']
  rw[h1]
  have hB:((k-(n-q*k):a4):a3)=(k:a3)-((n-q*k:a4):a3):=by
   have hmul:(q+1)*k=q*k+k:=by ring
   have:n-q*k<=k:=by omega
   exact Nat.cast_sub this
  rw[hB];ring
 rw[mul_sub,h9,h8]
 unfold V0
 have h7:∑ i:Fin n,(-c i*b7 ((q:a3)*c i)-(1-(q:a3)*c i)*b7 (1+1/(q:a3))) =
   (∑ i:Fin n,-(c i*b7 (c i)))-(k:a3)*b7 q -
    ((n:a3)-(q:a3)*(k:a3))*b7 (1+1/(q:a3)):=by
  have hpt:∀ i:Fin n,-c i*b7 ((q:a3)*c i)-(1-(q:a3)*c i)*b7 (1+1/(q:a3)) =
    -(c i*b7 (c i))-c i*b7 q-(1-(q:a3)*c i)*b7 (1+1/(q:a3)):=fun i=>by
   rw[r9 h5.ne' (h0 i).ne'];ring
  simp_rw[hpt,n1,<-q1,h2]
  have h1:∑ i:Fin n,(1-(q:a3)*c i)=(n:a3)-(q:a3)*(k:a3):=by
   rw[n1,<-f3,h2];simp
  rw[h1]
 rw[h7]
 have hA:((n-q*k:a4):a3)=(n:a3)-(q:a3)*(k:a3):=by
  rw[Nat.cast_sub h3,Nat.cast_mul]
 rw[hA];ring
lemma k1 {k:a4} (t:a3) (x:Fin k->a3) :
  (m6 (fun _:Fin (k+1)=>a3) 0).symm (t,x) =
   e9 (α:=fun _=>a3) t x:=by
 ext i;refine Fin.cases ?_ ?_ i
 ·simp[m6]
 ·intro j;simp[m6]
lemma p0 {α:Type*} [TopologicalSpace α] {k:a4}
  {f:α->a3} {g:α->Fin k->a3} (hf:d7 f) (hg:d7 g) :
  d7 (fun a=>e9 (α:=fun _=>a3) (f a) (g a)) :=
 continuous_pi fun i=>by
  refine Fin.cases ?_ ?_ i
  ·simpa only[dX] using hf
  ·intro j
   have:(fun a=>e9 (α:=fun _=>a3) (f a) (g a) j.succ)=fun a=>g a j:=by
    ext a;simp
   rw[this];exact (eU j).comp hg
lemma D0 {α:Type*} [MeasurableSpace α] {k:a4}
  {f:α->a3} {g:α->Fin k->a3} (hf:Measurable f) (hg:Measurable g) :
  Measurable (fun a=>e9 (α:=fun _=>a3) (f a) (g a)) :=
 measurable_pi_lambda _ fun i=>by
  refine Fin.cases ?_ ?_ i
  ·simpa only[dX] using hf
  ·intro j
   have:(fun a=>e9 (α:=fun _=>a3) (f a) (g a) j.succ)=fun a=>g a j:=by
    ext a;simp
   rw[this];exact (x9 j).comp hg
lemma dS {E F:Type*} [NormedAddCommGroup E] [NormedSpace a3 E]
  [NormedAddCommGroup F] [NormedSpace a3 F] {f:E->F} {f' g':E →L[a3] F} {x:E}
  (h:K8 f f' x) (heq:f'=g'):K8 f g' x:=heq ▸ h
structure o8 (ρ:a3->a3):Prop where
 cont:d7 ρ
 pos:∀ x,0<ρ x
 int:d8 ρ
 mass:∫ x:a3,ρ x=1
def i6 (ρ:a3->a3) (x:a3):a3 :=
 ∫ t in fM x,ρ t
lemma aY {ρ:a3->a3} (hρ:o8 ρ) (x:a3) :
  i6 ρ x=i6 ρ 0+∫ t in (0:a3)..x,ρ t:=by
 unfold i6
 by_cases hx:0<=x
 ·rw[g3 hx,
   <-iZ (vA lE) measurableSet_Ioc
    hρ.int.integrableOn hρ.int.integrableOn,tF hx]
 ·push_neg at hx
  rw[intervalIntegral.integral_symm,g3 hx.le]
  have h0:∫ t in fM (0:a3),ρ t =
    (∫ t in fM x,ρ t)+∫ t in gS x 0,ρ t:=by
   rw[<-iZ (vA lE) measurableSet_Ioc
    hρ.int.integrableOn hρ.int.integrableOn,tF hx.le]
  linarith
lemma N9 {ρ:a3->a3} (hρ:o8 ρ) (x:a3) :
  c9 (i6 ρ) (ρ x) x:=by
 have hfn:i6 ρ=fun t=>i6 ρ 0+∫ s in (0:a3)..t,ρ s :=
  funext (aY hρ)
 rw[hfn]
 have hd:=intervalIntegral.integral_hasDerivAt_right
  (hρ.cont.intervalIntegrable 0 x)
  (hρ.cont.stronglyMeasurableAtFilter _ _)
  hρ.cont.continuousAt
 exact b1 (hd.const_add (i6 ρ 0)) (by ext t;rfl)
lemma V3 {ρ:a3->a3} (hρ:o8 ρ):d7 (i6 ρ) :=
 H2.mpr fun x=>(N9 hρ x).continuousAt
lemma t4 {ρ:a3->a3} (hρ:o8 ρ):StrictMono (i6 ρ) :=
 strictMono_of_deriv_pos fun x=>by rw[(N9 hρ x).deriv];exact hρ.pos x
lemma gM {ρ:a3->a3} (hρ:o8 ρ) :
  Tendsto (i6 ρ) atTop (𝓝 1):=by
 rw[<-hρ.mass]
 have hfn:i6 ρ=fun x=>∫ t:a3,(fM x).indicator ρ t:=by
  ext x;unfold i6;rw[G3 L5]
 rw[hfn]
 refine iL (fun t=>‖ρ t‖)
  (a8 fun x=>(hρ.cont.measurable.indicator L5).aestronglyMeasurable)
  (a8 fun x=>a8 fun t=>Y9 _ _)
  hρ.int.norm
  (a8 fun t=>?_)
 refine J6.congr' ?_
 filter_upwards [W7 t] with x hx
 exact (l9 (Set.mem_Iic.mpr hx) ρ).symm
lemma gN {ρ:a3->a3} (hρ:o8 ρ) :
  Tendsto (i6 ρ) atBot (𝓝 0):=by
 have hfn:i6 ρ=fun x=>∫ t:a3,(fM x).indicator ρ t:=by
  ext x;unfold i6;rw[G3 L5]
 rw[hfn,<-integral_zero a3 a3]
 refine iL (fun t=>‖ρ t‖)
  (a8 fun x=>(hρ.cont.measurable.indicator L5).aestronglyMeasurable)
  (a8 fun x=>a8 fun t=>Y9 _ _)
  hρ.int.norm
  (a8 fun t=>?_)
 refine J6.congr' ?_
 filter_upwards [fD t] with x hx
 exact (m7 (Set.mem_Iic.not.mpr (not_le.mpr hx)) ρ).symm
lemma o7 {ρ:a3->a3} (hρ:o8 ρ) (x:a3) :
  i6 ρ x∈M7 (0:a3) 1:=by
 have h0:=(t4 hρ).monotone
 constructor
 ·have hlt:i6 ρ (x-1)< i6 ρ x:=(t4 hρ) (by linarith)
  have hge:0<= i6 ρ (x-1):=by
   unfold i6;exact setIntegral_nonneg L5 fun t _=>(hρ.pos t).le
  linarith
 ·have hlt:i6 ρ x< i6 ρ (x+1):=(t4 hρ) (by linarith)
  have hle:i6 ρ (x+1)<=1:=by
   rw[<-hρ.mass];unfold i6
   exact kC hρ.int (a8 fun t=>(hρ.pos t).le)
  linarith
lemma jK {ρ:a3->a3} (hρ:o8 ρ) {p:a3} (hp:p∈M7 (0:a3) 1) :
  ∃ x:a3,i6 ρ x=p:=by
 have h1:=(gN hρ).eventually (fK hp.1)
 have h2:=(gM hρ).eventually (cP hp.2)
 rw[Filter.eventually_atBot] at h1
 rw[Filter.eventually_atTop] at h2
 obtain ⟨a,ha⟩:=h1
 obtain ⟨b,hb⟩:=h2
 let a':=min a b
 let b':=max a b
 have ha':i6 ρ a'<p:=ha a' (G6 _ _)
 have hb':p< i6 ρ b':=hb b' (aQ _ _)
 have hab:a'<=b':=f8 (G6 _ _) (E9 _ _)
 obtain ⟨x,_,hx⟩:=intermediate_value_Icc hab (V3 hρ).continuousOn ⟨ha'.le,hb'.le⟩
 exact ⟨x,hx⟩
open Classical in
def o5 (ρ:a3->a3) (p:a3):a3 :=
 if h:∃ x:a3,i6 ρ x=p then Classical.choose h else 0
lemma x6 {ρ:a3->a3} (hρ:o8 ρ) {p:a3} (hp:p∈M7 (0:a3) 1) :
  i6 ρ (o5 ρ p)=p:=by
 have hex:∃ x:a3,i6 ρ x=p:=jK hρ hp
 unfold o5;rw[dif_pos hex]
 exact Classical.choose_spec hex
lemma s5 {ρ:a3->a3} (hρ:o8 ρ) (x:a3) :
  o5 ρ (i6 ρ x)=x :=
 (t4 hρ).injective
  (x6 hρ (o7 hρ x))
lemma q7 {ρ:a3->a3} (hρ:o8 ρ) :
  lK (o5 ρ) (M7 0 1):=by
 intro p hp q hq hpq
 by_contra hge;push_neg at hge
 have hle:i6 ρ (o5 ρ q)<= i6 ρ (o5 ρ p) :=
  (t4 hρ).monotone hge
 rw[x6 hρ hp,x6 hρ hq] at hle
 linarith
lemma eH {ρ:a3->a3} (hρ:o8 ρ) {p:a3} (hp:p∈M7 (0:a3) 1) :
  ContinuousAt (o5 ρ) p:=by
 rw[gX]
 intro ε hε
 let a:=o5 ρ p
 have hfa:i6 ρ a=p:=x6 hρ hp
 have hlo:i6 ρ (a - ε)<p:=hfa ▸ (t4 hρ) (by linarith)
 have hhi:p< i6 ρ (a+ε):=hfa ▸ (t4 hρ) (by linarith)
 let δ:=min (p-i6 ρ (a - ε)) (i6 ρ (a+ε)-p)
 have hδ:0<δ:=lt_min (I7.mpr hlo) (I7.mpr hhi)
 refine ⟨δ,hδ,fun q hq=>?_⟩
 rw[oN] at hq ⊢
 have h3:i6 ρ (a - ε)<q:=by linarith [(Y3.mp hq).1,G6 (p-i6 ρ (a - ε)) (i6 ρ (a+ε)-p)]
 have h4:q< i6 ρ (a+ε):=by linarith [(Y3.mp hq).2,R2 (p-i6 ρ (a - ε)) (i6 ρ (a+ε)-p)]
 have h0:q∈M7 (0:a3) 1 :=
  ⟨v2 (o7 hρ (a - ε)).1 h3,v2 h4 (o7 hρ (a+ε)).2⟩
 have h1:a - ε<o5 ρ q:=by
  rw[<-s5 hρ (a - ε)]
  exact q7 hρ (o7 hρ (a - ε)) h0 h3
 have h2:o5 ρ q<a+ε:=by
  rw[<-s5 hρ (a+ε)]
  exact q7 hρ h0 (o7 hρ (a+ε)) h4
 rw[Y3];constructor <;> linarith
lemma X2 {ρ:a3->a3} (hρ:o8 ρ) {p:a3} (hp:p∈M7 (0:a3) 1) :
  c9 (o5 ρ) (ρ (o5 ρ p))⁻¹ p:=by
 refine (N9 hρ (o5 ρ p)).of_local_left_inverse
  (eH hρ hp) (hρ.pos _).ne' ?_
 filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
 exact x6 hρ hq
lemma eX {ρ:a3->a3} (hρ:o8 ρ) :
  Tendsto (o5 ρ) (𝓝[<] 1) atTop:=by
 rw[tendsto_atTop]
 intro M
 have hM:=o7 hρ M
 filter_upwards [Ioo_mem_nhdsLT hM.2] with p hp
 have h0:p∈M7 (0:a3) 1:=⟨v2 hM.1 hp.1,hp.2⟩
 rw[<-s5 hρ M]
 exact (q7 hρ hM h0 hp.1).le
lemma eD {ρ:a3->a3} (hρ:o8 ρ) :
  Tendsto (o5 ρ) (𝓝[>] 0) atBot:=by
 rw[tendsto_atBot]
 intro M
 have hM:=o7 hρ M
 filter_upwards [tX hM.1] with p hp
 have h0:p∈M7 (0:a3) 1:=⟨hp.1,v2 hp.2 hM.2⟩
 rw[<-s5 hρ M]
 exact (q7 hρ h0 hM hp.2).le
def y6 (ρ₁ ρ₂:a3->a3) (x:a3):a3 :=
 o5 ρ₂ (i6 ρ₁ x)
lemma S7 {ρ₁ ρ₂:a3->a3} (h₁:o8 ρ₁) (h₂:o8 ρ₂) :
  StrictMono (y6 ρ₁ ρ₂):=fun x y hxy =>
 q7 h₂ (o7 h₁ x) (o7 h₁ y)
  (t4 h₁ hxy)
lemma iC {ρ₁ ρ₂:a3->a3} (h₁:o8 ρ₁) (h₂:o8 ρ₂) :
  Set.range (y6 ρ₁ ρ₂)=A9:=by
 ext y;simp only[Set.mem_range,z3,iff_true]
 obtain ⟨x,hx⟩:=jK h₁ (o7 h₂ y)
 exact ⟨x,by unfold y6;rw[hx,s5 h₂]⟩
lemma L2 {ρ₁ ρ₂:a3->a3} (h₁:o8 ρ₁) (h₂:o8 ρ₂) (x:a3) :
  c9 (y6 ρ₁ ρ₂) (ρ₁ x / ρ₂ (y6 ρ₁ ρ₂ x)) x:=by
 have h1:=N9 h₁ x
 have h2:=X2 h₂ (o7 h₁ x)
 exact b1 (b2 (h2.comp x h1) (by unfold y6;rw[div_eq_inv_mul]))
  (by ext t;rfl)
lemma V1 {ρ₁ ρ₂:a3->a3} (h₁:o8 ρ₁) (h₂:o8 ρ₂)
  (g:a3->ℝ≥0∞) :
  ∫⁻ y:a3,g y*a9 (ρ₂ y) =
   ∫⁻ x:a3,g (y6 ρ₁ ρ₂ x)*a9 (ρ₁ x):=by
 let T:=y6 ρ₁ ρ₂
 have h2:T '' A9=A9:=by rw[Set.image_univ];exact iC h₁ h₂
 have hf':∀ x∈(A9:Set a3),
   HasFDerivWithinAt T (u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))) A9 x :=
  fun x _=>(L2 h₁ h₂ x).hasFDerivAt.hasFDerivWithinAt
 have h0:=F5 volume v9.univ
  hf' (S7 h₁ h₂).injective.injOn (fun y=>g y*a9 (ρ₂ y))
 rw[h2,T9] at h0
 rw[h0]
 refine bW fun x=>?_
 have h1:(u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).det=ρ₁ x / ρ₂ (T x):=by
  have h3:(u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).toLinearMap =
    (ρ₁ x / ρ₂ (T x)) • LinearMap.id:=by ext;simp[s4]
  change fN (u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).toLinearMap=_
  rw[h3,tH,Module.finrank_self,pow_one,uB,m2]
 rw[h1,g8 (div_pos (h₁.pos x) (h₂.pos (T x)))]
 rw[X6,<-l1 (div_pos (h₁.pos x) (h₂.pos (T x))).le,
  div_mul_cancel₀ _ (h₂.pos (T x)).ne']
lemma kK {ρ₁ ρ₂:a3->a3} (h₁:o8 ρ₁) (h₂:o8 ρ₂)
  (g:a3->a3) :
  ∫ y:a3,g y*ρ₂ y=∫ x:a3,g (y6 ρ₁ ρ₂ x)*ρ₁ x:=by
 let T:=y6 ρ₁ ρ₂
 have h2:T '' A9=A9:=by rw[Set.image_univ];exact iC h₁ h₂
 have hf':∀ x∈(A9:Set a3),
   HasFDerivWithinAt T (u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))) A9 x :=
  fun x _=>(L2 h₁ h₂ x).hasFDerivAt.hasFDerivWithinAt
 have h0:=aE volume v9.univ
  hf' (S7 h₁ h₂).injective.injOn (fun y=>g y*ρ₂ y)
 rw[h2,T9] at h0
 rw[h0]
 refine integral_congr_ae (a8 fun x=>?_)
 have h1:(u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).det=ρ₁ x / ρ₂ (T x):=by
  have h3:(u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).toLinearMap =
    (ρ₁ x / ρ₂ (T x)) • LinearMap.id:=by ext;simp[s4]
  change fN (u3 (1:a3 →L[a3] a3) (ρ₁ x / ρ₂ (T x))).toLinearMap=_
  rw[h3,tH,Module.finrank_self,pow_one,uB,m2]
 dsimp only
 rw[h1,g8 (div_pos (h₁.pos x) (h₂.pos (T x))),l3]
 dsimp only[T]
 field_simp[(h₂.pos (y6 ρ₁ ρ₂ x)).ne']
lemma g5:d7 a6:=by
 unfold a6;fun_prop
lemma jI (x:a3):a6 (-x)=a6 x:=by
 unfold a6;simp[neg_sq]
lemma bN (x:a3):a6 x<=a6 0:=by
 unfold a6
 refine b5 ?_ (by positivity)
 rw[O9];nlinarith [d2 x]
lemma bS (x:a3):c9 a6 (-x*a6 x) x:=by
 unfold a6
 have h1:c9 (fun t:a3=>-(t^2)/2) (-x) x :=
  b1 (b2 (((i5 2 x).neg).div_const 2) (by ring)) (by ext t;rfl)
 have h2:=(R3 (-(x^2)/2)).comp x h1
 exact b1 (b2 (h2.const_mul (a5 (2*b3))⁻¹) (by ring)) (by ext t;rfl)
lemma m4:d8 a6:=by
 unfold a6
 have h:=iN (b:=(1/2:a3)) (by norm_num)
 have heq:(fun x:a3=>(a5 (2*b3))⁻¹*a7 (-(x^2)/2)) =
   fun x=>(a5 (2*b3))⁻¹*a7 (-(1/2:a3)*x^2):=by
  ext x;congr 2;ring
 rw[heq];exact h.const_mul _
lemma m0:o8 a6 :=
 ⟨g5,e6,m4,u4⟩
lemma J5:d8 (fun x:a3=>x^2*a6 x):=by
 have h4:d8 (fun x:a3=>4*a7 (-(1/4:a3)*x^2)) :=
  (iN (b:=(1/4:a3)) (by norm_num)).const_mul 4
 refine h4.mono' ((tW 2).mul g5).aestronglyMeasurable
  (a8 fun x=>?_)
 rw[d3,j7 (c7 (d2 x) (e6 x).le)]
 unfold a6
 have h5:(a5 (2*b3))⁻¹<=1:=by
  have hpi:(1:a3)<=2*b3:=by linarith [Real.pi_gt_three]
  have hs:1<=a5 (2*b3):=by rw[<-dN];exact bX hpi
  exact inv_le_one_of_one_le₀ hs
 have h0:x^2*a7 (-(x^2)/2)<=4*a7 (-(1/4:a3)*x^2):=by
  have h1:x^2/4<=a7 (x^2/4):=by linarith [R5 (x^2/4)]
  have h2:a7 (-(x^2)/2)=a7 (-(1/4:a3)*x^2)*a7 (-(x^2/4)):=by
   rw[<-C3];congr 1;ring
  rw[h2]
  have h3:x^2*a7 (-(x^2/4))<=4:=by
   rw[Real.exp_neg,mul_inv_le_iff₀ (f9 _)];linarith
  calc
   x^2*(a7 (-(1/4:a3)*x^2)*a7 (-(x^2/4)))
    = (x^2*a7 (-(x^2/4)))*a7 (-(1/4:a3)*x^2):=by ring
   _<=4*a7 (-(1/4:a3)*x^2):=i4 h3 (f9 _).le
 calc
  x^2*((a5 (2*b3))⁻¹*a7 (-(x^2)/2))
   = (a5 (2*b3))⁻¹*(x^2*a7 (-(x^2)/2)):=by ring
  _<=1*(4*a7 (-(1/4:a3)*x^2)) :=
    n7 h5 h0 (c7 (d2 x) (f9 _).le) B1
  _=4*a7 (-(1/4:a3)*x^2):=one_mul _
def F6 (x:a3):a3:=i6 a6 x
def Y6 (p:a3):a3:=o5 a6 p
lemma pY (x:a3):F6 (-x)=1-F6 x:=by
 have h1:∫ t in fM (-x),a6 t=∫ t in lY x,a6 t:=by
  have h0:fM (-x)=(fun t:a3=>-t) ⁻¹' lY x:=by ext t;simp
  rw[h0,<-G3 (measurableSet_Ici.preimage measurable_neg)]
  have heq:(fun t:a3=>((fun s:a3=>-s) ⁻¹' lY x).indicator a6 t) =
    fun t=>(lY x).indicator a6 (-t):=by
   ext t;by_cases ht:-t∈lY x
   ·simp only[Set.indicator,I4,ht,↓v6,jI]
   ·simp only[Set.indicator,I4,ht,↓v6]
  rw[heq,integral_neg_eq_self (fun t=>(lY x).indicator a6 t),
   G3 measurableSet_Ici]
 have h2:(∫ t in fM x,a6 t)+(∫ t in lY x,a6 t)=1:=by
  rw[<-setIntegral_congr_set Ioi_ae_eq_Ici,
   <-iZ (Set.Iic_disjoint_Ioi lE) measurableSet_Ioi
    m4.integrableOn m4.integrableOn,
   Set.Iic_union_Ioi,setIntegral_univ,u4]
 unfold F6 i6;linarith
lemma oZ:F6 0=1/2:=by
 have:=pY 0;simp at this;linarith
lemma jU:Y6 (1/2)=0:=by
 unfold Y6;rw[<-oZ]
 exact s5 m0 0
def c4 (r s:a3):a3 :=
 Y6 ((s+r)/(2*r))
def j6 (r s:a3):a3 :=
 (2*r*a6 (c4 r s))⁻¹
lemma fP {r:a3} (hr:0< r):c4 r 0=0:=by
 unfold c4
 have h1:(0+r)/(2*r)=1/2:=by field_simp[hr.ne'];ring
 rw[h1,jU]
lemma x5 {r:a3} (hr:0< r) :
  lK (c4 r) (M7 (-r) r):=by
 intro s1 hs1 s2 hs2 h12
 have hp1:(s1+r)/(2*r)∈M7 (0:a3) 1 :=
  ⟨div_pos (by linarith [hs1.1]) (by positivity),(M5 (by positivity)).mpr (by linarith [hs1.2])⟩
 have hp2:(s2+r)/(2*r)∈M7 (0:a3) 1 :=
  ⟨div_pos (by linarith [hs2.1]) (by positivity),(M5 (by positivity)).mpr (by linarith [hs2.2])⟩
 exact q7 m0 hp1 hp2
  (div_lt_div_of_pos_right (by linarith) (by positivity))
lemma S4 {r s:a3} (hr:0< r) (hs:|s| < r) :
  0<=c4 r s*s:=by
 rcases le_total 0 s with h0 | h0
 ·rcases eq_or_lt_of_le h0 with rfl | hpos
  ·simp
  ·have hgt:0<c4 r s:=by
    rw[<-fP hr]
    exact x5 hr ⟨by linarith,hr⟩ (Y3.mp hs) hpos
   exact c7 hgt.le hpos.le
 ·rcases eq_or_lt_of_le h0 with rfl | hneg
  ·simp
  ·have hlt:c4 r s<0:=by
    rw[<-fP hr]
    exact x5 hr (Y3.mp hs) ⟨by linarith,hr⟩ hneg
   nlinarith
lemma P7 {r s:a3} (hr:0< r) (hs:|s| < r) :
  c9 (c4 r) (j6 r s) s:=by
 have hp:(s+r)/(2*r)∈M7 (0:a3) 1:=by
  rw[Y3] at hs
  exact ⟨div_pos (by linarith) (by positivity),(M5 (by positivity)).mpr (by linarith)⟩
 have h1:c9 (fun t:a3=>(t+r)/(2*r)) (1/(2*r)) s :=
  b1 (((f6 s).add_const r).div_const (2*r)) (by ext t;rfl)
 have h2:=X2 m0 hp
 refine b1 (b2 (h2.comp s h1) ?_) (by ext t;rfl)
 unfold j6 c4 Y6
 field_simp[hr.ne',(e6 _).ne']
lemma S8 {r s:a3} (hr:0< r):0<j6 r s:=by
 unfold j6;exact x3.mpr (g1 (by positivity) (e6 _))
lemma aU {r s:a3} (hr:0< r) :
  a6 (c4 r s)*j6 r s=1/(2*r):=by
 unfold j6
 field_simp[hr.ne',(e6 _).ne']
lemma L0 {r:a3} (hr:0< r) :
  Tendsto (c4 r) (𝓝[<] r) atTop:=by
 have h0:Tendsto (fun s:a3=>(s+r)/(2*r)) (𝓝[<] r) (𝓝[<] 1):=by
  refine o6 _ ?_ ?_
  ·have hc:d7 (fun s:a3=>(s+r)/(2*r)):=by fun_prop
   have heq:(r+r)/(2*r)=1:=by field_simp[hr.ne'];ring
   exact heq ▸ (hc.tendsto r).mono_left V9
  ·filter_upwards [S9] with s hs
   exact (M5 (by positivity:(0:a3)<2*r)).mpr (by linarith [show s< r from hs])
 exact (eX m0).comp h0
lemma N6 {r:a3} (hr:0< r) :
  Tendsto (c4 r) (𝓝[>] (-r)) atBot:=by
 have h0:Tendsto (fun s:a3=>(s+r)/(2*r)) (𝓝[>] (-r)) (𝓝[>] 0):=by
  refine o6 _ ?_ ?_
  ·have hc:d7 (fun s:a3=>(s+r)/(2*r)):=by fun_prop
   have heq:(-r+r)/(2*r)=0:=by simp
   exact heq ▸ (hc.tendsto (-r)).mono_left V9
  ·filter_upwards [S9] with s hs
   exact div_pos (by linarith [show -r<s from hs]) (by positivity:(0:a3)<2*r)
 exact (eD m0).comp h0
def o0 (r s:a3):a3 :=
 2*r*(a6 0-if |s| < r then a6 (c4 r s) else 0)
lemma P8 {r s:a3} (hr:0< r) (hs:|s| < r) :
  c9 (o0 r) (c4 r s) s:=by
 have hev:o0 r =ᶠ[𝓝 s] fun t=>2*r*(a6 0-a6 (c4 r t)):=by
  have h0:sQ {t:a3 | |t| < r}:=cQ C6 continuous_const
  filter_upwards [h0.mem_nhds hs] with t ht
  unfold o0;rw[E4 ht]
 have hd1:=(bS (c4 r s)).comp s (P7 hr hs)
 have hd2:=((j9 s (a6 0)).sub hd1).const_mul (2*r)
 have hd3:c9 (fun t=>2*r*(a6 0-a6 (c4 r t)))
   (c4 r s) s:=by
  refine b1 (b2 hd2 ?_) (by ext t;rfl)
  have h1:=aU hr (s:=s)
  calc
   2*r*(0 - -(c4 r s)*a6 (c4 r s)*j6 r s)
    = 2*r*c4 r s*(a6 (c4 r s)*j6 r s):=by ring
   _=2*r*c4 r s*(1/(2*r)):=by rw[h1]
   _=c4 r s:=by field_simp[hr.ne']
 exact hd3.congr_of_eventuallyEq hev
lemma gO {r:a3} (hr:0< r):d7 (o0 r):=by
 have h4:Tendsto a6 atTop (𝓝 0):=by
  unfold a6
  have h1:Tendsto (fun x:a3=>-(x^2)/2) atTop atBot:=by
   rw[tendsto_atBot];intro M
   filter_upwards [W7 (max 1 (2 * |M|))] with x hx
   have h1:1<=x:=f8 (E9 _ _) hx
   have h2:2 * |M| ≤ x:=f8 (aQ _ _) hx
   have h3:x<=x^2:=by nlinarith
   linarith [le_abs_self M,neg_le_abs M]
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (a5 (2*b3))⁻¹
 have h6:Tendsto a6 atBot (𝓝 0):=by
  have heq:a6=fun x=>a6 (-x):=funext fun x=>(jI x).symm
  rw[heq];exact h4.comp tendsto_neg_atBot_atTop
 rw[H2]
 intro s
 by_cases hlt:|s| < r
 ·exact (P8 hr hlt).continuousAt
 ·by_cases hgt:r < |s|
  ·have hev:o0 r =ᶠ[𝓝 s] fun _=>2*r*a6 0:=by
    have h9:sQ {t:a3 | r < |t|}:=cQ continuous_const C6
    filter_upwards [h9.mem_nhds hgt] with t ht
    unfold o0;rw[A0 (F3.mpr ht.le),sub_zero]
   exact (pR (y:=2*r*a6 0)).congr hev.symm
  ·have hA:|s|=r:=C5 (F3.mp hgt) (F3.mp hlt)
   rw[continuousAt_iff_continuous_left_right]
   rcases eq_or_eq_neg_of_abs_eq hA with hs | hs
   ·rw[hs]
    constructor
    ·have h8:Tendsto (fun t=>if |t| < r then a6 (c4 r t) else 0) (𝓝[<] r) (𝓝 0):=by
      have hev:(fun t=>if |t| < r then a6 (c4 r t) else 0) =ᶠ[𝓝[<] r]
        fun t=>a6 (c4 r t):=by
       filter_upwards [Ioo_mem_nhdsLT (show -r< r by linarith)] with t ht
       rw[E4 (Y3.mpr ht)]
      exact (h4.comp (L0 hr)).congr' hev.symm
     have h7:o0 r r=2*r*(a6 0-0):=by
      unfold o0;rw[A0 (by simp[g8 hr])]
     rw[ContinuousWithinAt]
     have h0:Tendsto (o0 r) (𝓝[<] r) (𝓝 (o0 r r)):=by
      rw[h7];exact ((J6.sub h8).const_mul (2*r))
     have h5:𝓝[≤] r=𝓝[<] r ⊔ pure r:=by
      rw[<-nhdsWithin_singleton,<-nhdsWithin_union]
      congr 1;ext t;simp[le_iff_lt_or_eq]
     rw[h5]
     exact h0.sup (tendsto_pure_nhds _ _)
    ·have hev:o0 r =ᶠ[𝓝[≥] r] fun _=>2*r*a6 0:=by
      filter_upwards [S9] with t ht
      unfold o0
      have hge:r ≤ |t|:=f8 (Set.mem_Ici.mp ht) (le_abs_self t)
      rw[A0 (F3.mpr hge),sub_zero]
     exact uV.congr_of_eventuallyEq hev (by unfold o0;simp[g8 hr])
   ·rw[hs]
    constructor
    ·have hev:o0 r =ᶠ[𝓝[≤] (-r)] fun _=>2*r*a6 0:=by
      filter_upwards [S9] with t ht
      unfold o0
      have hge:r ≤ |t|:=by have:=Set.mem_Iic.mp ht;rw[cF (by linarith)];linarith
      rw[A0 (F3.mpr hge),sub_zero]
     exact uV.congr_of_eventuallyEq hev (by unfold o0;simp[g8 hr])
    ·have h8:Tendsto (fun t=>if |t| < r then a6 (c4 r t) else 0) (𝓝[>] (-r)) (𝓝 0):=by
      have hev:(fun t=>if |t| < r then a6 (c4 r t) else 0) =ᶠ[𝓝[>] (-r)]
        fun t=>a6 (c4 r t):=by
       filter_upwards [tX (show -r< r by linarith)] with t ht
       rw[E4 (Y3.mpr ht)]
      exact (h6.comp (N6 hr)).congr' hev.symm
     have h7:o0 r (-r)=2*r*(a6 0-0):=by
      unfold o0;rw[A0 (by simp[g8 hr])]
     rw[ContinuousWithinAt]
     have h0:Tendsto (o0 r) (𝓝[>] (-r)) (𝓝 (o0 r (-r))):=by
      rw[h7];exact ((J6.sub h8).const_mul (2*r))
     have h5:𝓝[≥] (-r)=𝓝[>] (-r) ⊔ pure (-r):=by
      rw[<-nhdsWithin_singleton,<-nhdsWithin_union]
      congr 1;ext t;simp[le_iff_lt_or_eq,eq_comm]
     rw[h5]
     exact h0.sup (tendsto_pure_nhds _ _)
def c5 (k:a4) (x:Fin k->a3):a3 :=
 ∏ j:Fin k,a6 (x j)
def b9 {k:a4} (x:E k):a3 :=
 c5 k (x:Fin k->a3)
lemma i9 (k:a4) (x:Fin k->a3):0<c5 k x :=
 z5 fun j _=>e6 (x j)
lemma g7 {k:a4} (x:E k):0<b9 x :=
 i9 k _
lemma n8 (k:a4):d7 (c5 k) :=
 W0 _ fun j _=>g5.comp (eU j)
lemma n5 {k:a4}:d7 (@b9 k) :=
 (n8 k).comp (lA 2 (fun _:Fin k=>a3))
lemma mW (k:a4) (x:Fin k->a3) :
  c5 k x=(a5 (2*b3))⁻¹^k*a7 (-(∑ j:Fin k,(x j)^2)/2):=by
 unfold c5 a6
 rw[gY,U9,L6,s6,<-Real.exp_sum]
 congr 2;rw[<-iK,Finset.sum_div]
lemma V7 {k:a4} (x:E k) :
  b9 x=(a5 (2*b3))⁻¹^k*a7 (-(‖x‖^2)/2):=by
 unfold b9
 rw[mW,f1]
lemma cZ {k:a4} (U:E k ≃ₗᵢ[a3] E k) (x:E k) :
  b9 (U x)=b9 x:=by
 rw[V7,V7,U.norm_map]
lemma o3 (k:a4) (t:a3) (x:Fin k->a3) :
  c5 (k+1) (e9 t x)=a6 t*c5 k x:=by
 unfold c5;rw[Fin.prod_univ_succ];simp
lemma G8 (k:a4):d8 (c5 k):=by
 induction k with
 | zero =>
  have:c5 0=fun _=>1:=by ext x;simp[c5]
  rw[this];exact integrable_const 1
 | succ k ih =>
  let e:=m6 (fun _:Fin (k+1)=>a3) 0
  have hmp:w6 e volume (volume.prod volume) :=
   q5 (fun _:Fin (k+1)=>a3) 0
  rw[<-hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
  have h0:c5 (k+1) ∘ e.symm=fun p:a3 × (Fin k->a3)=>a6 p.1*c5 k p.2:=by
   ext ⟨t,x⟩;dsimp only[P6,e];rw[k1];exact o3 k t x
  rw[h0]
  exact m4.mul_prod ih
lemma X1 (k:a4):∫ x:Fin k->a3,c5 k x=1:=by
 induction k with
 | zero =>
  have:c5 0=fun _=>1:=by ext x;simp[c5]
  have h1:(volume:Measure (Fin 0->a3)) A9=1:=by
   change iA (fun _:Fin 0=>(volume:Measure a3)) A9=1
   rw[oW];simp
  rw[this,integral_const,l3,m2,Q5,h1];simp
 | succ k ih =>
  let e:=m6 (fun _:Fin (k+1)=>a3) 0
  have hmp:w6 e volume (volume.prod volume) :=
   q5 (fun _:Fin (k+1)=>a3) 0
  rw[<-hmp.symm.integral_comp e.symm.measurableEmbedding (c5 (k+1))]
  have h0:(fun p:a3 × (Fin k->a3)=>c5 (k+1) (e.symm p)) =
    fun p=>a6 p.1*c5 k p.2:=by
   ext ⟨t,x⟩;dsimp only[e];rw[k1];exact o3 k t x
  rw[h0,qM,u4,ih,m2]
lemma o2 {k:a4}:d8 (@b9 k):=by
 have hmp:=A8 (Fin k)
 exact (hmp.integrable_comp_emb (p9 2 (Fin k->a3)).symm.measurableEmbedding).mpr (G8 k)
lemma lS {k:a4}:∫ x:E k,b9 x=1:=by
 have hmp:=A8 (Fin k)
 change ∫ x:E k,c5 k (oR x)=1
 rw[hmp.integral_comp (p9 2 (Fin k->a3)).symm.measurableEmbedding (c5 k)]
 exact X1 k
lemma dQ {k:a4}:∫⁻ x:E k,a9 (b9 x)=1:=by
 rw[<-j4 o2
  (a8 fun x=>(g7 x).le),lS,lO]
lemma aJ (k:a4) (j:Fin k) :
  d8 (fun x:Fin k->a3=>(x j)^2*c5 k x):=by
 induction k with
 | zero=>exact pW j
 | succ k ih =>
  let e:=m6 (fun _:Fin (k+1)=>a3) 0
  have hmp:w6 e volume (volume.prod volume) :=
   q5 (fun _:Fin (k+1)=>a3) 0
  rw[<-hmp.symm.integrable_comp_emb e.symm.measurableEmbedding]
  refine Fin.cases ?_ ?_ j
  ·have h0:(fun x:Fin (k+1)->a3=>(x 0)^2*c5 (k+1) x) ∘ e.symm =
     fun p:a3 × (Fin k->a3)=>(p.1^2*a6 p.1)*c5 k p.2:=by
    ext ⟨t,x⟩;dsimp only[P6,e]
    rw[k1,dX,o3];ring
   rw[h0]
   exact J5.mul_prod (G8 k)
  ·intro j'
   have h0:(fun x:Fin (k+1)->a3=>(x j'.succ)^2*c5 (k+1) x) ∘ e.symm =
     fun p:a3 × (Fin k->a3)=>a6 p.1*((p.2 j')^2*c5 k p.2):=by
    ext ⟨t,x⟩;dsimp only[P6,e]
    rw[k1,Fin.cons_succ,o3];ring
   rw[h0]
   exact m4.mul_prod (ih j')
lemma G1 (k:a4) :
  d8 (fun x:Fin k->a3=>(∑ j:Fin k,(x j)^2)*c5 k x):=by
 have heq:(fun x:Fin k->a3=>(∑ j:Fin k,(x j)^2)*c5 k x) =
   fun x=>∑ j:Fin k,(x j)^2*c5 k x:=by ext x;rw[q1]
 rw[heq]
 exact J1 _ fun j _=>aJ k j
lemma bP {t:a3} (ht:0<t):-(a7 1)⁻¹<=t*b7 t:=by
 have h1:=fT (x3.mpr (g1 ht (f9 1)))
 rw[z0,r9 ht.ne' (f9 1).ne',I9] at h1
 have h2:-(b7 t+1)<=(t*a7 1)⁻¹ - 1:=h1
 have h3:-b7 t<=(t*a7 1)⁻¹:=by linarith
 have h4:=b5 h3 ht.le
 rw[mul_inv,<-mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at h4
 linarith
lemma L8 {k:a4} {ρ:(Fin k->a3)->a3}
  (h0:d7 ρ) (h3:∀ y,0<ρ y)
  {C:a3} (hC:0<C) (h4:∀ y,ρ y<=C*c5 k y) :
  d8 (fun y:Fin k->a3=>b7 (ρ y/c5 k y)*ρ y):=by
 let M:a3:=max (a7 1)⁻¹ (C*max 0 (b7 C))
 have hM:0<=M:=f8 (by positivity) (E9 _ _)
 refine ((G8 k).const_mul M).mono'
  (by
   have hc:d7 (fun y=>b7 (ρ y/c5 k y)*ρ y) :=
    ((h0.div (n8 k) (fun y=>(i9 k y).ne')).log
     (fun y=>(div_pos (h3 y) (i9 k y)).ne')).mul h0
   exact hc.aestronglyMeasurable)
  (a8 fun y=>?_)
 rw[d3,M6]
 let t:=ρ y/c5 k y
 have h5:0<t:=div_pos (h3 y) (i9 k y)
 have h8:t<=C:=(div_le_iff₀ (i9 k y)).mpr (h4 y)
 have h6:0<c5 k y:=i9 k y
 have heq:b7 (ρ y/c5 k y)*ρ y=(t*b7 t)*c5 k y:=by
  dsimp only[t];field_simp[h6.ne']
 rw[heq]
 constructor
 ·have h1:=bP h5
  have h2:(a7 1)⁻¹<=M:=E9 _ _
  nlinarith
 ·have h1:t*b7 t<=C*max 0 (b7 C):=by
   by_cases hlt:t<=1
   ·have:b7 t<=0:=Real.log_nonpos h5.le hlt
    have:t*b7 t<=0:=T6 h5.le this
    have:0<=C*max 0 (b7 C):=c7 hC.le (E9 _ _)
    linarith
   ·push_neg at hlt
    have h7:b7 t<= max 0 (b7 C) :=
     f8 (Real.log_le_log h5 h8) (aQ _ _)
    exact n7 h8 h7 (jR hlt.le) hC.le
  have h2:C*max 0 (b7 C)<=M:=aQ _ _
  nlinarith
lemma bB {f:a3->a3} (h1:∀ x,0<=f x) (h0:d8 f) (n:a4) :
  ∃ R:a3,(n:a3)<=R∧f R<1/((n+1:a4):a3):=by
 by_contra h
 push_neg at h
 let ε:a3:=1/((n+1:a4):a3)
 have hε:0<ε:=by positivity
 obtain ⟨K,hK⟩:=exists_nat_gt ((∫ x:a3,f x) / ε)
 have hle:(K:a3)*ε<=∫ x:a3,f x:=by
  calc
   (K:a3)*ε=∫ _x in r0 (n:a3) ((n:a3)+K),ε:=by
     rw[dH,l3,Q5,Real.volume_Icc,
      m1 (by linarith [p8 (α:=a3) K])];ring
   _<=∫ x in r0 (n:a3) ((n:a3)+K),f x:=by
     refine bC (cD (hs:=measure_Icc_lt_top.ne)) h0.integrableOn
      H7 fun x hx=>h x hx.1
   _<=∫ x:a3,f x:=kC h0 (a8 h1)
 have:(∫ x:a3,f x)<(K:a3)*ε:=(div_lt_iff₀ hε).mp hK
 linarith
lemma iS {f:a3->a3} (h1:∀ x,0<=f x) (h0:d8 f) (n:a4) :
  ∃ L:a3,L<=-(n:a3)∧f L<1/((n+1:a4):a3):=by
 have h2:d8 (fun x=>f (-x)):=h0.comp_neg
 obtain ⟨R,hR,hfR⟩:=bB (fun x=>h1 (-x)) h2 n
 exact ⟨-R,by linarith,by simpa using hfR⟩
lemma iD {ρ:a3->a3} (hρ:o8 ρ)
  {C:a3} (hC:0<C) (h0:∀ y,ρ y<=C*a6 y) :
  let S:=y6 a6 ρ
  ∫ x:a3,(S x-x)^2*a6 x ≤
   2*∫ y:a3,b7 (ρ y/a6 y)*ρ y:=by
 intro S
 have h8:∀ x,c9 S (a6 x / ρ (S x)) x :=
  L2 m0 hρ
 have h4:d7 S:=H2.mpr fun x=>(h8 x).continuousAt
 have l0:∀ x,0<a6 x / ρ (S x):=fun x=>div_pos (e6 x) (hρ.pos (S x))
 have hX:d8 (fun x:a3=>(S x)^2*a6 x):=by
  have hy2:d8 (fun y:a3=>y^2*ρ y) :=
   (J5.const_mul C).mono' ((tW 2).mul hρ.cont).aestronglyMeasurable
    (a8 fun y=>by
     rw[d3,j7 (c7 (d2 y) (hρ.pos y).le)]
     nlinarith [h0 y,d2 y])
  have hl:∫⁻ x:a3,a9 ((S x)^2*a6 x)<⊤:=by
   have h1:∀ x,a9 ((S x)^2*a6 x) =
     a9 ((S x)^2)*a9 (a6 x) :=
    fun x=>l1 (d2 _)
   simp_rw[h1]
   rw[<-V1 m0 hρ (fun y=>a9 (y^2))]
   have h2:∀ y,a9 (y^2)*a9 (ρ y)=a9 (y^2*ρ y) :=
    fun y=>(l1 (d2 _)).symm
   simp_rw[h2]
   rw[<-j4 hy2 (a8 fun y=>c7 (d2 y) (hρ.pos y).le)]
   exact H4
  refine ⟨((h4.pow 2).mul g5).aestronglyMeasurable,?_⟩
  rw[M4 (a8 fun x=>c7 (d2 _) (e6 x).le)]
  exact hl
 have h5:d8 (fun x:a3=>(S x-x)^2*a6 x):=by
  refine ((hX.add J5).const_mul 2).mono'
   (((h4.sub i8).pow 2).mul g5).aestronglyMeasurable
   (a8 fun x=>?_)
  rw[d3,j7 (c7 (d2 _) (e6 x).le)]
  have h1:(S x-x)^2<=2*((S x)^2+x^2):=by nlinarith [d2 (S x+x)]
  show (S x-x)^2*a6 x<=2*((S x)^2*a6 x+x^2*a6 x)
  nlinarith [e6 x]
 have h6:d8 (fun x:a3=>|S x-x| * a6 x):=by
  refine (m4.add h5).mono'
   (((h4.sub i8).abs).mul g5).aestronglyMeasurable
   (a8 fun x=>?_)
  rw[d3,j7 (c7 (f4 _) (e6 x).le)]
  have h1:|S x-x| ≤ 1+(S x-x)^2:=by nlinarith [v1 (S x-x),d2 (|S x-x| - 1)]
  show |S x-x| * a6 x<=a6 x+(S x-x)^2*a6 x
  nlinarith [e6 x]
 have hJ:d8 (fun y:a3=>b7 (ρ y/a6 y)*ρ y):=by
  let M:a3:=max (a7 1)⁻¹ (C*max 0 (b7 C))
  refine (m4.const_mul M).mono'
   (by
    have hc:d7 (fun y=>b7 (ρ y/a6 y)*ρ y) :=
     ((hρ.cont.div g5 (fun y=>(e6 y).ne')).log
      (fun y=>(div_pos (hρ.pos y) (e6 y)).ne')).mul hρ.cont
    exact hc.aestronglyMeasurable)
   (a8 fun y=>?_)
  rw[d3,M6]
  let t:=ρ y/a6 y
  have hB:0<t:=div_pos (hρ.pos y) (e6 y)
  have kA:t<=C:=(div_le_iff₀ (e6 y)).mpr (h0 y)
  have heq:b7 (ρ y/a6 y)*ρ y=(t*b7 t)*a6 y:=by
   dsimp only[t];field_simp[(e6 y).ne']
  rw[heq]
  constructor
  ·nlinarith [bP hB,E9 (a7 1)⁻¹ (C*max 0 (b7 C)),e6 y]
  ·have h1:t*b7 t<=C*max 0 (b7 C):=by
    by_cases hlt:t<=1
    ·nlinarith [Real.log_nonpos hB.le hlt,c7 hC.le (E9 (0:a3) (b7 C))]
    ·push_neg at hlt
     exact n7 kA (f8 (Real.log_le_log hB kA) (aQ _ _))
      (jR hlt.le) hC.le
   nlinarith [aQ (a7 1)⁻¹ (C*max 0 (b7 C)),e6 y]
 have h7:d8 (fun x:a3=>b7 (ρ (S x)/a6 (S x))*a6 x):=by
  have hT:d8 (fun y:a3=>|b7 (ρ y/a6 y)| * ρ y):=by
   refine hJ.norm.mono' (by
    have hc:d7 (fun y=>|b7 (ρ y/a6 y)| * ρ y) :=
     (((hρ.cont.div g5 (fun y=>(e6 y).ne')).log
      (fun y=>(div_pos (hρ.pos y) (e6 y)).ne')).abs).mul hρ.cont
    exact hc.aestronglyMeasurable) (a8 fun y=>by
    rw[d3,d3,y9,y9,abs_abs])
  have hl:∫⁻ x:a3,a9 (|b7 (ρ (S x)/a6 (S x))| * a6 x)<⊤:=by
   have h1:∀ x,a9 (|b7 (ρ (S x)/a6 (S x))| * a6 x) =
     a9 |b7 (ρ (S x)/a6 (S x))| * a9 (a6 x) :=
    fun x=>l1 (f4 _)
   simp_rw[h1]
   rw[<-V1 m0 hρ (fun y=>a9 |b7 (ρ y/a6 y)|)]
   have h2:∀ y,a9 |b7 (ρ y/a6 y)| * a9 (ρ y) =
     a9 (|b7 (ρ y/a6 y)| * ρ y) :=
    fun y=>(l1 (f4 _)).symm
   simp_rw[h2]
   rw[<-j4 hT
    (a8 fun y=>c7 (f4 _) (hρ.pos y).le)]
   exact H4
  have hc:d7 (fun x=>b7 (ρ (S x)/a6 (S x))*a6 x) :=
   (((hρ.cont.comp h4).div (g5.comp h4) (fun x=>(e6 _).ne')).log
    (fun x=>(div_pos (hρ.pos _) (e6 _)).ne')).mul g5
  refine ⟨hc.aestronglyMeasurable,?_⟩
  have pG:∀ x,‖b7 (ρ (S x)/a6 (S x))*a6 x‖ =
    |b7 (ρ (S x)/a6 (S x))| * a6 x:=fun x=>by
   rw[d3,y9,g8 (e6 x)]
  rw[HasFiniteIntegral]
  simp_rw[<-ofReal_norm_eq_enorm,pG]
  exact hl
 have hpt:∀ x:a3,
   ((S x-x)^2/2)*a6 x ≤
    b7 (ρ (S x)/a6 (S x))*a6 x +
     ((a6 x / ρ (S x)-1)-x*(S x-x))*a6 x:=by
  intro x
  have hS':=l0 x
  have rC:b7 (a6 x / ρ (S x))<=a6 x / ρ (S x)-1 :=
   fT hS'
  have mT:ρ (S x)/a6 (S x) =
    a7 (((S x)^2-x^2)/2)/(a6 x / ρ (S x)):=by
   unfold a6
   have o9:(a5 (2*b3))⁻¹≠0:=jB (e5.mpr (by positivity)).ne'
   have s2:a7 (-((S x)^2)/2)*a7 (((S x)^2-x^2)/2)=a7 (-(x^2)/2):=by
    rw[<-C3];congr 1;ring
   have he1:a7 (-(x^2)/2)≠0:=(f9 _).ne'
   have he2:a7 (-((S x)^2)/2)≠0:=(f9 _).ne'
   have hρp:ρ (S x)≠0:=(hρ.pos _).ne'
   rw[<-s2]
   field_simp[o9,he2,hρp,(f9 (((S x)^2-x^2)/2)).ne']
  have rN:b7 (ρ (S x)/a6 (S x)) =
    ((S x)^2-x^2)/2-b7 (a6 x / ρ (S x)):=by
   rw[mT,bZ (f9 _).ne' hS'.ne',I9]
  have s0:((S x)^2-x^2)/2=(S x-x)^2/2+x*(S x-x):=by ring
  have p2:(S x-x)^2/2 ≤
    b7 (ρ (S x)/a6 (S x))+((a6 x / ρ (S x)-1)-x*(S x-x)):=by
   linarith
  have:=i4 p2 (e6 x).le
  linarith
 have h9:∀ x:a3,
   c9 (fun t=>(S t-t)*a6 t)
    (((a6 x / ρ (S x)-1)-x*(S x-x))*a6 x) x:=fun x=>by
  have h1:c9 (fun t=>S t-t) (a6 x / ρ (S x)-1) x :=
   b1 ((h8 x).sub (f6 x)) (by ext t;rfl)
  exact b1 (b2 (h1.mul (bS x)) (by ring)) (by ext t;rfl)
 have hLR:∀ L R:a3,L<=R →
   (∫ x in L..R,((S x-x)^2/2)*a6 x) ≤
    (∫ x in L..R,b7 (ρ (S x)/a6 (S x))*a6 x) +
     ((S R-R)*a6 R-(S L-L)*a6 L):=by
  intro L R hle
  have oJ:d7 (fun x=>((S x-x)^2/2)*a6 x) :=
   (((h4.sub i8).pow 2).div_const 2).mul g5
  have hQ:d7 (fun x=>b7 (ρ (S x)/a6 (S x))*a6 x) :=
   (((hρ.cont.comp h4).div (g5.comp h4) (fun x=>(e6 _).ne')).log
    (fun x=>(div_pos (hρ.pos _) (e6 _)).ne')).mul g5
  have hF:d7 (fun x=>((a6 x / ρ (S x)-1)-x*(S x-x))*a6 x) :=
   (((g5.div (hρ.cont.comp h4) (fun x=>(hρ.pos _).ne')).sub continuous_const).sub
    (i8.mul (h4.sub i8))).mul g5
  have s1:∫ x in L..R,((a6 x / ρ (S x)-1)-x*(S x-x))*a6 x =
    (S R-R)*a6 R-(S L-L)*a6 L :=
   l4 (fun x _=>h9 x) (hF.intervalIntegrable (μ:=volume) L R)
  have kZ:=W2 hle (oJ.intervalIntegrable (μ:=volume) L R)
   (show w7 (fun x=>b7 (ρ (S x)/a6 (S x))*a6 x +
     ((a6 x / ρ (S x)-1)-x*(S x-x))*a6 x) volume L R from
    (hQ.add hF).intervalIntegrable (μ:=volume) L R) (fun x _=>hpt x)
  rw[jP (hQ.intervalIntegrable (μ:=volume) L R) (hF.intervalIntegrable (μ:=volume) L R),s1] at kZ
  exact kZ
 choose R hR_ge hR_sm using bB (fun x=>c7 (f4 _) (e6 x).le) h6
 choose L hL_le hL_sm using iS (fun x=>c7 (f4 _) (e6 x).le) h6
 have hM:Tendsto R atTop atTop :=
  tendsto_atTop_mono hR_ge tN
 have hL:Tendsto L atTop atBot :=
  tendsto_atBot_mono hL_le (tendsto_neg_atTop_atBot.comp tN)
 have hU:∀ n:a4,L n<=R n:=fun n =>
  f8 (hL_le n) (f8 (by linarith [p8 (α:=a3) n]) (hR_ge n))
 have hS:Tendsto (fun n=>∫ x in L n..R n,((S x-x)^2/2)*a6 x) atTop
   (𝓝 (∫ x:a3,((S x-x)^2/2)*a6 x)):=by
  have qN:d8 (fun x:a3=>((S x-x)^2/2)*a6 x):=by
   have:(fun x:a3=>((S x-x)^2/2)*a6 x) =
     fun x=>(1/2:a3)*((S x-x)^2*a6 x):=by ext x;ring
   rw[this];exact h5.const_mul _
  have hA:(fun n=>∫ x in L n..R n,((S x-x)^2/2)*a6 x) =
    fun n=>∫ x:a3,(gS (L n) (R n)).indicator (fun x=>((S x-x)^2/2)*a6 x) x:=by
   ext n
   rw[g3 (hU n),G3 measurableSet_Ioc]
  rw[hA]
  refine W8 (fun x=>‖((S x-x)^2/2)*a6 x‖)
   (fun n=>(qN.aestronglyMeasurable.indicator measurableSet_Ioc)) qN.norm
   (fun n=>a8 fun x=>Y9 _ _)
   (a8 fun x=>?_)
  refine J6.congr' ?_
  filter_upwards [(hL.eventually (fD x)).and
   (hM.eventually (W7 x))] with n ⟨hLn,hRn⟩
  exact (l9 (Set.mem_Ioc.mpr ⟨hLn,hRn⟩) (fun x=>((S x-x)^2/2)*a6 x)).symm
 have k3:Tendsto (fun n=>∫ x in L n..R n,b7 (ρ (S x)/a6 (S x))*a6 x) atTop
   (𝓝 (∫ x:a3,b7 (ρ (S x)/a6 (S x))*a6 x)):=by
  have hA:(fun n=>∫ x in L n..R n,b7 (ρ (S x)/a6 (S x))*a6 x) =
    fun n=>∫ x:a3,(gS (L n) (R n)).indicator (fun x=>b7 (ρ (S x)/a6 (S x))*a6 x) x:=by
   ext n
   rw[g3 (hU n),G3 measurableSet_Ioc]
  rw[hA]
  refine W8 (fun x=>‖b7 (ρ (S x)/a6 (S x))*a6 x‖)
   (fun n=>h7.aestronglyMeasurable.indicator measurableSet_Ioc) h7.norm
   (fun n=>a8 fun x=>Y9 _ _)
   (a8 fun x=>?_)
  refine J6.congr' ?_
  filter_upwards [(hL.eventually (fD x)).and
   (hM.eventually (W7 x))] with n ⟨hLn,hRn⟩
  exact (l9 (Set.mem_Ioc.mpr ⟨hLn,hRn⟩) (fun x=>b7 (ρ (S x)/a6 (S x))*a6 x)).symm
 have hK:Tendsto (fun n=>(S (R n)-R n)*a6 (R n)-(S (L n)-L n)*a6 (L n))
   atTop (𝓝 0):=by
  rw[W3]
  intro ε hε
  obtain ⟨N,hN⟩:=eL (half_pos hε)
  refine ⟨N,fun n hn=>?_⟩
  rw[oN,sub_zero]
  have h1:|(S (R n)-R n)*a6 (R n)| < 1/((n+1:a4):a3):=by
   rw[y9,g8 (e6 _)];exact hR_sm n
  have h2:|(S (L n)-L n)*a6 (L n)| < 1/((n+1:a4):a3):=by
   rw[y9,g8 (e6 _)];exact hL_sm n
  have h3:1/((n+1:a4):a3)<=1/((N+1:a4):a3) :=
   k6 (by positivity:(0:a3)<((N+1:a4):a3))
    (qD.mpr (Y5 hn 1))
  have hN':1/((N+1:a4):a3)<ε / 2:=by push_cast;exact hN
  linarith [abs_sub ((S (R n)-R n)*a6 (R n)) ((S (L n)-L n)*a6 (L n))]
 have hP:Tendsto (fun n=>(∫ x in L n..R n,b7 (ρ (S x)/a6 (S x))*a6 x) +
   ((S (R n)-R n)*a6 (R n)-(S (L n)-L n)*a6 (L n))) atTop
   (𝓝 ((∫ x:a3,b7 (ρ (S x)/a6 (S x))*a6 x)+0)) :=
  k3.add hK
 have hR:=le_of_tendsto_of_tendsto hS hP
  (a8 fun n =>
   hLR (L n) (R n) (f8 (hL_le n) (f8 (by linarith:-(n:a3)<=(n:a3)) (hR_ge n))))
 rw[N3] at hR
 have p1:∫ x:a3,((S x-x)^2/2)*a6 x =
   (1/2:a3)*∫ x:a3,(S x-x)^2*a6 x:=by
  rw[<-f7];congr 1;ext x;ring
 have hY:∫ x:a3,b7 (ρ (S x)/a6 (S x))*a6 x =
   ∫ y:a3,b7 (ρ y/a6 y)*ρ y :=
  (kK m0 hρ (fun y=>b7 (ρ y/a6 y))).symm
 rw[p1,hY] at hR
 linarith
lemma bU {k:a4} {ρ:(Fin (k+1)->a3)->a3}
  (h0:d7 ρ) (h3:∀ y,0<ρ y)
  {C:a3} (hC:0<C) (h4:∀ y,ρ y<=C*c5 (k+1) y)
  {ρm:(Fin k->a3)->a3} (hρm_eq:∀ y',ρm y'=∫ t:a3,ρ (e9 t y'))
  (hρm_cont:d7 ρm) (hρm_pos:∀ y',0<ρm y')
  (hρc:∀ y',o8 (fun t=>ρ (e9 t y') / ρm y')) :
  d7 (fun p:(Fin k->a3) × a3=>y6 a6 (fun t=>ρ (e9 t p.1) / ρm p.1) p.2):=by
 let S:(Fin k->a3) × a3->a3:=fun p=>y6 a6 (fun t=>ρ (e9 t p.1) / ρm p.1) p.2
 have h5:∀ a:a3,d7 (fun y':Fin k->a3=>i6 (fun t=>ρ (e9 t y') / ρm y') a):=by
  intro a
  have heq:(fun y':Fin k->a3=>i6 (fun t=>ρ (e9 t y') / ρm y') a) =
    fun y'=>(∫ t:a3,(fM a).indicator (fun t=>ρ (e9 t y')) t) / ρm y':=by
   ext y';unfold i6
   rw[lI,G3 L5]
  rw[heq]
  refine d7.div ?_ hρm_cont (fun y'=>(hρm_pos y').ne')
  let M0:a3:=C*(a6 0)^k
  have hA:0<=M0:=c7 hC.le (pO (e6 0).le k)
  refine continuous_of_dominated (bound:=fun t:a3=>M0*a6 t)
   (fun y'=>((h0.comp (p0 i8 continuous_const)).measurable.indicator L5).aestronglyMeasurable)
   (fun y'=>a8 fun t=>?_)
   (m4.const_mul M0)
   (a8 fun t=>?_)
  ·rw[d3]
   by_cases ht:t∈fM a
   ·rw[l9 ht,g8 (h3 _)]
    have h1:=h4 (e9 t y')
    rw[o3] at h1
    have h2:c5 k y'<=(a6 0)^k:=by
     unfold c5
     calc
      ∏ j:Fin k,a6 (y' j)<=∏ _j:Fin k,a6 0 :=
        C8 (fun j _=>(e6 _).le) (fun j _=>bN _)
      _=(a6 0)^k:=by simp
    have:C*(a6 t*c5 k y')<=C*(a6 t*(a6 0)^k) :=
     b5 (b5 h2 (e6 t).le) hC.le
    dsimp only[M0];linarith
   ·rw[m7 ht,abs_zero];exact c7 hA (e6 t).le
  ·by_cases ht:t∈fM a
   ·simp_rw[l9 ht]
    exact h0.comp (p0 continuous_const i8)
   ·simp_rw[m7 ht];exact continuous_const
 rw[H2]
 intro ⟨y0,s0⟩
 rw[gX]
 intro ε hε
 let a:=S (y0,s0)
 have h6:i6 (fun t=>ρ (e9 t y0) / ρm y0) a=F6 s0 :=
  x6 (hρc y0) (o7 m0 s0)
 have hlo:i6 (fun t=>ρ (e9 t y0) / ρm y0) (a - ε)<F6 s0 :=
  h6 ▸ t4 (hρc y0) (by linarith)
 have hhi:F6 s0< i6 (fun t=>ρ (e9 t y0) / ρm y0) (a+ε) :=
  h6 ▸ t4 (hρc y0) (by linarith)
 have h9:sQ {p:(Fin k->a3) × a3 | i6 (fun t=>ρ (e9 t p.1) / ρm p.1) (a - ε)<F6 p.2} :=
  cQ ((h5 (a - ε)).comp F4) ((V3 m0).comp w5)
 have h8:sQ {p:(Fin k->a3) × a3 | F6 p.2< i6 (fun t=>ρ (e9 t p.1) / ρm p.1) (a+ε)} :=
  cQ ((V3 m0).comp w5) ((h5 (a+ε)).comp F4)
 have hB:{p:(Fin k->a3) × a3 | i6 (fun t=>ρ (e9 t p.1) / ρm p.1) (a - ε)<F6 p.2 ∧
   F6 p.2< i6 (fun t=>ρ (e9 t p.1) / ρm p.1) (a+ε)}∈𝓝 (y0,s0) :=
  (h9.inter h8).mem_nhds ⟨hlo,hhi⟩
 obtain ⟨δ,hδ,hF⟩:=Metric.mem_nhds_iff.mp hB
 refine ⟨δ,hδ,fun p hp=>?_⟩
 have ⟨h1,h2⟩:=hF hp
 rw[oN,Y3]
 have h7:=o7 m0 p.2
 have hlt1:a - ε<S p:=by
  change a - ε<o5 (fun t=>ρ (e9 t p.1) / ρm p.1) (F6 p.2)
  rw[<-s5 (hρc p.1) (a - ε)]
  exact q7 (hρc p.1) (o7 (hρc p.1) (a - ε)) h7 h1
 have hlt2:S p<a+ε:=by
  change o5 (fun t=>ρ (e9 t p.1) / ρm p.1) (F6 p.2)<a+ε
  rw[<-s5 (hρc p.1) (a+ε)]
  exact q7 (hρc p.1) h7 (o7 (hρc p.1) (a+ε)) h2
 constructor <;> linarith
theorem pX:∀ (k:a4) (ρ:(Fin k->a3)->a3),
  d7 ρ->(∀ y,0<ρ y)->(∃ C:a3,0<C∧∀ y,ρ y<=C*c5 k y) →
  ∫ y:Fin k->a3,ρ y=1 →
  ∃ S:(Fin k->a3)->(Fin k->a3),
   Measurable S ∧
   (∀ f:(Fin k->a3)->ℝ≥0∞,Measurable f →
    ∫⁻ x:Fin k->a3,f (S x)*a9 (c5 k x) =
     ∫⁻ y:Fin k->a3,f y*a9 (ρ y)) ∧
   ∫ x:Fin k->a3,(∑ j:Fin k,(S x j-x j)^2)*c5 k x ≤
    2*∫ y:Fin k->a3,b7 (ρ y/c5 k y)*ρ y:=by
 intro k
 induction k with
 | zero =>
  intro ρ _ _ _ o9
  have hρ1:ρ=fun _=>1:=by
   have u0:ρ=fun _=>ρ pW:=funext fun x=>C7 ρ (dY x pW)
   have vM:(volume:Measure (Fin 0->a3)) A9=1:=by
    change iA (fun _:Fin 0=>(volume:Measure a3)) A9=1
    rw[oW];simp
   have v0:ρ pW=1:=by
    rw[u0,integral_const,l3,Q5,vM] at o9
    simpa using o9
   ext x;rw[dY x pW,v0]
  have hg1:c5 0=fun _=>1:=by ext x;simp[c5]
  refine ⟨id,bK,fun f _=>?_,?_⟩
  ·rw[hρ1,hg1];rfl
  ·simp[hρ1,hg1]
 | succ k ih =>
  intro ρ h3 h9 ⟨C,hC,hY⟩ o9
  let e:=m6 (fun _:Fin (k+1)=>a3) 0
  have hmp:w6 e volume (volume.prod volume) :=
   q5 (fun _:Fin (k+1)=>a3) 0
  have hρ_int:d8 ρ :=
   ((G8 (k+1)).const_mul C).mono' h3.aestronglyMeasurable
    (a8 fun y=>by rw[d3,g8 (h9 y)];exact hY y)
  let ρm:(Fin k->a3)->a3:=fun y'=>∫ t:a3,ρ (e9 t y')
  have h7:∀ y':Fin k->a3,d8 (fun t:a3=>ρ (e9 t y')):=fun y' =>
   (m4.const_mul (C*c5 k y')).mono'
    (h3.comp (p0 i8 continuous_const)).aestronglyMeasurable
    (a8 fun t=>by
     rw[d3,g8 (h9 _)]
     have h1:=hY (e9 t y');rw[o3] at h1;linarith)
  have hρm_cont:d7 ρm:=by
   let M0:a3:=C*(a6 0)^k
   refine continuous_of_dominated (bound:=fun t=>M0*a6 t)
    (fun y'=>(h3.comp (p0 i8 continuous_const)).aestronglyMeasurable)
    (fun y'=>a8 fun t=>?_)
    (m4.const_mul M0)
    (a8 fun t=>h3.comp (p0 continuous_const i8))
   rw[d3,g8 (h9 _)]
   have h1:=hY (e9 t y');rw[o3] at h1
   have h2:c5 k y'<=(a6 0)^k:=by
    unfold c5
    calc
     ∏ j:Fin k,a6 (y' j)<=∏ _j:Fin k,a6 0 :=
       C8 (fun j _=>(e6 _).le) (fun j _=>bN _)
     _=(a6 0)^k:=by simp
   have:C*(a6 t*c5 k y')<=C*(a6 t*(a6 0)^k) :=
    b5 (b5 h2 (e6 t).le) hC.le
   dsimp only[M0];linarith
  have hρm_pos:∀ y':Fin k->a3,0<ρm y':=fun y'=>by
   dsimp only[ρm]
   have rN:d7 (fun t:a3=>ρ (e9 t y')) :=
    h3.comp (p0 i8 continuous_const)
   exact integral_pos_of_integrable_nonneg_nonzero rN (h7 y') (fun t=>(h9 _).le) (h9 (e9 0 y')).ne'
  have hρm_dom:∀ y':Fin k->a3,ρm y'<=C*c5 k y':=fun y'=>by
   dsimp only[ρm]
   calc
    ∫ t:a3,ρ (e9 t y')
     ≤ ∫ t:a3,(C*c5 k y')*a6 t :=
      bL (h7 y') (m4.const_mul _) fun t=>by
       have h1:=hY (e9 t y');rw[o3] at h1;linarith
    _=C*c5 k y':=by rw[f7,u4,m2]
  have hρm_mass:∫ y':Fin k->a3,ρm y'=1:=by
   have hL:(fun p:a3 × (Fin k->a3)=>ρ (e9 p.1 p.2))=ρ ∘ e.symm:=by
    ext ⟨t,y'⟩;dsimp only[P6,e];rw[k1]
   have qN:d8 (fun p:a3 × (Fin k->a3)=>ρ (e9 p.1 p.2)):=by
    rw[hL]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hρ_int
   calc
    ∫ y':Fin k->a3,ρm y'=∫ p:a3 × (Fin k->a3),ρ (e9 p.1 p.2) :=
      (hH _ qN).symm
    _=∫ p:a3 × (Fin k->a3),ρ (e.symm p):=by rw[hL];rfl
    _=∫ y:Fin (k+1)->a3,ρ y:=hmp.symm.integral_comp e.symm.measurableEmbedding ρ
    _=1:=o9
  have hρc:∀ y':Fin k->a3,o8 (fun t=>ρ (e9 t y') / ρm y'):=fun y' =>
   ⟨(h3.comp (p0 i8 continuous_const)).div_const _,
   fun t=>div_pos (h9 _) (hρm_pos y'),
   (h7 y').div_const _,
   by rw[lI,div_self (hρm_pos y').ne']⟩
  obtain ⟨Sm,h0,k3,uL⟩:=ih ρm hρm_cont hρm_pos ⟨C,hC,hρm_dom⟩ hρm_mass
  let Sc:(Fin k->a3) × a3->a3:=fun p=>y6 a6 (fun t=>ρ (e9 t p.1) / ρm p.1) p.2
  have h8:d7 Sc :=
   bU h3 h9 hC hY (fun _=>rfl) hρm_cont hρm_pos hρc
  let S:(Fin (k+1)->a3)->(Fin (k+1)->a3):=fun x =>
   e9 (Sc (Sm (fun j=>x j.succ),x 0)) (Sm (fun j=>x j.succ))
  have hR:Measurable S:=by
   have t2:Measurable (fun x:Fin (k+1)->a3=>(fun j:Fin k=>x j.succ)) :=
    measurable_pi_lambda _ fun j=>x9 j.succ
   exact D0
    (h8.measurable.comp ((h0.comp t2).prodMk (x9 0)))
    (h0.comp t2)
  have l0:∀ f:(Fin (k+1)->a3)->ℝ≥0∞,Measurable f →
    ∫⁻ x:Fin (k+1)->a3,f (S x)*a9 (c5 (k+1) x) =
     ∫⁻ y:Fin (k+1)->a3,f y*a9 (ρ y):=by
   intro f hf
   have hl1:∫⁻ x:Fin (k+1)->a3,f (S x)*a9 (c5 (k+1) x) =
     ∫⁻ x':Fin k->a3,(∫⁻ s:a3,f (e9 (Sc (Sm x',s)) (Sm x'))*a9 (a6 s)) *
      a9 (c5 k x'):=by
    rw[<-hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hL:(fun p:a3 × (Fin k->a3)=>f (S (e.symm p))*a9 (c5 (k+1) (e.symm p))) =
      fun p=>(f (e9 (Sc (Sm p.2,p.1)) (Sm p.2))*a9 (a6 p.1)) *
       a9 (c5 k p.2):=by
     ext ⟨s,x'⟩
     have he:e.symm (s,x')=e9 s x':=k1 s x'
     rw[he,o3,l1 (e6 s).le]
     have hSe:S (e9 s x')=e9 (Sc (Sm x',s)) (Sm x'):=by
      ext i;refine Fin.cases ?_ ?_ i <;> simp[S]
     rw[hSe];ring
    rw[hL,oQ]
    ·refine bW fun x'=>?_
     dsimp only
     rw[lintegral_mul_const _ ?_]
     have hS:Measurable (fun s:a3=>e9 (α:=fun _=>a3) (Sc (Sm x',s)) (Sm x')) :=
      D0 (h8.measurable.comp (w4.prodMk bK)) w4
     exact (hf.comp hS).mul (g5.measurable.ennreal_ofReal)
    ·have hS:Measurable (fun p:a3 × (Fin k->a3)=>e9 (α:=fun _=>a3) (Sc (Sm p.2,p.1)) (Sm p.2)) :=
      D0
       (h8.measurable.comp ((h0.comp O8).prodMk Z9))
       (h0.comp O8)
     exact (((hf.comp hS).mul ((g5.comp F4).measurable.ennreal_ofReal)).mul
      (((n8 k).comp w5).measurable.ennreal_ofReal)).aemeasurable
   have t3:∀ y':Fin k->a3,
     ∫⁻ s:a3,f (e9 (Sc (y',s)) y')*a9 (a6 s) =
      ∫⁻ t:a3,f (e9 t y')*a9 (ρ (e9 t y') / ρm y'):=fun y' =>
    (V1 m0 (hρc y') (fun t=>f (e9 t y'))).symm
   rw[hl1]
   simp_rw[t3]
   have sI:Measurable (fun y':Fin k->a3 =>
     ∫⁻ t:a3,f (e9 t y')*a9 (ρ (e9 t y') / ρm y')):=by
    have hM:Measurable (fun p:(Fin k->a3) × a3 =>
      f (e9 p.2 p.1)*a9 (ρ (e9 p.2 p.1) / ρm p.1)):=by
     have hc:Measurable (fun p:(Fin k->a3) × a3=>e9 (α:=fun _=>a3) p.2 p.1) :=
      D0 O8 Z9
     exact (hf.comp hc).mul (((h3.measurable.comp hc).div (hρm_cont.measurable.comp Z9)).ennreal_ofReal)
    exact hM.lintegral_prod_right'
   rw[k3 _ sI]
   have hl2:∫⁻ y':Fin k->a3,(∫⁻ t:a3,f (e9 t y')*a9 (ρ (e9 t y') / ρm y')) *
      a9 (ρm y') =
     ∫⁻ y:Fin (k+1)->a3,f y*a9 (ρ y):=by
    have rC:∀ y':Fin k->a3,
      (∫⁻ t:a3,f (e9 t y')*a9 (ρ (e9 t y') / ρm y'))*a9 (ρm y') =
       ∫⁻ t:a3,f (e9 t y')*a9 (ρ (e9 t y')):=fun y'=>by
     rw[<-lintegral_mul_const _ (by
      have hc:Measurable (fun t:a3=>e9 (α:=fun _=>a3) t y'):=D0 bK w4
      exact (hf.comp hc).mul (((h3.measurable.comp hc).div w4).ennreal_ofReal))]
     refine bW fun t=>?_
     rw[mul_assoc,<-l1 (E5 (h9 _).le (hρm_pos y').le),
      div_mul_cancel₀ _ (hρm_pos y').ne']
    simp_rw[rC]
    rw[<-hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hL:(fun p:a3 × (Fin k->a3)=>f (e.symm p)*a9 (ρ (e.symm p))) =
      fun p=>f (e9 p.1 p.2)*a9 (ρ (e9 p.1 p.2)):=by
     ext ⟨t,y'⟩;dsimp only[e];rw[k1]
    rw[hL]
    symm
    refine oQ _ ?_
    have hc:Measurable (fun p:a3 × (Fin k->a3)=>e9 (α:=fun _=>a3) p.1 p.2) :=
     D0 Z9 O8
    exact ((hf.comp hc).mul ((h3.measurable.comp hc).ennreal_ofReal)).aemeasurable
   exact hl2
  refine ⟨S,hR,l0,?_⟩
  have hA:d8 (fun p:a3 × (Fin k->a3) =>
    ((Sc (Sm p.2,p.1)-p.1)^2+∑ j:Fin k,(Sm p.2 j-p.2 j)^2) *
     (a6 p.1*c5 k p.2)):=by
   have sH:d8 (fun x:Fin (k+1)->a3=>(∑ j:Fin (k+1),(S x j)^2)*c5 (k+1) x):=by
    have hy2:d8 (fun y:Fin (k+1)->a3=>(∑ j:Fin (k+1),(y j)^2)*ρ y) :=
     ((G1 (k+1)).const_mul C).mono'
      ((t9 _ fun j _=>(eU j).pow 2).mul h3).aestronglyMeasurable
      (a8 fun y=>by
       rw[d3,j7 (c7 (k9 fun _ _=>d2 _) (h9 y).le)]
       have:=hY y
       have hnn:0<=∑ j:Fin (k+1),(y j)^2:=k9 fun _ _=>d2 _
       nlinarith)
    have p1:Measurable (fun x:Fin (k+1)->a3=>(∑ j:Fin (k+1),(S x j)^2)*c5 (k+1) x) :=
     (cJ _ fun j _=>((x9 j).comp hR).pow_const 2).mul
      (n8 (k+1)).measurable
    refine ⟨p1.aestronglyMeasurable,?_⟩
    rw[M4 (a8 fun x =>
     c7 (k9 fun _ _=>d2 _) (i9 (k+1) x).le)]
    have h1:∀ x,a9 ((∑ j:Fin (k+1),(S x j)^2)*c5 (k+1) x) =
      a9 (∑ j:Fin (k+1),(S x j)^2)*a9 (c5 (k+1) x) :=
     fun x=>l1 (k9 fun _ _=>d2 _)
    simp_rw[h1]
    rw[l0 (fun y=>a9 (∑ j:Fin (k+1),(y j)^2))
     ((cJ _ fun j _=>(x9 j).pow_const 2).ennreal_ofReal)]
    have h2:∀ y,a9 (∑ j:Fin (k+1),(y j)^2)*a9 (ρ y) =
      a9 ((∑ j:Fin (k+1),(y j)^2)*ρ y) :=
     fun y=>(l1 (k9 fun _ _=>d2 _)).symm
    simp_rw[h2]
    rw[<-j4 hy2
     (a8 fun y=>c7 (k9 fun _ _=>d2 _) (h9 y).le)]
    exact H4
   have oJ:d8 (fun x:Fin (k+1)->a3 =>
     (∑ j:Fin (k+1),(S x j-x j)^2)*c5 (k+1) x):=by
    refine ((sH.add (G1 (k+1))).const_mul 2).mono'
     ((cJ _ fun j _=>(((x9 j).comp hR).sub (x9 j)).pow_const 2).mul
      (n8 (k+1)).measurable).aestronglyMeasurable
     (a8 fun x=>?_)
    rw[d3,j7 (c7 (k9 fun _ _=>d2 _) (i9 _ x).le)]
    have hle:∑ j:Fin (k+1),(S x j-x j)^2<=2*(∑ j:Fin (k+1),(S x j)^2+∑ j:Fin (k+1),(x j)^2):=by
     rw[<-g4,f3]
     exact j5 fun j _=>by nlinarith [d2 (S x j+x j)]
    have hg:=(i9 (k+1) x).le
    show (∑ j:Fin (k+1),(S x j-x j)^2)*c5 (k+1) x ≤
     2*((∑ j:Fin (k+1),(S x j)^2)*c5 (k+1) x +
       (∑ j:Fin (k+1),(x j)^2)*c5 (k+1) x)
    nlinarith
   have hL:=(hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr oJ
   refine hL.congr (a8 fun ⟨s,x'⟩=>?_)
   dsimp only[P6,e]
   rw[k1,hD,o3]
   simp[S]
  have uK:∫ x:Fin (k+1)->a3,(∑ j:Fin (k+1),(S x j-x j)^2)*c5 (k+1) x =
    (∫ x':Fin k->a3,(∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x') +
    ∫ x':Fin k->a3,(∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x':=by
   rw[<-hmp.symm.integral_comp e.symm.measurableEmbedding]
   have vJ:(fun p:a3 × (Fin k->a3) =>
     (∑ j:Fin (k+1),(S (e.symm p) j-e.symm p j)^2)*c5 (k+1) (e.symm p)) =
     fun p=>((Sc (Sm p.2,p.1)-p.1)^2+∑ j:Fin k,(Sm p.2 j-p.2 j)^2) *
      (a6 p.1*c5 k p.2):=by
    ext ⟨s,x'⟩
    dsimp only[e]
    rw[k1,hD,o3];simp[S]
   rw[vJ,hH _ hA]
   have kZ:d8 (fun x':Fin k->a3=>(∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x'):=by
    have hN:d8 (fun p:a3 × (Fin k->a3) =>
      (∑ j:Fin k,(Sm p.2 j-p.2 j)^2)*(a6 p.1*c5 k p.2)) :=
     hA.mono' (by
      have hm:Measurable (fun p:a3 × (Fin k->a3) =>
        (∑ j:Fin k,(Sm p.2 j-p.2 j)^2)*(a6 p.1*c5 k p.2)) :=
       (cJ _ fun j _=>(((x9 j).comp (h0.comp O8)).sub
        ((x9 j).comp O8)).pow_const 2).mul
        ((g5.comp F4).measurable.mul ((n8 k).comp w5).measurable)
      exact hm.aestronglyMeasurable)
      (a8 fun ⟨s,x'⟩=>by
       dsimp only
       have mT:0<=∑ j:Fin k,(Sm x' j-x' j)^2:=k9 fun _ _=>d2 _
       have hp:0<=a6 s*c5 k x':=c7 (e6 s).le (i9 k x').le
       rw[d3,j7 (c7 mT hp)]
       nlinarith [d2 (Sc (Sm x',s)-s)])
    have h:=hN.integral_prod_right
    refine h.congr (a8 fun x'=>?_)
    dsimp only
    have s0:(fun s:a3=>(∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')) =
      fun s=>((∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x')*a6 s:=by ext s;ring
    rw[s0,f7,u4,m2]
   have hB:d8 (fun x':Fin k->a3=>(∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x'):=by
    have hN:d8 (fun p:a3 × (Fin k->a3) =>
      (Sc (Sm p.2,p.1)-p.1)^2*(a6 p.1*c5 k p.2)) :=
     hA.mono' (by
      have hm:Measurable (fun p:a3 × (Fin k->a3) =>
        (Sc (Sm p.2,p.1)-p.1)^2*(a6 p.1*c5 k p.2)) :=
       (((h8.measurable.comp ((h0.comp O8).prodMk Z9)).sub Z9).pow_const 2).mul
        ((g5.comp F4).measurable.mul ((n8 k).comp w5).measurable)
      exact hm.aestronglyMeasurable)
      (a8 fun ⟨s,x'⟩=>by
       dsimp only
       have mT:0<=∑ j:Fin k,(Sm x' j-x' j)^2:=k9 fun _ _=>d2 _
       have hp:0<=a6 s*c5 k x':=c7 (e6 s).le (i9 k x').le
       rw[d3,j7 (c7 (d2 _) hp)]
       nlinarith)
    have h:=hN.integral_prod_right
    refine h.congr (a8 fun x'=>?_)
    dsimp only
    have s0:(fun s:a3=>(Sc (Sm x',s)-s)^2*(a6 s*c5 k x')) =
      fun s=>((Sc (Sm x',s)-s)^2*a6 s)*c5 k x':=by ext s;ring
    rw[s0,cB]
   have hT:∀ᵐ x' ∂(volume:Measure (Fin k->a3)),
     ∫ s:a3,((Sc (Sm x',s)-s)^2+∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x') =
      (∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x' +
       (∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x':=by
    filter_upwards [hA.prod_left_ae] with x' hx'
    have h2:d8 (fun s:a3=>(∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')):=by
     have:(fun s:a3=>(∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')) =
       fun s=>((∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x')*a6 s:=by ext s;ring
     rw[this];exact m4.const_mul _
    have h1:d8 (fun s:a3=>(Sc (Sm x',s)-s)^2*(a6 s*c5 k x')):=by
     have:(fun s:a3=>(Sc (Sm x',s)-s)^2*(a6 s*c5 k x')) =
       fun s=>(((Sc (Sm x',s)-s)^2+∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')) -
        ((∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')):=by ext s;ring
     rw[this];exact hx'.sub h2
    have vL:(fun s:a3=>((Sc (Sm x',s)-s)^2+∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')) =
      fun s=>(Sc (Sm x',s)-s)^2*(a6 s*c5 k x') +
       (∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x'):=by ext s;ring
    rw[vL,integral_add h1 h2]
    have uJ:∫ s:a3,(Sc (Sm x',s)-s)^2*(a6 s*c5 k x') =
      (∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x':=by
     rw[<-cB];congr 1;ext s;ring
    have vK:∫ s:a3,(∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x') =
      (∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x':=by
     have:(fun s:a3=>(∑ j:Fin k,(Sm x' j-x' j)^2)*(a6 s*c5 k x')) =
       fun s=>((∑ j:Fin k,(Sm x' j-x' j)^2)*c5 k x')*a6 s:=by ext s;ring
     rw[this,f7,u4,m2]
    rw[uJ,vK,qO]
   rw[integral_congr_ae hT,integral_add kZ hB]
  let KLc:(Fin k->a3)->a3:=fun y' =>
   ∫ t:a3,b7 ((ρ (e9 t y') / ρm y')/a6 t)*(ρ (e9 t y') / ρm y')
  have h4:∀ y',0<=KLc y':=fun y'=>by
   have h1d:=iD (hρc y') (div_pos (g1 hC (i9 k y')) (hρm_pos y')) (fun t=>by
    have hd:=hY (e9 t y');rw[o3] at hd
    rw[hO,O2 (hρm_pos y')];linarith)
   have hnn:0<=∫ s:a3,(y6 a6 (fun t=>ρ (e9 t y') / ρm y') s-s)^2*a6 s :=
    integral_nonneg fun s=>c7 (d2 _) (e6 s).le
   dsimp only[KLc];linarith
  have s1:∀ x':Fin k->a3,
    ∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s<=2*KLc (Sm x'):=fun x' =>
   iD (hρc (Sm x')) (div_pos (g1 hC (i9 k (Sm x'))) (hρm_pos (Sm x'))) (fun t=>by
    have hd:=hY (e9 t (Sm x'));rw[o3] at hd
    rw[hO,O2 (hρm_pos (Sm x'))];linarith)
  have hX:=L8 h3 h9 hC hY
  have s2:=L8 hρm_cont hρm_pos hC hρm_dom
  have hU:d8 (fun p:a3 × (Fin k->a3) =>
    b7 (ρ (e9 p.1 p.2)/c5 (k+1) (e9 p.1 p.2))*ρ (e9 p.1 p.2)):=by
   have h1:=(hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hX
   refine h1.congr (a8 fun ⟨t,y'⟩=>?_)
   dsimp only[P6,e];rw[k1]
  have h6:d8 (fun p:a3 × (Fin k->a3) =>
    b7 (ρm p.2/c5 k p.2)*ρ (e9 p.1 p.2)):=by
   have h1:d8 (fun p:a3 × (Fin k->a3)=>|b7 (ρm p.2/c5 k p.2)| * ρ (e9 p.1 p.2)):=by
    have h2:d8 (fun y':Fin k->a3=>|b7 (ρm y'/c5 k y')| * ρm y'):=by
     refine s2.norm.mono' (by
      have hc:d7 (fun y'=>|b7 (ρm y'/c5 k y')| * ρm y') :=
       (((hρm_cont.div (n8 k) (fun y'=>(i9 k y').ne')).log
        (fun y'=>(div_pos (hρm_pos y') (i9 k y')).ne')).abs).mul hρm_cont
      exact hc.aestronglyMeasurable) (a8 fun y'=>by
      rw[d3,d3,y9,y9,abs_abs])
    have hcm:d7 (fun p:a3 × (Fin k->a3)=>|b7 (ρm p.2/c5 k p.2)| * ρ (e9 p.1 p.2)) :=
     ((((hρm_cont.comp w5).div ((n8 k).comp w5)
      (fun p=>(i9 k p.2).ne')).log
      (fun p=>(div_pos (hρm_pos p.2) (i9 k p.2)).ne')).abs).mul
      (h3.comp (p0 F4 w5))
    refine ⟨hcm.aestronglyMeasurable,?_⟩
    rw[M4 (a8 fun p=>c7 (f4 _) (h9 _).le),
     y5,oQ _ (hcm.measurable.ennreal_ofReal.aemeasurable)]
    have rC:∀ y':Fin k->a3,
      ∫⁻ t:a3,a9 (|b7 (ρm y'/c5 k y')| * ρ (e9 t y')) =
       a9 (|b7 (ρm y'/c5 k y')| * ρm y'):=fun y'=>by
     have heq:∀ t,a9 (|b7 (ρm y'/c5 k y')| * ρ (e9 t y')) =
       a9 |b7 (ρm y'/c5 k y')| * a9 (ρ (e9 t y')) :=
      fun t=>l1 (f4 _)
     simp_rw[heq]
     rw[lintegral_const_mul _ (show Measurable (fun t:a3=>a9 (ρ (e9 t y'))) from
      (h3.comp (p0 i8 continuous_const)).measurable.ennreal_ofReal),
      <-j4 (h7 y') (a8 fun t=>(h9 _).le),
      <-l1 (f4 _)]
    simp_rw[rC]
    rw[<-j4 h2 (a8 fun y'=>c7 (f4 _) (hρm_pos y').le)]
    exact H4
   exact h1.mono' ((((hρm_cont.comp w5).div ((n8 k).comp w5)
     (fun p=>(i9 k p.2).ne')).log
     (fun p=>(div_pos (hρm_pos p.2) (i9 k p.2)).ne')).mul
     (h3.comp (p0 F4 w5))).aestronglyMeasurable
    (a8 fun p=>by
     rw[d3,y9,g8 (h9 _)])
  have h5:d8 (fun p:a3 × (Fin k->a3) =>
    b7 ((ρ (e9 p.1 p.2) / ρm p.2)/a6 p.1)*ρ (e9 p.1 p.2)):=by
   have u1:(fun p:a3 × (Fin k->a3) =>
     b7 ((ρ (e9 p.1 p.2) / ρm p.2)/a6 p.1)*ρ (e9 p.1 p.2)) =
     fun p=>b7 (ρ (e9 p.1 p.2)/c5 (k+1) (e9 p.1 p.2))*ρ (e9 p.1 p.2) -
      b7 (ρm p.2/c5 k p.2)*ρ (e9 p.1 p.2):=by
    ext ⟨t,y'⟩
    have h1:(ρ (e9 t y') / ρm y')/a6 t =
      (ρ (e9 t y')/c5 (k+1) (e9 t y'))/(ρm y'/c5 k y'):=by
     rw[o3];field_simp[(hρm_pos y').ne',(e6 t).ne',(i9 k y').ne']
    rw[h1,bZ (div_pos (h9 _) (i9 _ _)).ne' (div_pos (hρm_pos y') (i9 k y')).ne']
    ring
   rw[u1];exact hU.sub h6
  have hJ:d8 (fun y':Fin k->a3=>KLc y'*ρm y'):=by
   have h:=h5.integral_prod_right
   refine h.congr (a8 fun y'=>?_)
   dsimp only[KLc]
   rw[<-cB]
   refine integral_congr_ae (a8 fun t=>?_)
   field_simp[(hρm_pos y').ne']
  have pG:∫ y:Fin (k+1)->a3,b7 (ρ y/c5 (k+1) y)*ρ y =
    (∫ y':Fin k->a3,b7 (ρm y'/c5 k y')*ρm y') +
     ∫ y':Fin k->a3,KLc y'*ρm y':=by
   rw[<-hmp.symm.integral_comp e.symm.measurableEmbedding,<-y5]
   have uC:(fun p:a3 × (Fin k->a3) =>
     b7 (ρ (e.symm p)/c5 (k+1) (e.symm p))*ρ (e.symm p)) =
     fun p=>b7 (ρm p.2/c5 k p.2)*ρ (e9 p.1 p.2) +
      b7 ((ρ (e9 p.1 p.2) / ρm p.2)/a6 p.1)*ρ (e9 p.1 p.2):=by
    ext ⟨t,y'⟩
    dsimp only[e];rw[k1]
    have h1:(ρ (e9 t y') / ρm y')/a6 t =
      (ρ (e9 t y')/c5 (k+1) (e9 t y'))/(ρm y'/c5 k y'):=by
     rw[o3];field_simp[(hρm_pos y').ne',(e6 t).ne',(i9 k y').ne']
    rw[h1,bZ (div_pos (h9 _) (i9 _ _)).ne' (div_pos (hρm_pos y') (i9 k y')).ne']
    ring
   have t1:∫ p:a3 × (Fin k->a3),b7 (ρ (e.symm p)/c5 (k+1) (e.symm p))*ρ (e.symm p) =
     ∫ p:a3 × (Fin k->a3),(b7 (ρm p.2/c5 k p.2)*ρ (e9 p.1 p.2) +
      b7 ((ρ (e9 p.1 p.2) / ρm p.2)/a6 p.1)*ρ (e9 p.1 p.2)) :=
    C7 (fun g=>∫ p:a3 × (Fin k->a3),g p) uC
   rw[t1,integral_add h6 h5,y5,
    hH _ h6,hH _ h5]
   congr 1
   ·refine integral_congr_ae (a8 fun y'=>?_)
    dsimp only;rw[f7]
   ·refine integral_congr_ae (a8 fun y'=>?_)
    dsimp only[KLc];rw[<-cB]
    refine integral_congr_ae (a8 fun t=>?_)
    field_simp[(hρm_pos y').ne']
  have hQ:Measurable KLc:=by
   have hM:Measurable (fun p:(Fin k->a3) × a3 =>
     b7 ((ρ (e9 p.2 p.1) / ρm p.1)/a6 p.2)*(ρ (e9 p.2 p.1) / ρm p.1)):=by
    have hc:d7 (fun p:(Fin k->a3) × a3 =>
      b7 ((ρ (e9 p.2 p.1) / ρm p.1)/a6 p.2)*(ρ (e9 p.2 p.1) / ρm p.1)) :=
     ((((h3.comp (p0 w5 F4)).div (hρm_cont.comp F4) (fun p=>(hρm_pos p.1).ne')).div
      (g5.comp w5) (fun p=>(e6 p.2).ne')).log
      (fun p=>(div_pos (div_pos (h9 _) (hρm_pos p.1)) (e6 p.2)).ne')).mul
      ((h3.comp (p0 w5 F4)).div (hρm_cont.comp F4) (fun p=>(hρm_pos p.1).ne'))
    exact hc.measurable
   exact hM.stronglyMeasurable.integral_prod_right'.measurable
  have hP:∫⁻ x':Fin k->a3,a9 (KLc (Sm x')*c5 k x') =
    ∫⁻ y':Fin k->a3,a9 (KLc y'*ρm y'):=by
   have h1:∀ x',a9 (KLc (Sm x')*c5 k x') =
     a9 (KLc (Sm x'))*a9 (c5 k x'):=fun x'=>l1 (h4 _)
   have h2:∀ y',a9 (KLc y'*ρm y') =
     a9 (KLc y')*a9 (ρm y'):=fun y'=>l1 (h4 _)
   simp_rw[h1,h2]
   exact k3 (fun y'=>a9 (KLc y')) hQ.ennreal_ofReal
  have hF:d8 (fun x':Fin k->a3=>KLc (Sm x')*c5 k x'):=by
   refine ⟨((hQ.comp h0).mul (n8 k).measurable).aestronglyMeasurable,?_⟩
   rw[M4 (a8 fun x'=>c7 (h4 _) (i9 k x').le),
    hP,<-j4 hJ (a8 fun y'=>c7 (h4 _) (hρm_pos y').le)]
   exact H4
  have p2:∫ x':Fin k->a3,KLc (Sm x')*c5 k x'=∫ y':Fin k->a3,KLc y'*ρm y':=by
   have kA:a9 (∫ x':Fin k->a3,KLc (Sm x')*c5 k x') =
     a9 (∫ y':Fin k->a3,KLc y'*ρm y'):=by
    rw[j4 hF (a8 fun x'=>c7 (h4 _) (i9 k x').le),
     j4 hJ (a8 fun y'=>c7 (h4 _) (hρm_pos y').le),hP]
   exact (S6 (integral_nonneg fun _=>c7 (h4 _) (i9 k _).le)
    (integral_nonneg fun _=>c7 (h4 _) (hρm_pos _).le)).mp kA
  have hK:d8 (fun x':Fin k->a3=>(2*KLc (Sm x'))*c5 k x'):=by
   have heq:(fun x':Fin k->a3=>(2*KLc (Sm x'))*c5 k x') =
     fun x'=>2*(KLc (Sm x')*c5 k x'):=by ext x';ring
   rw[heq];exact hF.const_mul 2
  have hB:d8 (fun x':Fin k->a3=>(∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x'):=by
   refine hK.mono' ?_ (a8 fun x'=>?_)
   ·have hM:Measurable (fun p:(Fin k->a3) × a3=>(Sc (Sm p.1,p.2)-p.2)^2*a6 p.2) :=
     (((h8.measurable.comp ((h0.comp Z9).prodMk O8)).sub O8).pow_const 2).mul
      (g5.comp w5).measurable
    exact (hM.stronglyMeasurable.integral_prod_right'.measurable.mul (n8 k).measurable).aestronglyMeasurable
   ·rw[d3,j7 (c7 (integral_nonneg fun s=>c7 (d2 _) (e6 s).le) (i9 k x').le)]
    exact i4 (s1 x') (i9 k x').le
  have u2:∫ x':Fin k->a3,(∫ s:a3,(Sc (Sm x',s)-s)^2*a6 s)*c5 k x' ≤
    2*∫ y':Fin k->a3,KLc y'*ρm y':=by
   calc
    _<=∫ x':Fin k->a3,(2*KLc (Sm x'))*c5 k x' :=
      bL hB hK fun x'=>i4 (s1 x') (i9 k x').le
    _=2*∫ x':Fin k->a3,KLc (Sm x')*c5 k x':=by
      rw[<-f7];congr 1;ext x';ring
    _=2*∫ y':Fin k->a3,KLc y'*ρm y':=by rw[p2]
  rw[uK,pG]
  linarith
def P0 {k:a4} (M:Matrix (Fin k) (Fin k) a3):E k →L[a3] E k :=
 LinearMap.toContinuousLinearMap
  {toFun:=fun x=>e4 2 (M *ᵥ (x:Fin k->a3))
   map_add':=fun x y=>by ext j;simp[nI]
   map_smul':=fun c x=>by ext j;simp[lZ] }
lemma eF {k:a4} (M:Matrix (Fin k) (Fin k) a3) :
  (P0 M).det=M.det:=by
 let b:=(eN (Fin k) a3).toBasis
 change fN (P0 M).toLinearMap=M.det
 rw[<-qQ b]
 congr 1;ext j l
 simp[pU,b,P0,e7]
lemma V6 {m k:a4} (a:Fin m->a3) (u:Fin m->E k)
  (T T':Fin m->a3->a3) (x:E k)
  (hT':∀ i,c9 (T i) (T' i ⟪u i,x⟫) ⟪u i,x⟫) :
  K8 (fun z:E k=>∑ i:Fin m,(a i*T i ⟪u i,z⟫) • u i)
   (P0 (m8 a u (fun i=>T' i ⟪u i,x⟫))) x:=by
 have h3:∀ i:Fin m,
   K8 (fun z:E k=>(a i*T i ⟪u i,z⟫) • u i)
    ((a i*T' i ⟪u i,x⟫) • ((gJ a3 (u i)).smulRight (u i))) x:=by
  intro i
  have h6:K8 (fun z:E k=>⟪u i,z⟫) (gJ a3 (u i)) x:=(gJ a3 (u i)).hasFDerivAt
  have h4:K8 (fun z:E k=>T i ⟪u i,z⟫) (T' i ⟪u i,x⟫ • gJ a3 (u i)) x :=
   (hT' i).comp_hasFDerivAt x h6
  have h7:K8 (fun z:E k=>a i*T i ⟪u i,z⟫) ((a i*T' i ⟪u i,x⟫) • gJ a3 (u i)) x :=
   dS (h4.const_mul (a i)) (by ext z;simp[mul_assoc])
  have hsm:K8 (fun z:E k=>(a i*T i ⟪u i,z⟫) • u i)
    (((a i*T' i ⟪u i,x⟫) • gJ a3 (u i)).smulRight (u i)) x :=
   h7.smul_const (u i)
  exact dS hsm (by ext z j;simp[mul_assoc])
 have h2:=K8.sum (u:=b4) fun i _=>h3 i
 have h5:(∑ i:Fin m,fun z:E k=>(a i*T i ⟪u i,z⟫) • u i) =
   fun z:E k=>∑ i:Fin m,(a i*T i ⟪u i,z⟫) • u i:=by
  ext z j;simp[B8]
 have h0:(∑ i:Fin m,(a i*T' i ⟪u i,x⟫) • ((gJ a3 (u i)).smulRight (u i))) =
   P0 (m8 a u (fun i=>T' i ⟪u i,x⟫)):=by
  ext z j
  have h1:(∑ i:Fin m,(a i*T' i ⟪u i,x⟫) • ((gJ a3 (u i)).smulRight (u i))) z =
    ∑ i:Fin m,((a i*T' i ⟪u i,x⟫) • ((gJ a3 (u i)).smulRight (u i))) z :=
   map_sum (ContinuousLinearMap.apply a3 (E k) z) _ _
  change ((∑ i:Fin m,(a i*T' i ⟪u i,x⟫) • ((gJ a3 (u i)).smulRight (u i))) z) j =
   (m8 a u (fun i=>T' i ⟪u i,x⟫) *ᵥ (z:Fin k->a3)) j
  rw[h1,bO]
  simp only[K9,H8,m8,z9,s7,l3,
   k0,p6,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
   innerSL_apply_apply,w0,q4,o1,F9]
  simp_rw[q1,f3]
  rw[u8]
  refine b6 rfl fun l _=>b6 rfl fun i _=>by ring
 rw[h5,h0] at h2
 exact h2
lemma gD {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (r:Fin m->a3) (hr:∀ i,0< r i) :
  let K:Set (E k):={x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}
  let F:E k->E k:=fun x=>∑ i:Fin m,(a i*c4 (r i) ⟪u i,x⟫) • u i
  let DF:E k->Matrix (Fin k) (Fin k) a3:=fun x=>m8 a u (fun i=>j6 (r i) ⟪u i,x⟫)
  sQ K ∧
  volume K=volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i} ∧
  0<(volume K).toReal∧volume K<⊤ ∧
  Set.InjOn F K∧F '' K=A9 ∧
  (∀ x∈K,K8 F (P0 (DF x)) x) ∧
  ∃ h1:E k->E k,
   d7 h1∧(∀ y,h1 y∈K)∧(∀ y,F (h1 y)=y)∧(∀ x∈K,h1 (F x)=x):=by
 intro K F DF
 let Kcl:Set (E k):={x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i}
 have hL:sQ K:=by
  have:K=⋂ i:Fin m,{x:E k | |⟪u i,x⟫| < r i}:=by ext x;simp[K]
  rw[this];exact isOpen_iInter_of_finite fun i=>cQ (C6.comp (continuous_const.inner i8)) continuous_const
 have hP:bM Kcl:=by
  have:Kcl=⋂ i:Fin m,{x:E k | |⟪u i,x⟫| ≤ r i}:=by ext x;simp[Kcl]
  rw[this];exact Q6 fun i=>O3 (C6.comp (continuous_const.inner i8)) continuous_const
 have h8:Bornology.IsBounded Kcl:=by
  rw[B3 0]
  let R:a3:=a5 (∑ i:Fin m,a i*(r i)^2)
  refine ⟨R,fun x hx=>?_⟩
  rw[A1,I2]
  have hsq:‖x‖^2<=R^2:=by
   rw[<-hF.sum_sq_inner x,i7 (k9 fun i _=>c7 (hF.1 i).le (d2 _))]
   refine j5 fun i _=>b5 ?_ (hF.1 i).le
   rw[<-v1 ⟪u i,x⟫]
   exact eS (by linarith [f4 ⟪u i,x⟫,hr i]) (hx i)
  nlinarith [n6 x,g9 (∑ i:Fin m,a i*(r i)^2)]
 have h3:IsCompact Kcl:=W4 hP h8
 have t2:volume K=volume Kcl:=by
  have vM:K⊆Kcl:=fun x hx i=>(hx i).le
  have vO:Kcl \ K⊆⋃ i:Fin m,({x:E k | ⟪u i,x⟫=r i}∪{x:E k | ⟪u i,x⟫=-(r i)}):=by
   intro x ⟨hcl,pG⟩
   simp only[K,l5,tT,F3] at pG
   obtain ⟨i,hi⟩:=pG
   have heq:|⟪u i,x⟫|=r i:=C5 (hcl i) hi
   exact cH.mpr ⟨i,(abs_eq (hr i).le).mp heq⟩
  have vP:volume (Kcl \ K)=0:=by
   refine measure_mono_null vO (oP fun i=>?_)
   have hui:u i≠0:=fun h=>by have:=hF.2.1 i;rw[h,kD] at this;linarith
   exact pP (y8 (u i) hui (r i))
    (y8 (u i) hui (-(r i)))
  exact C5 (v5 vM) (by
   calc
    volume Kcl=volume (K∪(Kcl \ K)):=by rw[Set.union_diff_cancel vM]
    _<=volume K+volume (Kcl \ K):=measure_union_le _ _
    _=volume K:=by rw[vP,N3])
 have u1:0<volume K:=by
  have h0:(0:E k)∈K:=fun i=>by simp[hr i]
  obtain ⟨ε,hε,sH⟩:=Metric.isOpen_iff.mp hL 0 h0
  exact e8 (Metric.measure_ball_pos volume 0 hε) (v5 sH)
 have h9:volume K<⊤:=by
  obtain ⟨R,hR⟩:=B3 (0:E k) |>.mp h8
  exact r4 (v5 (t:=J7 (0:E k) R) fun x hx=>hR (fun i=>(hx i).le)) I8
 have v0:0<(volume K).toReal:=uE u1.ne' h9.ne
 have hQ:∀ x∈K,K8 F (P0 (DF x)) x:=fun x hx =>
  V6 a u (fun i=>c4 (r i)) (fun i=>j6 (r i)) x
   (fun i=>P7 (hr i) (hx i))
 have rC:Set.InjOn F K:=by
  intro x hx y hy hxy
  have h0:⟪F x-F y,x-y⟫=0:=by rw[hxy,J0,tC]
  have o9:⟪F x-F y,x-y⟫ =
    ∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫ - c4 (r i) ⟪u i,y⟫)*(⟪u i,x⟫ - ⟪u i,y⟫):=by
   dsimp only[F]
   rw[<-n1,kB]
   refine b6 rfl fun i _=>?_
   rw[<-sub_smul,d9,M3];ring
  rw[o9] at h0
  have rN:∀ i:Fin m,
    0<=a i*(c4 (r i) ⟪u i,x⟫ - c4 (r i) ⟪u i,y⟫)*(⟪u i,x⟫ - ⟪u i,y⟫):=by
   intro i
   rcases le_total ⟪u i,x⟫ ⟪u i,y⟫ with hle | hle
   ·have uJ:=(x5 (hr i)).monotoneOn (Y3.mp (hx i)) (Y3.mp (hy i)) hle
    exact sM (T6 (hF.1 i).le (cA.mpr uJ)) (cA.mpr hle)
   ·have uJ:=(x5 (hr i)).monotoneOn (Y3.mp (hy i)) (Y3.mp (hx i)) hle
    exact c7 (c7 (hF.1 i).le (L9.mpr uJ)) (L9.mpr hle)
  have vN:∀ i:Fin m,⟪u i,x⟫=⟪u i,y⟫:=fun i=>by
   have hi0:=(A5 fun j _=>rN j).mp h0 i (c6 i)
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   ·have w1:=x5 (hr i) (Y3.mp (hx i)) (Y3.mp (hy i)) hlt
    have:0<a i*(c4 (r i) ⟪u i,x⟫ - c4 (r i) ⟪u i,y⟫)*(⟪u i,x⟫ - ⟪u i,y⟫) :=
     mul_pos_of_neg_of_neg (eK (hF.1 i) (sub_neg.mpr w1)) (sub_neg.mpr hlt)
    linarith
   ·have vS:=x5 (hr i) (Y3.mp (hy i)) (Y3.mp (hx i)) hgt
    have:0<a i*(c4 (r i) ⟪u i,x⟫ - c4 (r i) ⟪u i,y⟫)*(⟪u i,x⟫ - ⟪u i,y⟫) :=
     g1 (g1 (hF.1 i) (I7.mpr vS)) (I7.mpr hgt)
    linarith
  have uK:‖x-y‖^2=0:=by
   rw[<-hF.sum_sq_inner (x-y)]
   refine R9 fun i _=>?_
   rw[M3,vN i,J0,T5 C4,p7]
  exact fH.mp (aP.mp (O7.mp uK))
 let Ψ:E k->a3:=fun x=>∑ i:Fin m,a i*o0 (r i) ⟪u i,x⟫
 have hΨ_cont:d7 Ψ :=
  t9 _ fun i _=>continuous_const.mul ((gO (hr i)).comp (continuous_const.inner i8))
 have h7:F '' K=A9:=by
  ext y;simp only[Set.mem_image,z3,iff_true]
  let obj:E k->a3:=fun x=>Ψ x - ⟪y,x⟫
  have hA:d7 obj:=hΨ_cont.sub (continuous_const.inner i8)
  have u2:(0:E k)∈Kcl:=fun i=>by simp[(hr i).le]
  obtain ⟨x0,hU,hY⟩:=h3.exists_isMinOn ⟨0,u2⟩ hA.continuousOn
  have qN:x0∈K:=by
   by_contra hnotK
   simp only[K,l5,tT,F3] at hnotK
   obtain ⟨i0,hi0⟩:=hnotK
   have s0:|⟪u i0,x0⟫|=r i0:=C5 (hU i0) hi0
   let g:a3->a3:=fun t=>obj ((1-t) • x0)
   have t3:d7 g:=hA.comp ((continuous_const.sub i8).smul continuous_const)
   have hT:∀ t∈M7 (0:a3) 1,(1-t) • x0∈K:=fun t ⟨ht0,ht1⟩ i=>by
    rw[j8,y9,g8 (by linarith:0<1-t)]
    have hi:=hU i
    nlinarith [hr i]
   have s2:∀ t∈M7 (0:a3) 1,
     c9 g (-(∑ i:Fin m,a i*c4 (r i) ((1-t)*⟪u i,x0⟫)*⟪u i,x0⟫)+⟪y,x0⟫) t:=by
    intro t ht
    have hin:=hT t ht
    have hΨ_d:c9 (fun s=>Ψ ((1-s) • x0))
      (-(∑ i:Fin m,a i*c4 (r i) ((1-t)*⟪u i,x0⟫)*⟪u i,x0⟫)) t:=by
     have oJ:∀ i:Fin m,
       c9 (fun s=>a i*o0 (r i) ((1-s)*⟪u i,x0⟫))
        (-(a i*c4 (r i) ((1-t)*⟪u i,x0⟫)*⟪u i,x0⟫)) t:=by
      intro i
      have hK:c9 (fun s=>(1-s)*⟪u i,x0⟫) (-⟪u i,x0⟫) t :=
       b1 (b2 (((j9 t (1:a3)).sub (f6 t)).mul_const _) (by ring)) (by ext s;rfl)
      have hsi:|(1-t)*⟪u i,x0⟫| < r i:=by simpa[j8] using hin i
      have hc:=(P8 (hr i) hsi).comp t hK
      exact b1 (b2 (hc.const_mul (a i)) (by ring)) (by ext s;rfl)
     have o9:=c9.sum (u:=b4) fun i _=>oJ i
     exact b1 (b2 o9 (by simp[iK]))
      (by ext s;simp[Ψ,j8,B8])
    have uC:c9 (fun s=>⟪y,(1-s) • x0⟫) (-⟪y,x0⟫) t :=
     b1 (b2 (((j9 t (1:a3)).sub (f6 t)).mul_const ⟪y,x0⟫) (by ring))
      (by ext s;exact (j8 y x0 (1-s)).symm)
    exact b1 (b2 (hΨ_d.sub uC) (by ring)) (by ext s;rfl)
   have mT:Tendsto (fun t:a3=>a i0*c4 (r i0) ((1-t)*⟪u i0,x0⟫)*⟪u i0,x0⟫)
     (𝓝[>] 0) atTop:=by
    rcases eq_or_eq_neg_of_abs_eq s0 with hs0 | hs0
    ·rw[hs0]
     have hK:Tendsto (fun t:a3=>(1-t)*r i0) (𝓝[>] 0) (𝓝[<] (r i0)):=by
      refine o6 _ ?_ ?_
      ·have hc:d7 (fun t:a3=>(1-t)*r i0):=by fun_prop
       simpa using (hc.tendsto 0).mono_left V9
      ·filter_upwards [S9] with t ht
       exact lN.mpr (by nlinarith [bE.mp ht,hr i0])
     have ht1:=(L0 (hr i0)).comp hK
     have vK:0<a i0*r i0:=g1 (hF.1 i0) (hr i0)
     have heq:(fun t=>a i0*c4 (r i0) ((1-t)*r i0)*r i0) =
       fun t=>(a i0*r i0)*c4 (r i0) ((1-t)*r i0):=by ext t;ring
     rw[heq]
     exact jZ.const_mul_atTop vK ht1
    ·rw[hs0]
     have hK:Tendsto (fun t:a3=>(1-t)*(-r i0)) (𝓝[>] 0) (𝓝[>] (-r i0)):=by
      refine o6 _ ?_ ?_
      ·have hc:d7 (fun t:a3=>(1-t)*(-r i0)):=by fun_prop
       simpa using (hc.tendsto 0).mono_left V9
      ·filter_upwards [S9] with t ht
       exact bE.mpr (by nlinarith [bE.mp ht,hr i0])
     have ht1:=(N6 (hr i0)).comp hK
     have vJ:a i0*(-r i0)<0:=eK (hF.1 i0) (neg_lt_zero.mpr (hr i0))
     have heq:(fun t=>a i0*c4 (r i0) ((1-t)*(-r i0))*(-r i0)) =
       fun t=>(a i0*(-r i0))*c4 (r i0) ((1-t)*(-r i0)):=by ext t;ring
     rw[heq]
     exact jZ.const_mul_atBot_of_neg vJ ht1
   have hev:=mT.eventually (Filter.eventually_gt_atTop ⟪y,x0⟫)
   rw[uN,qF] at hev
   obtain ⟨δ0,hδ0,sH⟩:=hev
   let δ:=min (δ0/2) (1/2)
   have hδ_pos:0<δ:=lt_min (half_pos hδ0) (by norm_num)
   have hδ_lt1:δ<1:=r4 (R2 _ _) (by norm_num)
   obtain ⟨c,h4,s1⟩:=aB g
    (fun t=>-(∑ i:Fin m,a i*c4 (r i) ((1-t)*⟪u i,x0⟫)*⟪u i,x0⟫)+⟪y,x0⟫)
    hδ_pos t3.continuousOn (fun t ht=>s2 t ⟨ht.1,v2 ht.2 hδ_lt1⟩)
   have hci0:⟪y,x0⟫<a i0*c4 (r i0) ((1-c)*⟪u i0,x0⟫)*⟪u i0,x0⟫:=by
    refine sH ?_ h4.1
    rw[oN,sub_zero,g8 h4.1]
    linarith [h4.2,G6 (δ0/2) (1/2)]
   have vR:a i0*c4 (r i0) ((1-c)*⟪u i0,x0⟫)*⟪u i0,x0⟫ ≤
     ∑ i:Fin m,a i*c4 (r i) ((1-c)*⟪u i,x0⟫)*⟪u i,x0⟫:=by
    refine u6 (f:=fun i=>a i*c4 (r i) ((1-c)*⟪u i,x0⟫)*⟪u i,x0⟫)
     (fun i _=>?_) (c6 i0)
    have h1c:0<1-c:=by linarith [v2 h4.2 hδ_lt1]
    have hsi:|(1-c)*⟪u i,x0⟫| < r i:=by simpa[j8] using hT c ⟨h4.1,v2 h4.2 hδ_lt1⟩ i
    have hnn:=S4 (hr i) hsi
    have vW:a i*c4 (r i) ((1-c)*⟪u i,x0⟫)*⟪u i,x0⟫ =
      (a i/(1-c))*(c4 (r i) ((1-c)*⟪u i,x0⟫)*((1-c)*⟪u i,x0⟫)):=by
     field_simp[h1c.ne']
    rw[vW];exact c7 (E5 (hF.1 i).le h1c.le) hnn
   have wB:g δ<g 0:=by
    have w2:(g δ - g 0)/(δ - 0)<0:=by rw[<-s1];linarith
    rw[sub_zero,div_lt_iff₀ hδ_pos,N0] at w2;linarith
   have hg0:g 0=obj x0:=by simp[g]
   have hδ_mem:(1 - δ) • x0∈Kcl:=fun i=>(hT δ ⟨hδ_pos,hδ_lt1⟩ i).le
   have vV:=hY hδ_mem
   change obj x0<=g δ at vV
   linarith
  refine ⟨x0,qN,?_⟩
  have u0:∀ v:E k,⟪F x0-y,v⟫=0:=by
   intro v
   let h:a3->a3:=fun t=>obj (x0+t • v)
   have vX:IsLocalMin h 0:=by
    have wA:{t:a3 | x0+t • v∈K}∈𝓝 (0:a3) :=
     (hL.preimage (continuous_const.add (i8.smul continuous_const))).mem_nhds (by simpa using qN)
    filter_upwards [wA] with t ht
    have hle:obj x0<=obj (x0+t • v):=hY (fun i=>(ht i).le)
    change obj (x0+(0:a3) • v)<=obj (x0+t • v)
    simpa only[zero_smul,N3] using hle
   have hd:c9 h ⟪F x0-y,v⟫ 0:=by
    have hΨ_d:c9 (fun t:a3=>Ψ (x0+t • v)) ⟪F x0,v⟫ (0:a3):=by
     have oJ:∀ i:Fin m,
       c9 (fun t:a3=>a i*o0 (r i) (⟪u i,x0⟫+t*⟪u i,v⟫))
        (a i*c4 (r i) ⟪u i,x0⟫*⟪u i,v⟫) (0:a3):=fun i=>by
      have hK:c9 (fun t:a3=>⟪u i,x0⟫+t*⟪u i,v⟫) ⟪u i,v⟫ (0:a3) :=
       b1 (b2 ((j9 (0:a3) ⟪u i,x0⟫).add ((f6 (0:a3)).mul_const _)) (by ring)) (by ext t;rfl)
      have hc:=(P8 (hr i) (by simpa using qN i)).comp (0:a3) hK
      exact b1 (b2 (hc.const_mul (a i)) (by simp[mul_assoc])) (by ext t;rfl)
     have o9:=c9.sum (u:=b4) fun i _=>oJ i
     have l0:∑ i:Fin m,a i*c4 (r i) ⟪u i,x0⟫*⟪u i,v⟫=⟪F x0,v⟫:=by
      dsimp only[F];rw[kB]
      exact b6 rfl fun i _=>(d9 (u i) v (a i*c4 (r i) ⟪u i,x0⟫)).symm
     have hB:(∑ i:Fin m,fun t:a3=>a i*o0 (r i) (⟪u i,x0⟫+t*⟪u i,v⟫)) =
       fun t:a3=>Ψ (x0+t • v):=by
      ext t;rw[B8];dsimp only[Ψ]
      refine b6 rfl fun i _=>by rw[I1,j8]
     exact b1 (b2 o9 l0) hB
    have vU:c9 (fun t:a3=>⟪y,x0+t • v⟫) ⟪y,v⟫ (0:a3):=by
     have hK:=b2 ((j9 (0:a3) ⟪y,x0⟫).add ((f6 (0:a3)).mul_const ⟪y,v⟫)) (by ring)
     have hB:((fun _:a3=>⟪y,x0⟫)+fun t:a3=>id t*⟪y,v⟫)=fun t:a3=>⟪y,x0+t • v⟫:=by
      ext t;simp only[Pi.add_apply,id_eq,I1,j8]
     exact b1 hK hB
    exact b1 (b2 (hΨ_d.sub vU) (dL (F x0) y v).symm) (by ext t;rfl)
   exact vX.hasDerivAt_eq_zero hd
  have h0:=u0 (F x0-y)
  rw[g6] at h0
  exact fH.mp (aP.mp (O7.mp h0))
 let h1:E k->E k:=fun y=>Classical.choose (show ∃ x∈K,F x=y by
  have:y∈F '' K:=h7.symm ▸ z3 y;exact this)
 have h2:∀ y,h1 y∈K:=fun y=>(Classical.choose_spec (show ∃ x∈K,F x=y by
  have:y∈F '' K:=h7.symm ▸ z3 y;exact this)).1
 have h6:∀ y,F (h1 y)=y:=fun y=>(Classical.choose_spec (show ∃ x∈K,F x=y by
  have:y∈F '' K:=h7.symm ▸ z3 y;exact this)).2
 have hX:∀ x∈K,h1 (F x)=x:=fun x hx =>
  rC (h2 (F x)) hx (h6 (F x))
 have hS:d7 h1:=by
  rw[H2]
  intro y0
  rw[gX]
  intro ε hε
  by_contra pG
  push_neg at pG
  have vT:∀ n:a4,∃ y:E k,dist y y0<1/((n+1:a4):a3)∧ε<=dist (h1 y) (h1 y0) :=
   fun n=>pG (1/((n+1:a4):a3)) (by positivity)
  choose yn hyn_dist hyn_far using vT
  have t1:Tendsto yn atTop (𝓝 y0):=by
   rw[W3];intro η hη
   obtain ⟨N,hN⟩:=eL hη
   exact ⟨N,fun n hn=>e8 (hyn_dist n)
    (f8 (k6 (by positivity:(0:a3)<((N+1:a4):a3))
     (qD.mpr (Y5 hn 1))) (by push_cast;exact hN.le))⟩
  obtain ⟨hC,kA,φ,hφ_mono,hJ⟩ :=
   h3.tendsto_subseq (fun n=>fun i=>(h2 (yn n) i).le)
  have k3:hC∈K:=by
   by_contra hnotK
   simp only[K,l5,tT,F3] at hnotK
   obtain ⟨i0,hi0⟩:=hnotK
   have s0:|⟪u i0,hC⟫|=r i0:=C5 (kA i0) hi0
   have vZ:∃ M:a3,∀ n,⟪yn (φ n),h1 (yn (φ n))⟫<=M:=by
    obtain ⟨R,hR⟩:=B3 (0:E k) |>.mp h8
    refine ⟨(‖y0‖+1)*max R 0,fun n=>?_⟩
    have hny:‖yn (φ n)‖<=‖y0‖+1:=by
     have hd:dist (yn (φ n)) y0<1:=e8 (hyn_dist (φ n)) (by
      rw[lJ (by positivity)];exact_mod_cast jS (φ n))
     have vY:=norm_sub_norm_le (yn (φ n)) y0
     rw[<-dist_eq_norm] at vY;linarith
    have hnx:‖h1 (yn (φ n))‖<= max R 0:=by
     have:=hR (fun i=>(h2 (yn (φ n)) i).le)
     rw[A1,I2] at this
     exact f8 this (E9 _ _)
    calc
     ⟪yn (φ n),h1 (yn (φ n))⟫<=‖yn (φ n)‖*‖h1 (yn (φ n))‖:=real_inner_le_norm _ _
     _<=(‖y0‖+1)*max R 0:=n7 hny hnx (n6 _) (by positivity)
   obtain ⟨M,hM⟩:=vZ
   have sI:∀ n,a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*⟪u i0,h1 (yn (φ n))⟫ ≤
     ⟪yn (φ n),h1 (yn (φ n))⟫:=fun n=>by
    calc
     a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*⟪u i0,h1 (yn (φ n))⟫
      = ⟪(a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫) • u i0,h1 (yn (φ n))⟫ :=
       (d9 _ _ _).symm
     _<=∑ i:Fin m,⟪(a i*c4 (r i) ⟪u i,h1 (yn (φ n))⟫) • u i,h1 (yn (φ n))⟫ :=
       u6 (f:=fun i=>⟪(a i*c4 (r i) ⟪u i,h1 (yn (φ n))⟫) • u i,h1 (yn (φ n))⟫)
        (fun i _=>by rw[d9,mul_assoc];exact c7 (hF.1 i).le (S4 (hr i) (h2 (yn (φ n)) i)))
        (c6 i0)
     _=⟪F (h1 (yn (φ n))),h1 (yn (φ n))⟫:=(kB _ _ _).symm
     _=⟪yn (φ n),h1 (yn (φ n))⟫:=by rw[h6]
   have h5:Tendsto (fun n=>⟪u i0,h1 (yn (φ n))⟫) atTop (𝓝 ⟪u i0,hC⟫) :=
    ((continuous_const.inner i8).tendsto hC).comp hJ
   have kZ:Tendsto (fun n=>a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*⟪u i0,h1 (yn (φ n))⟫)
     atTop atTop:=by
    rcases eq_or_eq_neg_of_abs_eq s0 with hs0 | hs0
    ·rw[hs0] at h5
     have vL:Tendsto (fun n=>⟪u i0,h1 (yn (φ n))⟫) atTop (𝓝[<] (r i0)) :=
      o6 _ h5
       (a8 fun n=>(Y3.mp (h2 (yn (φ n)) i0)).2)
     have ht1:=(L0 (hr i0)).comp vL
     have ht2:Tendsto (fun n=>a i0*⟪u i0,h1 (yn (φ n))⟫) atTop (𝓝 (a i0*r i0)) :=
      h5.const_mul (a i0)
     have uL:(fun n=>a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*⟪u i0,h1 (yn (φ n))⟫) =
       fun n=>c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*(a i0*⟪u i0,h1 (yn (φ n))⟫):=by ext n;ring
     rw[uL]
     exact jZ.atTop_mul_pos (g1 (hF.1 i0) (hr i0)) ht1 ht2
    ·rw[hs0] at h5
     have vQ:Tendsto (fun n=>⟪u i0,h1 (yn (φ n))⟫) atTop (𝓝[>] (-r i0)) :=
      o6 _ h5
       (a8 fun n=>(Y3.mp (h2 (yn (φ n)) i0)).1)
     have ht1:=(N6 (hr i0)).comp vQ
     have ht2:Tendsto (fun n=>-(a i0*⟪u i0,h1 (yn (φ n))⟫)) atTop (𝓝 (a i0*r i0)):=by
      have:=(h5.const_mul (a i0)).neg;simpa[mul_neg,neg_neg] using this
     have uL:(fun n=>a i0*c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫*⟪u i0,h1 (yn (φ n))⟫) =
       fun n=>(-c4 (r i0) ⟪u i0,h1 (yn (φ n))⟫)*(-(a i0*⟪u i0,h1 (yn (φ n))⟫)):=by ext n;ring
     rw[uL]
     exact jZ.atTop_mul_pos (g1 (hF.1 i0) (hr i0)) (tendsto_neg_atBot_atTop.comp ht1) ht2
   obtain ⟨N,hN⟩:=(tendsto_atTop.mp kZ (M+1)).exists
   linarith [hM N,sI N]
  have p2:Tendsto (fun n=>F (h1 (yn (φ n)))) atTop (𝓝 (F hC)) :=
   ((hQ hC k3).continuousAt.tendsto).comp hJ
  simp_rw[h6] at p2
  have hFx:F hC=y0:=tendsto_nhds_unique p2 (t1.comp hφ_mono.tendsto_atTop)
  have p1:hC=h1 y0:=by rw[<-hFx,hX hC k3]
  rw[p1] at hJ
  obtain ⟨N,hN⟩:=W3.mp hJ ε hε
  exact F3.mpr (hyn_far (φ N)) (hN N lE)
 exact ⟨hL,t2,v0,h9,rC,h7,hQ,h1,hS,h2,h6,hX⟩
theorem z6 {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (r:Fin m->a3) (hr:∀ i,0< r i) :
  let K:Set (E k):={x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}
  let V:a3:=(volume K).toReal
  let B:a3:=∏ i:Fin m,(2*r i)^(a i)
  let δ:a3:=b7 (B/V)
  0<V∧V<=B∧0<=δ ∧
  volume K=volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i} ∧
  ∃ X:E k->E k,
   Measurable X ∧
   (∀ g,X g∈K) ∧
   d8 (fun g:E k=>u9 a u (fun i=>b7 (j6 (r i) ⟪u i,X g⟫))*b9 g) ∧
   d8 (fun g:E k=>(∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g) ∧
   (∀ i:Fin m,d8 (fun g:E k=>(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2*b9 g)) ∧
   (∀ i j:Fin m,d8 (fun g:E k =>
    r6 |b7 (j6 (r i) ⟪u i,X g⟫)-b7 (j6 (r j) ⟪u j,X g⟫)| * b9 g)) ∧
   (∫ g:E k,(∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g) +
    2*(∫ g:E k,u9 a u (fun i=>b7 (j6 (r i) ⟪u i,X g⟫))*b9 g)<=2*δ:=by
 intro K V B δ
 obtain ⟨hM,vU,h7,u2,s1,p2,hY,h0,kZ,o9,hL,sH⟩ :=
  gD hF r hr
 have h8:0<B:=z5 fun i _=>k8 (g1 L3 (hr i)) _
 let F:E k->E k:=fun x=>∑ i:Fin m,(a i*c4 (r i) ⟪u i,x⟫) • u i
 let DF:E k->Matrix (Fin k) (Fin k) a3:=fun x=>m8 a u (fun i=>j6 (r i) ⟪u i,x⟫)
 change Set.InjOn F K at s1
 change F '' K=A9 at p2
 change ∀ x∈K,K8 F (P0 (DF x)) x at hY
 change ∀ y,F (h0 y)=y at hL
 change ∀ x∈K,h0 (F x)=x at sH
 have hB:∀ x:E k,(DF x).PosDef:=fun x=>hF.frameMat_posDef fun i=>S8 (hr i)
 let h5:E k->Fin m->a3:=fun x i=>b7 (j6 (r i) ⟪u i,x⟫)
 let h6:E k->a3:=fun x=>(∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫)^2) - ‖F x‖^2
 have mT:∀ x:E k,0<=h6 x:=fun x=>by
  dsimp only[h6]
  have h1:‖F x‖^2=∑ i:Fin m,a i*c4 (r i) ⟪u i,x⟫*⟪u i,F x⟫:=by
   rw[<-g6]
   change ⟪∑ i:Fin m,(a i*c4 (r i) ⟪u i,x⟫) • u i,F x⟫=_
   rw[kB];refine b6 rfl fun i _=>d9 _ _ _
  have h2:∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫ - ⟪u i,F x⟫)^2>=0 :=
   k9 fun i _=>c7 (hF.1 i).le (d2 _)
  have vM:∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫ - ⟪u i,F x⟫)^2 =
    (∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫)^2) -
    2*(∑ i:Fin m,a i*c4 (r i) ⟪u i,x⟫*⟪u i,F x⟫) +
    ∑ i:Fin m,a i*⟪u i,F x⟫^2:=by
   have hpt:∀ i,a i*(c4 (r i) ⟪u i,x⟫ - ⟪u i,F x⟫)^2 =
     a i*(c4 (r i) ⟪u i,x⟫)^2-2*(a i*c4 (r i) ⟪u i,x⟫*⟪u i,F x⟫) +
     a i*⟪u i,F x⟫^2:=fun i=>by ring
   simp_rw[hpt,g4,n1,<-f3]
  rw[vM,<-h1,hF.sum_sq_inner (F x)] at h2
  linarith
 have hT:∀ x:E k,
   b9 (F x)*(DF x).det=(1/B)*a7 (u9 a u (h5 x)+h6 x/2):=by
  intro x
  have rC:0<(DF x).det:=(hB x).det_pos
  have vZ:DF x=m8 a u (fun i=>a7 (h5 x i)):=by
   dsimp only[DF,h5];congr 1;ext i;exact (jE (S8 (hr i))).symm
  have vP:b7 (b9 (F x)*(DF x).det) =
    b7 ((1/B)*a7 (u9 a u (h5 x)+h6 x/2)):=by
   rw[r9 (g7 _).ne' rC.ne',
    r9 (V4.mpr h8).ne' (f9 _).ne',I9,dI,z0]
   rw[V7,r9 (jA (x3.mpr (e5.mpr (by positivity))) k).ne' (f9 _).ne',
    bY,z0,I9,vZ]
   unfold u9
   have wP:∑ i:Fin m,a i*h5 x i =
     -b7 B+(k:a3)*b7 (a5 (2*b3)) +
      (1/2:a3)*∑ i:Fin m,a i*(c4 (r i) ⟪u i,x⟫)^2:=by
    have t3:∀ i,h5 x i=-b7 (2*r i)+b7 (a5 (2*b3)) +
      (c4 (r i) ⟪u i,x⟫)^2/2:=fun i=>by
     dsimp only[h5,j6,a6]
     rw[z0,
      r9 (g1 L3 (hr i)).ne' (g1 (x3.mpr (e5.mpr (by positivity))) (f9 _)).ne',
      r9 (jB (e5.mpr (by positivity)).ne') (f9 _).ne',
      z0,I9];ring
    have wG:b7 B=∑ i:Fin m,a i*b7 (2*r i):=by
     dsimp only[B];rw[gU fun i _=>(k8 (g1 L3 (hr i)) _).ne']
     refine b6 rfl fun i _=>by rw[gT (g1 L3 (hr i))]
    simp_rw[t3]
    have hpt:∀ i,a i*(-b7 (2*r i)+b7 (a5 (2*b3)) +
      (c4 (r i) ⟪u i,x⟫)^2/2) =
      -(a i*b7 (2*r i))+a i*b7 (a5 (2*b3)) +
      (1/2:a3)*(a i*(c4 (r i) ⟪u i,x⟫)^2):=fun i=>by ring
    simp_rw[hpt,g4,iK,<-q1,<-f3,
     hF.sum_weights,wG]
   dsimp only[h6]
   linarith
  exact Real.log_injOn_pos (g1 (g7 _) rC)
   (g1 (V4.mpr h8) (f9 _)) vP
 have w1:∀ g:E k->ℝ≥0∞,∫⁻ y:E k,g y=∫⁻ x in K,a9 (DF x).det*g (F x):=fun g=>by
  have vO:=F5 volume hM.measurableSet
   (fun x hx=>(hY x hx).hasFDerivWithinAt) s1 g
  rw[p2,T9] at vO
  rw[vO]
  refine setLIntegral_congr_fun hM.measurableSet fun x _=>?_
  rw[eF,g8 (hB x).det_pos]
 have wA:∀ g:E k->a3,∫ y:E k,g y=∫ x in K,(DF x).det*g (F x):=fun g=>by
  have vO:=aE volume hM.measurableSet
   (fun x hx=>(hY x hx).hasFDerivWithinAt) s1 g
  rw[p2,T9] at vO
  rw[vO]
  refine B2 hM.measurableSet fun x _=>?_
  rw[eF,g8 (hB x).det_pos,l3]
 have t1:V<=B:=by
  have h1:a9 V<=a9 B:=by
   have wH:a9 V=volume K:=tA u2.ne
   rw[wH]
   calc
    volume K=∫⁻ _x in K,(1:ℝ≥0∞):=by simp
    _<=∫⁻ x in K,a9 (B*(b9 (F x)*(DF x).det)):=by
      refine setLIntegral_mono' hM.measurableSet fun x _=>?_
      rw[hT x,show B*(1/B*a7 (u9 a u (h5 x)+h6 x/2)) =
       a7 (u9 a u (h5 x)+h6 x/2) by field_simp[h8.ne']]
      rw[<-lO]
      exact n4 (Real.one_le_exp (aD (Q0 hF _) (by linarith [mT x])))
    _=a9 B*∫⁻ x in K,a9 (DF x).det*a9 (b9 (F x)):=by
      have hpt:∀ x,a9 (B*(b9 (F x)*(DF x).det)) =
        a9 B*(a9 (DF x).det*a9 (b9 (F x))):=fun x=>by
       rw[l1 h8.le,l1 (g7 _).le,s4 (a9 (b9 _))]
      simp_rw[hpt,fJ _ _ D4]
    _=a9 B*∫⁻ y:E k,a9 (b9 y):=by
      rw[<-w1 (fun y=>a9 (b9 y))]
    _=a9 B:=by rw[dQ,m2]
  exact (dP h8.le).mp h1
 have hδ_nn:0<=δ:=jR ((lC h7).mpr t1)
 let ρE:E k->a3:=fun y=>(V*(DF (h0 y)).det)⁻¹
 let ρpi:(Fin k->a3)->a3:=fun y=>ρE (e4 2 y)
 have h9:∀ i:Fin m,d7 (fun y:E k=>c4 (r i) ⟪u i,h0 y⟫):=fun i=>by
  rw[H2];intro y
  have h1:ContinuousAt (c4 (r i)) ⟪u i,h0 y⟫ :=
   (P7 (hr i) (o9 y i)).continuousAt
  exact ContinuousAt.comp (f:=fun z:E k=>⟪u i,h0 z⟫) h1 (continuous_const.inner kZ).continuousAt
 have hR:∀ i:Fin m,d7 (fun y:E k=>j6 (r i) ⟪u i,h0 y⟫):=fun i=>by
  unfold j6
  exact d7.inv₀ (continuous_const.mul (g5.comp (h9 i)))
   (fun y=>(g1 (g1 L3 (hr i)) (e6 _)).ne')
 have l0:d7 (fun y:E k=>(DF (h0 y)).det):=by
  refine V2 fun r' c'=>?_
  have hfn:(fun y:E k=>DF (h0 y) r' c') =
    fun y=>∑ i:Fin m,a i*j6 (r i) ⟪u i,h0 y⟫*k0 (u i) r' c':=by
   ext y;simp[DF,m8,z9,s7]
  rw[hfn]
  exact t9 _ fun i _=>(continuous_const.mul (hR i)).mul continuous_const
 have hρE_cont:d7 ρE :=
  d7.inv₀ (continuous_const.mul l0) (fun y=>(g1 h7 (hB (h0 y)).det_pos).ne')
 have hρE_pos:∀ y:E k,0<ρE y:=fun y=>x3.mpr (g1 h7 (hB (h0 y)).det_pos)
 have hρE_dom:∀ y:E k,ρE y<=(B/V)*b9 y:=fun y=>by
  have h1:=hT (h0 y)
  rw[hL y] at h1
  have wJ:1<=a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2) :=
   Real.one_le_exp (aD (Q0 hF _) (by linarith [mT (h0 y)]))
  have h2:1/B<=b9 y*(DF (h0 y)).det:=by
   rw[h1];nlinarith [V4.mpr h8]
  dsimp only[ρE]
  have kA:0<(DF (h0 y)).det:=(hB (h0 y)).det_pos
  rw[inv_le_iff_one_le_mul₀ (g1 h7 kA)]
  have h3:1<=B*(b9 y*(DF (h0 y)).det):=by
   rw[dI,inv_le_iff_one_le_mul₀ h8] at h2;linarith
  have h4:B/V*b9 y*(V*(DF (h0 y)).det)=B*(b9 y*(DF (h0 y)).det):=by
   rw[hO,hO,mul_div_assoc,mul_div_cancel_left₀ _ h7.ne'];ring
  linarith
 have hρE_mass:∫ y:E k,ρE y=1:=by
  rw[wA]
  have w2:∀ x∈K,(DF x).det*ρE (F x)=V⁻¹:=fun x hx=>by
   dsimp only[ρE];rw[sH x hx]
   have kA:(DF x).det≠0:=(hB x).det_pos.ne'
   field_simp[h7.ne',kA]
  rw[B2 hM.measurableSet w2,dH,l3,Q5]
  exact mul_inv_cancel₀ h7.ne'
 have hlog_ρE:∀ y:E k,b7 (ρE y/b9 y) =
   δ - u9 a u (h5 (h0 y))-h6 (h0 y)/2:=fun y=>by
  have h1:=hT (h0 y)
  rw[hL y] at h1
  have kA:0<(DF (h0 y)).det:=(hB (h0 y)).det_pos
  have wC:ρE y/b9 y=(B/V)*a7 (-(u9 a u (h5 (h0 y))+h6 (h0 y)/2)):=by
   dsimp only[ρE]
   have h1':a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2)=B*(b9 y*(DF (h0 y)).det):=by
    rw[h1];field_simp[h8.ne']
   rw[Real.exp_neg,h1']
   field_simp[h7.ne',kA.ne',(g7 y).ne',h8.ne']
  rw[wC,r9 (div_pos h8 h7).ne' (f9 _).ne',I9]
  dsimp only[δ];ring
 have hC:=u5 (Fin k)
 have vL:=A8 (Fin k)
 have hρpi_cont:d7 ρpi:=hρE_cont.comp (P4 2 (fun _:Fin k=>a3))
 have hρpi_pos:∀ y,0<ρpi y:=fun y=>hρE_pos _
 have hρpi_dom:∃ C:a3,0<C∧∀ y,ρpi y<=C*c5 k y :=
  ⟨B/V,div_pos h8 h7,fun y=>hρE_dom (e4 2 y)⟩
 have hρpi_mass:∫ y:Fin k->a3,ρpi y=1:=by
  change ∫ y:Fin k->a3,ρE (e4 2 y)=1
  rw[hC.integral_comp (p9 2 (Fin k->a3)).measurableEmbedding ρE]
  exact hρE_mass
 obtain ⟨Spi,uL,uC,vV⟩:=pX k ρpi hρpi_cont hρpi_pos hρpi_dom hρpi_mass
 let S:E k->E k:=fun g=>e4 2 (Spi (oR g))
 let X:E k->E k:=fun g=>h0 (S g)
 have hK:Measurable S :=
  (P4 2 (fun _:Fin k=>a3)).measurable.comp
   (uL.comp (lA 2 (fun _:Fin k=>a3)).measurable)
 have vQ:Measurable X:=kZ.measurable.comp hK
 have vY:∀ g,X g∈K:=fun g=>o9 (S g)
 have hFX:∀ g,F (X g)=S g:=fun g=>hL (S g)
 have v0:∀ f:E k->ℝ≥0∞,Measurable f →
   ∫⁻ g:E k,f (S g)*a9 (b9 g) =
    ∫⁻ y:E k,f y*a9 (ρE y):=fun f hf=>by
  have h1:∫⁻ g:E k,f (S g)*a9 (b9 g) =
    ∫⁻ x:Fin k->a3,f (e4 2 (Spi x))*a9 (c5 k x) :=
   (hC.lintegral_comp_emb (p9 2 (Fin k->a3)).measurableEmbedding _).symm
  have h2:∫⁻ y:E k,f y*a9 (ρE y) =
    ∫⁻ y:Fin k->a3,f (e4 2 y)*a9 (ρpi y) :=
   (hC.lintegral_comp_emb (p9 2 (Fin k->a3)).measurableEmbedding _).symm
  rw[h1,h2]
  exact uC (fun y=>f (e4 2 y))
   (hf.comp (P4 2 (fun _:Fin k=>a3)).measurable)
 have hQ:∀ h:E k->a3,Measurable h->(∀ y,0<=h y)->d8 (fun y=>h y*ρE y) →
   d8 (fun g=>h (S g)*b9 g) ∧
   ∫ g:E k,h (S g)*b9 g=∫ y:E k,h y*ρE y:=by
  intro h hm hnn wF
  have hl:∫⁻ g:E k,a9 (h (S g)*b9 g) =
    ∫⁻ y:E k,a9 (h y*ρE y):=by
   have h1:∀ g,a9 (h (S g)*b9 g)=a9 (h (S g))*a9 (b9 g) :=
    fun g=>l1 (hnn _)
   have h2:∀ y,a9 (h y*ρE y)=a9 (h y)*a9 (ρE y) :=
    fun y=>l1 (hnn _)
   simp_rw[h1,h2]
   exact v0 (fun y=>a9 (h y)) hm.ennreal_ofReal
  have vK:d8 (fun g:E k=>h (S g)*b9 g):=by
   refine ⟨((hm.comp hK).mul n5.measurable).aestronglyMeasurable,?_⟩
   rw[M4 (a8 fun g=>c7 (hnn _) (g7 g).le),
    hl,<-j4 wF (a8 fun y=>c7 (hnn _) (hρE_pos y).le)]
   exact H4
  refine ⟨vK,?_⟩
  have heq:a9 (∫ g:E k,h (S g)*b9 g)=a9 (∫ y:E k,h y*ρE y):=by
   rw[j4 vK (a8 fun g=>c7 (hnn _) (g7 g).le),
    j4 wF (a8 fun y=>c7 (hnn _) (hρE_pos y).le),hl]
  exact (S6
   (integral_nonneg fun _=>c7 (hnn _) (g7 _).le)
   (integral_nonneg fun _=>c7 (hnn _) (hρE_pos _).le)).mp heq
 have hA:∀ i:Fin m,d7 (fun y:E k=>h5 (h0 y) i):=fun i =>
  (hR i).log fun y=>(S8 (hr i)).ne'
 have u0:d7 (fun y:E k=>u9 a u (h5 (h0 y))):=by
  unfold u9
  refine d7.sub ?_ (t9 _ fun i _=>continuous_const.mul (hA i))
  have wB:d7 (fun y:E k=>(m8 a u (fun i=>a7 (h5 (h0 y) i))).det) :=
   V2 fun r' c'=>by
    have hfn:(fun y:E k=>m8 a u (fun i=>a7 (h5 (h0 y) i)) r' c') =
      fun y=>∑ i:Fin m,a i*a7 (h5 (h0 y) i)*k0 (u i) r' c':=by
     ext y;simp[m8,z9,s7]
    rw[hfn]
    exact t9 _ fun i _=>(continuous_const.mul (v4.comp (hA i))).mul continuous_const
  exact wB.log fun y=>(hF.frameMat_posDef fun _=>f9 _).det_pos.ne'
 have s2:d7 (fun y:E k=>h6 (h0 y)):=by
  dsimp only[h6]
  have vT:d7 (fun y:E k=>‖F (h0 y)‖^2):=by
   simp_rw[hL];exact tE.pow 2
  exact (t9 _ fun i _=>continuous_const.mul ((h9 i).pow 2)).sub vT
 have oJ:∀ y:E k,(u9 a u (h5 (h0 y))+h6 (h0 y)/2)*ρE y<=(B/V)*b9 y:=fun y=>by
  have wQ:0<=u9 a u (h5 (h0 y))+h6 (h0 y)/2 :=
   aD (Q0 hF _) (by linarith [mT (h0 y)])
  have h1:u9 a u (h5 (h0 y))+h6 (h0 y)/2 ≤
    a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2):=by
   linarith [R5 (u9 a u (h5 (h0 y))+h6 (h0 y)/2)]
  have h2:a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2)*ρE y=(B/V)*b9 y:=by
   have hj:=hT (h0 y);rw[hL y] at hj
   dsimp only[ρE]
   have kA:(DF (h0 y)).det≠0:=(hB (h0 y)).det_pos.ne'
   have vM:a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2) =
     B*(b9 y*(DF (h0 y)).det):=by rw[hj];field_simp[h8.ne']
   rw[vM];field_simp[h7.ne',kA]
  calc
   (u9 a u (h5 (h0 y))+h6 (h0 y)/2)*ρE y
    ≤ a7 (u9 a u (h5 (h0 y))+h6 (h0 y)/2)*ρE y :=
     i4 h1 (hρE_pos y).le
   _=(B/V)*b9 y:=h2
 have hN:d8 (fun y:E k=>u9 a u (h5 (h0 y))*ρE y) :=
  (o2.const_mul (B/V)).mono' (u0.mul hρE_cont).aestronglyMeasurable
   (a8 fun y=>by
    rw[d3,j7 (c7 (Q0 hF _) (hρE_pos y).le)]
    have hP:=mT (h0 y)
    nlinarith [oJ y,hρE_pos y])
 have hU:d8 (fun y:E k=>h6 (h0 y)*ρE y) :=
  (o2.const_mul (2*(B/V))).mono' (s2.mul hρE_cont).aestronglyMeasurable
   (a8 fun y=>by
    rw[d3,j7 (c7 (mT _) (hρE_pos y).le)]
    have hJ:=Q0 hF (h5 (h0 y))
    nlinarith [oJ y,hρE_pos y])
 have vN:∫ y:E k,b7 (ρE y/b9 y)*ρE y =
   δ - (∫ y:E k,u9 a u (h5 (h0 y))*ρE y)-(1/2:a3)*(∫ y:E k,h6 (h0 y)*ρE y):=by
  have wN:(fun y:E k=>b7 (ρE y/b9 y)*ρE y) =
    fun y=>(δ*ρE y-u9 a u (h5 (h0 y))*ρE y)-(1/2:a3)*(h6 (h0 y)*ρE y):=by
   ext y;rw[hlog_ρE y];ring
  have hρE_int:d8 ρE :=
   (o2.const_mul (B/V)).mono' hρE_cont.aestronglyMeasurable
    (a8 fun y=>by rw[d3,g8 (hρE_pos y)];exact hρE_dom y)
  have uJ:d8 (fun y:E k=>δ*ρE y-u9 a u (h5 (h0 y))*ρE y) :=
   (hρE_int.const_mul δ).sub hN
  rw[wN,lH uJ (hU.const_mul (1/2)),
   lH (hρE_int.const_mul δ) hN,f7,f7,hρE_mass,m2]
 have wE:∫ g:E k,‖S g-g‖^2*b9 g ≤
   2*∫ y:E k,b7 (ρE y/b9 y)*ρE y:=by
  have wO:∫ g:E k,‖S g-g‖^2*b9 g =
    ∫ x:Fin k->a3,(∑ j:Fin k,(Spi x j-x j)^2)*c5 k x:=by
   rw[<-hC.integral_comp (p9 2 (Fin k->a3)).measurableEmbedding
    (fun g:E k=>‖S g-g‖^2*b9 g)]
   refine integral_congr_ae (a8 fun x=>?_)
   dsimp only
   congr 1;rw[f1];rfl
  have wL:∫ y:E k,b7 (ρE y/b9 y)*ρE y =
    ∫ y:Fin k->a3,b7 (ρpi y/c5 k y)*ρpi y:=by
   rw[<-hC.integral_comp (p9 2 (Fin k->a3)).measurableEmbedding
    (fun y:E k=>b7 (ρE y/b9 y)*ρE y)]
   rfl
  rw[wO,wL];exact vV
 have rN:∀ g:E k,
   ∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2 =
    h6 (X g)+‖S g-g‖^2:=fun g=>by
  have wD:∑ i:Fin m,a i*c4 (r i) ⟪u i,X g⟫*⟪u i,g⟫=⟪S g,g⟫:=by
   rw[<-hFX g];dsimp only[F];rw[kB]
   exact b6 rfl fun i _=>(d9 _ _ _).symm
  have vM:∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2 =
    (∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫)^2) -
    2*(∑ i:Fin m,a i*c4 (r i) ⟪u i,X g⟫*⟪u i,g⟫) +
    ∑ i:Fin m,a i*⟪u i,g⟫^2:=by
   have hpt:∀ i,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2 =
     a i*(c4 (r i) ⟪u i,X g⟫)^2 -
     2*(a i*c4 (r i) ⟪u i,X g⟫*⟪u i,g⟫)+a i*⟪u i,g⟫^2:=fun i=>by ring
   simp_rw[hpt,g4,n1,<-f3]
  rw[vM,wD,hF.sum_sq_inner g]
  dsimp only[h6];rw[hFX g,O4]
  ring
 obtain ⟨vJ,vW⟩:=hQ (fun y=>u9 a u (h5 (h0 y))) u0.measurable
  (fun y=>Q0 hF _) hN
 obtain ⟨qN,vR⟩:=hQ (fun y=>h6 (h0 y)) s2.measurable
  (fun y=>mT _) hU
 have pG:d8 (fun g:E k=>‖g‖^2*b9 g):=by
  have h1:=(vL.integrable_comp_emb (p9 2 (Fin k->a3)).symm.measurableEmbedding).mpr
   (G1 k)
  refine h1.congr (a8 fun y=>?_)
  change (∑ j:Fin k,(y j)^2)*b9 y=‖y‖^2*b9 y
  rw[f1]
 have k3:d8 (fun g:E k=>‖S g-g‖^2*b9 g):=by
  have vS:d8 (fun y:E k=>‖y‖^2*ρE y) :=
   (pG.const_mul (B/V)).mono' ((tE.pow 2).mul hρE_cont).aestronglyMeasurable
    (a8 fun y=>by
     rw[d3,j7 (c7 (d2 _) (hρE_pos y).le)]
     nlinarith [hρE_dom y,d2 ‖y‖])
  obtain ⟨u1,_⟩:=hQ (fun y=>‖y‖^2) (tE.pow 2).measurable (fun _=>d2 _) vS
  refine ((u1.add pG).const_mul 2).mono'
   (((hK.sub bK).norm.pow_const 2).mul n5.measurable).aestronglyMeasurable
   (a8 fun g=>?_)
  rw[d3,j7 (c7 (d2 _) (g7 g).le)]
  have h1:‖S g-g‖^2<=2*(‖S g‖^2+‖g‖^2):=by
   have htri:‖S g-g‖<=‖S g‖+‖g‖:=norm_sub_le _ _
   nlinarith [d2 (‖S g‖ - ‖g‖),n6 (S g-g),n6 (S g),n6 g]
  show ‖S g-g‖^2*b9 g<=2*(‖S g‖^2*b9 g+‖g‖^2*b9 g)
  nlinarith [g7 g]
 have hX:d8 (fun g:E k =>
   (∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g):=by
  have heq:(fun g:E k=>(∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g) =
    fun g=>h6 (X g)*b9 g+‖S g-g‖^2*b9 g:=by
   ext g;rw[rN g,add_mul]
  rw[heq];exact qN.add k3
 have hS:∀ i:Fin m,
   d8 (fun g:E k=>(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2*b9 g):=by
  intro i
  have p1:Measurable (fun g:E k=>c4 (r i) ⟪u i,X g⟫):=(h9 i).measurable.comp hK
  refine (hX.const_mul (a i)⁻¹).mono'
   (((p1.sub (continuous_const.inner i8).measurable).pow_const 2).mul
    n5.measurable).aestronglyMeasurable
   (a8 fun g=>?_)
  rw[d3,j7 (c7 (d2 _) (g7 g).le)]
  have hle:a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2 ≤
    ∑ j:Fin m,a j*(c4 (r j) ⟪u j,X g⟫ - ⟪u j,g⟫)^2 :=
   u6 (f:=fun j=>a j*(c4 (r j) ⟪u j,X g⟫ - ⟪u j,g⟫)^2)
    (fun j _=>c7 (hF.1 j).le (d2 _)) (c6 i)
  have hle':=b5 hle (x3.mpr (hF.1 i)).le
  rw[<-mul_assoc,inv_mul_cancel₀ (hF.1 i).ne',one_mul] at hle'
  have hle'':=i4 hle' (g7 g).le
  linarith
 have s0:∀ i j:Fin m,
   d8 (fun g:E k=>r6 |h5 (X g) i-h5 (X g) j| * b9 g):=by
  intro i j
  have uK:d7 r6:=by unfold r6;fun_prop
  have sI:∀ l:Fin m,Measurable (fun g:E k=>h5 (X g) l):=fun l=>(hA l).measurable.comp hK
  have t2:∀ l:Fin m,d8 (fun g:E k=>(c4 (r l) ⟪u l,X g⟫)^2*b9 g):=fun l=>by
   have wM:d8 (fun g:E k=>⟪u l,g⟫^2*b9 g) :=
    pG.mono' (((continuous_const.inner i8).pow 2).mul n5).aestronglyMeasurable
     (a8 fun g=>by
      rw[d3,j7 (c7 (d2 _) (g7 g).le)]
      have hcs:⟪u l,g⟫^2<=‖g‖^2:=by
       have h1:=q6 (u l) g
       rw[hF.2.1 l,one_mul] at h1
       nlinarith [v1 ⟪u l,g⟫,f4 ⟪u l,g⟫,n6 g]
      exact i4 hcs (g7 g).le)
   have p1:Measurable (fun g:E k=>c4 (r l) ⟪u l,X g⟫):=(h9 l).measurable.comp hK
   refine (((hS l).add wM).const_mul 2).mono'
    ((p1.pow_const 2).mul n5.measurable).aestronglyMeasurable
    (a8 fun g=>?_)
   rw[d3,j7 (c7 (d2 _) (g7 g).le)]
   have hsq:(c4 (r l) ⟪u l,X g⟫)^2 ≤
     2*((c4 (r l) ⟪u l,X g⟫ - ⟪u l,g⟫)^2+⟪u l,g⟫^2):=by
    nlinarith [d2 (c4 (r l) ⟪u l,X g⟫ - 2*⟪u l,g⟫)]
   show (c4 (r l) ⟪u l,X g⟫)^2*b9 g ≤
    2*((c4 (r l) ⟪u l,X g⟫ - ⟪u l,g⟫)^2*b9 g+⟪u l,g⟫^2*b9 g)
   nlinarith [g7 g]
  let Cij:a3:=|b7 (2*r j)-b7 (2*r i)|
  refine ((o2.const_mul Cij).add (((t2 i).add (t2 j)).const_mul (1/2))).mono'
   ((uK.measurable.comp ((sI i).sub (sI j)).abs).mul n5.measurable).aestronglyMeasurable
   (a8 fun g=>?_)
  rw[d3,j7 (c7 (mG (f4 _)) (g7 g).le)]
  have wI:r6 |h5 (X g) i-h5 (X g) j| ≤ |h5 (X g) i-h5 (X g) j|:=by
   unfold r6;linarith [m3.mpr (neg_nonpos.mpr (f4 (h5 (X g) i-h5 (X g) j)))]
  have hzd:h5 (X g) i-h5 (X g) j=(b7 (2*r j)-b7 (2*r i)) +
    ((c4 (r i) ⟪u i,X g⟫)^2/2-(c4 (r j) ⟪u j,X g⟫)^2/2):=by
   have t3:∀ l,h5 (X g) l=-b7 (2*r l)+b7 (a5 (2*b3)) +
     (c4 (r l) ⟪u l,X g⟫)^2/2:=fun l=>by
    dsimp only[h5,j6,a6]
    rw[z0,
     r9 (g1 L3 (hr l)).ne' (g1 (x3.mpr (e5.mpr (by positivity))) (f9 _)).ne',
     r9 (jB (e5.mpr (by positivity)).ne') (f9 _).ne',
     z0,I9];ring
   rw[t3 i,t3 j];ring
  have wK:|h5 (X g) i-h5 (X g) j| ≤
    Cij+(1/2:a3)*((c4 (r i) ⟪u i,X g⟫)^2+(c4 (r j) ⟪u j,X g⟫)^2):=by
   rw[hzd]
   have h1:=abs_add_le (b7 (2*r j)-b7 (2*r i))
    ((c4 (r i) ⟪u i,X g⟫)^2/2-(c4 (r j) ⟪u j,X g⟫)^2/2)
   have h2:=abs_sub ((c4 (r i) ⟪u i,X g⟫)^2/2) ((c4 (r j) ⟪u j,X g⟫)^2/2)
   rw[j7 (a:=(c4 (r i) ⟪u i,X g⟫)^2/2) (by positivity),
    j7 (a:=(c4 (r j) ⟪u j,X g⟫)^2/2) (by positivity)] at h2
   dsimp only[Cij];linarith
  show r6 |h5 (X g) i-h5 (X g) j| * b9 g ≤
   Cij*b9 g+(1/2:a3)*((c4 (r i) ⟪u i,X g⟫)^2*b9 g +
    (c4 (r j) ⟪u j,X g⟫)^2*b9 g)
  nlinarith [g7 g]
 refine ⟨h7,t1,hδ_nn,vU,X,vQ,vY,vJ,hX,hS,s0,?_⟩
 have vX:∫ g:E k,(∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g =
   (∫ g:E k,h6 (X g)*b9 g)+∫ g:E k,‖S g-g‖^2*b9 g:=by
  have heq:(fun g:E k=>(∑ i:Fin m,a i*(c4 (r i) ⟪u i,X g⟫ - ⟪u i,g⟫)^2)*b9 g) =
    fun g=>h6 (X g)*b9 g+‖S g-g‖^2*b9 g:=by
   ext g;rw[rN g,add_mul]
  rw[heq,integral_add qN k3]
 rw[vX,vR,vW]
 linarith [wE,vN]
lemma aW {m d:a4} {b:Fin m->a3} {v:Fin m->E d}
  (hF:l2 b v) (f:Fin m->a3->a3) (hf:∀ i,o8 (f i)) :
  ∫⁻ t:E d,a9 (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i))<=1:=by
 let T:Fin m->a3->a3:=fun i s=>y6 (f i) a6 s
 let T':Fin m->a3->a3:=fun i s=>f i s/a6 (T i s)
 have h7:∀ i s,c9 (T i) (T' i s) s:=fun i s =>
  L2 (hf i) m0 s
 have h4:∀ i s,0<T' i s:=fun i s=>div_pos ((hf i).pos s) (e6 _)
 let F:E d->E d:=fun t=>∑ i:Fin m,(b i*T i ⟪v i,t⟫) • v i
 let DF:E d->Matrix (Fin d) (Fin d) a3:=fun t=>m8 b v (fun i=>T' i ⟪v i,t⟫)
 have h3:∀ t:E d,(DF t).PosDef:=fun t=>hF.frameMat_posDef fun i=>h4 i _
 have h9:∀ t:E d,K8 F (P0 (DF t)) t:=fun t =>
  V6 b v T T' t (fun i=>h7 i ⟪v i,t⟫)
 have hA:Function.Injective F:=by
  intro t1 t2 ht
  have h0:⟪F t1-F t2,t1-t2⟫=0:=by rw[ht,J0,tC]
  have hN:⟪F t1-F t2,t1-t2⟫ =
    ∑ i:Fin m,b i*(T i ⟪v i,t1⟫ - T i ⟪v i,t2⟫)*(⟪v i,t1⟫ - ⟪v i,t2⟫):=by
   dsimp only[F];rw[<-n1,kB]
   refine b6 rfl fun i _=>by rw[<-sub_smul,d9,M3];ring
  rw[hN] at h0
  have hsm:∀ i,StrictMono (T i):=fun i=>S7 (hf i) m0
  have hnn:∀ i,0<=b i*(T i ⟪v i,t1⟫ - T i ⟪v i,t2⟫)*(⟪v i,t1⟫ - ⟪v i,t2⟫):=fun i=>by
   rcases le_total ⟪v i,t1⟫ ⟪v i,t2⟫ with hle | hle
   ·exact sM
     (T6 (hF.1 i).le (cA.mpr ((hsm i).monotone hle))) (cA.mpr hle)
   ·exact c7 (c7 (hF.1 i).le (L9.mpr ((hsm i).monotone hle))) (L9.mpr hle)
  have hL:∀ i,⟪v i,t1⟫=⟪v i,t2⟫:=fun i=>by
   have hi0:=(A5 fun j _=>hnn j).mp h0 i (c6 i)
   by_contra hne
   rcases lt_or_gt_of_ne hne with hlt | hgt
   ·have:0<b i*(T i ⟪v i,t1⟫ - T i ⟪v i,t2⟫)*(⟪v i,t1⟫ - ⟪v i,t2⟫) :=
     mul_pos_of_neg_of_neg (eK (hF.1 i) (sub_neg.mpr (hsm i hlt))) (sub_neg.mpr hlt)
    linarith
   ·have:0<b i*(T i ⟪v i,t1⟫ - T i ⟪v i,t2⟫)*(⟪v i,t1⟫ - ⟪v i,t2⟫) :=
     g1 (g1 (hF.1 i) (I7.mpr (hsm i hgt))) (I7.mpr hgt)
    linarith
  have hB:‖t1-t2‖^2=0:=by
   rw[<-hF.sum_sq_inner (t1-t2)]
   refine R9 fun i _=>by rw[M3,hL i,J0,T5 C4,p7]
  exact fH.mp (aP.mp (O7.mp hB))
 have hpt:∀ t:E d,∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)<=b9 (F t)*(DF t).det:=by
  intro t
  let z:Fin m->a3:=fun i=>b7 (T' i ⟪v i,t⟫)
  have hC:DF t=m8 b v (fun i=>a7 (z i)):=by
   dsimp only[DF,z];congr 1;ext i;exact (jE (h4 i _)).symm
  have hR:0<=(∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2) - ‖F t‖^2:=by
   have h1:‖F t‖^2=∑ i:Fin m,b i*T i ⟪v i,t⟫*⟪v i,F t⟫:=by
    rw[<-g6]
    change ⟪∑ i:Fin m,(b i*T i ⟪v i,t⟫) • v i,F t⟫=_
    rw[kB];refine b6 rfl fun i _=>d9 _ _ _
   have h2:0<=∑ i:Fin m,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 :=
    k9 fun i _=>c7 (hF.1 i).le (d2 _)
   have hQ:∑ i:Fin m,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 =
     (∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2)-2*(∑ i:Fin m,b i*T i ⟪v i,t⟫*⟪v i,F t⟫) +
     ∑ i:Fin m,b i*⟪v i,F t⟫^2:=by
    have hq:∀ i,b i*(T i ⟪v i,t⟫ - ⟪v i,F t⟫)^2 =
      b i*(T i ⟪v i,t⟫)^2-2*(b i*T i ⟪v i,t⟫*⟪v i,F t⟫)+b i*⟪v i,F t⟫^2:=fun i=>by ring
    simp_rw[hq,g4,n1,<-f3]
   rw[hQ,<-h1,hF.sum_sq_inner (F t)] at h2;linarith
  have h5:0<∏ i:Fin m,(f i ⟪v i,t⟫)^(b i) :=
   z5 fun i _=>k8 ((hf i).pos _) _
  have h6:0<b9 (F t)*(DF t).det:=g1 (g7 _) (h3 t).det_pos
  rw[<-vB h5 h6]
  rw[gU fun i _=>(k8 ((hf i).pos _) _).ne',
   r9 (g7 _).ne' (h3 t).det_pos.ne',
   V7,r9 (jA (x3.mpr (e5.mpr (by positivity))) d).ne' (f9 _).ne',
   bY,z0,I9,hC]
  have hJ:=Q0 hF z
  unfold u9 at hJ
  have hP:∑ i:Fin m,b i*z i =
    (∑ i:Fin m,b i*b7 (f i ⟪v i,t⟫))+(d:a3)*b7 (a5 (2*b3)) +
     (1/2:a3)*∑ i:Fin m,b i*(T i ⟪v i,t⟫)^2:=by
   have hM:∀ i,z i=b7 (f i ⟪v i,t⟫)+b7 (a5 (2*b3))+(T i ⟪v i,t⟫)^2/2:=fun i=>by
    dsimp only[z,T',a6]
    rw[bZ ((hf i).pos _).ne' (by positivity),
     r9 (jB (e5.mpr (by positivity)).ne') (f9 _).ne',
     z0,I9];ring
   simp_rw[hM]
   have hq:∀ i,b i*(b7 (f i ⟪v i,t⟫)+b7 (a5 (2*b3))+(T i ⟪v i,t⟫)^2/2) =
     b i*b7 (f i ⟪v i,t⟫)+b i*b7 (a5 (2*b3)) +
      (1/2:a3)*(b i*(T i ⟪v i,t⟫)^2):=fun i=>by ring
   simp_rw[hq,g4,<-q1,<-f3,hF.sum_weights]
  have h8:∑ i:Fin m,b7 ((f i ⟪v i,t⟫)^(b i))=∑ i:Fin m,b i*b7 (f i ⟪v i,t⟫) :=
   b6 rfl fun i _=>gT ((hf i).pos _) _
  rw[h8]
  linarith
 calc
  ∫⁻ t:E d,a9 (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i))
   ≤ ∫⁻ t:E d,a9 (DF t).det*a9 (b9 (F t)):=by
    refine nM fun t=>?_
    rw[<-l1 (h3 t).det_pos.le,s4 (DF t).det]
    exact n4 (hpt t)
  _=∫⁻ y in F '' A9,a9 (b9 y):=by
    have hK:=F5 volume v9.univ
     (fun t _=>(h9 t).hasFDerivWithinAt) hA.injOn (fun y=>a9 (b9 y))
    rw[T9] at hK
    rw[hK]
    refine bW fun t=>?_
    rw[eF,g8 (h3 t).det_pos]
  _<=∫⁻ y:E d,a9 (b9 y):=setLIntegral_le_lintegral _ _
  _=1:=dQ
theorem iH {m d:a4} {b:Fin m->a3} {v:Fin m->E d}
  (hF:l2 b v) (f:Fin m->a3->a3)
  (h2:∀ i,d7 (f i)) (hnn:∀ i s,0<=f i s) (h3:∀ i,d8 (f i)) :
  ∫⁻ t:E d,a9 (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)) ≤
   a9 (∏ i:Fin m,(∫ s:a3,f i s)^(b i)):=by
 have h7:∀ ε:a3,0<ε →
   ∫⁻ t:E d,a9 (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i)) ≤
    a9 (∏ i:Fin m,((∫ s:a3,f i s)+ε)^(b i)):=by
  intro ε hε
  let I:Fin m->a3:=fun i=>(∫ s:a3,f i s)+ε
  have h4:∀ i,0<I i:=fun i=>jO (integral_nonneg (hnn i)) hε
  let g:Fin m->a3->a3:=fun i s=>(f i s+ε*a6 s)/I i
  have h5:∀ i,o8 (g i):=fun i =>
   ⟨((h2 i).add (continuous_const.mul g5)).div_const (I i),
   fun s=>div_pos (jO (hnn i s) (g1 hε (e6 s))) (h4 i),
   ((h3 i).add (m4.const_mul ε)).div_const (I i),
   by
      dsimp only[g,I];rw[lI,integral_add (h3 i) (m4.const_mul ε),
      f7,u4,m2,div_self (h4 i).ne']⟩
  have hBL:=aW hF g h5
  have h6:0<∏ i:Fin m,(I i)^(b i):=z5 fun i _=>k8 (h4 i) _
  calc
   ∫⁻ t:E d,a9 (∏ i:Fin m,(f i ⟪v i,t⟫)^(b i))
    ≤ ∫⁻ t:E d,a9 ((∏ i:Fin m,(I i)^(b i))*∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)):=by
     refine nM fun t=>n4 ?_
     rw[<-gY]
     refine C8 (fun i _=>C0 (hnn i _) _) fun i _=>?_
     have h1:(I i)^(b i)*(g i ⟪v i,t⟫)^(b i)=(f i ⟪v i,t⟫+ε*a6 ⟪v i,t⟫)^(b i):=by
      rw[<-sW (h4 i).le ((h5 i).pos _).le]
      congr 1;dsimp only[g];field_simp[(h4 i).ne']
     rw[h1]
     exact D9 (hnn i _) (by linarith [g1 hε (e6 ⟪v i,t⟫)]) (hF.1 i).le
   _=a9 (∏ i:Fin m,(I i)^(b i))*∫⁻ t:E d,a9 (∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)):=by
     have hpt:∀ t,a9 ((∏ i:Fin m,(I i)^(b i))*∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)) =
       a9 (∏ i:Fin m,(I i)^(b i))*a9 (∏ i:Fin m,(g i ⟪v i,t⟫)^(b i)) :=
      fun t=>l1 h6.le
     simp_rw[hpt,fJ _ _ D4]
   _<=a9 (∏ i:Fin m,(I i)^(b i))*1:=b5 hBL bot_le
   _=a9 (∏ i:Fin m,((∫ s:a3,f i s)+ε)^(b i)):=by rw[m2]
 have h8:Tendsto (fun ε:a3=>a9 (∏ i:Fin m,((∫ s:a3,f i s)+ε)^(b i)))
   (𝓝[>] 0) (𝓝 (a9 (∏ i:Fin m,(∫ s:a3,f i s)^(b i)))):=by
  have hc:d7 (fun ε:a3=>∏ i:Fin m,((∫ s:a3,f i s)+ε)^(b i)) :=
   W0 _ fun i _ =>
    (continuous_const.add i8).rpow_const fun _=>Or.inr (hF.1 i).le
  have h0:(∏ i:Fin m,((∫ s:a3,f i s)+0)^(b i))=∏ i:Fin m,(∫ s:a3,f i s)^(b i):=by
   simp
  have ht1:Tendsto (fun ε:a3=>∏ i:Fin m,((∫ s:a3,f i s)+ε)^(b i)) (𝓝[>] 0)
    (𝓝 (∏ i:Fin m,(∫ s:a3,f i s)^(b i))) :=
   h0 ▸ (hc.tendsto 0).mono_left V9
  exact (ENNReal.continuous_ofReal.tendsto _).comp ht1
 exact ge_of_tendsto h8 (eventually_nhdsWithin_of_forall fun ε hε=>h7 ε hε)
def N7 {k:a4} (w:E k):E k →ₗ[a3] E k :=
 {toFun:=fun x=>x-(2*⟪w,x⟫ / ‖w‖^2) • w
  map_add':=fun x y=>by rw[I1];module
  map_smul':=fun c x=>by
   rw[j8];simp only[RingHom.id_apply]
   have:(2*(c*⟪w,x⟫) / ‖w‖^2) • w=c • ((2*⟪w,x⟫ / ‖w‖^2) • w):=by
    rw[F1];congr 1;ring
   rw[this,smul_sub] }
lemma gB {k:a4} (w:E k) (hw:w≠0):Function.Involutive (N7 w):=by
 intro x
 have hnw:‖w‖^2≠0:=(v8 (l6.mpr hw)).ne'
 dsimp only[N7,W1,dC]
 rw[M3,j8,g6]
 have h0:2*(⟪w,x⟫ - 2*⟪w,x⟫ / ‖w‖^2*‖w‖^2) / ‖w‖^2=-(2*⟪w,x⟫ / ‖w‖^2):=by
  field_simp[hnw];ring
 rw[h0,neg_smul,sub_neg_eq_add,sub_add_cancel]
lemma lT {k:a4} (w:E k) (hw:w≠0) (x:E k):‖N7 w x‖=‖x‖:=by
 have hnw:‖w‖^2≠0:=(v8 (l6.mpr hw)).ne'
 have hsq:‖N7 w x‖^2=‖x‖^2:=by
  dsimp only[N7,W1,dC]
  rw[O4,G4,t7,d3,v1,
   Y2,j3 w x]
  field_simp[hnw];ring
 nlinarith [n6 (N7 w x),n6 x]
def pN {k:a4} (w:E k) (hw:w≠0):E k ≃ₗᵢ[a3] E k :=
 {toLinearEquiv:=LinearEquiv.ofInvolutive (N7 w) (gB w hw)
  norm_map':=lT w hw }
lemma gG {k:a4} (w:E k) (hw:w≠0) (x:E k) :
  pN w hw x=x-(2*⟪w,x⟫ / ‖w‖^2) • w:=rfl
lemma H9 {k:a4} {e u:E k} (he:‖e‖=1) (hu:‖u‖=1) :
  ∃ U:E k ≃ₗᵢ[a3] E k,U e=u∧∀ z:E k,⟪e,z⟫=0->⟪u,z⟫=0->U z=z:=by
 by_cases heu:u=e
 ·subst heu;exact ⟨LinearIsometryEquiv.refl a3 (E k),rfl,fun _ _ _=>rfl⟩
 ·have hw:u-e≠0:=sub_ne_zero.mpr heu
  refine ⟨pN (u-e) hw,?_,?_⟩
  ·rw[gG]
   have hnw:‖u-e‖^2=2-2*⟪u,e⟫:=by
    rw[O4,hu,he];ring
   have h1:‖u-e‖^2≠0:=(v8 (l6.mpr hw)).ne'
   have hin:⟪u-e,e⟫=⟪u,e⟫ - 1:=by
    rw[dL,g6,he];ring
   have h0:2*⟪u-e,e⟫ / ‖u-e‖^2=-1:=by
    rw[div_eq_iff h1,hin,hnw];ring
   rw[h0,neg_one_smul,sub_neg_eq_add,hW]
  ·intro z hze hzu
   rw[gG,dL,hzu,hze,J0,p7,fF,zero_smul,sub_zero]
lemma nY {k:a4} (u:E k) (hu:‖u‖=1) (f:a3->a3) :
  ∫ g:E k,f ⟪u,g⟫*b9 g=∫ s:a3,f s*a6 s:=by
 have hk:1<=k:=by
  by_contra h0;push_neg at h0
  have hk0:k=0:=by omega
  subst hk0
  have:u=0:=dY _ _
  rw[this,kD] at hu;norm_num at hu
 cases k with
 | zero=>omega
 | succ k' =>
  let e0:E (k'+1):=e7 0 1
  have he0:‖e0‖=1:=by simp[e0,Z1]
  obtain ⟨U,hUe,_⟩:=H9 he0 hu
  have h5:w6 U volume volume:=s9 U
  rw[<-h5.integral_comp U.toHomeomorph.measurableEmbedding (fun g:E (k'+1)=>f ⟪u,g⟫*b9 g)]
  have h2:(fun g:E (k'+1)=>f ⟪u,U g⟫*b9 (U g)) =
    fun g=>f (g 0)*b9 g:=by
   ext g
   rw[cZ U g,<-hUe,U.inner_map_map,f2]
   simp
  rw[h2]
  have h1:=u5 (Fin (k'+1))
  rw[<-h1.integral_comp (p9 2 (Fin (k'+1)->a3)).measurableEmbedding
   (fun g:E (k'+1)=>f (g 0)*b9 g)]
  let e:=m6 (fun _:Fin (k'+1)=>a3) 0
  have h3:=q5 (fun _:Fin (k'+1)=>a3) 0
  rw[<-h3.symm.integral_comp e.symm.measurableEmbedding]
  have h4:(fun p:a3 × (Fin k'->a3) =>
    f ((e4 2 (e.symm p)).ofLp 0)*b9 (e4 2 (e.symm p))) =
    fun p=>(f p.1*a6 p.1)*c5 k' p.2:=by
   ext ⟨s,x'⟩;dsimp only[e,b9,cS]
   rw[k1,dX,o3];ring
  rw[h4,y5,qM (f:=fun s=>f s*a6 s) (g:=c5 k'),X1 k',m2]
lemma z7 {k:a4} (u:E k) (hu:‖u‖=1) :
  ∫ g:E k,a7 (-(⟪u,g⟫^2)/3)*b9 g=a5 (3/5):=by
 have h1:=nY u hu (fun s=>a7 (-(s^2)/3))
 rw[h1]
 have heq:(fun s:a3=>a7 (-(s^2)/3)*a6 s) =
   fun s=>a7 (-(1/3:a3)*s^2)*a6 s:=by ext s;congr 2;ring
 rw[heq,L7 (by norm_num)]
 have h53:1+2*(1/3:a3)=5/3:=by ring
 rw[h53,Q1 (by norm_num:(0:a3)<=5),Q1 (by norm_num:(0:a3)<=3),one_div_div]
lemma Q3 {k:a4} (u v:E k) (hu:‖u‖=1) (hv:‖v‖=1) :
  ∫ g:E k,a7 (-(⟪u,g⟫^2+⟪v,g⟫^2)/6)*b9 g =
   3/a5 (16 - ⟪u,v⟫^2):=by
 let ρ:a3:=⟪u,v⟫
 have hρ2:ρ^2<=1:=by
  have h1:=q6 u v
  rw[hu,hv,m2] at h1
  nlinarith [v1 ρ,f4 ρ]
 have hk:1<=k:=by
  by_contra h0;push_neg at h0
  have hk0:k=0:=by omega
  subst hk0;have:u=0:=dY _ _;rw[this,kD] at hu;norm_num at hu
 cases k with
 | zero=>omega
 | succ k' =>
  let e0:E (k'+1):=e7 0 1
  have he0:‖e0‖=1:=by simp[e0,Z1]
  obtain ⟨U1,hC,_⟩:=H9 he0 hu
  let v':E (k'+1):=U1.symm v
  have hB:‖v'‖=1:=by simp[v',hv]
  have hJ:v' 0=ρ:=by
   have h1:⟪e0,v'⟫=v' 0:=by simp[e0,f2]
   rw[<-h1];dsimp only[v'];rw[<-U1.inner_map_map,fO,hC]
  let h3:E (k'+1):=v' - ρ • e0
  have h8:⟪e0,h3⟫=0:=by
   dsimp only[h3];rw[M3,j8,g6,he0,
    show ⟪e0,v'⟫=ρ by simpa[e0,f2] using hJ];ring
  have h5:‖h3‖^2=1 - ρ^2:=by
   dsimp only[h3];rw[O4,G4,t7,d3,v1,hB,he0,
    Y2,j3 e0 v',
    show ⟪e0,v'⟫=ρ by simpa[e0,f2] using hJ];ring
  by_cases hvp0:h3=0
  ·
   have hρ_eq1:ρ^2=1:=by rw[hvp0,kD,T5 C4] at h5;linarith
   have hX:v=ρ • u:=by
    have:v'=ρ • e0:=fH.mp hvp0
    calc
     v=U1 v':=(U1.apply_symm_apply v).symm
     _=U1 (ρ • e0):=by rw[this]
     _=ρ • U1 e0:=aA U1 ρ e0
     _=ρ • u:=by rw[hC]
   have oJ:(fun g:E (k'+1)=>a7 (-(⟪u,g⟫^2+⟪v,g⟫^2)/6)*b9 g) =
     fun g=>a7 (-(⟪u,g⟫^2)/3)*b9 g:=by
    ext g;rw[hX,d9,t7,hρ_eq1,one_mul];congr 2;ring
   rw[oJ,z7 u hu,hρ_eq1]
   have h15:(16:a3)-1=15:=by ring
   rw[h15,Q1 (by norm_num:(0:a3)<=3)]
   have hQ:a5 15=a5 3*a5 5:=by
    rw[<-E2 (by norm_num:(0:a3)<=3)];norm_num
   rw[hQ]
   have hs3:a5 3≠0:=(e5.mpr (by norm_num)).ne'
   have hs5:a5 5≠0:=(e5.mpr (by norm_num)).ne'
   field_simp[hs3,hs5];rw[i7 (by norm_num:(0:a3)<=3)]
  ·
   cases k' with
   | zero =>
    exfalso;apply hvp0;ext j
    rw[Fin.eq_zero j]
    have:⟪e0,h3⟫=h3 0:=by simp[e0,f2]
    simp only[PiLp.zero_apply];linarith
   | succ k'' =>
    let e1:E (k''+2):=e7 1 1
    have he1:‖e1‖=1:=by simp[e1,Z1]
    have o9:⟪e0,e1⟫=0:=by simp[e0,e1,f2,H3]
    let s:a3:=a5 (1 - ρ^2)
    have hF:‖h3‖=s:=by
     have:‖h3‖^2=s^2:=by rw[h5,i7 (by linarith)]
     nlinarith [n6 h3,g9 (1 - ρ^2)]
    have h7:0<s:=hF ▸ l6.mpr hvp0
    let h4:E (k''+2):=s⁻¹ • h3
    have h6:‖h4‖=1:=by
     dsimp only[h4];rw[G4,d3,g8 (x3.mpr h7),hF,inv_mul_cancel₀ h7.ne']
    have h9:⟪e0,h4⟫=0:=by dsimp only[h4];rw[j8,h8,p7]
    obtain ⟨U2,hT,hP⟩:=H9 he1 h6
    have hU:U2 e0=e0:=hP e0 (by rw[j3];exact o9) (by rw[j3];exact h9)
    let U:E (k''+2) ≃ₗᵢ[a3] E (k''+2):=U2.trans U1
    have hY:U e0=u:=by simp[U,hU,hC]
    have kZ:U e1=U1 h4:=by simp[U,hT]
    have l0:=s9 U
    rw[<-l0.integral_comp U.toHomeomorph.measurableEmbedding
     (fun g:E (k''+2)=>a7 (-(⟪u,g⟫^2+⟪v,g⟫^2)/6)*b9 g)]
    have hL:(fun g:E (k''+2)=>a7 (-(⟪u,U g⟫^2+⟪v,U g⟫^2)/6)*b9 (U g)) =
      fun g=>a7 (-((g 0)^2+(ρ*g 0+s*g 1)^2)/6)*b9 g:=by
     ext g
     rw[cZ U g]
     have h1:⟪u,U g⟫=g 0:=by
      rw[<-hY,U.inner_map_map];simp[e0,f2]
     have h2:⟪v,U g⟫=ρ*g 0+s*g 1:=by
      have hS:v'=ρ • e0+s • h4:=by
       dsimp only[h4,h3]
       rw[F1,mul_inv_cancel₀ h7.ne',W9,hW]
      have p2:v=ρ • U e0+s • U e1:=by
       calc
        v=U1 v':=(U1.apply_symm_apply v).symm
        _=U1 (ρ • e0+s • h4):=by rw[hS]
        _=ρ • U1 e0+s • U1 h4:=by rw[map_add,aA,aA]
        _=ρ • U e0+s • U e1:=by rw[hY,hC,kZ]
      rw[p2,T7,d9,d9,
       U.inner_map_map,U.inner_map_map]
      simp[e0,e1,f2]
     rw[h1,h2]
    rw[hL]
    have hA:=u5 (Fin (k''+2))
    rw[<-hA.integral_comp (p9 2 (Fin (k''+2)->a3)).measurableEmbedding
     (fun g:E (k''+2)=>a7 (-((g 0)^2+(ρ*g 0+s*g 1)^2)/6)*b9 g)]
    let eA:=m6 (fun _:Fin (k''+2)=>a3) 0
    let eB:=m6 (fun _:Fin (k''+1)=>a3) 0
    have kA:=q5 (fun _:Fin (k''+2)=>a3) 0
    have p1:=q5 (fun _:Fin (k''+1)=>a3) 0
    rw[<-kA.symm.integral_comp eA.symm.measurableEmbedding]
    have hK:(fun p:a3 × (Fin (k''+1)->a3) =>
      a7 (-(((e4 2 (eA.symm p)).ofLp 0)^2 +
       (ρ*(e4 2 (eA.symm p)).ofLp 0+s*(e4 2 (eA.symm p)).ofLp 1)^2)/6) *
       b9 (e4 2 (eA.symm p))) =
      fun p=>a7 (-(p.1^2+(ρ*p.1+s*p.2 0)^2)/6)*(a6 p.1*c5 (k''+1) p.2):=by
     ext ⟨x,z⟩;dsimp only[eA,b9,cS]
     rw[k1,dX,show (1:Fin (k''+2))=Fin.succ 0 from rfl,
      Fin.cons_succ,o3]
    rw[hK]
    have hR:d8 (fun p:a3 × (Fin (k''+1)->a3) =>
      a7 (-(p.1^2+(ρ*p.1+s*p.2 0)^2)/6)*(a6 p.1*c5 (k''+1) p.2)):=by
     have mT:d7 (fun p:a3 × (Fin (k''+1)->a3) =>
       a7 (-(p.1^2+(ρ*p.1+s*p.2 0)^2)/6)):=by fun_prop
     have hcA:d7 (fun p:a3 × (Fin (k''+1)->a3) =>
       a7 (-(p.1^2+(ρ*p.1+s*p.2 0)^2)/6)*(a6 p.1*c5 (k''+1) p.2)) :=
      mT.mul ((g5.comp F4).mul ((n8 (k''+1)).comp w5))
     refine (m4.mul_prod (G8 (k''+1))).mono' hcA.aestronglyMeasurable
      (a8 fun ⟨x,z⟩=>?_)
     dsimp only
     rw[d3,g8 (g1 (f9 _) (g1 (e6 x) (i9 (k''+1) z)))]
     have k3:a7 (-(x^2+(ρ*x+s*z 0)^2)/6)<=1 :=
      m3.mpr (by nlinarith [d2 x,d2 (ρ*x+s*z 0)])
     exact mul_le_of_le_one_left (g1 (e6 x) (i9 (k''+1) z)).le k3
    rw[y5,integral_prod _ hR]
    have hM:∀ x:a3,
      ∫ z:Fin (k''+1)->a3,a7 (-(x^2+(ρ*x+s*z 0)^2)/6) *
       (a6 x*c5 (k''+1) z) =
      (∫ y:a3,a7 (-(x^2+(ρ*x+s*y)^2)/6)*a6 y)*a6 x:=fun x=>by
     rw[<-p1.symm.integral_comp eB.symm.measurableEmbedding]
     have hN:(fun q:a3 × (Fin k''->a3) =>
       a7 (-(x^2+(ρ*x+s*eB.symm q 0)^2)/6) *
        (a6 x*c5 (k''+1) (eB.symm q))) =
       fun q=>(a7 (-(x^2+(ρ*x+s*q.1)^2)/6)*a6 q.1*a6 x) *
        c5 k'' q.2:=by
      ext ⟨y,z'⟩;dsimp only[eB]
      rw[k1,dX,o3];ring
     rw[hN,y5,
      qM (f:=fun y=>a7 (-(x^2+(ρ*x+s*y)^2)/6)*a6 y*a6 x)
       (g:=c5 k''),
      X1 k'',m2,cB]
    simp_rw[hM]
    exact cK hρ2
def dU:a3:=a5 (3/5)
def Z5 (A B s:a3):a3 :=
 dU*(1-s)/((16-s)*(2/9+2/(3*a7 1)*(2-A - B)))
lemma t0 {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (i:Fin m) :
  ∑ j∈b4.erase i,a i*a j*⟪u i,u j⟫^2=a i*(1-a i):=by
 have h1:=hF.sum_sq_inner (u i)
 rw[hF.2.1 i,O0,<-y3 _ _ (c6 i),
  g6,hF.2.1 i,O0,O0,m2] at h1
 have h2:∑ j∈b4.erase i,a j*⟪u j,u i⟫^2=1-a i:=by linarith
 calc
  ∑ j∈b4.erase i,a i*a j*⟪u i,u j⟫^2
   = a i*∑ j∈b4.erase i,a j*⟪u j,u i⟫^2:=by
    rw[f3];refine b6 rfl fun j _=>by rw[j3 (u i) (u j)];ring
  _=a i*(1-a i):=by rw[h2]
lemma lU {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (i:Fin m):a i<=1:=by
 have h:=t0 hF i
 have hnn:0<=∑ j∈b4.erase i,a i*a j*⟪u i,u j⟫^2 :=
  k9 fun j _=>c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _)
 nlinarith [hF.1 i]
lemma nZ {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (v:Fin m->a3) :
  ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   a i*a j*⟪u i,u j⟫^2*(v i-v j)^2<=∑ i:Fin m,a i*(v i)^2:=by
 have hJ:2*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
   ∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2:=by
  let f:Fin m->Fin m->a3:=fun i j=>a i*a j*⟪u i,u j⟫^2*(v i-v j)^2
  have h5:∀ i,f i i=0:=fun i=>by simp[f]
  have h0:∀ i j,f j i=f i j:=fun i j=>by dsimp only[f];rw[j3];ring
  have h8:∀ i:Fin m,∑ j:Fin m,f i j =
    (∑ j∈b4.filter (fun j:Fin m=>i<j),f i j) +
    (∑ j∈b4.filter (fun j:Fin m=>j< i),f i j):=by
   intro i
   have h7:J2 (b4.filter fun j:Fin m=>i<j)
     (b4.filter fun j:Fin m=>j< i):=by
    rw[S3];intro j _ h1 h2;exact lt_asymm h1 h2
   rw[<-cW h7]
   have h4:(b4.filter fun j:Fin m=>i<j) ∪
     (b4.filter fun j:Fin m=>j< i)=b4.erase i:=by
    ext j;simp only[Y1,c8,c6,hE,
     p5,and_true,fW,or_comm]
   rw[h4,<-y3 _ _ (c6 i),h5,fG]
  have h6:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>j< i),f i j =
    ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),f i j:=by
   simp_rw[O6];rw[u8]
   refine b6 rfl fun i _=>b6 rfl fun j _=>by
    by_cases h:i<j <;> simp[h,h0]
  change 2*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),f i j=∑ i:Fin m,∑ j:Fin m,f i j
  simp_rw[h8,g4,h6];ring
 have hexp:∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
   2*(∑ i:Fin m,a i*(v i)^2) -
   2*∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2:=by
  have h1:∀ i j:Fin m,a i*a j*⟪u i,u j⟫^2*(v i-v j)^2 =
    a i*(v i)^2*(a j*⟪u j,u i⟫^2)+a j*(v j)^2*(a i*⟪u i,u j⟫^2) -
    2*(a i*v i*(a j*v j)*⟪u i,u j⟫^2):=fun i j=>by rw[j3 (u j) (u i)];ring
  simp_rw[h1,n1,g4,<-f3]
  have hA:∑ i:Fin m,a i*(v i)^2*∑ j:Fin m,a j*⟪u j,u i⟫^2=∑ i:Fin m,a i*(v i)^2 :=
   b6 rfl fun i _=>by rw[hF.sum_sq_inner (u i),hF.2.1 i,O0,m2]
  have hB:∑ i:Fin m,∑ j:Fin m,a j*(v j)^2*(a i*⟪u i,u j⟫^2)=∑ j:Fin m,a j*(v j)^2:=by
   rw[u8];refine b6 rfl fun j _=>?_
   rw[<-f3,hF.sum_sq_inner (u j),hF.2.1 j,O0,m2]
  have hC:∑ i:Fin m,∑ j:Fin m,a i*v i*(a j*v j)*⟪u i,u j⟫^2 =
    ∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2:=by
   have hsq:∀ i j:Fin m,⟪u i,u j⟫^2=∑ r:Fin k,∑ c:Fin k,(u i r*u i c)*(u j r*u j c):=fun i j=>by
    rw[q4,sq]
    simp only[o1,F9]
    rw[q1]
    refine b6 rfl fun r _=>?_
    rw[f3];refine b6 rfl fun c _=>by ring
   calc
    ∑ i:Fin m,∑ j:Fin m,a i*v i*(a j*v j)*⟪u i,u j⟫^2
     = ∑ i:Fin m,∑ j:Fin m,∑ r:Fin k,∑ c:Fin k,
       (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=by
      refine b6 rfl fun i _=>b6 rfl fun j _=>?_
      rw[hsq i j,f3];refine b6 rfl fun r _=>?_
      rw[f3];refine b6 rfl fun c _=>by ring
    _=∑ r:Fin k,∑ c:Fin k,∑ i:Fin m,∑ j:Fin m,
       (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=by
      have h3:∀ i:Fin m,∑ j:Fin m,∑ r:Fin k,∑ c:Fin k,
        (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)) =
        ∑ r:Fin k,∑ c:Fin k,∑ j:Fin m,
         (a i*v i*(u i r*u i c))*(a j*v j*(u j r*u j c)):=fun i=>by
       rw[u8];refine b6 rfl fun r _=>u8
      simp_rw[h3]
      rw[u8];refine b6 rfl fun r _=>u8
    _=_:=by
      refine b6 rfl fun r _=>b6 rfl fun c _=>?_
      rw[sq,q1];refine b6 rfl fun i _=>(f3 _ _ _).symm
  rw[hA,hB,hC];ring
 have h9:0<=∑ r:Fin k,∑ c:Fin k,(∑ i:Fin m,a i*v i*(u i r*u i c))^2 :=
  k9 fun _ _=>k9 fun _ _=>d2 _
 linarith
lemma eG {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (b:Fin m->a3) (hb:∀ i,0<b i) (v:Fin m->a3) :
  ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   a i*a j*⟪u i,u j⟫^2 *
    (a5 (min (b i) (b j)/b i)*v i-a5 (min (b i) (b j)/b j)*v j)^2 ≤
   ∑ i:Fin m,a i*(v i)^2:=by
 by_cases hm:(b4:Finset (Fin m)).Nonempty
 ·let Bmax:a3:=b4.sup' hm b
  have h9:0<Bmax:=e8 (hb (Classical.choose hm)) (M9 b (Classical.choose_spec hm))
  let vx:a3->Fin m->a3:=fun x i=>if x<=b i then v i/a5 (b i) else 0
  have h7:∀ l:Fin m,Measurable (fun x:a3=>vx x l):=fun l=>by
   dsimp only[vx];exact Measurable.ite L5 w4 w4
  have h4:∀ i j:Fin m,w7 (fun x=>(vx x i-vx x j)^2) volume 0 Bmax:=fun i j=>by
   have hL:Measurable (fun x=>(vx x i-vx x j)^2) :=
    ((h7 i).sub (h7 j)).pow_const 2
   have hbd:∀ x,|(vx x i-vx x j)^2| ≤ (|v i/a5 (b i)| + |v j/a5 (b j)|)^2:=fun x=>by
    rw[j7 (d2 _),<-v1 (vx x i-vx x j)]
    refine eS (by linarith [f4 (vx x i-vx x j),f4 (v i/a5 (b i)),f4 (v j/a5 (b j))]) ?_
    have hi:|vx x i| ≤ |v i/a5 (b i)|:=by dsimp only[vx];split_ifs <;> simp[f4]
    have hj:|vx x j| ≤ |v j/a5 (b j)|:=by dsimp only[vx];split_ifs <;> simp[f4]
    linarith [abs_sub (vx x i) (vx x j)]
   exact (uU (c:=(|v i/a5 (b i)| + |v j/a5 (b j)|)^2)).mono_fun'
    hL.aestronglyMeasurable (a8 fun x=>by simpa[d3] using hbd x)
  have h3:∀ i:Fin m,w7 (fun x=>(vx x i)^2) volume 0 Bmax:=fun i=>by
   refine (uU (c:=(v i/a5 (b i))^2)).mono_fun'
    ((h7 i).pow_const 2).aestronglyMeasurable (a8 fun x=>?_)
   dsimp only;rw[d3,j7 (d2 _)]
   dsimp only[vx];split_ifs
   ·exact lE
   ·simpa only[T5 C4] using d2 (v i/a5 (b i))
  have hK:∀ i:Fin m,∫ x in (0:a3)..Bmax,(vx x i)^2=(v i)^2:=fun i=>by
   have h8:b i<=Bmax:=M9 b (c6 i)
   rw[<-q0
    ((h3 i).mono_set (G0 oU (T8.mpr (Or.inl ⟨(hb i).le,h8⟩))))
    ((h3 i).mono_set (G0 (T8.mpr (Or.inl ⟨(hb i).le,h8⟩)) fX))]
   have h1:∫ x in (0:a3)..b i,(vx x i)^2=(v i)^2:=by
    have h5:oV (fun x=>(vx x i)^2) (fun _=>(v i/a5 (b i))^2) (gS 0 (b i)) :=
     fun x hx=>by dsimp only[vx];rw[E4 hx.2]
    rw[g3 (hb i).le,B2 measurableSet_Ioc h5,
     dH,l3,Q5,qC,
     m1 (by linarith [hb i]),sub_zero,T0,i7 (hb i).le]
    field_simp[(hb i).ne']
   have h2:∫ x in b i..Bmax,(vx x i)^2=0:=by
    have h5:oV (fun x=>(vx x i)^2) (fun _=>(0:a3)) (gS (b i) Bmax) :=
     fun x hx=>by dsimp only[vx];rw[A0 (not_le.mpr hx.1)];simp
    rw[g3 h8,B2 measurableSet_Ioc h5,integral_zero]
   rw[h1,h2,N3]
  have hJ:∀ i j:Fin m,
    (a5 (min (b i) (b j)/b i)*v i-a5 (min (b i) (b j)/b j)*v j)^2 ≤
     ∫ x in (0:a3)..Bmax,(vx x i-vx x j)^2:=fun i j=>by
   let m_ij:=min (b i) (b j)
   have h0:0< m_ij:=lt_min (hb i) (hb j)
   have hC:m_ij<=Bmax:=f8 (G6 _ _) (M9 b (c6 i))
   rw[<-q0
    ((h4 i j).mono_set (G0 oU (T8.mpr (Or.inl ⟨h0.le,hC⟩))))
    ((h4 i j).mono_set (G0 (T8.mpr (Or.inl ⟨h0.le,hC⟩)) fX))]
   have h1:∫ x in (0:a3)..m_ij,(vx x i-vx x j)^2 =
     (a5 (m_ij/b i)*v i-a5 (m_ij/b j)*v j)^2:=by
    have h5:oV (fun x=>(vx x i-vx x j)^2)
      (fun _=>(v i/a5 (b i)-v j/a5 (b j))^2) (gS 0 m_ij) :=
     fun x hx=>by
      dsimp only[vx]
      rw[E4 (f8 hx.2 (G6 _ _)),E4 (f8 hx.2 (R2 _ _))]
    rw[g3 h0.le,B2 measurableSet_Ioc h5,
     dH,l3,Q5,qC,
     m1 (by linarith),sub_zero]
    rw[Q1 h0.le,Q1 h0.le]
    have hsq:a5 m_ij^2=m_ij:=i7 h0.le
    have:(a5 m_ij/a5 (b i)*v i-a5 m_ij/a5 (b j)*v j)^2 =
      a5 m_ij^2*(v i/a5 (b i)-v j/a5 (b j))^2:=by ring
    rw[this,hsq]
   have h2:0<=∫ x in m_ij..Bmax,(vx x i-vx x j)^2 :=
    intervalIntegral.integral_nonneg hC fun x _=>d2 _
   linarith
  have h6:∀ i:Fin m,
    w7 (fun x=>∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2) volume 0 Bmax:=fun i=>by
   have h:=w7.sum (b4.filter fun j:Fin m=>i<j)
    (fun j _=>(h4 i j).const_mul (a i*a j*⟪u i,u j⟫^2))
   have heq:(∑ j∈b4.filter fun j:Fin m=>i<j,
     fun x=>a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2) =
     fun x=>∑ j∈b4.filter fun j:Fin m=>i<j,
      a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2:=by ext x;simp[B8]
   exact heq ▸ h
  have hB:w7 (fun x=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2) volume 0 Bmax:=by
   have h:=w7.sum b4 (fun i _=>h6 i)
   have heq:(∑ i:Fin m,fun x=>∑ j∈b4.filter fun j:Fin m=>i<j,
     a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2) =
     fun x=>∑ i:Fin m,∑ j∈b4.filter fun j:Fin m=>i<j,
      a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2:=by ext x;simp[B8]
   exact heq ▸ h
  have hA:w7 (fun x=>∑ i:Fin m,a i*(vx x i)^2) volume 0 Bmax:=by
   have h:=w7.sum b4 (fun i _=>(h3 i).const_mul (a i))
   have heq:(∑ i:Fin m,fun x=>a i*(vx x i)^2)=fun x=>∑ i:Fin m,a i*(vx x i)^2:=by
    ext x;simp[B8]
   exact heq ▸ h
  calc
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2 *
      (a5 (min (b i) (b j)/b i)*v i-a5 (min (b i) (b j)/b j)*v j)^2
    ≤ ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*∫ x in (0:a3)..Bmax,(vx x i-vx x j)^2 :=
     j5 fun i _=>j5 fun j _ =>
      b5 (hJ i j) (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
   _=∫ x in (0:a3)..Bmax,∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     a i*a j*⟪u i,u j⟫^2*(vx x i-vx x j)^2:=by
     rw[T3 fun i _=>h6 i]
     refine b6 rfl fun i _=>?_
     rw[T3 fun j _=>(h4 i j).const_mul _]
     refine b6 rfl fun j _=>(U5 _ _).symm
   _<=∫ x in (0:a3)..Bmax,∑ i:Fin m,a i*(vx x i)^2 :=
     W2 h9.le hB hA (fun x _=>nZ hF (vx x))
   _=∑ i:Fin m,a i*∫ x in (0:a3)..Bmax,(vx x i)^2:=by
     rw[T3 fun i _=>(h3 i).const_mul _]
     refine b6 rfl fun i _=>U5 _ _
   _=∑ i:Fin m,a i*(v i)^2:=b6 rfl fun i _=>by rw[hK i]
 ·rw[bI] at hm;simp[hm]
lemma Q4 {ti tj s:a3} (hs0:0<=s) (hs1:s<=1)
  (h0:ti=1∨tj=1) :
  dU*(1-s)/(16-s)<=dU*(ti^2+tj^2)-2*(3/a5 (16-s))*ti*tj:=by
 have h16:0<16-s:=by linarith
 have h3:0<dU:=e5.mpr (by norm_num)
 have h4:dU^2=3/5:=i7 (by norm_num:(0:a3)<=3/5)
 let D:a3:=3/a5 (16-s)
 have h6:D^2=9/(16-s):=by
  dsimp only[D];rw[T0,i7 h16.le];norm_num
 have h7:dU-D^2/dU=dU*(1-s)/(16-s):=by
  have h1:dU-D^2/dU=(dU^2-D^2)/dU:=by field_simp[h3.ne']
  rw[h1,h4,h6]
  have h2:3/5-9/(16-s)=(3/5)*((1-s)/(16-s)):=by field_simp[h16.ne'];ring
  rw[h2,<-h4];field_simp[h3.ne']
 rcases h0 with rfl | rfl
 ·have h5:dU*(1^2+tj^2)-2*D*1*tj=dU*(tj-D/dU)^2+(dU-D^2/dU):=by
   field_simp[h3.ne'];ring
  rw[h5,h7]
  nlinarith [d2 (tj-D/dU)]
 ·have h5:dU*(ti^2+1^2)-2*D*ti*1=dU*(ti-D/dU)^2+(dU-D^2/dU):=by
   field_simp[h3.ne'];ring
  rw[h5,h7]
  nlinarith [d2 (ti-D/dU)]
set_option maxHeartbeats 600000 in
lemma kF {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (r:Fin m->a3) (hr:∀ i,0< r i) :
  let V:a3:=(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i}).toReal
  let B:a3:=∏ i:Fin m,(2*r i)^(a i)
  let δ:a3:=b7 (B/V)
  (∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   (a i*a j*⟪u i,u j⟫^2)*Z5 (a i) (a j) (⟪u i,u j⟫^2))<=δ:=by
 intro V B δ
 obtain ⟨hV_pos,hV_le_B,hδ_nn,yO,X,hX_meas,hX_mem,hJ_int,hsum_int,wP,xP,hcouple⟩ :=
  z6 hF r hr
 have hV_eq:V=(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal:=by dsimp only[V];rw[<-yO]
 have hδ_eq:δ=b7 (B/(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal):=by
  dsimp only[δ];rw[hV_eq]
 rw[hδ_eq]
 set δ':=b7 (B/(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal)
 let Ti:Fin m->E k->a3:=fun i g=>c4 (r i) ⟪u i,X g⟫
 let Gi:Fin m->E k->a3:=fun i g=>⟪u i,g⟫
 let ei:Fin m->E k->a3:=fun i g=>Ti i g-Gi i g
 let zi:E k->Fin m->a3:=fun g i=>b7 (j6 (r i) ⟪u i,X g⟫)
 let β:Fin m->a3:=fun i=>-b7 (r i)
 have hzd:∀ g i j,zi g i-zi g j=(β i+(Ti i g)^2/2)-(β j+(Ti j g)^2/2):=fun g i j=>by
  have hz_eq:∀ l,zi g l=-b7 2+β l+b7 (a5 (2*b3))+(Ti l g)^2/2:=fun l=>by
   dsimp only[zi,β,Ti,j6]
   rw[z0,r9 (g1 L3 (hr l)).ne' (e6 _).ne',
    r9 (by norm_num) (hr l).ne']
   unfold a6
   rw[r9 (jB (e5.mpr (by positivity)).ne') (f9 _).ne',
    z0,I9];ring
  rw[hz_eq i,hz_eq j];ring
 let b:Fin m->a3:=fun i=>(r i)^(-(2/3:a3))
 have hb_pos:∀ i,0<b i:=fun i=>k8 (hr i) _
 let hJ:Fin m->Fin m->a3:=fun i j=>a7 (-(β i-min (β i) (β j))/3)
 have xG:∀ i j,hJ i j=a5 (min (b i) (b j)/b i):=fun i j=>by
  have hbi:b i=a7 (2*β i/3):=by
   dsimp only[b,β];rw[X9 (hr i)];congr 1;ring
  have hbj:b j=a7 (2*β j/3):=by
   dsimp only[b,β];rw[X9 (hr j)];congr 1;ring
  have hmin:min (b i) (b j)=a7 (2*min (β i) (β j)/3):=by
   rw[hbi,hbj]
   rcases le_total (β i) (β j) with hle | hle
   ·rw[G7 hle,G7 (O9.mpr (by linarith))]
   ·rw[D7 hle,D7 (O9.mpr (by linarith))]
  rw[hmin,hbi,<-Real.exp_sub]
  have hsq:a7 (2*min (β i) (β j)/3-2*β i/3)=(hJ i j)^2:=by
   dsimp only[hJ];rw[<-I3];congr 1;ring
  rw[hsq,B9 (f9 _).le]
 have wL:∀ i j,hJ i j<=1:=fun i j =>
  m3.mpr (by linarith [G6 (β i) (β j)])
 have zA:∀ i j,hJ i j=1∨hJ j i=1:=fun i j=>by
  rcases le_total (β i) (β j) with hle | hle
  ·left;dsimp only[hJ];rw[G7 hle,J0,kE,fF,aO]
  ·right;dsimp only[hJ];rw[min_comm,D7 hle,J0,kE,fF,aO]
 have hscalar_T:∀ g i j,
   (hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 ≤
    (2/9:a3)*r6 |zi g i-zi g j|:=by
  intro g i j
  let s1:a3:=(β i-min (β i) (β j))+(Ti i g)^2/2
  let s2:a3:=(β j-min (β i) (β j))+(Ti j g)^2/2
  have hs1_nn:0<=s1:=aD (L9.mpr (G6 _ _)) (by positivity)
  have hs2_nn:0<=s2:=aD (L9.mpr (R2 _ _)) (by positivity)
  have he1:hJ i j*a7 (-((Ti i g)^2)/6)=a7 (-s1/3):=by
   dsimp only[hJ,s1];rw[<-C3];congr 1;ring
  have he2:hJ j i*a7 (-((Ti j g)^2)/6)=a7 (-s2/3):=by
   dsimp only[hJ,s2];rw[min_comm,<-C3];congr 1;ring
  have hdiff:s1-s2=zi g i-zi g j:=by dsimp only[s1,s2];rw[hzd g i j];ring
  rw[he1,he2]
  have h1:=fS hs1_nn hs2_nn
  rw[hdiff] at h1
  have h2:(a7 (-s1/3)-a7 (-s2/3))^2<=(1-a7 (-|zi g i-zi g j| / 3))^2:=by
   rw[<-v1 (a7 (-s1/3)-a7 (-s2/3))]
   exact eS (by linarith [f4 (a7 (-s1/3)-a7 (-s2/3)),m3.mpr (show -|zi g i-zi g j| / 3<=0 by linarith [f4 (zi g i-zi g j)])]) h1
  have h3:=aI (f4 (zi g i-zi g j))
  linarith
 have yI:∀ i j,
   dU*(1 - ⟪u i,u j⟫^2)/(16 - ⟪u i,u j⟫^2) ≤
    ∫ g:E k,(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g:=by
  intro i j
  have hexp_fn:(fun g:E k =>
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g) =
    fun g=>(hJ i j)^2*(a7 (-((Gi i g)^2)/3)*b9 g) +
     (hJ j i)^2*(a7 (-((Gi j g)^2)/3)*b9 g) -
     (2*hJ i j*hJ j i)*(a7 (-((Gi i g)^2+(Gi j g)^2)/6)*b9 g):=by
   ext g
   have hsq1:a7 (-((Gi i g)^2)/6)^2=a7 (-((Gi i g)^2)/3):=by
    rw[<-I3];congr 1;ring
   have hsq2:a7 (-((Gi j g)^2)/6)^2=a7 (-((Gi j g)^2)/3):=by
    rw[<-I3];congr 1;ring
   have wR:a7 (-((Gi i g)^2)/6)*a7 (-((Gi j g)^2)/6) =
     a7 (-((Gi i g)^2+(Gi j g)^2)/6):=by
    rw[<-C3];congr 1;ring
   calc
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g
     = ((hJ i j)^2*a7 (-((Gi i g)^2)/6)^2 +
      (hJ j i)^2*a7 (-((Gi j g)^2)/6)^2 -
      2*hJ i j*hJ j i*(a7 (-((Gi i g)^2)/6)*a7 (-((Gi j g)^2)/6)))*b9 g:=by ring
    _=_:=by rw[hsq1,hsq2,wR];ring
  have wO:∀ l:Fin m,d7 (Gi l):=fun l=>continuous_const.inner i8
  have hint1:d8 (fun g:E k=>a7 (-((Gi i g)^2)/3)*b9 g) :=
   o2.mono'
    ((v4.comp ((((wO i).pow 2).neg).div_const 3)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi i g)^2)/3)<=1:=m3.mpr (by nlinarith [d2 (Gi i g)])
     nlinarith [g7 g])
  have hint2:d8 (fun g:E k=>a7 (-((Gi j g)^2)/3)*b9 g) :=
   o2.mono'
    ((v4.comp ((((wO j).pow 2).neg).div_const 3)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi j g)^2)/3)<=1:=m3.mpr (by nlinarith [d2 (Gi j g)])
     nlinarith [g7 g])
  have hint3:d8 (fun g:E k=>a7 (-((Gi i g)^2+(Gi j g)^2)/6)*b9 g) :=
   o2.mono'
    ((v4.comp (((((wO i).pow 2).add ((wO j).pow 2)).neg).div_const 6)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi i g)^2+(Gi j g)^2)/6)<=1 :=
      m3.mpr (by nlinarith [d2 (Gi i g),d2 (Gi j g)])
     nlinarith [g7 g])
  have hint12:d8 (fun g:E k =>
    (hJ i j)^2*(a7 (-((Gi i g)^2)/3)*b9 g) +
    (hJ j i)^2*(a7 (-((Gi j g)^2)/3)*b9 g)) :=
   (hint1.const_mul _).add (hint2.const_mul _)
  rw[hexp_fn,lH hint12 (hint3.const_mul _),
   integral_add (hint1.const_mul _) (hint2.const_mul _),
   f7,f7,f7,
   z7 (u i) (hF.2.1 i),
   z7 (u j) (hF.2.1 j),
   Q3 (u i) (u j) (hF.2.1 i) (hF.2.1 j)]
  have hs1:⟪u i,u j⟫^2<=1:=by
   have h1:=q6 (u i) (u j)
   rw[hF.2.1 i,hF.2.1 j,m2] at h1
   nlinarith [v1 ⟪u i,u j⟫,f4 ⟪u i,u j⟫]
  have yC:=Q4 (d2 ⟪u i,u j⟫) hs1 (zA i j)
  unfold dU at yC ⊢
  linarith
 have xF:∀ i j:Fin m,
   d8 (fun g:E k=>(hJ i j*a7 (-((Gi i g)^2)/6) -
    hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g):=fun i j =>
  (o2.const_mul 4).mono'
   ((((continuous_const.mul (v4.comp (((((continuous_const.inner i8).pow 2).neg).div_const 6)))).sub
    (continuous_const.mul (v4.comp (((((continuous_const.inner i8).pow 2).neg).div_const 6))))).pow 2).mul
    n5).aestronglyMeasurable
   (a8 fun g=>by
   rw[d3,j7 (c7 (d2 _) (g7 g).le)]
   have h1:0<=hJ i j*a7 (-((Gi i g)^2)/6):=c7 (f9 _).le (f9 _).le
   have h2:hJ i j*a7 (-((Gi i g)^2)/6)<=1 :=
    mul_le_one₀ (wL i j) (f9 _).le
     (m3.mpr (by nlinarith [d2 (Gi i g)]))
   have h3:0<=hJ j i*a7 (-((Gi j g)^2)/6):=c7 (f9 _).le (f9 _).le
   have h4:hJ j i*a7 (-((Gi j g)^2)/6)<=1 :=
    mul_le_one₀ (wL j i) (f9 _).le
     (m3.mpr (by nlinarith [d2 (Gi j g)]))
   have hsq:(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2<=4:=by nlinarith
   show (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g ≤
    4*b9 g
   nlinarith [g7 g])
 have hL_pair:∀ i j:Fin m,i<j->a i*a j*⟪u i,u j⟫^2>0 →
   Z5 (a i) (a j) (⟪u i,u j⟫^2) ≤
    (∫ g:E k,r6 |zi g i-zi g j| * b9 g) +
    (∫ g:E k,(ei i g)^2*b9 g)/(2*(1-a i)) +
    (∫ g:E k,(ei j g)^2*b9 g)/(2*(1-a j)):=by
  intro i j hij hw_pos
  have hai_lt1:a i<1:=by
   have xN:=t0 hF i
   have hle:a i*a j*⟪u i,u j⟫^2<=∑ l∈b4.erase i,a i*a l*⟪u i,u l⟫^2 :=
    u6 (f:=fun l=>a i*a l*⟪u i,u l⟫^2)
     (fun l _=>c7 (c7 (hF.1 i).le (hF.1 l).le) (d2 _))
     (p5.mpr ⟨hij.ne',c6 j⟩)
   nlinarith [hF.1 i]
  have haj_lt1:a j<1:=by
   have xN:=t0 hF j
   have hle:a j*a i*⟪u j,u i⟫^2<=∑ l∈b4.erase j,a j*a l*⟪u j,u l⟫^2 :=
    u6 (f:=fun l=>a j*a l*⟪u j,u l⟫^2)
     (fun l _=>c7 (c7 (hF.1 j).le (hF.1 l).le) (d2 _))
     (p5.mpr ⟨hij.ne,c6 i⟩)
   rw[j3] at hle
   nlinarith [hF.1 j]
  let K_ij:a3:=2/9+2/(3*a7 1)*(2-a i-a j)
  have hK_pos:0<K_ij:=by
   dsimp only[K_ij]
   exact add_pos (by norm_num) (g1 (by positivity) (by linarith))
  have hpt_cs:∀ g:E k,
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2 ≤
     K_ij*(r6 |zi g i-zi g j| + (ei i g)^2/(2*(1-a i))+(ei j g)^2/(2*(1-a j))):=by
   intro g
   let u0:a3:=hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6)
   let u1:a3:=hJ i j*(a7 (-((Gi i g)^2)/6)-a7 (-((Ti i g)^2)/6))
   let u2:a3:=-hJ j i*(a7 (-((Gi j g)^2)/6)-a7 (-((Ti j g)^2)/6))
   have hdecomp:hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6) =
     u0+u1+u2:=by dsimp only[u0,u1,u2];ring
   let α0:a3:=2/9
   let α1:a3:=2/(3*a7 1)*(1-a i)
   let α2:a3:=2/(3*a7 1)*(1-a j)
   have hα0:0<α0:=by positivity
   have hα1:0<α1:=g1 (by positivity) (I7.mpr hai_lt1)
   have hα2:0<α2:=g1 (by positivity) (I7.mpr haj_lt1)
   have hαsum:α0+α1+α2=K_ij:=by dsimp only[α0,α1,α2,K_ij];ring
   have h3cs:(u0+u1+u2)^2<=(α0+α1+α2)*(u0^2 / α0+u1^2 / α1+u2^2 / α2):=by
    have h1:0<=(α0*u1 - α1*u0)^2/(α0*α1):=E5 (d2 _) (g1 hα0 hα1).le
    have h2:0<=(α0*u2 - α2*u0)^2/(α0*α2):=E5 (d2 _) (g1 hα0 hα2).le
    have h3:0<=(α1*u2 - α2*u1)^2/(α1*α2):=E5 (d2 _) (g1 hα1 hα2).le
    have hid:(α0+α1+α2)*(u0^2 / α0+u1^2 / α1+u2^2 / α2)-(u0+u1+u2)^2 =
      (α0*u1 - α1*u0)^2/(α0*α1)+(α0*u2 - α2*u0)^2/(α0*α2) +
      (α1*u2 - α2*u1)^2/(α1*α2):=by
     field_simp[hα0.ne',hα1.ne',hα2.ne'];ring
    linarith
   have hu0_le:u0^2 / α0<= r6 |zi g i-zi g j|:=by
    dsimp only[α0];rw[div_le_iff₀ (by positivity:(0:a3)<2/9)];linarith [hscalar_T g i j]
   have hu1_le:u1^2 / α1<=(ei i g)^2/(2*(1-a i)):=by
    have hlip:=K5 (Gi i g) (Ti i g)
    have hsq:u1^2<=(1/(3*a7 1))*(ei i g)^2:=by
     dsimp only[u1];rw[t7,<-v1 (a7 _-a7 _)]
     have hlip2:|a7 (-((Gi i g)^2)/6)-a7 (-((Ti i g)^2)/6)|^2 ≤
       (1/(3*a7 1))*(ei i g)^2:=by
      have wR:=G5 (f4 _) hlip
      simp only[<-sq] at wR
      refine wR.trans_eq ?_
      rw[t7,T0,O0,i7 (by positivity),v1];dsimp only[ei];ring
     have ht2:(hJ i j)^2<=1:=by
      have h1:=wL i j
      have h0:0<=hJ i j:=(f9 _).le
      nlinarith
     calc
      (hJ i j)^2 * |a7 (-((Gi i g)^2)/6)-a7 (-((Ti i g)^2)/6)|^2
       ≤ 1*((1/(3*a7 1))*(ei i g)^2):=n7 ht2 hlip2 (d2 _) B1
      _=(1/(3*a7 1))*(ei i g)^2:=one_mul _
    rw[div_le_div_iff₀ hα1 (by linarith:0<2*(1-a i))]
    have wR:=i4 hsq (by linarith:(0:a3)<=2*(1-a i))
    dsimp only[α1];exact wR.trans_eq (by ring)
   have hu2_le:u2^2 / α2<=(ei j g)^2/(2*(1-a j)):=by
    have hlip:=K5 (Gi j g) (Ti j g)
    have hsq:u2^2<=(1/(3*a7 1))*(ei j g)^2:=by
     dsimp only[u2];rw[t7,neg_sq,<-v1 (a7 _-a7 _)]
     have hlip2:|a7 (-((Gi j g)^2)/6)-a7 (-((Ti j g)^2)/6)|^2 ≤
       (1/(3*a7 1))*(ei j g)^2:=by
      have wR:=G5 (f4 _) hlip
      simp only[<-sq] at wR
      refine wR.trans_eq ?_
      rw[t7,T0,O0,i7 (by positivity),v1];dsimp only[ei];ring
     have ht2:(hJ j i)^2<=1:=by
      have h1:=wL j i
      have h0:0<=hJ j i:=(f9 _).le
      nlinarith
     calc
      (hJ j i)^2 * |a7 (-((Gi j g)^2)/6)-a7 (-((Ti j g)^2)/6)|^2
       ≤ 1*((1/(3*a7 1))*(ei j g)^2):=n7 ht2 hlip2 (d2 _) B1
      _=(1/(3*a7 1))*(ei j g)^2:=one_mul _
    rw[div_le_div_iff₀ hα2 (by linarith:0<2*(1-a j))]
    have wR:=i4 hsq (by linarith:(0:a3)<=2*(1-a j))
    dsimp only[α2];exact wR.trans_eq (by ring)
   rw[hdecomp,<-hαsum]
   exact f8 h3cs (b5 (by linarith) (by linarith))
  have hint_rhs:d8 (fun g:E k =>
    K_ij*(r6 |zi g i-zi g j| + (ei i g)^2/(2*(1-a i))+(ei j g)^2/(2*(1-a j)))*b9 g):=by
   have heq:(fun g:E k =>
     K_ij*(r6 |zi g i-zi g j| + (ei i g)^2/(2*(1-a i))+(ei j g)^2/(2*(1-a j)))*b9 g) =
     fun g=>K_ij*(r6 |zi g i-zi g j| * b9 g +
      ((ei i g)^2*b9 g)/(2*(1-a i))+((ei j g)^2*b9 g)/(2*(1-a j))):=by
    ext g;ring
   rw[heq]
   exact (((xP i j).add ((wP i).div_const _)).add ((wP j).div_const _)).const_mul K_ij
  have hint_mono:=bL (xF i j) hint_rhs fun g =>
   i4 (hpt_cs g) (g7 g).le
  have hrhs_eval:∫ g:E k,K_ij*(r6 |zi g i-zi g j| + (ei i g)^2/(2*(1-a i))+(ei j g)^2/(2*(1-a j)))*b9 g =
    K_ij*((∫ g:E k,r6 |zi g i-zi g j| * b9 g) +
     (∫ g:E k,(ei i g)^2*b9 g)/(2*(1-a i)) +
     (∫ g:E k,(ei j g)^2*b9 g)/(2*(1-a j))):=by
   have heq:(fun g:E k =>
     K_ij*(r6 |zi g i-zi g j| + (ei i g)^2/(2*(1-a i))+(ei j g)^2/(2*(1-a j)))*b9 g) =
     fun g=>K_ij*(r6 |zi g i-zi g j| * b9 g +
      ((ei i g)^2*b9 g)/(2*(1-a i))+((ei j g)^2*b9 g)/(2*(1-a j))):=by ext g;ring
   have h1:d8 (fun g:E k=>r6 |zi g i-zi g j| * b9 g):=xP i j
   have h2:d8 (fun g:E k=>(ei i g)^2*b9 g/(2*(1-a i))):=(wP i).div_const _
   have h3:d8 (fun g:E k=>(ei j g)^2*b9 g/(2*(1-a j))):=(wP j).div_const _
   have h12:d8 (fun g:E k=>r6 |zi g i-zi g j| * b9 g+(ei i g)^2*b9 g/(2*(1-a i))):=h1.add h2
   rw[heq,f7,integral_add h12 h3,integral_add h1 h2,lI,lI]
  rw[hrhs_eval] at hint_mono
  have zK:=f8 (yI i j) hint_mono
  unfold Z5
  have h16:0<16 - ⟪u i,u j⟫^2:=by
   have h1:=q6 (u i) (u j);rw[hF.2.1 i,hF.2.1 j,m2] at h1
   have h2:⟪u i,u j⟫^2<=1:=by nlinarith [v1 ⟪u i,u j⟫,f4 ⟪u i,u j⟫]
   linarith
  rw[div_le_iff₀ (g1 h16 hK_pos)]
  have:dU*(1 - ⟪u i,u j⟫^2)/(16 - ⟪u i,u j⟫^2)*(16 - ⟪u i,u j⟫^2)=dU*(1 - ⟪u i,u j⟫^2) :=
   div_mul_cancel₀ _ h16.ne'
  have wR:=i4 zK h16.le
  rw[this] at wR;linarith
 let w:Fin m->Fin m->a3:=fun i j=>a i*a j*⟪u i,u j⟫^2
 let Ephi:Fin m->Fin m->a3:=fun i j=>∫ g:E k,r6 |zi g i-zi g j| * b9 g
 let Ee:Fin m->a3:=fun i=>∫ g:E k,(ei i g)^2*b9 g
 have hEe_nn:∀ i,0<=Ee i:=fun i=>integral_nonneg fun g=>c7 (d2 _) (g7 g).le
 have hsum_L:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Z5 (a i) (a j) (⟪u i,u j⟫^2) ≤
   (∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Ephi i j) +
   (1/2:a3)*∑ i:Fin m,a i*Ee i:=by
  have hterm_le:∀ i:Fin m,∀ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*Z5 (a i) (a j) (⟪u i,u j⟫^2) ≤
     w i j*Ephi i j +
     (if a i<1 then w i j*Ee i/(2*(1-a i)) else 0) +
     (if a j<1 then w i j*Ee j/(2*(1-a j)) else 0):=by
   intro i j hj
   have hij:i<j:=(c8.mp hj).2
   have hw_nn:0<=w i j:=c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _)
   rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
   ·rw[<-hw0,N0,N0,N0,fF,N0,fF];split_ifs <;> linarith
   ·have hai_lt1:a i<1:=by
     have xN:=t0 hF i
     have hle:w i j<=∑ l∈b4.erase i,w i l :=
      u6 (f:=fun l=>w i l)
       (fun l _=>c7 (c7 (hF.1 i).le (hF.1 l).le) (d2 _))
       (p5.mpr ⟨hij.ne',c6 j⟩)
     nlinarith [hF.1 i]
    have haj_lt1:a j<1:=by
     have xN:=t0 hF j
     have hle:w j i<=∑ l∈b4.erase j,w j l :=
      u6 (f:=fun l=>w j l)
       (fun l _=>c7 (c7 (hF.1 j).le (hF.1 l).le) (d2 _))
       (p5.mpr ⟨hij.ne,c6 i⟩)
     have hsym:w j i=w i j:=by dsimp only[w];rw[j3];ring
     rw[hsym] at hle;nlinarith [hF.1 j]
    rw[E4 hai_lt1,E4 haj_lt1]
    have h1:=b5 (hL_pair i j hij hw_pos) hw_pos.le
    have hr:w i j*(Ephi i j+Ee i/(2*(1-a i))+Ee j/(2*(1-a j))) =
      w i j*Ephi i j+w i j*Ee i/(2*(1-a i))+w i j*Ee j/(2*(1-a j)):=by ring
    linarith
  let xR:Fin m->Fin m->a3:=fun i j=>if a i<1 then w i j*Ee i/(2*(1-a i)) else 0
  have hsum_err:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),(xR i j+xR j i) ≤
    (1/2:a3)*∑ i:Fin m,a i*Ee i:=by
   have xV:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),(xR i j+xR j i) =
     ∑ i:Fin m,∑ j∈b4.erase i,xR i j:=by
    simp_rw[g4]
    have hswap:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),xR j i =
      ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>j< i),xR i j:=by
     simp_rw[O6];rw[u8]
    rw[hswap,<-g4]
    refine b6 rfl fun i _=>?_
    have xM:J2 (b4.filter fun j:Fin m=>i<j)
      (b4.filter fun j:Fin m=>j< i):=by
     rw[S3];intro j _ h1 h2;exact lt_asymm h1 h2
    rw[<-cW xM]
    congr 1;ext j;simp only[Y1,c8,c6,hE,
     p5,and_true,fW,or_comm]
   rw[xV,f3]
   refine j5 fun i _=>?_
   dsimp only[xR]
   by_cases hai:a i<1
   ·simp only[hai,↓v6]
    have hpull:∑ j∈b4.erase i,w i j*Ee i/(2*(1-a i)) =
      (∑ j∈b4.erase i,w i j)*(Ee i/(2*(1-a i))):=by
     rw[q1];refine b6 rfl fun j _=>by ring
    rw[hpull,t0 hF i]
    have hne:1-a i≠0:=(I7.mpr hai).ne'
    field_simp[hne];linarith
   ·simp only[hai,↓v6,jH]
    exact c7 (by positivity) (c7 (hF.1 i).le (hEe_nn i))
  calc
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Z5 (a i) (a j) (⟪u i,u j⟫^2)
    ≤ ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      (w i j*Ephi i j+(xR i j+xR j i)):=by
     refine j5 fun i _=>j5 fun j hj=>?_
     have hsym:w j i=w i j:=by dsimp only[w];rw[j3];ring
     have:=hterm_le i j hj
     dsimp only[xR];rw[hsym];linarith
   _=(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Ephi i j) +
     ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),(xR i j+xR j i):=by
     simp_rw[g4]
   _<=_:=hZ lE hsum_err
 have hEphi_le_J:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Ephi i j ≤
   ∫ g:E k,u9 a u (zi g)*b9 g:=by
  calc
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*Ephi i j
    = ∫ g:E k,(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*r6 |zi g i-zi g j|)*b9 g:=by
     simp_rw[q1]
     rw[integral_finset_sum _ fun i _=>J1 _ fun j _=>by
      have heq:(fun g:E k=>w i j*r6 |zi g i-zi g j| * b9 g) =
        fun g=>w i j*(r6 |zi g i-zi g j| * b9 g):=by ext g;ring
      rw[heq];exact (xP i j).const_mul _]
     refine b6 rfl fun i _=>?_
     rw[integral_finset_sum _ fun j _=>by
      have heq:(fun g:E k=>w i j*r6 |zi g i-zi g j| * b9 g) =
        fun g=>w i j*(r6 |zi g i-zi g j| * b9 g):=by ext g;ring
      rw[heq];exact (xP i j).const_mul _]
     refine b6 rfl fun j _=>?_
     dsimp only[Ephi];rw[<-f7];congr 1;ext g;ring
   _<=∫ g:E k,u9 a u (zi g)*b9 g :=
     bL (by
      have heq:(fun g:E k=>(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
        w i j*r6 |zi g i-zi g j|)*b9 g) =
        fun g=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
         w i j*(r6 |zi g i-zi g j| * b9 g):=by
       ext g;simp_rw[q1,mul_assoc]
      rw[heq]
      exact J1 _ fun i _=>J1 _ fun j _=>(xP i j).const_mul _)
      hJ_int (fun g=>i4 (aX hF (zi g)) (g7 g).le)
 have hEe_sum:∑ i:Fin m,a i*Ee i =
   ∫ g:E k,(∑ i:Fin m,a i*(ei i g)^2)*b9 g:=by
  have heq:(fun g:E k=>(∑ i:Fin m,a i*(ei i g)^2)*b9 g) =
    fun g=>∑ i:Fin m,a i*((ei i g)^2*b9 g):=by
   ext g;simp_rw[q1,mul_assoc]
  rw[heq,integral_finset_sum _ fun i _=>(wP i).const_mul _]
  refine b6 rfl fun i _=>(f7 _ _).symm
 linarith [hsum_L,hEphi_le_J,hEe_sum,hcouple]
set_option maxHeartbeats 600000 in
lemma mR {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (r:Fin m->a3) (hr:∀ i,0< r i) :
  let V:a3:=(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i}).toReal
  let B:a3:=∏ i:Fin m,(2*r i)^(a i)
  let δ:a3:=b7 (B/V)
  (∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2))<=20*δ:=by
 intro V B δ
 obtain ⟨hV_pos,hV_le_B,hδ_nn,yO,X,hX_meas,hX_mem,hJ_int,hsum_int,wP,xP,hcouple⟩ :=
  z6 hF r hr
 have hV_eq:V=(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal:=by dsimp only[V];rw[<-yO]
 have hδ_eq:δ=b7 (B/(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal):=by
  dsimp only[δ];rw[hV_eq]
 rw[hδ_eq]
 set δ':=b7 (B/(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| < r i}).toReal)
 let Ti:Fin m->E k->a3:=fun i g=>c4 (r i) ⟪u i,X g⟫
 let Gi:Fin m->E k->a3:=fun i g=>⟪u i,g⟫
 let ei:Fin m->E k->a3:=fun i g=>Ti i g-Gi i g
 let zi:E k->Fin m->a3:=fun g i=>b7 (j6 (r i) ⟪u i,X g⟫)
 let β:Fin m->a3:=fun i=>-b7 (r i)
 have hzd:∀ g i j,zi g i-zi g j=(β i+(Ti i g)^2/2)-(β j+(Ti j g)^2/2):=fun g i j=>by
  have hz_eq:∀ l,zi g l=-b7 2+β l+b7 (a5 (2*b3))+(Ti l g)^2/2:=fun l=>by
   dsimp only[zi,β,Ti,j6]
   rw[z0,r9 (g1 L3 (hr l)).ne' (e6 _).ne',
    r9 (by norm_num) (hr l).ne']
   unfold a6
   rw[r9 (jB (e5.mpr (by positivity)).ne') (f9 _).ne',
    z0,I9];ring
  rw[hz_eq i,hz_eq j];ring
 let b:Fin m->a3:=fun i=>(r i)^(-(2/3:a3))
 have hb_pos:∀ i,0<b i:=fun i=>k8 (hr i) _
 let hJ:Fin m->Fin m->a3:=fun i j=>a7 (-(β i-min (β i) (β j))/3)
 have xG:∀ i j,hJ i j=a5 (min (b i) (b j)/b i):=fun i j=>by
  have hbi:b i=a7 (2*β i/3):=by
   dsimp only[b,β];rw[X9 (hr i)];congr 1;ring
  have hbj:b j=a7 (2*β j/3):=by
   dsimp only[b,β];rw[X9 (hr j)];congr 1;ring
  have hmin:min (b i) (b j)=a7 (2*min (β i) (β j)/3):=by
   rw[hbi,hbj]
   rcases le_total (β i) (β j) with hle | hle
   ·rw[G7 hle,G7 (O9.mpr (by linarith))]
   ·rw[D7 hle,D7 (O9.mpr (by linarith))]
  rw[hmin,hbi,<-Real.exp_sub]
  have hsq:a7 (2*min (β i) (β j)/3-2*β i/3)=(hJ i j)^2:=by
   dsimp only[hJ];rw[<-I3];congr 1;ring
  rw[hsq,B9 (f9 _).le]
 have wL:∀ i j,hJ i j<=1:=fun i j =>
  m3.mpr (by linarith [G6 (β i) (β j)])
 have zA:∀ i j,hJ i j=1∨hJ j i=1:=fun i j=>by
  rcases le_total (β i) (β j) with hle | hle
  ·left;dsimp only[hJ];rw[G7 hle,J0,kE,fF,aO]
  ·right;dsimp only[hJ];rw[min_comm,D7 hle,J0,kE,fF,aO]
 have hscalar_T:∀ g i j,
   (hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 ≤
    (2/9:a3)*r6 |zi g i-zi g j|:=by
  intro g i j
  let s1:a3:=(β i-min (β i) (β j))+(Ti i g)^2/2
  let s2:a3:=(β j-min (β i) (β j))+(Ti j g)^2/2
  have hs1_nn:0<=s1:=aD (L9.mpr (G6 _ _)) (by positivity)
  have hs2_nn:0<=s2:=aD (L9.mpr (R2 _ _)) (by positivity)
  have he1:hJ i j*a7 (-((Ti i g)^2)/6)=a7 (-s1/3):=by
   dsimp only[hJ,s1];rw[<-C3];congr 1;ring
  have he2:hJ j i*a7 (-((Ti j g)^2)/6)=a7 (-s2/3):=by
   dsimp only[hJ,s2];rw[min_comm,<-C3];congr 1;ring
  have hdiff:s1-s2=zi g i-zi g j:=by dsimp only[s1,s2];rw[hzd g i j];ring
  rw[he1,he2]
  have h1:=fS hs1_nn hs2_nn
  rw[hdiff] at h1
  have h2:(a7 (-s1/3)-a7 (-s2/3))^2<=(1-a7 (-|zi g i-zi g j| / 3))^2:=by
   rw[<-v1 (a7 (-s1/3)-a7 (-s2/3))]
   exact eS (by linarith [f4 (a7 (-s1/3)-a7 (-s2/3)),m3.mpr (show -|zi g i-zi g j| / 3<=0 by linarith [f4 (zi g i-zi g j)])]) h1
  have h3:=aI (f4 (zi g i-zi g j))
  linarith
 have yI:∀ i j,
   dU*(1 - ⟪u i,u j⟫^2)/(16 - ⟪u i,u j⟫^2) ≤
    ∫ g:E k,(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g:=by
  intro i j
  have hexp_fn:(fun g:E k =>
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g) =
    fun g=>(hJ i j)^2*(a7 (-((Gi i g)^2)/3)*b9 g) +
     (hJ j i)^2*(a7 (-((Gi j g)^2)/3)*b9 g) -
     (2*hJ i j*hJ j i)*(a7 (-((Gi i g)^2+(Gi j g)^2)/6)*b9 g):=by
   ext g
   have hsq1:a7 (-((Gi i g)^2)/6)^2=a7 (-((Gi i g)^2)/3):=by
    rw[<-I3];congr 1;ring
   have hsq2:a7 (-((Gi j g)^2)/6)^2=a7 (-((Gi j g)^2)/3):=by
    rw[<-I3];congr 1;ring
   have wR:a7 (-((Gi i g)^2)/6)*a7 (-((Gi j g)^2)/6) =
     a7 (-((Gi i g)^2+(Gi j g)^2)/6):=by
    rw[<-C3];congr 1;ring
   calc
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g
     = ((hJ i j)^2*a7 (-((Gi i g)^2)/6)^2 +
      (hJ j i)^2*a7 (-((Gi j g)^2)/6)^2 -
      2*hJ i j*hJ j i*(a7 (-((Gi i g)^2)/6)*a7 (-((Gi j g)^2)/6)))*b9 g:=by ring
    _=_:=by rw[hsq1,hsq2,wR];ring
  have wO:∀ l:Fin m,d7 (Gi l):=fun l=>continuous_const.inner i8
  have hint1:d8 (fun g:E k=>a7 (-((Gi i g)^2)/3)*b9 g) :=
   o2.mono'
    ((v4.comp ((((wO i).pow 2).neg).div_const 3)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi i g)^2)/3)<=1:=m3.mpr (by nlinarith [d2 (Gi i g)])
     nlinarith [g7 g])
  have hint2:d8 (fun g:E k=>a7 (-((Gi j g)^2)/3)*b9 g) :=
   o2.mono'
    ((v4.comp ((((wO j).pow 2).neg).div_const 3)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi j g)^2)/3)<=1:=m3.mpr (by nlinarith [d2 (Gi j g)])
     nlinarith [g7 g])
  have hint3:d8 (fun g:E k=>a7 (-((Gi i g)^2+(Gi j g)^2)/6)*b9 g) :=
   o2.mono'
    ((v4.comp (((((wO i).pow 2).add ((wO j).pow 2)).neg).div_const 6)).mul n5).aestronglyMeasurable
    (a8 fun g=>by
     rw[d3,g8 (g1 (f9 _) (g7 g))]
     have:a7 (-((Gi i g)^2+(Gi j g)^2)/6)<=1 :=
      m3.mpr (by nlinarith [d2 (Gi i g),d2 (Gi j g)])
     nlinarith [g7 g])
  have hint12:d8 (fun g:E k =>
    (hJ i j)^2*(a7 (-((Gi i g)^2)/3)*b9 g) +
    (hJ j i)^2*(a7 (-((Gi j g)^2)/3)*b9 g)) :=
   (hint1.const_mul _).add (hint2.const_mul _)
  rw[hexp_fn,lH hint12 (hint3.const_mul _),
   integral_add (hint1.const_mul _) (hint2.const_mul _),
   f7,f7,f7,
   z7 (u i) (hF.2.1 i),
   z7 (u j) (hF.2.1 j),
   Q3 (u i) (u j) (hF.2.1 i) (hF.2.1 j)]
  have hs1:⟪u i,u j⟫^2<=1:=by
   have h1:=q6 (u i) (u j)
   rw[hF.2.1 i,hF.2.1 j,m2] at h1
   nlinarith [v1 ⟪u i,u j⟫,f4 ⟪u i,u j⟫]
  have yC:=Q4 (d2 ⟪u i,u j⟫) hs1 (zA i j)
  unfold dU at yC ⊢
  linarith
 have xF:∀ i j:Fin m,
   d8 (fun g:E k=>(hJ i j*a7 (-((Gi i g)^2)/6) -
    hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g):=fun i j =>
  (o2.const_mul 4).mono'
   ((((continuous_const.mul (v4.comp (((((continuous_const.inner i8).pow 2).neg).div_const 6)))).sub
    (continuous_const.mul (v4.comp (((((continuous_const.inner i8).pow 2).neg).div_const 6))))).pow 2).mul
    n5).aestronglyMeasurable
   (a8 fun g=>by
   rw[d3,j7 (c7 (d2 _) (g7 g).le)]
   have h1:0<=hJ i j*a7 (-((Gi i g)^2)/6):=c7 (f9 _).le (f9 _).le
   have h2:hJ i j*a7 (-((Gi i g)^2)/6)<=1 :=
    mul_le_one₀ (wL i j) (f9 _).le
     (m3.mpr (by nlinarith [d2 (Gi i g)]))
   have h3:0<=hJ j i*a7 (-((Gi j g)^2)/6):=c7 (f9 _).le (f9 _).le
   have h4:hJ j i*a7 (-((Gi j g)^2)/6)<=1 :=
    mul_le_one₀ (wL j i) (f9 _).le
     (m3.mpr (by nlinarith [d2 (Gi j g)]))
   have hsq:(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2<=4:=by nlinarith
   show (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g ≤
    4*b9 g
   nlinarith [g7 g])
 let w:Fin m->Fin m->a3:=fun i j=>a i*a j*⟪u i,u j⟫^2
 let α:a3:=2/9
 let β0:a3:=2/(3*a7 1)
 have hα_pos:0<α:=by positivity
 have hβ0_pos:0<β0:=by positivity
 have hpt_global:∀ g:E k,
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2 ≤
    (α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2):=by
  intro g
  let v:Fin m->a3:=fun i=>a7 (-((Gi i g)^2)/6)-a7 (-((Ti i g)^2)/6)
  have hterm_cs:∀ i j:Fin m,
    (hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2 ≤
     (α+β0)*((hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 / α +
      (hJ i j*v i-hJ j i*v j)^2 / β0):=fun i j=>by
   let A:=hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6)
   let B:=hJ i j*v i-hJ j i*v j
   have hdecomp:hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6)=A+B:=by
    dsimp only[A,B,v];ring
   rw[hdecomp]
   have hnn:0<=(α*B - β0*A)^2/(α*β0):=E5 (d2 _) (g1 hα_pos hβ0_pos).le
   have hid:(α+β0)*(A^2 / α+B^2 / β0)-(A+B)^2=(α*B - β0*A)^2/(α*β0):=by
    field_simp[hα_pos.ne',hβ0_pos.ne'];ring
   linarith
  have hpart1:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*((hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 / α) ≤
    u9 a u (zi g):=by
   calc
    _<=∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),w i j*r6 |zi g i-zi g j|:=by
      refine j5 fun i _=>j5 fun j _=>?_
      refine b5 ?_ (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
      rw[div_le_iff₀ hα_pos];dsimp only[α];linarith [hscalar_T g i j]
    _<=u9 a u (zi g):=aX hF (zi g)
  have hpart2:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*((hJ i j*v i-hJ j i*v j)^2 / β0) ≤
    (1/2:a3)*∑ i:Fin m,a i*(ei i g)^2:=by
   have hpull:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*((hJ i j*v i-hJ j i*v j)^2 / β0) =
     β0⁻¹*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*(hJ i j*v i-hJ j i*v j)^2:=by
    rw[f3];refine b6 rfl fun i _=>?_
    rw[f3];refine b6 rfl fun j _=>by ring
   rw[hpull]
   have hfc:=eG hF b hb_pos v
   have hrew:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*(hJ i j*v i-hJ j i*v j)^2 =
     ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      a i*a j*⟪u i,u j⟫^2 *
       (a5 (min (b i) (b j)/b i)*v i-a5 (min (b i) (b j)/b j)*v j)^2:=by
    refine b6 rfl fun i _=>b6 rfl fun j _=>?_
    rw[xG i j,xG j i,min_comm (b j) (b i)]
   have hv_le:∑ i:Fin m,a i*(v i)^2<=(1/(3*a7 1))*∑ i:Fin m,a i*(ei i g)^2:=by
    rw[f3]
    refine j5 fun i _=>?_
    have hlip:=K5 (Gi i g) (Ti i g)
    have hsq:(v i)^2<=(1/(3*a7 1))*(ei i g)^2:=by
     rw[<-v1 (v i)]
     have wR:=G5 (f4 (v i)) hlip
     simp only[<-sq] at wR
     refine wR.trans_eq ?_
     rw[t7,T0,O0,i7 (by positivity),v1];dsimp only[ei];ring
    have:=b5 hsq (hF.1 i).le
    linarith
   have zK:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*(hJ i j*v i-hJ j i*v j)^2 ≤
     (1/(3*a7 1))*∑ i:Fin m,a i*(ei i g)^2:=by
    rw[hrew];exact f8 hfc hv_le
   calc
    β0⁻¹*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*(hJ i j*v i-hJ j i*v j)^2
     ≤ β0⁻¹*((1/(3*a7 1))*∑ i:Fin m,a i*(ei i g)^2) :=
      b5 zK (x3.mpr hβ0_pos).le
    _=(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2:=by
      dsimp only[β0];field_simp[(f9 1).ne']
  calc
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2
    ≤ ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*((α+β0)*((hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 / α +
       (hJ i j*v i-hJ j i*v j)^2 / β0)) :=
     j5 fun i _=>j5 fun j _ =>
      b5 (hterm_cs i j) (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
   _=(α+β0)*((∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*((hJ i j*a7 (-((Ti i g)^2)/6)-hJ j i*a7 (-((Ti j g)^2)/6))^2 / α)) +
     (∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*((hJ i j*v i-hJ j i*v j)^2 / β0))):=by
     rw[mul_add,f3,f3,<-g4]
     refine b6 rfl fun i _=>?_
     rw[f3,f3,<-g4]
     refine b6 rfl fun j _=>by ring
   _<=(α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2) :=
     b5 (hZ hpart1 hpart2) (by linarith)
 have hlhs_int:d8 (fun g:E k=>(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2)*b9 g):=by
  have heq:(fun g:E k=>(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2)*b9 g) =
    fun g=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*((hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g):=by
   ext g;simp_rw[q1,mul_assoc]
  rw[heq]
  exact J1 _ fun i _=>J1 _ fun j _=>(xF i j).const_mul _
 have hrhs_int:d8 (fun g:E k =>
   (α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2)*b9 g):=by
  have heq:(fun g:E k =>
    (α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2)*b9 g) =
    fun g=>(α+β0)*(u9 a u (zi g)*b9 g +
     (1/2:a3)*((∑ i:Fin m,a i*(ei i g)^2)*b9 g)):=by ext g;ring
  rw[heq];exact (hJ_int.add (hsum_int.const_mul (1/2))).const_mul (α+β0)
 have hint_le:=bL hlhs_int hrhs_int fun g=>i4 (hpt_global g) (g7 g).le
 have hlhs_eval:∫ g:E k,(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2)*b9 g =
   ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*∫ g:E k,(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g:=by
  have heq:(fun g:E k=>(∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2)*b9 g) =
    fun g=>∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*((hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g):=by
   ext g;simp_rw[q1,mul_assoc]
  rw[heq,integral_finset_sum _ fun i _=>J1 _ fun j _=>(xF i j).const_mul _]
  refine b6 rfl fun i _=>?_
  rw[integral_finset_sum _ fun j _=>(xF i j).const_mul _]
  refine b6 rfl fun j _=>f7 _ _
 have hrhs_eval:∫ g:E k,(α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2)*b9 g ≤
   (α+β0)*δ':=by
  have heq:(fun g:E k=>(α+β0)*(u9 a u (zi g)+(1/2:a3)*∑ i:Fin m,a i*(ei i g)^2)*b9 g) =
    fun g=>(α+β0)*(u9 a u (zi g)*b9 g+(1/2:a3)*((∑ i:Fin m,a i*(ei i g)^2)*b9 g)):=by
   ext g;ring
  rw[heq,f7,integral_add hJ_int (hsum_int.const_mul (1/2)),f7]
  exact b5 (by linarith [hcouple]) (by linarith)
 let E_def:a3:=∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2)
 have hE_symm:E_def=2*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   w i j*(1 - ⟪u i,u j⟫^2):=by
  let f:Fin m->Fin m->a3:=fun i j=>w i j*(1 - ⟪u i,u j⟫^2)
  have hdiag0:∀ i,f i i=0:=fun i=>by dsimp only[f];rw[g6,hF.2.1 i];ring
  have hfsymm:∀ i j,f j i=f i j:=fun i j=>by dsimp only[f,w];rw[j3];ring
  have xV:∀ i:Fin m,∑ j:Fin m,f i j =
    (∑ j∈b4.filter (fun j:Fin m=>i<j),f i j) +
    (∑ j∈b4.filter (fun j:Fin m=>j< i),f i j):=fun i=>by
   have xM:J2 (b4.filter fun j:Fin m=>i<j)
     (b4.filter fun j:Fin m=>j< i):=by
    rw[S3];intro j _ h1 h2;exact lt_asymm h1 h2
   rw[<-cW xM]
   have hunion:(b4.filter fun j:Fin m=>i<j) ∪
     (b4.filter fun j:Fin m=>j< i)=b4.erase i:=by
    ext j;simp only[Y1,c8,c6,hE,
     p5,and_true,fW,or_comm]
   rw[hunion,<-y3 _ _ (c6 i),hdiag0,fG]
  have hswap:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>j< i),f i j =
    ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),f i j:=by
   simp_rw[O6];rw[u8]
   refine b6 rfl fun i _=>b6 rfl fun j _=>by
    by_cases h:i<j <;> simp[h,hfsymm]
  change ∑ i:Fin m,∑ j:Fin m,f i j=_
  simp_rw[xV,g4,hswap];ring
 have hE_lower:(dU/32)*E_def<=(α+β0)*δ':=by
  have h1:(dU/32)*E_def<=∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
    w i j*(dU*(1 - ⟪u i,u j⟫^2)/(16 - ⟪u i,u j⟫^2)):=by
   rw[hE_symm,show dU/32*(2*∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*(1 - ⟪u i,u j⟫^2)) =
     ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
      w i j*(dU*(1 - ⟪u i,u j⟫^2)/16) by
      rw[<-mul_assoc,f3];refine b6 rfl fun i _=>?_
      rw[f3];refine b6 rfl fun j _=>by ring]
   refine j5 fun i _=>j5 fun j _=>?_
   refine b5 ?_ (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
   have hs1:⟪u i,u j⟫^2<=1:=by
    have h:=q6 (u i) (u j);rw[hF.2.1 i,hF.2.1 j,m2] at h
    nlinarith [v1 ⟪u i,u j⟫,f4 ⟪u i,u j⟫]
   have h16_pos:0<16 - ⟪u i,u j⟫^2:=by linarith
   have hnum_nn:0<=dU*(1 - ⟪u i,u j⟫^2):=c7 (g9 _) (by linarith)
   exact w3 hnum_nn h16_pos (by linarith [d2 ⟪u i,u j⟫])
  have h2:∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*(dU*(1 - ⟪u i,u j⟫^2)/(16 - ⟪u i,u j⟫^2)) ≤
    ∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
     w i j*∫ g:E k,(hJ i j*a7 (-((Gi i g)^2)/6)-hJ j i*a7 (-((Gi j g)^2)/6))^2*b9 g :=
   j5 fun i _=>j5 fun j _ =>
    b5 (yI i j) (c7 (c7 (hF.1 i).le (hF.1 j).le) (d2 _))
  linarith [hlhs_eval,hint_le,hrhs_eval]
 have hconst:(α+β0)<=20*(dU/32):=by
  have he:(8/3:a3)<a7 1:=by linarith [Real.exp_one_gt_d9]
  have hMG_gt:(77/100:a3)<dU:=by
   unfold dU
   have h1:(77/100:a3)^2<3/5:=by norm_num
   have h2:(77/100:a3)^2<(a5 (3/5))^2:=by rw[i7 (by norm_num)];exact h1
   nlinarith [g9 (3/5)]
  have hβ0_lt:β0<1/4:=by
   dsimp only[β0];rw[div_lt_iff₀ (by positivity)];linarith
  dsimp only[α];linarith
 have hMG_pos:0<dU:=e5.mpr (by norm_num)
 have hE_le:(dU/32)*E_def<=(dU/32)*(20*δ'):=by nlinarith [hδ_nn]
 exact le_of_mul_le_mul_left hE_le (by positivity)
theorem N5 {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) (r:Fin m->a3) (hr:∀ i,0< r i) :
  let V:a3:=(volume {x:E k | ∀ i:Fin m,|⟪u i,x⟫| ≤ r i}).toReal
  let B:a3:=∏ i:Fin m,(2*r i)^(a i)
  let δ:a3:=b7 (B/V)
  (∑ i:Fin m,∑ j∈b4.filter (fun j:Fin m=>i<j),
   (a i*a j*⟪u i,u j⟫^2)*Z5 (a i) (a j) (⟪u i,u j⟫^2))<=δ ∧
  (∑ i:Fin m,∑ j:Fin m,a i*a j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2))<=20*δ :=
 ⟨kF hF r hr,mR hF r hr⟩
theorem r7 {n k:a4} (hk:1<=k) (hkn:k<=n)
  (f:E k →ₗᵢ[a3] E n)
  (yF:∀ i:Fin n,‖b8 f i‖^2=1/((n/k:a4):a3) ∨
   ‖b8 f i‖^2=1/((n/k+1:a4):a3))
  (yO:d5 f =
   a9 (∏ i:Fin n,(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2))) :
  R6 k f.toLinearMap.range:=by
 let q:a4:=n/k
 have hQ:0<q:=gW hkn (by omega)
 have xW:(0:a3)<q:=i3.mpr hQ
 let c:Fin n->a3:=fun i=>‖b8 f i‖^2
 have hL:∀ i:Fin n,0<c i:=fun i=>by
  rcases yF i with h | h <;> dsimp only[c] <;> rw[h] <;> positivity
 have vU:∀ i:Fin n,b8 f i≠0:=fun i h=>by
  have:=hL i;dsimp only[c] at this;rw[h,kD,T5 C4] at this;linarith
 let u:Fin n->E k:=fun i=>(‖b8 f i‖)⁻¹ • b8 f i
 have vP:∀ i:Fin n,‖u i‖=1:=fun i=>by
  dsimp only[u];rw[G4,d3,g8 (x3.mpr (l6.mpr (vU i))),
   inv_mul_cancel₀ (l6.mpr (vU i)).ne']
 have hF:l2 c u:=by
  refine ⟨hL,vP,?_⟩
  rw[<-r8 f]
  unfold m8
  refine b6 rfl fun i _=>?_
  ext r s;simp only[s7,l3,k0,p6,m2,u,c,w0]
  have hni:‖b8 f i‖≠0:=(l6.mpr (vU i)).ne'
  field_simp[hni]
 let r:Fin n->a3:=fun i=>1/(2*a5 (c i))
 have yJ:∀ i,0< r i:=fun i=>div_pos one_pos (g1 L3 (e5.mpr (hL i)))
 have yL:{x:E k | ∀ i:Fin n,|⟪u i,x⟫| ≤ r i}=f ⁻¹' cube n:=by
  rw[q2];ext x
  simp only[l5,u,r,c,d9,y9,B9 (n6 _)]
  refine forall_congr' fun i=>?_
  have hni:0<‖b8 f i‖:=l6.mpr (vU i)
  rw[g8 (x3.mpr hni),inv_mul_le_iff₀ hni]
  have:‖b8 f i‖*(1/(2*‖b8 f i‖))=1/2:=by field_simp[hni.ne']
  rw[this]
 have hB_eq:∏ i:Fin n,(2*r i)^(c i)=∏ i:Fin n,(c i)^(-(c i)/2):=by
  refine x7 rfl fun i _=>?_
  have h2r:2*r i=(c i)^(-(1/2:a3)):=by
   dsimp only[r]
   have:2*(1/(2*a5 (c i)))=(a5 (c i))⁻¹:=by field_simp[(e5.mpr (hL i)).ne']
   rw[this,D8,<-E3 (hL i).le]
  rw[h2r,<-v3 (hL i).le];congr 1;ring
 have wS:0<∏ i:Fin n,(c i)^(-(c i)/2):=z5 fun i _=>k8 (hL i) _
 have hV_eq_B:(volume {x:E k | ∀ i:Fin n,|⟪u i,x⟫| ≤ r i}).toReal=∏ i:Fin n,(2*r i)^(c i):=by
  rw[yL,hB_eq]
  change (d5 f).toReal=_
  rw[yO,m1 wS.le]
 have hE0:∑ i:Fin n,∑ j:Fin n,c i*c j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2)=0:=by
  have hth:=(N5 hF r yJ).2
  rw[hV_eq_B,div_self (hB_eq ▸ wS).ne',oM,p7] at hth
  refine C5 hth (k9 fun i _=>k9 fun j _=>?_)
  have hs1:⟪u i,u j⟫^2<=1:=by
   have h:=q6 (u i) (u j);rw[vP i,vP j,m2] at h
   nlinarith [v1 ⟪u i,u j⟫,f4 ⟪u i,u j⟫]
  exact c7 (c7 (c7 (hL i).le (hL j).le) (d2 _)) (by linarith)
 have x0:∀ i j:Fin n,⟪u i,u j⟫=0∨⟪u i,u j⟫=1∨⟪u i,u j⟫=-1:=by
  intro i j
  have hnn:∀ i' j':Fin n,0<=c i'*c j'*⟪u i',u j'⟫^2*(1 - ⟪u i',u j'⟫^2):=fun i' j'=>by
   have hs1:⟪u i',u j'⟫^2<=1:=by
    have h:=q6 (u i') (u j');rw[vP i',vP j',m2] at h
    nlinarith [v1 ⟪u i',u j'⟫,f4 ⟪u i',u j'⟫]
   exact c7 (c7 (c7 (hL i').le (hL j').le) (d2 _)) (by linarith)
  have h1:=(A5 fun i' _=>k9 fun j' _=>hnn i' j').mp hE0 i (c6 i)
  have h2:=(A5 fun j' _=>hnn i j').mp h1 j (c6 j)
  have h3:⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2)=0:=by
   have hcc:c i*c j≠0:=(g1 (hL i) (hL j)).ne'
   have:(c i*c j)*(⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2))=0:=by linarith
   exact (mul_eq_zero.mp this).resolve_left hcc
  rcases mul_eq_zero.mp h3 with h0 | h1'
  ·left;exact O7.mp h0
  ·right
   have hsq:⟪u i,u j⟫^2=1:=by linarith
   rcases sq_eq_one_iff.mp hsq with h | h
   ·exact Or.inl h
   ·exact Or.inr h
 have wT:∀ i j:Fin n,(⟪u i,u j⟫=1∨⟪u i,u j⟫=-1)->u j=⟪u i,u j⟫ • u i:=by
  intro i j hpm
  have hsq:‖u j - ⟪u i,u j⟫ • u i‖^2=0:=by
   rw[O4,vP j,G4,t7,d3,v1,vP i,
    Y2,j3 (u i) (u j)]
   rcases hpm with h | h <;> rw[h] <;> ring
  exact fH.mp (aP.mp (O7.mp hsq))
 let cls:Fin n->Finset (Fin n):=fun i=>b4.filter fun j:Fin n=>⟪u i,u j⟫≠0
 have wB:∀ i,i∈cls i:=fun i =>
  c8.mpr ⟨c6 i,by rw[g6,vP i];norm_num⟩
 have vV:∀ i j:Fin n,cls i=cls j∨J2 (cls i) (cls j):=by
  intro i j
  rcases x0 i j with wY | hpm
  ·right;rw[W6];intro l hli hlj
   have h1:=(c8.mp hli).2
   have h2:=(c8.mp hlj).2
   have hpm1:⟪u i,u l⟫=1∨⟪u i,u l⟫=-1:=(x0 i l).resolve_left h1
   have hl1:=wT i l hpm1
   have hjl:⟪u j,u l⟫=0:=by rw[hl1,j8,j3 (u i) (u j),wY,p7]
   exact h2 hjl
  ·left;ext l
   have hj:=wT i j hpm
   have hin:⟪u j,u l⟫=⟪u i,u j⟫*⟪u i,u l⟫:=by
    conv_lhs=>rw[hj]
    rw[d9]
   simp only[cls,c8,c6,hE,hin]
   have hne:⟪u i,u j⟫≠0:=by rcases hpm with h | h <;> rw[h] <;> norm_num
   exact ⟨fun h=>E8 hne h,fun h=>(mul_ne_zero_iff.mp h).2⟩
 have zI:∀ i:Fin n,∑ j∈cls i,c j=1:=fun i=>by
  have h1:=hF.sum_sq_inner (u i)
  rw[vP i,O0] at h1
  rw[<-h1]
  have wG:∑ j:Fin n,c j*⟪u j,u i⟫^2=∑ j∈cls i,c j*⟪u j,u i⟫^2:=by
   rw[<-J9 (y7 (cls i))]
   intro j _ hj
   have wY:⟪u i,u j⟫=0:=by simpa[cls] using hj
   rw[j3,wY,T5 C4,p7]
  rw[wG]
  refine b6 rfl fun j hj=>?_
  have hne:⟪u i,u j⟫≠0:=(c8.mp hj).2
  have hpm:=(x0 i j).resolve_left hne
  rw[j3];rcases hpm with h | h <;> rw[h] <;> ring
 let hT:Finset (Finset (Fin n)):=b4.image cls
 have vN:uZ (hT:Set (Finset (Fin n))) id:=by
  intro C1 hC1 C2 hC2 hne
  obtain ⟨i1,_,rfl⟩:=F2.mp hC1
  obtain ⟨i2,_,rfl⟩:=F2.mp hC2
  exact (vV i1 i2).resolve_left hne
 have vT:hT.biUnion id=b4:=by
  ext i;simp only[uP,c6,id_eq,iff_true]
  exact ⟨cls i,K1 cls (c6 i),wB i⟩
 have hclasses_card:hT.card=k:=by
  have hsum:∑ C∈hT,∑ j∈C,c j=(k:a3):=by
   change ∑ C∈hT,∑ j∈id C,c j=(k:a3)
   rw[<-mB vN,vT,hF.sum_weights]
  have h1:∑ C∈hT,∑ j∈C,c j=(hT.card:a3):=by
   calc
    ∑ C∈hT,∑ j∈C,c j=∑ _C∈hT,(1:a3):=by
      refine b6 rfl fun C hC=>?_
      obtain ⟨i,_,rfl⟩:=F2.mp hC
      exact zI i
    _=(hT.card:a3):=by simp
  have:(hT.card:a3)=(k:a3):=by linarith
  exact_mod_cast this
 let eC:hT ≃ Fin k:=hT.equivFinOfCardEq hclasses_card
 let vR:Fin k->Finset (Fin n):=fun t=>(eC.symm t).1
 have xB:∀ t:Fin k,vR t∈hT:=fun t=>(eC.symm t).2
 have yG:∀ t:Fin k,(vR t).Nonempty:=fun t=>by
  obtain ⟨i,_,hi⟩:=F2.mp (xB t)
  exact ⟨i,hi ▸ wB i⟩
 let rep:Fin k->Fin n:=fun t=>Classical.choose (yG t)
 have wJ:∀ t:Fin k,rep t∈vR t:=fun t=>Classical.choose_spec (yG t)
 have wA:∀ t:Fin k,vR t=cls (rep t):=fun t=>by
  obtain ⟨i,_,hi⟩:=F2.mp (xB t)
  have hri:rep t∈cls i:=hi ▸ wJ t
  have hnotd:¬ J2 (cls i) (cls (rep t)):=gZ.mpr ⟨rep t,hri,wB _⟩
  rw[<-hi];exact (vV i (rep t)).resolve_right hnotd
 let v:Fin k->E k:=fun t=>u (rep t)
 have hv_ortho:Orthonormal a3 v:=by
  rw[orthonormal_iff_ite]
  intro t1 t2
  by_cases ht:t1=t2
  ·subst ht;rw[E4 rfl,g6,vP,O0]
  ·rw[A0 ht]
   have hneC:vR t1≠vR t2:=fun h=>ht (eC.symm.injective (aS.ext h))
   have xM:J2 (cls (rep t1)) (cls (rep t2)):=by
    rw[<-wA t1,<-wA t2]
    exact vN (xB t1) (xB t2) hneC
   have hnot:rep t2 ∉ cls (rep t1):=Finset.disjoint_right.mp xM (wB _)
   by_contra hne0;exact hnot (c8.mpr ⟨c6 _,hne0⟩)
 let wU:aT (Fin k) a3 (E k) :=
  aT.mkOfOrthogonalEqBot hv_ortho (by
   have hcard:Module.finrank a3 (uX a3 (Set.range v))=Module.finrank a3 (E k):=by
    rw[finrank_span_eq_card hv_ortho.linearIndependent,s6,hI]
   exact Submodule.orthogonal_eq_bot_iff.mpr (Submodule.eq_top_of_finrank_eq hcard))
 let b:Fin n->Fin k:=fun i=>eC ⟨cls i,K1 cls (c6 i)⟩
 have hb_mem:∀ i:Fin n,i∈vR (b i):=fun i=>by
  dsimp only[vR,b];simp[wB i]
 have hb_eq:∀ i:Fin n,vR (b i)=cls i:=fun i=>by dsimp only[vR,b];simp
 have hb_iff:∀ (i:Fin n) (t:Fin k),b i=t↔i∈vR t:=fun i t=>by
  constructor
  ·rintro rfl;exact hb_mem i
  ·intro hi
   have hnotd:¬ J2 (vR t) (cls i):=gZ.mpr ⟨i,hi,wB i⟩
   have heq:vR t=cls i:=by
    rw[wA t] at hnotd ⊢;exact (vV (rep t) i).resolve_right hnotd
   have zP:(⟨cls i,K1 cls (c6 i)⟩:hT)=eC.symm t :=
    aS.ext heq.symm
   dsimp only[b];rw[zP,Equiv.apply_symm_apply]
 let sign:Fin n->a3:=fun i=>⟪v (b i),u i⟫
 have zW:∀ i:Fin n,sign i=1∨sign i=-1:=fun i=>by
  have xY:i∈cls (rep (b i)):=wA (b i) ▸ hb_mem i
  exact (x0 (rep (b i)) i).resolve_left (c8.mp xY).2
 have yX:∀ i:Fin n,u i=sign i • v (b i):=fun i =>
  wT (rep (b i)) i (zW i)
 let wM:Fin k->a3:=fun t=>(vR t).inf' (yG t) (fun i=>r i)
 have vO:∀ t:Fin k,0<wM t:=fun t=>(uQ (yG t)).mpr fun i _=>yJ i
 have hpre_onb:wU.repr '' (f ⁻¹' cube n)={y:E k | ∀ t:Fin k,|y t| ≤ wM t}:=by
  rw[<-yL]
  ext y
  constructor
  ·rintro ⟨x,hx,rfl⟩ t
   rw[Finset.le_inf'_iff (yG t)]
   intro i hi
   have hbt:b i=t:=(hb_iff i t).mpr hi
   have hrepr:wU.repr x t=⟪v t,x⟫:=by
    simp[aT.repr_apply_apply,wU,v]
   rw[hrepr]
   have hxi:=hx i
   rw[yX i,hbt,d9,y9,
    show |sign i|=1 by rcases zW i with h | h <;> rw[h] <;> norm_num,one_mul] at hxi
   exact hxi
  ·intro hy
   refine ⟨wU.repr.symm y,fun i=>?_,wU.repr.apply_symm_apply y⟩
   rw[yX i,d9,y9,
    show |sign i|=1 by rcases zW i with h | h <;> rw[h] <;> norm_num,one_mul]
   have hinner:⟪v (b i),wU.repr.symm y⟫=y (b i):=by
    have:=wU.repr_apply_apply (wU.repr.symm y) (b i)
    simpa[wU,v] using this.symm
   rw[hinner]
   exact f8 (hy (b i)) (W5 (fun j=>r j) (hb_mem i))
 have hvol_min:d6 f=∏ t:Fin k,(2*wM t):=by
  unfold d6 d5
  have hmp:=wU.measurePreserving_repr
  have heq_m:volume (f ⁻¹' cube n)=volume {y:E k | ∀ t:Fin k,|y t| ≤ wM t}:=by
   have hpre:f ⁻¹' cube n=wU.repr ⁻¹' {y:E k | ∀ t:Fin k,|y t| ≤ wM t}:=by
    rw[<-hpre_onb,Set.preimage_image_eq _ wU.repr.injective]
   rw[hpre,hmp.measure_preimage]
   have hcl:bM {y:E k | ∀ t:Fin k,|y t| ≤ wM t}:=by
    have:{y:E k | ∀ t:Fin k,|y t| ≤ wM t}=⋂ t:Fin k,{y:E k | |y t| ≤ wM t}:=by ext y;simp
    rw[this];exact Q6 fun t=>O3 (C6.comp (B4 t).continuous) continuous_const
   exact hcl.measurableSet.nullMeasurableSet
  rw[heq_m,eV wM (fun t=>(vO t).le),
   <-dB (fun t _=>by linarith [vO t]),
   m1 (mC fun t _=>by linarith [vO t])]
 have hB_factor:∏ i:Fin n,(2*r i)^(c i)=∏ t:Fin k,∏ i∈vR t,(2*r i)^(c i):=by
  have xV:∏ i:Fin n,(2*r i)^(c i)=∏ C∈hT,∏ i∈C,(2*r i)^(c i):=by
   change ∏ i:Fin n,(2*r i)^(c i)=∏ C∈hT,∏ i∈id C,(2*r i)^(c i)
   rw[<-uD vN,vT]
  rw[xV]
  exact pK (fun C hC=>eC ⟨C,hC⟩) (fun _ _=>c6 _)
   (fun C1 h1 C2 h2 h=>C7 aS.val (eC.injective h))
   (fun t _=>⟨vR t,xB t,by simp[vR]⟩)
   (fun C hC=>by simp[vR])
 have hclass_le:∀ t:Fin k,2*wM t<=∏ i∈vR t,(2*r i)^(c i):=fun t=>by
  have h1:2*wM t=∏ i∈vR t,(2*wM t)^(c i):=by
   rw[<-dV (by linarith [vO t]),wA t,zI (rep t),sU]
  rw[h1]
  exact C8 (fun i _=>(k8 (by linarith [vO t]) _).le) fun i hi =>
   D9 (by linarith [vO t]) (by linarith [W5 (fun j=>r j) hi]) (hL i).le
 have yD:∏ t:Fin k,(2*wM t)=∏ t:Fin k,∏ i∈vR t,(2*r i)^(c i):=by
  rw[<-hvol_min,<-hB_factor]
  unfold d6;rw[yO,m1 wS.le,<-hB_eq]
 have hc_const:∀ (t:Fin k) (i:Fin n),i∈vR t->r i=wM t:=by
  intro t i hi
  have ht_eq:2*wM t=∏ j∈vR t,(2*r j)^(c j):=by
   by_contra hne
   have hlt:2*wM t<∏ j∈vR t,(2*r j)^(c j):=k7 (hclass_le t) hne
   have hprod_lt:∏ s:Fin k,(2*wM s)<∏ s:Fin k,∏ j∈vR s,(2*r j)^(c j):=by
    rw[<-N4 b4 (fun s=>2*wM s) (c6 t),
     <-N4 b4 (fun s=>∏ j∈vR s,(2*r j)^(c j)) (c6 t)]
    have zN:∏ s∈b4.erase t,(2*wM s) ≤
      ∏ s∈b4.erase t,∏ j∈vR s,(2*r j)^(c j) :=
     C8 (fun s _=>by linarith [vO s]) (fun s _=>hclass_le s)
    have yP:0<∏ s∈b4.erase t,(2*wM s) :=
     z5 fun s _=>by linarith [vO s]
    nlinarith [vO t]
   linarith
  by_contra hri_ne
  have hri_gt:wM t< r i:=k7 (W5 (fun j=>r j) hi) (Ne.symm hri_ne)
  have hstrict_i:(2*wM t)^(c i)<(2*r i)^(c i) :=
   Real.rpow_lt_rpow (by linarith [vO t]) (by linarith) (hL i)
  have hprod_lt:∏ j∈vR t,(2*wM t)^(c j)<∏ j∈vR t,(2*r j)^(c j):=by
   rw[<-N4 (vR t) (fun j=>(2*wM t)^(c j)) hi,
    <-N4 (vR t) (fun j=>(2*r j)^(c j)) hi]
   have zN:∏ j∈(vR t).erase i,(2*wM t)^(c j)<=∏ j∈(vR t).erase i,(2*r j)^(c j) :=
    C8 (fun j _=>(k8 (by linarith [vO t]) _).le) fun j hj =>
     D9 (by linarith [vO t]) (by linarith [W5 (fun l=>r l) (Finset.mem_of_mem_erase hj)]) (hL j).le
   have yP:0<∏ j∈(vR t).erase i,(2*wM t)^(c j) :=
    z5 fun j _=>k8 (by linarith [vO t]) _
   calc
    (2*wM t)^(c i)*∏ j∈(vR t).erase i,(2*wM t)^(c j)
     < (2*r i)^(c i)*∏ j∈(vR t).erase i,(2*wM t)^(c j) :=
      L4 hstrict_i yP
    _<=(2*r i)^(c i)*∏ j∈(vR t).erase i,(2*r j)^(c j) :=
      b5 zN (k8 (by linarith [yJ i]) _).le
  have h1:∏ j∈vR t,(2*wM t)^(c j)=2*wM t:=by
   rw[<-dV (by linarith [vO t]),wA t,zI (rep t),sU]
  linarith
 have hblock_card:∀ t:Fin k,blockSize b t=(vR t).card:=fun t=>by
  rw[u7];congr 1;ext i;simp[hb_iff]
 have hc_eq_rep:∀ (t:Fin k) (i:Fin n),i∈vR t->c i=c (rep t):=fun t i hi=>by
  have h1:r i=r (rep t):=by rw[hc_const t i hi,hc_const t (rep t) (wJ t)]
  dsimp only[r] at h1
  have hs1:a5 (c i)=a5 (c (rep t)):=by
   have h2:2*a5 (c i)=2*a5 (c (rep t)):=by
    simpa only[dI,inv_inv] using C7 Inv.inv h1
   linarith
  have hsq:=C7 (fun x=>x^2) hs1
  rwa[i7 (hL i).le,i7 (hL (rep t)).le] at hsq
 have hcard_mul_c:∀ t:Fin k,((vR t).card:a3)*c (rep t)=1:=fun t=>by
  have h1:∑ i∈vR t,c i=1:=wA t ▸ zI (rep t)
  rw[b6 rfl (fun i hi=>hc_eq_rep t i hi),x4,K2] at h1
  exact h1
 have hsz:∀ t:Fin k,blockSize b t=n/k∨blockSize b t=n/k+1:=fun t=>by
  rw[hblock_card t]
  have hm:=hcard_mul_c t
  rcases yF (rep t) with h | h
  ·left;change c (rep t)=1/(q:a3) at h;rw[h] at hm
   have:((vR t).card:a3)=(q:a3):=by field_simp[xW.ne'] at hm;linarith
   exact_mod_cast this
  ·right;change c (rep t)=1/((q+1:a4):a3) at h;rw[h] at hm
   have hqp:(0:a3)<(q+1:a4):=by positivity
   have:((vR t).card:a3)=((q+1:a4):a3):=by field_simp[hqp.ne'] at hm;linarith
   exact_mod_cast this
 have hcnt:Nat.card {t:Fin k // blockSize b t=n/k+1}=n % k:=by
  rw[J3,O5]
  let S:Finset (Fin k):=b4.filter fun t=>blockSize b t=n/k+1
  have hsum_blk:∑ t:Fin k,blockSize b t=n:=by
   simp_rw[hblock_card]
   have h1:∑ t:Fin k,(vR t).card=∑ C∈hT,C.card:=by
    symm
    exact M8 (fun C hC=>eC ⟨C,hC⟩) (fun _ _=>c6 _)
     (fun C1 h1 C2 h2 h=>C7 aS.val (eC.injective h))
     (fun t _=>⟨vR t,xB t,by simp[vR]⟩) (fun C hC=>by simp[vR])
   have h2:∑ C∈hT,(id C).card=n:=by
    rw[<-Finset.card_biUnion vN,vT,L6,s6]
   exact h1.trans h2
  have wG:∑ t:Fin k,blockSize b t=(k-S.card)*(n/k)+S.card*(n/k+1):=by
   rw[<-Finset.sum_compl_add_sum S]
   congr 1
   ·calc
     ∑ t∈Sᶜ,blockSize b t=∑ _t∈Sᶜ,(n/k):=b6 rfl fun t ht=>by
       have hne:blockSize b t≠n/k+1:=by simpa[S] using ht
       exact (hsz t).resolve_right hne
     _=Sᶜ.card*(n/k):=by simp
     _=(k-S.card)*(n/k):=by rw[nL,s6]
   ·calc
     ∑ t∈S,blockSize b t=∑ _t∈S,(n/k+1):=b6 rfl fun t ht=>by
       simpa[S] using ht
     _=S.card*(n/k+1):=by simp
  have hScard_le:S.card<=k:=by simpa[s6] using Finset.card_le_univ S
  have xK:(n/k)*k+n % k=n:=by linarith [B7 n k,s4 k (n/k)]
  have hmul1:(k-S.card)*(n/k)+S.card*(n/k+1)=(n/k)*k+S.card:=by
   have:(k-S.card)*(n/k)+S.card*(n/k)=k*(n/k):=by
    rw[<-Nat.add_mul,nQ hScard_le]
   linarith
  change S.card=n % k
  linarith
 refine ⟨b,sign,zW,hsz,hcnt,?_⟩
 have hfv:∀ t:Fin k,f (v t)=(a5 (c (rep t))) •
   (e4 2 (fun i:Fin n=>if b i=t then sign i else 0):E n):=by
  intro t;ext i
  rw[<-w9 f i (v t)]
  change ⟪b8 f i,v t⟫=a5 (c (rep t))*(if b i=t then sign i else 0)
  have hrow_eq:b8 f i=a5 (c i) • u i:=by
   dsimp only[u,c];rw[B9 (n6 _),F1,mul_inv_cancel₀ (l6.mpr (vU i)).ne',W9]
  rw[hrow_eq,d9,yX i,d9]
  by_cases hbt:b i=t
  ·rw[E4 hbt,hbt,g6,vP,O0,m2,
    hc_eq_rep t i ((hb_iff i t).mp hbt)]
  ·rw[A0 hbt,p7]
   have wY:⟪v (b i),v t⟫=0:=by
    have:=orthonormal_iff_ite.mp hv_ortho (b i) t
    rwa[A0 hbt] at this
   rw[wY,p7,p7]
 apply C5
 ·rintro _ ⟨x,rfl⟩
  have hv_eq:∀ t:Fin k,wU t=v t:=fun t=>by simp[wU]
  have hx:x=∑ t:Fin k,(wU.repr x t) • v t:=by
   simpa only[hv_eq] using (wU.sum_repr x).symm
  rw[hx,map_sum]
  refine lL _ fun t _=>?_
  rw[aA]
  change (wU.repr x t) • f (v t)∈_
  rw[hfv t,F1]
  exact Z6 _ _ (bD ⟨t,rfl⟩)
 ·rw[lM]
  rintro _ ⟨t,rfl⟩
  refine ⟨(a5 (c (rep t)))⁻¹ • v t,?_⟩
  rw[aA]
  change (a5 (c (rep t)))⁻¹ • f (v t)=_
  rw[hfv t,F1,inv_mul_cancel₀ (e5.mpr (hL (rep t))).ne',W9]
theorem G2 {k q:a4} (hk:1<=k) (hq:1<=q)
  (f:E k →ₗᵢ[a3] E (q*k)) :
  d5 f<=l7 (q*k) k ∧
  (d5 f=l7 (q*k) k↔R6 k f.toLinearMap.range):=by
 have hk0:0<k:=by omega
 have hq0:0<q:=by omega
 have hkn:k<=q*k:=Nat.le_mul_of_pos_left k hq0
 have xW:(0:a3)<q:=i3.mpr hq0
 have hbalV:l7 (q*k) k=a9 (a5 ((q:a3)^k)):=by
  unfold l7
  rw[nR q hk0,pT];simp
 let xU:=b4.filter fun i:Fin (q*k)=>b8 f i≠0
 let m:=xU.card
 let eNz:Fin m ≃ xU:=(xU.equivFinOfCardEq rfl).symm
 let wI:Fin m->a3:=fun j=>‖b8 f (eNz j).1‖^2
 let u_nz:Fin m->E k:=fun j=>(‖b8 f (eNz j).1‖)⁻¹ • b8 f (eNz j).1
 have hne_nz:∀ j:Fin m,b8 f (eNz j).1≠0:=fun j=>(c8.mp (eNz j).2).2
 have hL:∀ j:Fin m,0<wI j:=fun j=>v8 (l6.mpr (hne_nz j))
 have vP:∀ j:Fin m,‖u_nz j‖=1:=fun j=>by
  dsimp only[u_nz];rw[G4,d3,g8 (x3.mpr (l6.mpr (hne_nz j))),
   inv_mul_cancel₀ (l6.mpr (hne_nz j)).ne']
 have hF_nz:l2 wI u_nz:=by
  refine ⟨hL,vP,?_⟩
  rw[<-r8 f]
  unfold m8
  have wG:∑ i:Fin (q*k),k0 (b8 f i)=∑ i∈xU,k0 (b8 f i):=by
   rw[<-J9 (y7 xU)]
   intro i _ hi
   have h0:b8 f i=0:=by simpa[xU] using hi
   ext r s;simp[k0,h0]
  rw[wG]
  refine M8 (fun j _=>(eNz j).1) (fun j _=>(eNz j).2)
   (fun j1 _ j2 _ h=>eNz.injective (aS.ext h))
   (fun i hi=>⟨eNz.symm ⟨i,hi⟩,c6 _,by simp⟩) (fun j _=>?_)
  ext r s;simp only[s7,l3,k0,p6,m2,u_nz,wI,w0]
  have hni:‖b8 f (eNz j).1‖≠0:=(l6.mpr (hne_nz j)).ne'
  field_simp[hni]
 let r_nz:Fin m->a3:=fun j=>1/(2*a5 (wI j))
 have yJ:∀ j,0< r_nz j:=fun j=>div_pos one_pos (g1 L3 (e5.mpr (hL j)))
 have yL:{x:E k | ∀ j:Fin m,|⟪u_nz j,x⟫| ≤ r_nz j}=f ⁻¹' cube (q*k):=by
  rw[q2];ext x;simp only[l5]
  constructor
  ·intro h i
   by_cases h0:b8 f i=0
   ·rw[h0,tC,abs_zero];norm_num
   ·let j:=eNz.symm ⟨i,c8.mpr ⟨c6 i,h0⟩⟩
    have hj:=h j
    have hej:(eNz j).1=i:=by simp[j]
    dsimp only[u_nz,r_nz,wI] at hj
    rw[hej,d9,y9,B9 (n6 _),
     g8 (x3.mpr (l6.mpr h0)),inv_mul_le_iff₀ (l6.mpr h0)] at hj
    have hni:‖b8 f i‖≠0:=(l6.mpr h0).ne'
    have:‖b8 f i‖*(1/(2*‖b8 f i‖))=1/2:=by field_simp[hni]
    rwa[this] at hj
  ·intro h j
   have hi:=h (eNz j).1
   have hni:0<‖b8 f (eNz j).1‖:=l6.mpr (hne_nz j)
   dsimp only[u_nz,r_nz,wI]
   rw[d9,y9,B9 (n6 _),
    g8 (x3.mpr hni),inv_mul_le_iff₀ hni]
   have:‖b8 f (eNz j).1‖*(1/(2*‖b8 f (eNz j).1‖))=1/2:=by field_simp[hni.ne']
   rwa[this]
 obtain ⟨_,hV_le_B,_,hvol_open,_⟩:=z6 hF_nz r_nz yJ
 have hB_eq:∏ j:Fin m,(2*r_nz j)^(wI j)=∏ j:Fin m,(wI j)^(-(wI j)/2):=by
  refine x7 rfl fun j _=>?_
  have h2r:2*r_nz j=(wI j)^(-(1/2:a3)):=by
   dsimp only[r_nz]
   have:2*(1/(2*a5 (wI j)))=(a5 (wI j))⁻¹:=by field_simp[(e5.mpr (hL j)).ne']
   rw[this,D8,<-E3 (hL j).le]
  rw[h2r,<-v3 (hL j).le];congr 1;ring
 have hV_le_B':d6 f<=∏ j:Fin m,(wI j)^(-(wI j)/2):=by
  unfold d6 d5
  rw[<-yL,<-hvol_open,<-hB_eq];exact hV_le_B
 have hpt_ent:∀ x:a3,0<=x →
   (if x=0 then 0 else -x*b7 x)<=(1/(q:a3))*b7 q+(b7 q-1)*(x-1/(q:a3)):=by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | y0
  ·simp only[↓v6];have h1:(1/(q:a3))*b7 q+(b7 q-1)*(0-1/(q:a3))=1/(q:a3):=by ring
   rw[h1];positivity
  ·rw[A0 y0.ne']
   have hlog:=fT (x3.mpr (g1 xW y0))
   rw[z0,r9 xW.ne' y0.ne'] at hlog
   have wR:=b5 hlog y0.le
   rw[mul_sub,mul_inv,s4 (q:a3)⁻¹,<-mul_assoc,mul_inv_cancel₀ y0.ne',one_mul,m2,<-dI] at wR
   linarith
 have hlogB_le:b7 (∏ j:Fin m,(wI j)^(-(wI j)/2))<=b7 (a5 ((q:a3)^k)):=by
  have wS:0<∏ j:Fin m,(wI j)^(-(wI j)/2):=z5 fun j _=>k8 (hL j) _
  rw[gU fun j _=>(k8 (hL j) _).ne',
   sX (pO xW.le k),bY]
  have hLHS:∑ j:Fin m,b7 ((wI j)^(-(wI j)/2)) =
    (1/2:a3)*∑ i:Fin (q*k),(if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)):=by
   have zP:∑ i:Fin (q*k),(if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)) =
     ∑ i∈xU,-(‖b8 f i‖^2)*b7 (‖b8 f i‖^2):=by
    rw[<-J9 (y7 xU)]
    ·refine b6 rfl fun i hi=>by
      have hne:‖b8 f i‖^2≠0:=(v8 (l6.mpr (c8.mp hi).2)).ne'
      rw[A0 hne]
    ·intro i _ hi
     have h0:b8 f i=0:=by simpa[xU] using hi
     simp[h0]
   rw[zP]
   have hbij:∑ i∈xU,-(‖b8 f i‖^2)*b7 (‖b8 f i‖^2) =
     ∑ j:Fin m,-(wI j)*b7 (wI j):=by
    symm
    exact M8 (fun j _=>(eNz j).1) (fun j _=>(eNz j).2)
     (fun j1 _ j2 _ h=>eNz.injective (aS.ext h))
     (fun i hi=>⟨eNz.symm ⟨i,hi⟩,c6 _,by simp⟩) (fun _ _=>rfl)
   rw[hbij,f3]
   refine b6 rfl fun j _=>by rw[gT (hL j)];ring
  have hsum_ent:∑ i:Fin (q*k),(if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)) ≤
    (k:a3)*b7 q:=by
   calc
    _<=∑ i:Fin (q*k),((1/(q:a3))*b7 q+(b7 q-1)*(‖b8 f i‖^2-1/(q:a3))) :=
      j5 fun i _=>hpt_ent _ (d2 _)
    _=(q*k:a4)*((1/(q:a3))*b7 q) +
      (b7 q-1)*((∑ i:Fin (q*k),‖b8 f i‖^2)-(q*k:a4)*(1/(q:a3))):=by
      rw[g4,x4,K2,L6,s6,
       <-f3,n1,x4,K2,L6,s6]
    _=(k:a3)*b7 q:=by
      rw[G9 f];push_cast;field_simp[xW.ne'];ring
  rw[hLHS];linarith
 have hB_le_W:∏ j:Fin m,(wI j)^(-(wI j)/2)<=a5 ((q:a3)^k) :=
  (vB (z5 fun j _=>k8 (hL j) _) (by positivity)).mp hlogB_le
 have hle:d5 f<=l7 (q*k) k:=by
  rw[<-r3 f,hbalV]
  exact n4 (f8 hV_le_B' hB_le_W)
 refine ⟨hle,⟨fun heq=>?_,n2 hk hkn f⟩⟩
 have hsec_eq:d6 f=a5 ((q:a3)^k):=by
  unfold d6;rw[heq,hbalV,m1 (by positivity)]
 have zJ:∏ j:Fin m,(wI j)^(-(wI j)/2)=a5 ((q:a3)^k) :=
  C5 hB_le_W (hsec_eq ▸ hV_le_B')
 have hci_eq:∀ i:Fin (q*k),‖b8 f i‖^2=1/(q:a3):=by
  have hsum_gap:∑ i:Fin (q*k),
    (((1/(q:a3))*b7 q+(b7 q-1)*(‖b8 f i‖^2-1/(q:a3))) -
     (if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)))=0:=by
   have hlog_eq:=C7 b7 zJ
   rw[gU fun j _=>(k8 (hL j) _).ne',
    sX (pO xW.le k),bY] at hlog_eq
   have zP:∑ i:Fin (q*k),(if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)) =
     ∑ j:Fin m,-(wI j)*b7 (wI j):=by
    have h1:∑ i:Fin (q*k),(if ‖b8 f i‖^2=0 then 0 else -(‖b8 f i‖^2)*b7 (‖b8 f i‖^2)) =
      ∑ i∈xU,-(‖b8 f i‖^2)*b7 (‖b8 f i‖^2):=by
     rw[<-J9 (y7 xU)]
     ·refine b6 rfl fun i hi=>by
       rw[A0 (v8 (l6.mpr (c8.mp hi).2)).ne']
     ·intro i _ hi
      have h0:b8 f i=0:=by simpa[xU] using hi
      simp[h0]
    rw[h1];symm
    exact M8 (fun j _=>(eNz j).1) (fun j _=>(eNz j).2)
     (fun j1 _ j2 _ h=>eNz.injective (aS.ext h))
     (fun i hi=>⟨eNz.symm ⟨i,hi⟩,c6 _,by simp⟩) (fun _ _=>rfl)
   have h2:∑ j:Fin m,b7 ((wI j)^(-(wI j)/2))=(1/2:a3)*∑ j:Fin m,-(wI j)*b7 (wI j):=by
    rw[f3];refine b6 rfl fun j _=>by rw[gT (hL j)];ring
   rw[n1,zP]
   have hlin:∑ i:Fin (q*k),((1/(q:a3))*b7 q+(b7 q-1)*(‖b8 f i‖^2-1/(q:a3))) =
     (k:a3)*b7 q:=by
    rw[g4,x4,K2,L6,s6,
     <-f3,n1,x4,K2,L6,s6,
     G9 f];push_cast;field_simp[xW.ne'];ring
   rw[hlin];linarith
  intro i
  have hgap0:=(A5 fun j _=>L9.mpr (hpt_ent _ (d2 _))).mp hsum_gap i (c6 i)
  by_cases h0:‖b8 f i‖^2=0
  ·rw[h0,E4 rfl] at hgap0
   have:(1/(q:a3))*b7 q+(b7 q-1)*(0-1/(q:a3))-0=1/(q:a3):=by ring
   rw[this] at hgap0;linarith [V4.mpr xW]
  ·rw[A0 h0] at hgap0
   have y0:0<‖b8 f i‖^2:=k7 (d2 _) (Ne.symm h0)
   have hlog_eq:b7 ((q:a3)*‖b8 f i‖^2)⁻¹=((q:a3)*‖b8 f i‖^2)⁻¹ - 1:=by
    rw[z0,r9 xW.ne' y0.ne',inv_eq_one_div,
     div_sub_one (g1 xW y0).ne',eq_div_iff (g1 xW y0).ne']
    have h1:‖b8 f i‖^2*(b7 q+b7 (‖b8 f i‖^2))=‖b8 f i‖^2-1/(q:a3):=by linarith
    have h2:=C7 (fun t=>(q:a3)*t) h1
    have h3:(q:a3)*(‖b8 f i‖^2-1/(q:a3))=(q:a3)*‖b8 f i‖^2-1:=by
     field_simp[xW.ne']
    linarith
   have hinv_eq:((q:a3)*‖b8 f i‖^2)⁻¹=1:=by
    by_contra hne1
    have hlt:=Real.log_lt_sub_one_of_pos (x3.mpr (g1 xW y0)) hne1
    linarith
   have hprod1:(q:a3)*‖b8 f i‖^2=1:=inv_eq_one.mp hinv_eq
   field_simp[xW.ne'];linarith
 refine r7 hk hkn f
  (fun i=>Or.inl (by rw[nR q hk0];exact hci_eq i)) ?_
 rw[heq,hbalV]
 congr 1
 have yD:∏ i:Fin (q*k),(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2)=a5 ((q:a3)^k):=by
  simp_rw[hci_eq]
  rw[U9,L6,s6,
   <-K3,<-v3 (by positivity)]
  have hexp:-(1/(q:a3))/2*((q*k:a4):a3)=-((k:a3)/2):=by
   push_cast;field_simp[xW.ne']
  rw[hexp,dI,aN xW.le,E3 xW.le,inv_inv,
   D8,<-K3,<-v3 xW.le]
  congr 1;ring
 exact yD.symm
def c3 (n k:a4):a3 :=
 a5 (((n/k:a4):a3)^(k-n % k)*(((n/k+1:a4):a3)^(n % k)))
lemma m9 (n k:a4) :
  l7 n k=a9 (c3 n k):=rfl
lemma m5 {n k:a4} (hk:1<=k) (hkn:k<=n):0<c3 n k:=by
 unfold c3
 have hq:0<n/k:=gW hkn (by omega)
 have hqr:(0:a3)<(n/k:a4):=i3.mpr hq
 exact e5.mpr (g1 (jA hqr _) (jA (by positivity) _))
lemma V8 {n k q:a4} (hk:1<=k) (hq:1<=q)
  (hlo:q*k<=n) (hhi:n<(q+1)*k) :
  c3 (n+1) k/c3 n k =
   a5 (((q+1:a4):a3)/(q:a3)):=by
 have hk0:0<k:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have xK:n/k=q:=by
  have h1:q<=n/k:=(A7 hk0).mpr hlo
  have h2:n/k<q+1:=(I0 hk0).mpr hhi
  omega
 set r:=n % k
 have hr_lt:r<k:=nS n hk0
 have hn_eq:n=q*k+r:=by
  have:=B7 n k;rw[xK,s4 k q] at this;omega
 have hbase_n:((n/k:a4):a3)^(k-n % k)*(((n/k+1:a4):a3)^(n % k)) =
   (q:a3)^(k-r)*((q+1:a4):a3)^r:=by rw[xK]
 have hbase_s:(((n+1)/k:a4):a3)^(k-(n+1) % k)*((((n+1)/k+1:a4):a3)^((n+1) % k)) =
   (q:a3)^(k-r - 1)*((q+1:a4):a3)^(r+1):=by
  by_cases hr1:r+1<k
  ·have hd1:(n+1)/k=q:=by
    have h1:q<=(n+1)/k:=(A7 hk0).mpr (by omega)
    have h2:(n+1)/k<q+1:=(I0 hk0).mpr (by nlinarith)
    omega
   have hm1:(n+1) % k=r+1:=by
    have:=B7 (n+1) k;rw[hd1,s4 k q] at this;omega
   rw[hd1,hm1,show k-(r+1)=k-r - 1 by omega]
  ·have hrk:r+1=k:=by omega
   have hn1:n+1=(q+1)*k:=by nlinarith
   rw[hn1,nR (q+1) hk0,pT]
   simp[show k-r - 1=0 by omega,hrk]
 unfold c3
 rw[hbase_n,hbase_s,<-Q1 (by positivity)]
 congr 1
 have hq_pow:(q:a3)^(k-r)=(q:a3)^(k-r - 1)*(q:a3):=by
  rw[<-pow_succ,show k-r - 1+1=k-r by omega]
 rw[hq_pow,pow_succ]
 field_simp[hQ.ne',hR.ne',(jA hQ (k-r - 1)).ne',(jA hR r).ne']
lemma V5 {n k q:a4} (hk:1<=k) (hq:2<=q)
  (hlo:q*k<n) (hhi:n<(q+1)*k)
  (f:E k →ₗᵢ[a3] E n)
  (hmax:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
   d6 g/c3 m k<=d6 f/c3 n k) :
  ∀ i:Fin n,1/((q+1:a4):a3)<=‖b8 f i‖^2∧‖b8 f i‖^2<=1/(q:a3):=by
 have hq1:1<=q:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr (by omega)
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have hkn:k<=n:=by nlinarith
 have s0:0<c3 n k:=m5 hk hkn
 have vZ:0<d6 f:=J4 f
 intro i
 have hhi_i:‖b8 f i‖^2<=1/(q:a3):=by
  obtain ⟨g,hg⟩:=kN f i
  have hW1_pos:0<c3 (n+1) k:=m5 hk (by omega)
  have hstep:=V8 hk hq1 hlo.le hhi
  have hVg:d6 g=a5 (1+‖b8 f i‖^2)*d6 f:=by
   unfold d6
   rw[hg,aF,m1 (g9 _)]
  have yC:=hmax (n+1) (by omega) (by omega) g
  rw[hVg,div_le_div_iff₀ hW1_pos s0] at yC
  have hsqrt_le:a5 (1+‖b8 f i‖^2)<=a5 (((q+1:a4):a3)/(q:a3)):=by
   rw[<-hstep,le_div_iff₀ s0]
   nlinarith
  have hsq:1+‖b8 f i‖^2<=((q+1:a4):a3)/(q:a3):=by
   have h1:=G5 (g9 _) hsqrt_le
   rwa[T4 (by positivity),T4 (by positivity)] at h1
  have xK:((q+1:a4):a3)/(q:a3)=1+1/(q:a3):=by push_cast;field_simp[hQ.ne']
  linarith
 have hlo_i:1/((q+1:a4):a3)<=‖b8 f i‖^2:=by
  have hci_lt1:‖b8 f i‖^2<1:=by
   have h1q:1/(q:a3)<=1/2:=k6 (by norm_num) (by exact_mod_cast hq)
   linarith
  have hn_pos:1<=n:=by nlinarith
  obtain ⟨n',hn'⟩:∃ n',n=n'+1:=⟨n-1,by omega⟩
  subst hn'
  obtain ⟨g,hg⟩:=gH f i hci_lt1
  have hW0_pos:0<c3 n' k:=m5 hk (by nlinarith)
  have hstep:=V8 hk hq1 (by omega:q*k<=n') (by omega:n'<(q+1)*k)
  have hVg:a5 (1 - ‖b8 f i‖^2)*d6 f<=d6 g:=by
   unfold d6
   have h1:=K4 (B5 g).ne hg
   rwa[aF,m1 (g9 _)] at h1
  have yC:=hmax n' (by omega) (by omega) g
  have h1:a5 (1 - ‖b8 f i‖^2)*d6 f/c3 n' k ≤
    d6 f/c3 (n'+1) k :=
   f8 (s8 hVg hW0_pos.le) yC
  rw[div_le_div_iff₀ hW0_pos s0] at h1
  have hsqrt_le:a5 (1 - ‖b8 f i‖^2)<=a5 ((q:a3)/((q+1:a4):a3)):=by
   have zS:c3 n' k/c3 (n'+1) k =
     a5 ((q:a3)/((q+1:a4):a3)):=by
    rw[<-inv_div,hstep,<-Real.sqrt_inv,inv_div]
   rw[<-zS,le_div_iff₀ s0]
   nlinarith
  have hsq:1 - ‖b8 f i‖^2<=(q:a3)/((q+1:a4):a3):=by
   have h2:=G5 (g9 _) hsqrt_le
   rwa[T4 (by linarith),T4 (by positivity)] at h2
  have xK:1-(q:a3)/((q+1:a4):a3)=1/((q+1:a4):a3):=by
   push_cast;field_simp[hR.ne'];ring
  linarith
 exact ⟨hlo_i,hhi_i⟩
lemma Z4 {n k q:a4} (hk:1<=k) (hq:5<=q)
  (hlo:q*k<n) (hhi:n<(q+1)*k)
  (f:E k →ₗᵢ[a3] E n)
  (hmax:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
   d6 g/c3 m k<=d6 f/c3 n k) :
  d6 f<=c3 n k ∧
  (d6 f=c3 n k->R6 k f.toLinearMap.range):=by
 have hkn:k<=n:=by nlinarith
 have hq1:1<=q:=by omega
 have hq2:2<=q:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have wE:=V5 hk hq2 hlo hhi f hmax
 let c:Fin n->a3:=fun i=>‖b8 f i‖^2
 have hL:∀ i,0<c i:=fun i=>e8 (by positivity) (wE i).1
 have zB:∀ i,c i<1:=fun i=>r4 (wE i).2 (by
  have:1/(q:a3)<=1/5:=k6 (by norm_num) (by exact_mod_cast hq)
  linarith)
 have vU:∀ i,b8 f i≠0:=fun i h=>by
  have:=hL i;dsimp only[c] at this;rw[h,kD,T5 C4] at this;linarith
 let u:Fin n->E k:=fun i=>(‖b8 f i‖)⁻¹ • b8 f i
 have vP:∀ i,‖u i‖=1:=fun i=>by
  dsimp only[u];rw[G4,d3,g8 (x3.mpr (l6.mpr (vU i))),
   inv_mul_cancel₀ (l6.mpr (vU i)).ne']
 have hF:l2 c u:=by
  refine ⟨hL,vP,?_⟩
  rw[<-r8 f];unfold m8
  refine b6 rfl fun i _=>?_
  ext r s;simp only[s7,l3,k0,p6,m2,u,c,w0]
  have hni:‖b8 f i‖≠0:=(l6.mpr (vU i)).ne'
  field_simp[hni]
 let r:Fin n->a3:=fun i=>1/(2*a5 (c i))
 have yJ:∀ i,0< r i:=fun i=>div_pos one_pos (g1 L3 (e5.mpr (hL i)))
 have yL:{x:E k | ∀ i:Fin n,|⟪u i,x⟫| ≤ r i}=f ⁻¹' cube n:=by
  rw[q2];ext x
  simp only[l5,u,r,c,d9,y9,B9 (n6 _)]
  refine forall_congr' fun i=>?_
  have hni:0<‖b8 f i‖:=l6.mpr (vU i)
  rw[g8 (x3.mpr hni),inv_mul_le_iff₀ hni,
   show ‖b8 f i‖*(1/(2*‖b8 f i‖))=1/2 by field_simp[hni.ne']]
 let B:a3:=∏ i:Fin n,(c i)^(-(c i)/2)
 have hB_eq:∏ i:Fin n,(2*r i)^(c i)=B:=by
  refine x7 rfl fun i _=>?_
  have h2r:2*r i=(c i)^(-(1/2:a3)):=by
   dsimp only[r]
   rw[show 2*(1/(2*a5 (c i)))=(a5 (c i))⁻¹ by field_simp[(e5.mpr (hL i)).ne'],
    D8,<-E3 (hL i).le]
  rw[h2r,<-v3 (hL i).le];congr 1;ring
 have wS:0<B:=z5 fun i _=>k8 (hL i) _
 have vZ:0<d6 f:=J4 f
 have s0:0<c3 n k:=m5 hk hkn
 have hE_le:(k:a3) - ∑ i:Fin n,∑ j:Fin n,⟪b8 f i,b8 f j⟫^4/(c i*c j) ≤
   20*b7 (B/d6 f):=by
  have hth:=(N5 hF r yJ).2
  rw[yL,hB_eq] at hth
  have hLHS:∑ i:Fin n,∑ j:Fin n,c i*c j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2) =
    (k:a3) - ∑ i:Fin n,∑ j:Fin n,⟪b8 f i,b8 f j⟫^4/(c i*c j):=by
   have hterm:∀ i j:Fin n,c i*c j*⟪u i,u j⟫^2*(1 - ⟪u i,u j⟫^2) =
     ⟪b8 f i,b8 f j⟫^2 - ⟪b8 f i,b8 f j⟫^4/(c i*c j):=fun i j=>by
    have hui:⟪u i,u j⟫=⟪b8 f i,b8 f j⟫ / (‖b8 f i‖*‖b8 f j‖):=by
     dsimp only[u];rw[d9,j8];ring
    rw[hui];dsimp only[c]
    have hni:‖b8 f i‖≠0:=(l6.mpr (vU i)).ne'
    have hnj:‖b8 f j‖≠0:=(l6.mpr (vU j)).ne'
    field_simp[hni,hnj]
   simp_rw[hterm,n1]
   have hsum2:∑ i:Fin n,∑ j:Fin n,⟪b8 f i,b8 f j⟫^2=(k:a3):=by
    have hrow:∀ i:Fin n,∑ j:Fin n,⟪b8 f i,b8 f j⟫^2=c i:=fun i=>by
     have:=F0 f (b8 f i)
     simpa only[j3 (b8 f i)] using this
    simp_rw[hrow];exact G9 f
   rw[hsum2]
  rwa[hLHS] at hth
 have wW:∀ g:E k →ₗᵢ[a3] E n,d5 g<=d5 f:=fun g=>by
  have h1:=hmax n hlo.le hhi.le g
  rw[O2 s0] at h1
  rw[<-r3 g,<-r3 f]
  exact n4 h1
 let P:Fin n->Fin n->a3:=fun i j=>⟪b8 f i,b8 f j⟫
 have hTq_le_E:∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1) ≤
   (k:a3) - ∑ i:Fin n,∑ j:Fin n,(P i j)^4/(c i*c j) :=
  lW hq1 c P (fun i=>(wE i).1) (fun i=>(wE i).2) (G9 f)
   (fun i j=>j3 _ _) (fun i=>g6 _)
   (fun i=>by simpa only[P,j3 (b8 f i)] using F0 f (b8 f i))
   (fun i j hne=>by
    rw[M6];constructor
    ·have h:=B6 f wW i j hne (zB i);dsimp only[c,P];linarith
    ·have h:=B6 f wW j i hne.symm (zB j)
     dsimp only[c,P];rw[j3 (b8 f i) (b8 f j)] at h;linarith)
 have xO:n/k=q:=by
  have h1:q<=n/k:=(A7 (by omega)).mpr hlo.le
  have h2:n/k<q+1:=(I0 (by omega)).mpr hhi
  omega
 have hmod_n:n % k=n-q*k:=by
  have:=B7 n k;rw[xO,s4 k q] at this;omega
 have hW_eq:c3 n k =
   a5 (((q:a3)^(k-(n-q*k)))*(((q+1:a4):a3)^(n-q*k))):=by
  unfold c3;rw[xO,hmod_n]
 have h2logBW:2*b7 (B/c3 n k) ≤
   H0 q*∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1):=by
  rw[bZ wS.ne' s0.ne',hW_eq,<-Z2 hk hq1 hlo.le hhi c hL (G9 f),
   f3]
  exact j5 fun i _=>(bA hq1 (wE i).1 (wE i).2).2
 have hδ_nn:0<=b7 (B/d6 f):=by
  have h1:d6 f<=B:=by
   obtain ⟨_,hVB,_,hopen,_⟩:=z6 hF r yJ
   unfold d6 d5;rw[<-yL,<-hopen,<-hB_eq];exact hVB
  exact jR ((lC vZ).mpr h1)
 have hAq_lt:H0 q<1/10:=by
  have h1:=bV hq1
  have h2:1/(2*(q:a3))<=1/10:=k6 (by norm_num) (by linarith [show (5:a3)<=q by exact_mod_cast hq])
  linarith
 have hAq_nn:0<=H0 q:=by
  let cmid:a3:=(1/((q+1:a4):a3)+1/(q:a3))/2
  have hlt:1/((q+1:a4):a3)<1/(q:a3):=jM hQ (by push_cast;linarith)
  have hcmid_lo:1/((q+1:a4):a3)<cmid:=by dsimp only[cmid];linarith
  have hcmid_hi:cmid<1/(q:a3):=by dsimp only[cmid];linarith
  have h0:=bA hq1 hcmid_lo.le hcmid_hi.le
  have hTpos:0<(1-(q:a3)*cmid)*(((q+1:a4):a3)*cmid-1):=by
   have h1:0<1-(q:a3)*cmid:=by
    have:(q:a3)*cmid<(q:a3)*(1/(q:a3)):=D6 hcmid_hi hQ
    rw[g2 hQ.ne'] at this;linarith
   have h2:0<((q+1:a4):a3)*cmid-1:=by
    have hqp:(0:a3)<((q+1:a4):a3):=by positivity
    have:((q+1:a4):a3)*(1/((q+1:a4):a3))<((q+1:a4):a3)*cmid :=
     D6 hcmid_lo hqp
    rw[g2 hqp.ne'] at this;linarith
   exact g1 h1 h2
  nlinarith [h0.1,h0.2]
 have hlog_split:b7 (B/d6 f)=b7 (B/c3 n k)+b7 (c3 n k/d6 f):=by
  rw[<-r9 (div_pos wS s0).ne' (div_pos s0 vZ).ne']
  congr 1;field_simp[s0.ne',vZ.ne']
 have hmain_ineq:(1-10*H0 q)*b7 (B/d6 f)<=b7 (c3 n k/d6 f):=by
  have h1:b7 (B/c3 n k)<=10*H0 q*b7 (B/d6 f):=by
   have hTq_le:∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1)<=20*b7 (B/d6 f) :=
    f8 hTq_le_E hE_le
   nlinarith
  linarith
 have hVf_le_Wn:d6 f<=c3 n k:=by
  have h0:0<=b7 (c3 n k/d6 f):=by nlinarith
  exact (lC vZ).mp (Real.log_nonneg_iff (div_pos s0 vZ) |>.mp h0)
 refine ⟨hVf_le_Wn,fun heq=>?_⟩
 have hδ0:b7 (B/d6 f)=0:=by
  have hlog0:b7 (c3 n k/d6 f)=0:=by
   rw[heq,div_self s0.ne',oM]
  rw[hlog0] at hmain_ineq
  have wZ:0<1-10*H0 q:=by linarith
  nlinarith [hδ_nn]
 have hB_eq_V:d6 f=B:=by
  have h1:B/d6 f=1:=by
   have:=C7 a7 hδ0
   rwa[jE (div_pos wS vZ),aO] at this
  exact ((div_eq_one_iff_eq vZ.ne').mp h1).symm
 have hTq0:∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1)=0:=by
  have hle0:∑ i:Fin n,(1-(q:a3)*c i)*(((q+1:a4):a3)*c i-1)<=0:=by
   have:=f8 hTq_le_E hE_le;rw[hδ0,p7] at this;exact this
  refine C5 hle0 (k9 fun i _=>?_)
  have h1:0<=1-(q:a3)*c i:=by
   have:=b5 (wE i).2 hQ.le
   rw[g2 hQ.ne'] at this;linarith
  have h2:0<=((q+1:a4):a3)*c i-1:=by
   have hqp:(0:a3)<((q+1:a4):a3):=by positivity
   have:=b5 (wE i).1 hqp.le
   rw[g2 hqp.ne'] at this;linarith
  exact c7 h1 h2
 have yF:∀ i:Fin n,‖b8 f i‖^2=1/((n/k:a4):a3)∨‖b8 f i‖^2=1/((n/k+1:a4):a3):=by
  intro i
  have hi0:=(A5 fun j _=>by
   have h1:0<=1-(q:a3)*c j:=by
    have:=b5 (wE j).2 hQ.le
    rw[g2 hQ.ne'] at this;linarith
   have h2:0<=((q+1:a4):a3)*c j-1:=by
    have hqp:(0:a3)<((q+1:a4):a3):=by positivity
    have:=b5 (wE j).1 hqp.le
    rw[g2 hqp.ne'] at this;linarith
   exact c7 h1 h2).mp hTq0 i (c6 i)
  rw[xO]
  rcases mul_eq_zero.mp hi0 with h1 | h2
  ·left;dsimp only[c] at h1;field_simp[hQ.ne'];linarith
  ·right;dsimp only[c] at h2
   have hqp:(0:a3)<((q+1:a4):a3):=by positivity
   field_simp[hqp.ne'];linarith
 refine r7 hk hkn f yF ?_
 rw[<-r3 f,hB_eq_V]
def R7 (q m:a4) (c:a3):a3 :=
 V0 q c/(2*c*(1-(m:a3)*c))
lemma pA {m k:a4} {a:Fin m->a3} {u:Fin m->E k}
  (hF:l2 a u) {α β:Fin m} (hne:α≠β) (hs:⟪u α,u β⟫^2<1) :
  a α*a β*⟪u α,u β⟫^2<=(1-a α)*(1-a β):=by
 let ρ:a3:=⟪u α,u β⟫
 let A:a3:=1-a α - a β*ρ^2
 let B:a3:=ρ*(1-a α - a β)
 let C:a3:=1-a β - a α*ρ^2
 have hquad:∀ x₁ x₂:a3,0<=A*x₁^2+2*B*x₁*x₂+C*x₂^2:=fun x₁ x₂=>by
  let w:E k:=x₁ • u α+x₂ • u β
  have hsum:a α*⟪u α,w⟫^2+a β*⟪u β,w⟫^2<=‖w‖^2:=by
   rw[<-hF.sum_sq_inner w]
   have hpair:({α,β}:Finset (Fin m))⊆b4:=y7 _
   have hle:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun γ=>a γ*⟪u γ,w⟫^2) hpair
    (fun γ _ _=>c7 (hF.1 γ).le (d2 _))
   rwa[Finset.sum_pair hne] at hle
  have hw_norm:‖w‖^2=x₁^2+2*ρ*x₁*x₂+x₂^2:=by
   dsimp only[w,ρ]
   rw[eT,G4,G4,t7,t7,d3,d3,
    v1,v1,hF.2.1 α,hF.2.1 β,d9,j8];ring
  have hw_α:⟪u α,w⟫=x₁+ρ*x₂:=by
   dsimp only[w,ρ];rw[I1,j8,j8,g6,hF.2.1 α];ring
  have hw_β:⟪u β,w⟫=ρ*x₁+x₂:=by
   dsimp only[w,ρ];rw[I1,j8,j8,g6,hF.2.1 β,
    j3 (u β) (u α)];ring
  rw[hw_norm,hw_α,hw_β] at hsum
  dsimp only[A,B,C];linarith
 have hA_nn:0<=A:=by simpa using hquad 1 0
 have hdet_nn:0<=A*C-B^2:=by
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  ·have hB0:B=0:=by
    by_contra hBne
    have:=hquad (-(C+1)/(2*B)) 1
    rw[<-hA0] at this
    have hcalc:0*(-(C+1)/(2*B))^2+2*B*(-(C+1)/(2*B))*1+C*1^2=-1:=by
     field_simp[hBne];ring
    linarith
   rw[<-hA0,hB0];norm_num
  ·have:=hquad (-B) A
   have hfac:A*(-B)^2+2*B*(-B)*A+C*A^2=A*(A*C-B^2):=by ring
   rw[hfac] at this
   exact tU this hApos
 have hid:A*C-B^2=(1 - ρ^2)*((1-a α)*(1-a β)-a α*a β*ρ^2):=by
  dsimp only[A,B,C];ring
 rw[hid] at hdet_nn
 have h1s:0<1 - ρ^2:=by linarith
 have:=tU hdet_nn h1s
 linarith
lemma bQ {q b:a4} (hq:1<=q) (hgb:q<=b) :
  (b:a3)<=(q:a3)*(((q+1:a4):a3)/(q:a3))^(b-q):=by
 obtain ⟨d,rfl⟩:∃ d,b=q+d:=⟨b-q,by omega⟩
 clear hgb
 rw[Nat.add_sub_cancel_left]
 induction d with
 | zero=>simp
 | succ d ih =>
  have hQ:(0:a3)<(q:a4):=i3.mpr hq
  have hstep:((q+(d+1):a4):a3)<=((q+d:a4):a3)*(((q+1:a4):a3)/(q:a3)):=by
   rw[mul_div_assoc',le_div_iff₀ hQ]
   push_cast;nlinarith [p8 (α:=a3) d]
  calc
   ((q+(d+1):a4):a3)
    ≤ ((q+d:a4):a3)*(((q+1:a4):a3)/(q:a3)):=hstep
   _<=((q:a3)*(((q+1:a4):a3)/(q:a3))^d)*(((q+1:a4):a3)/(q:a3)) :=
     i4 ih (by positivity)
   _=(q:a3)*(((q+1:a4):a3)/(q:a3))^(d+1):=by rw[pow_succ];ring
lemma dE {n k q m l:a4} (hk:2<=k) (hq:1<=q)
  (hlo:q*k<n) (hhi:n<(q+1)*k) (hm:m<=q) (hl:l<=q) :
  let R:a3:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
  (k=2->1<=R*c3 n k) ∧
  (2<k->c3 (n-m - l) (k-2)<=R*c3 n k):=by
 intro R
 have hQ:(0:a3)<(q:a4):=i3.mpr hq
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have hrat_ge1:(1:a3)<=((q+1:a4):a3)/(q:a3) :=
  (lC hQ).mpr (by push_cast;linarith)
 have wN:0<R:=by dsimp only[R];positivity
 have xO:n/k=q:=by
  have h1:q<=n/k:=(A7 (by omega)).mpr hlo.le
  have h2:n/k<q+1:=(I0 (by omega)).mpr hhi
  omega
 have hmod_n:n % k=n-q*k:=by
  have:=B7 n k;rw[xO,s4 k q] at this;omega
 have hWn_sq:(c3 n k)^2 =
   (q:a3)^k*(((q+1:a4):a3)/(q:a3))^(n-q*k):=by
  unfold c3
  rw[i7 (by positivity),xO,hmod_n,T0]
  have hr_le:n-q*k<=k:=by
   have:(q+1)*k=q*k+k:=by ring
   omega
  have hpow:(q:a3)^k=(q:a3)^(k-(n-q*k))*(q:a3)^(n-q*k):=by
   rw[<-pow_add,nQ hr_le]
  rw[hpow];field_simp[(jA hQ (n-q*k)).ne']
 constructor
 ·intro hk2
  subst hk2
  have hn_eq:n=2*q+1:=by omega
  have hW_ge:(q:a3)<=c3 n 2:=by
   have h1:(q:a3)^2<=(c3 n 2)^2:=by
    rw[hWn_sq,show n-q*2=1 by omega,pow_one]
    have:(q:a3)^2*(((q+1:a4):a3)/(q:a3))=(q:a3)*((q+1:a4):a3):=by
     field_simp[hQ.ne']
    rw[this];push_cast;nlinarith
   nlinarith [m5 (by omega:1<=2) (by omega:2<=n)]
  have hR_ge:(q:a3)⁻¹<=R:=by
   dsimp only[R]
   have h1:(1:a3)<=a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l)):=by
    rw[<-dN];exact bX (one_le_pow₀ hrat_ge1)
   nlinarith [x3.mpr hQ]
  calc
   (1:a3)=(q:a3)⁻¹*(q:a3):=(inv_mul_cancel₀ hQ.ne').symm
   _<=R*c3 n 2:=n7 hR_ge hW_ge hQ.le wN.le
 ·intro hk2
  let N:=n-m - l
  let k':=k-2
  have hk'_pos:0<k':=by omega
  have hqk_split:q*k=q*k'+2*q:=by
   have hk_eq:k=k'+2:=by dsimp only[k'];omega
   rw[hk_eq,mul_add];ring
  have hN_ge:q*k'<=N:=by dsimp only[N];omega
  let qN:=N/k'
  let rN:=N % k'
  have hqN_ge:q<=qN:=(A7 hk'_pos).mpr hN_ge
  have hrN_lt:rN<k':=nS N hk'_pos
  have hN_eq:N=qN*k'+rN:=by
   have:=B7 N k';rw[s4 k' qN] at this;omega
  have hWN_sq:(c3 N k')^2 ≤
    (q:a3)^k'*(((q+1:a4):a3)/(q:a3))^(N-q*k'):=by
   unfold c3
   rw[i7 (by positivity)]
   have h1:=pow_le_pow_left₀ (by positivity) (bQ hq hqN_ge) (k'-rN)
   have h2:=pow_le_pow_left₀ (by positivity) (bQ hq (by omega:q<=qN+1)) rN
   calc
    ((qN:a3)^(k'-rN))*(((qN+1:a4):a3)^rN)
     ≤ ((q:a3)*(((q+1:a4):a3)/(q:a3))^(qN-q))^(k'-rN) *
      ((q:a3)*(((q+1:a4):a3)/(q:a3))^(qN+1-q))^rN :=
      n7 h1 h2 (by positivity) (by positivity)
    _=(q:a3)^((k'-rN)+rN) *
      (((q+1:a4):a3)/(q:a3))^((qN-q)*(k'-rN)+(qN+1-q)*rN):=by
      rw[t7,t7,<-pow_mul,<-pow_mul];ring_nf
    _=(q:a3)^k'*(((q+1:a4):a3)/(q:a3))^(N-q*k'):=by
      have he1:(k'-rN)+rN=k':=nQ hrN_lt.le
      have he2:(qN-q)*(k'-rN)+(qN+1-q)*rN=N-q*k':=by
       zify [hrN_lt.le,hqN_ge,hN_ge,show q<=qN+1 by omega]
       have hNz:(N:ℤ)=(qN:ℤ)*(k':ℤ)+(rN:ℤ):=by exact_mod_cast hN_eq
       linarith
      rw[he1,he2]
  have hsq_le:(c3 N k')^2<=(R*c3 n k)^2:=by
   rw[t7,hWn_sq]
   have hR_sq:R^2=(q:a3)⁻¹^2*(((q+1:a4):a3)/(q:a3))^(2*q-m - l):=by
    dsimp only[R];rw[t7,i7 (by positivity)]
   rw[hR_sq]
   have hexp:(2*q-m - l)+(n-q*k)=N-q*k':=by dsimp only[N];omega
   have hqk2:(q:a3)^k=(q:a3)^2*(q:a3)^k':=by
    rw[<-pow_add,show 2+k'=k by omega]
   calc
    (c3 N k')^2
     ≤ (q:a3)^k'*(((q+1:a4):a3)/(q:a3))^(N-q*k'):=hWN_sq
    _=(q:a3)⁻¹^2*(((q+1:a4):a3)/(q:a3))^(2*q-m - l) *
      ((q:a3)^k*(((q+1:a4):a3)/(q:a3))^(n-q*k)):=by
      rw[<-hexp,pow_add,hqk2];field_simp[hQ.ne']
  have hWk':=m5 (by omega:1<=k') (by nlinarith:k'<=N)
  have hWk:=m5 (by omega:1<=k) (by nlinarith:k<=n)
  have hRW_pos:0<R*c3 n k:=g1 wN hWk
  nlinarith
def U3 (t z₁:a3):a3 :=
 if 1-2*t<z₁ then z₁ - (1-2*t)
 else if z₁ < -1+2*t then (-1+2*t)-z₁ else 0
lemma lV (t:a3):Measurable (U3 t):=by
 unfold U3
 exact Measurable.ite measurableSet_Ioi (bK.sub w4)
  (Measurable.ite measurableSet_Iio (w4.sub bK) w4)
lemma oY {t z₁:a3} (ht0:0<t) (ht1:t<=1/2) (hz₁:z₁∈r0 (-1:a3) 1) :
  volume {z₂:a3 | |z₂| ≤ 1∧2*(1-t) < |z₁+z₂|}=a9 (U3 t z₁):=by
 unfold U3
 by_cases hhi:1-2*t<z₁
 ·rw[E4 hhi]
  have hset:{z₂:a3 | |z₂| ≤ 1∧2*(1-t) < |z₁+z₂|}=gS (2*(1-t)-z₁) 1:=by
   ext z₂;simp only[l5,Set.mem_Ioc,M6]
   constructor
   ·rintro ⟨⟨hz2l,hz2r⟩,hgt⟩
    refine ⟨?_,hz2r⟩
    rcases lt_abs.mp hgt with h | h <;> linarith [hz₁.1,hz₁.2]
   ·rintro ⟨h1,h2⟩
    refine ⟨⟨by linarith [hz₁.2],h2⟩,lt_abs.mpr (Or.inl (by linarith))⟩
  rw[hset,qC];congr 1;ring
 ·rw[A0 hhi]
  by_cases hlo:z₁ < -1+2*t
  ·rw[E4 hlo]
   have hset:{z₂:a3 | |z₂| ≤ 1∧2*(1-t) < |z₁+z₂|}=sJ (-1) (-2*(1-t)-z₁):=by
    ext z₂;simp only[l5,bF,M6]
    constructor
    ·rintro ⟨⟨hz2l,hz2r⟩,hgt⟩
     refine ⟨hz2l,?_⟩
     rcases lt_abs.mp hgt with h | h <;> linarith [hz₁.1,hz₁.2]
    ·rintro ⟨h1,h2⟩
     refine ⟨⟨h1,by linarith [hz₁.1]⟩,lt_abs.mpr (Or.inr (by linarith))⟩
   rw[hset,Real.volume_Ico];congr 1;ring
  ·rw[A0 hlo]
   have hset:{z₂:a3 | |z₂| ≤ 1∧2*(1-t) < |z₁+z₂|}=∅:=by
    ext z₂;simp only[l5,iQ,iff_false,not_and,F3]
    intro hz2
    rw[M6] at hz2 ⊢;constructor <;> linarith
   rw[hset,bJ,tR]
lemma iG {t:a3} (ht0:0<t) (ht1:t<=1/2) :
  ∫⁻ z₁ in r0 (-1:a3) 1,a9 (U3 t z₁)=a9 (4*t^2):=by
 let g:a3->a3:=U3 t
 have hg_nn:∀ z₁,0<=g z₁:=fun z₁=>by
  dsimp only[g,U3];split_ifs with h1 h2 <;> linarith
 have hg_int:gK g (r0 (-1:a3) 1):=by
  have h1:gK (fun z₁=>(P5 (1-2*t)).indicator (fun z₁=>z₁ - (1-2*t)) z₁) (r0 (-1:a3) 1) :=
   ((i8.sub continuous_const).continuousOn.integrableOn_Icc).indicator measurableSet_Ioi
  have h2:gK (fun z₁=>(fL (-1+2*t)).indicator (fun z₁=>(-1+2*t)-z₁) z₁) (r0 (-1:a3) 1) :=
   ((continuous_const.sub i8).continuousOn.integrableOn_Icc).indicator measurableSet_Iio
  refine (h1.add h2).congr_fun (fun z₁ _=>?_) H7
  dsimp only[g,U3,Pi.add_apply]
  by_cases hhi:1-2*t<z₁
  ·have hnotlo:¬ z₁ < -1+2*t:=by linarith
   rw[E4 hhi,l9 (bE.mpr hhi),
    m7 (show z₁ ∉ fL (-1+2*t) from hnotlo),N3]
  ·rw[A0 hhi,m7 (show z₁ ∉ P5 (1-2*t) from hhi),fG]
   by_cases hlo:z₁ < -1+2*t
   ·rw[E4 hlo,l9 (lN.mpr hlo)]
   ·rw[A0 hlo,m7 (show z₁ ∉ fL (-1+2*t) from hlo)]
 rw[<-j4 hg_int (a8 hg_nn)]
 congr 1
 rw[t5,<-g3 (by norm_num:(-1:a3)<=1)]
 have hint_g:w7 g volume (-1) 1:=by
  rw[intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)];exact hg_int
 have ha1:(-1:a3)<=-1+2*t:=by linarith
 have ha2:-1+2*t<=1-2*t:=by linarith
 have ha3:1-2*t<=1:=by linarith
 rw[<-q0 (b:=-1+2*t)
  (hint_g.mono_set (G0 oU (T8.mpr (Or.inl ⟨ha1,by linarith⟩))))
  (hint_g.mono_set (G0 (T8.mpr (Or.inl ⟨ha1,by linarith⟩)) fX)),
  <-q0 (a:=-1+2*t) (b:=1-2*t) (c:=1)
  (hint_g.mono_set (G0 (T8.mpr (Or.inl ⟨ha1,by linarith⟩)) (T8.mpr (Or.inl ⟨by linarith,ha3⟩))))
  (hint_g.mono_set (G0 (T8.mpr (Or.inl ⟨by linarith,ha3⟩)) fX))]
 have hI1:∫ z₁ in (-1:a3)..(-1+2*t),g z₁=2*t^2:=by
  have xC:oV g (fun z₁=>(-1+2*t)-z₁) (gS (-1) (-1+2*t)):=fun z₁ hz=>by
   dsimp only[g,U3];rw[A0 (by linarith [hz.2])]
   by_cases hlt:z₁ < -1+2*t
   ·rw[E4 hlt]
   ·have heq:z₁=-1+2*t:=by linarith [hz.2]
    rw[A0 hlt,heq,J0]
  rw[g3 ha1,B2 measurableSet_Ioc xC,
   <-g3 ha1]
  have hftc:=l4 (f:=fun z=>(-1+2*t)*z-z^2/2)
   (f':=fun z=>(-1+2*t)-z) (a:=-1) (b:=-1+2*t)
   (fun z _=>b1 (b2 (((f6 z).const_mul (-1+2*t)).sub ((i5 2 z).div_const 2)) (by ring)) (by ext w;rfl))
   ((continuous_const.sub i8).intervalIntegrable (μ:=volume) _ _)
  rw[hftc];ring
 have hI2:∫ z₁ in (-1+2*t)..(1-2*t),g z₁=0:=by
  have xC:oV g (fun _=>(0:a3)) (gS (-1+2*t) (1-2*t)):=fun z₁ hz=>by
   dsimp only[g,U3];rw[A0 (by linarith [hz.2]),A0 (by linarith [hz.1])]
  rw[g3 ha2,B2 measurableSet_Ioc xC,integral_zero]
 have hI3:∫ z₁ in (1-2*t)..1,g z₁=2*t^2:=by
  have xC:oV g (fun z₁=>z₁ - (1-2*t)) (gS (1-2*t) 1):=fun z₁ hz=>by
   dsimp only[g,U3];rw[E4 hz.1]
  rw[g3 ha3,B2 measurableSet_Ioc xC,
   <-g3 ha3]
  have hftc:=l4 (f:=fun z=>z^2/2-(1-2*t)*z)
   (f':=fun z=>z-(1-2*t)) (a:=1-2*t) (b:=1)
   (fun z _=>b1 (b2 (((i5 2 z).div_const 2).sub ((f6 z).const_mul (1-2*t))) (by ring)) (by ext w;rfl))
   ((i8.sub continuous_const).intervalIntegrable (μ:=volume) _ _)
  rw[hftc];ring
 rw[hI1,hI2,hI3];ring
set_option maxHeartbeats 600000 in
lemma iT {n k q:a4} (hk:2<=k) (hq:2<=q)
  (hlo:q*k<n) (hhi:n<(q+1)*k)
  (f:E k →ₗᵢ[a3] E n)
  (hV_ge:c3 n k<=d6 f)
  (wE:∀ i:Fin n,1/((q+1:a4):a3)<=‖b8 f i‖^2∧‖b8 f i‖^2<=1/(q:a3))
  (hIH:2<k->∀ (N:a4),2*(k-2)<=N->∀ g:E (k-2) →ₗᵢ[a3] E N,
   d5 g<=l7 N (k-2))
  {C₁ C₂:Finset (Fin n)} (hC₁_ne:C₁.Nonempty) (hC₂_ne:C₂.Nonempty) (xM:J2 C₁ C₂)
  (hm_le:C₁.card<=q) (hl_le:C₂.card<=q)
  {c d:a3} {u₁ u₂:E k} (hu₁:‖u₁‖=1) (hu₂:‖u₂‖=1)
  (hC₁_spec:∀ i∈C₁,‖b8 f i‖^2=c∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 c) • u₁)
  (hC₂_spec:∀ i∈C₂,‖b8 f i‖^2=d∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 d) • u₂)
  (hρ_pos:0<⟪u₁,u₂⟫) (hρ_lt1:⟪u₁,u₂⟫<1)
  {t:a3} (ht0:0<t) (ht1:t<=1/2) :
  let ρ:a3:=⟪u₁,u₂⟫
  let u:a3:=a5 (1 - ρ^2)
  let g:a3:=a5 (c*d)
  let R:a3:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-C₁.card-C₂.card))
  volume {x:E k | x∈f ⁻¹' cube n∧2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|} ≤
   a9 (R*t^2/(g*u))*d5 f:=by
 intro ρ u g R
 obtain ⟨i₁,hi₁⟩:=hC₁_ne
 obtain ⟨i₂,hi₂⟩:=hC₂_ne
 have xQ:1/((q+1:a4):a3)<=c:=(hC₁_spec i₁ hi₁).1 ▸ (wE i₁).1
 have hd_lo:1/((q+1:a4):a3)<=d:=(hC₂_spec i₂ hi₂).1 ▸ (wE i₂).1
 have hq1:1<=q:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have hL:0<c:=e8 (by positivity) xQ
 have p1:0<d:=e8 (by positivity) hd_lo
 have vS:0<u:=e5.mpr (by nlinarith)
 have zE:u^2=1 - ρ^2:=i7 (by nlinarith)
 have wQ:0<g:=e5.mpr (g1 hL p1)
 have wN:0<R:=by dsimp only[R];positivity
 have vZ:0<d6 f:=J4 f
 obtain ⟨k'',hk''⟩:∃ k'',k=k''+2:=⟨k-2,by omega⟩
 subst hk''
 let e0:E (k''+2):=e7 0 1
 let e1:E (k''+2):=e7 1 1
 have he0:‖e0‖=1:=by simp[e0,Z1]
 have he1:‖e1‖=1:=by simp[e1,Z1]
 have he01:⟪e0,e1⟫=0:=by simp[e0,e1,f2,H3]
 obtain ⟨U1,hU1e,_⟩:=H9 he0 hu₁
 let v':E (k''+2):=U1.symm u₂
 have hv'_norm:‖v'‖=1:=by simp[v',hu₂]
 have hv'_0:⟪e0,v'⟫=ρ:=by
  dsimp only[v',ρ];rw[<-U1.inner_map_map,fO,hU1e]
 let vperp:E (k''+2):=v' - ρ • e0
 have hvperp_0:⟪e0,vperp⟫=0:=by
  dsimp only[vperp];rw[M3,j8,g6,he0,hv'_0];ring
 have hvperp_norm:‖vperp‖=u:=by
  have hsq:‖vperp‖^2=u^2:=by
   dsimp only[vperp];rw[O4,G4,t7,d3,v1,hv'_norm,he0,
    Y2,j3 e0 v',hv'_0,zE];ring
  nlinarith [n6 vperp]
 let zD:E (k''+2):=u⁻¹ • vperp
 have hwunit_norm:‖zD‖=1:=by
  dsimp only[zD];rw[G4,d3,g8 (x3.mpr vS),hvperp_norm,inv_mul_cancel₀ vS.ne']
 have hwunit_0:⟪e0,zD⟫=0:=by dsimp only[zD];rw[j8,hvperp_0,p7]
 obtain ⟨U2,hU2e1,hU2fix⟩:=H9 he1 hwunit_norm
 have hU2e0:U2 e0=e0:=hU2fix e0 (by rw[j3];exact he01) (by rw[j3];exact hwunit_0)
 let U:E (k''+2) ≃ₗᵢ[a3] E (k''+2):=U2.trans U1
 have hUe0:U e0=u₁:=by simp[U,hU2e0,hU1e]
 have hUe1:U e1=U1 zD:=by simp[U,hU2e1]
 have hu₂_U:u₂=ρ • U e0+u • U e1:=by
  have hv_dec:v'=ρ • e0+u • zD:=by
   dsimp only[zD,vperp];rw[F1,mul_inv_cancel₀ vS.ne',W9,hW]
  calc
   u₂=U1 v':=(U1.apply_symm_apply u₂).symm
   _=U1 (ρ • e0+u • zD):=by rw[hv_dec]
   _=ρ • U1 e0+u • U1 zD:=by rw[map_add,aA,aA]
   _=ρ • U e0+u • U e1:=by rw[hUe0,hU1e,hUe1]
 have hmpU:=s9 U
 let f':E (k''+2) →ₗᵢ[a3] E n:=f.comp U.toLinearIsometry
 let S_E:Set (E (k''+2)) :=
  {x:E (k''+2) | x∈f' ⁻¹' cube n ∧
   2*(1-t) < |2*a5 c*x 0+2*a5 d*(ρ*x 0+u*x 1)|}
 have hpreU:U ⁻¹' {x:E (k''+2) | x∈f ⁻¹' cube n ∧
   2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|}=S_E:=by
  ext x
  have h1:⟪u₁,U x⟫=x 0:=by rw[<-hUe0,U.inner_map_map];simp[e0,f2]
  have h2:⟪u₂,U x⟫=ρ*x 0+u*x 1:=by
   rw[hu₂_U,T7,d9,d9,U.inner_map_map,U.inner_map_map]
   simp[e0,e1,f2]
  change (f (U x)∈cube n∧2*(1-t) < |2*a5 c*⟪u₁,U x⟫+2*a5 d*⟪u₂,U x⟫|) ↔
   (f (U x)∈cube n∧2*(1-t) < |2*a5 c*x 0+2*a5 d*(ρ*x 0+u*x 1)|)
  rw[h1,h2]
 have hvol_U:volume {x:E (k''+2) | x∈f ⁻¹' cube n ∧
   2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|}=volume S_E:=by
  rw[<-hpreU,hmpU.measure_preimage]
  have hc_in:d7 (fun x:E (k''+2)=>|2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|):=by fun_prop
  have hmeas:v9 {x:E (k''+2) | x∈f ⁻¹' cube n ∧
    2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|} :=
   (F8 f).inter (cQ continuous_const hc_in).measurableSet
  exact hmeas.nullMeasurableSet
 rw[hvol_U]
 let p2:a3->a3->E k''->E (k''+2):=fun x₀ x₁ w=>e4 2 (e9 x₀ (e9 x₁ (oR w)))
 have hfiber_le:∀ x₀ x₁:a3,volume {w:E k'' | p2 x₀ x₁ w∈f' ⁻¹' cube n} ≤
   a9 (R*d6 f):=by
  intro x₀ x₁
  have hfr:=dE (n:=n) (k:=k''+2) (q:=q) (m:=C₁.card) (l:=C₂.card)
   (by omega) hq1 hlo hhi hm_le hl_le
  cases k'' with
  | zero =>
   have hvol0:(volume:Measure (E 0)) A9=1:=by
    have hmp:=A8 (Fin 0)
    have:(volume:Measure (Fin 0->a3)) A9=1:=by
     change iA (fun _:Fin 0=>(volume:Measure a3)) A9=1
     rw[oW];simp
    rw[<-this,<-hmp.measure_preimage v9.univ.nullMeasurableSet];rfl
   have h1le:(1:a3)<=R*d6 f:=f8 (hfr.1 rfl) (b5 hV_ge wN.le)
   calc
    volume {w:E 0 | p2 x₀ x₁ w∈f' ⁻¹' cube n}
     ≤ volume (A9:Set (E 0)):=v5 (Set.subset_univ _)
    _=a9 1:=by rw[hvol0,lO]
    _<=a9 (R*d6 f):=n4 h1le
  | succ k3 =>
   let yW:Finset (Fin n):=(C₁∪C₂)ᶜ
   let N:a4:=yW.card
   have hN_eq:N=n-C₁.card-C₂.card:=by
    dsimp only[N,yW];rw[nL,s6,Finset.card_union_of_disjoint xM];omega
   let y2:Fin N ≃ yW:=(yW.equivFinOfCardEq rfl).symm
   let xI:E (k3+1) →ₗᵢ[a3] E (k3+1+2) :=
    jF
     {toFun:=fun w=>p2 0 0 w
      map_add':=fun w1 w2=>by
       ext j;refine Fin.cases ?_ (fun j'=>Fin.cases ?_ (fun j''=>?_) j') j <;> simp[p2]
      map_smul':=fun s w=>by
       ext j;refine Fin.cases ?_ (fun j'=>Fin.cases ?_ (fun j''=>?_) j') j <;> simp[p2] }
     (fun w=>by
      change ‖p2 0 0 w‖=‖w‖
      have hsq:‖p2 0 0 w‖^2=‖w‖^2:=by
       rw[f1,f1,hD,hD]
       simp[p2]
      nlinarith [n6 (p2 0 0 w),n6 w])
   have hvanish:∀ i∈C₁∪C₂,∀ w:E (k3+1),f' (xI w) i=0:=by
    intro i hi w
    have heq:f' (xI w) i=⟪b8 f i,U (xI w)⟫:=by
     change f (U (xI w)) i=⟪b8 f i,U (xI w)⟫
     exact (w9 f i (U (xI w))).symm
    rw[heq]
    have h0:⟪u₁,U (xI w)⟫=0:=by
     rw[<-hUe0,U.inner_map_map];simp[e0,f2,xI,p2]
    have h1:⟪u₂,U (xI w)⟫=0:=by
     rw[hu₂_U,T7,d9,d9,U.inner_map_map,U.inner_map_map]
     simp[e0,e1,f2,xI,p2]
    rcases Y1.mp hi with hC1 | hC2
    ·obtain ⟨_,s,_,hrw⟩:=hC₁_spec i hC1;rw[hrw,d9,h0,p7]
    ·obtain ⟨_,s,_,hrw⟩:=hC₂_spec i hC2;rw[hrw,d9,h1,p7]
   let wX:E (k3+1) →ₗᵢ[a3] E N :=
    jF
     {toFun:=fun w=>e4 2 (fun j:Fin N=>f' (xI w) (y2 j).1)
      map_add':=fun w1 w2=>by ext j;simp
      map_smul':=fun s w=>by ext j;simp }
     (fun w=>by
      change ‖e4 2 (fun j:Fin N=>f' (xI w) (y2 j).1)‖=‖w‖
      have hsq:‖e4 2 (fun j:Fin N=>f' (xI w) (y2 j).1)‖^2=‖w‖^2:=by
       have hfull:‖f' (xI w)‖^2=‖w‖^2:=by rw[f'.norm_map,xI.norm_map]
       rw[<-hfull,f1,f1]
       have wG:∑ i:Fin n,(f' (xI w) i)^2=∑ i∈yW,(f' (xI w) i)^2:=by
        rw[<-J9 (y7 yW)]
        intro i _ hi
        have xY:i∈C₁∪C₂:=by
         simp only[yW,Finset.mem_compl,not_not] at hi;exact hi
        rw[hvanish i xY w,T5 C4]
       rw[wG]
       exact M8 (fun j _=>(y2 j).1) (fun j _=>(y2 j).2)
        (fun j1 _ j2 _ h=>y2.injective (aS.ext h))
        (fun i hi=>⟨y2.symm ⟨i,hi⟩,c6 _,by simp⟩) (fun _ _=>rfl)
      nlinarith [n6 w,n6 (e4 2 (fun j:Fin N=>f' (xI w) (y2 j).1))])
   have hsub_fib:{w:E (k3+1) | p2 x₀ x₁ w∈f' ⁻¹' cube n} ⊆
     {w:E (k3+1) | ∀ j:Fin N,|⟪b8 wX j,w⟫+f' (p2 x₀ x₁ 0) (y2 j).1| ≤ 1/2}:=by
    intro w hw j
    have hdec:p2 x₀ x₁ w=p2 x₀ x₁ 0+xI w:=by
     ext l;refine Fin.cases ?_ (fun l'=>Fin.cases ?_ (fun l''=>?_) l') l <;> simp[p2,xI]
    have h1:f' (p2 x₀ x₁ w) (y2 j).1=⟪b8 wX j,w⟫+f' (p2 x₀ x₁ 0) (y2 j).1:=by
     rw[hdec,map_add,fU,w9 wX j w]
     change f' (p2 x₀ x₁ 0) (y2 j).1+f' (xI w) (y2 j).1=f' (xI w) (y2 j).1+f' (p2 x₀ x₁ 0) (y2 j).1
     ring
    rw[<-h1];exact hw (y2 j).1
   have hBM:=BrunnMinkowski.volume_translated_slab_le (b8 wX) (fun _=>1/2)
    (fun j=>f' (p2 x₀ x₁ 0) (y2 j).1) (by
     have hN1_pos:(0:a3)<(N:a3)+1:=jO (p8 N) one_pos
     refine ⟨2*a5 ((N:a3)+1),g1 L3 (e5.mpr hN1_pos),fun w hw=>?_⟩
     rw[A1,I2]
     have hsq:‖w‖^2<=4*((N:a3)+1):=by
      rw[<-F0 wX w]
      calc
       ∑ j:Fin N,⟪b8 wX j,w⟫^2<=∑ _j:Fin N,(4:a3):=by
         refine j5 fun j _=>?_
         have h1:|⟪b8 wX j,w⟫| ≤ 3/2:=by linarith [hw j]
         nlinarith [v1 ⟪b8 wX j,w⟫,f4 ⟪b8 wX j,w⟫]
       _=4*(N:a3):=by simp[s4]
       _<=4*((N:a3)+1):=by linarith
     have h2sq:(2*a5 ((N:a3)+1))^2=4*((N:a3)+1):=by
      rw[t7,i7 hN1_pos.le];ring
     nlinarith [n6 w,g9 ((N:a3)+1)])
   have hrem_vol:volume {w:E (k3+1) | ∀ j:Fin N,|⟪b8 wX j,w⟫| ≤ 1/2}=d5 wX:=by
    unfold d5;rw[q2]
   have hIH_ap:d5 wX<=l7 N (k3+1):=by
    have hkgt:2<k3+1+2:=by omega
    have hsub_k:k3+1+2-2=k3+1:=by omega
    have hN_ge2:2*(k3+1)<=N:=by
     have hqk:q*(k3+1+2)=q*(k3+1)+2*q:=by ring
     have hqN:q*(k3+1)<=N:=by omega
     have h2q:2*(k3+1)<=q*(k3+1):=Y4 (k3+1) hq
     omega
    have:=hIH hkgt N (by omega) (hsub_k ▸ wX)
    simpa[hsub_k] using this
   have hfr2:c3 N (k3+1)<=R*d6 f:=by
    have h1:=hfr.2 (by omega:2<k3+1+2)
    rw[show k3+1+2-2=k3+1 by omega,<-hN_eq] at h1
    exact f8 h1 (b5 hV_ge wN.le)
   calc
    volume {w:E (k3+1) | p2 x₀ x₁ w∈f' ⁻¹' cube n}
     ≤ volume {w:E (k3+1) | ∀ j:Fin N,|⟪b8 wX j,w⟫+f' (p2 x₀ x₁ 0) (y2 j).1| ≤ 1/2} :=
      v5 hsub_fib
    _<=volume {w:E (k3+1) | ∀ j:Fin N,|⟪b8 wX j,w⟫| ≤ 1/2}:=hBM
    _=d5 wX:=hrem_vol
    _<=l7 N (k3+1):=hIH_ap
    _=a9 (c3 N (k3+1)):=rfl
    _<=a9 (R*d6 f):=n4 hfr2
 let xT:a3->a3->Prop:=fun x₀ x₁ =>
  |2*a5 c*x₀| ≤ 1∧|2*a5 d*(ρ*x₀+u*x₁)| ≤ 1 ∧
  2*(1-t) < |2*a5 c*x₀+2*a5 d*(ρ*x₀+u*x₁)|
 have hSE_imp_P:∀ x₀ x₁ (w:E k''),p2 x₀ x₁ w∈S_E->xT x₀ x₁:=by
  intro x₀ x₁ w hx
  obtain ⟨_,s1,hs1,hrow1⟩:=hC₁_spec i₁ hi₁
  obtain ⟨_,s2,hs2,hrow2⟩:=hC₂_spec i₂ hi₂
  have h0:⟪u₁,U (p2 x₀ x₁ w)⟫=x₀:=by
   rw[<-hUe0,U.inner_map_map];simp[e0,f2,p2]
  have h1:⟪u₂,U (p2 x₀ x₁ w)⟫=ρ*x₀+u*x₁:=by
   rw[hu₂_U,T7,d9,d9,U.inner_map_map,U.inner_map_map]
   simp[e0,e1,f2,p2]
  have hf1:|2*a5 c*x₀| ≤ 1:=by
   have hm1:|f' (p2 x₀ x₁ w) i₁| ≤ 1/2:=hx.1 i₁
   have heq1:f' (p2 x₀ x₁ w) i₁=s1*a5 c*x₀:=by
    change f (U (p2 x₀ x₁ w)) i₁=_
    rw[<-w9 f i₁,hrow1,d9,h0]
   rw[heq1,y9,y9,show |s1|=1 by rcases hs1 with rfl | rfl <;> norm_num,one_mul,<-y9] at hm1
   rw[mul_assoc,y9,g8 L3];linarith
  have hf2:|2*a5 d*(ρ*x₀+u*x₁)| ≤ 1:=by
   have hm2:|f' (p2 x₀ x₁ w) i₂| ≤ 1/2:=hx.1 i₂
   have heq2:f' (p2 x₀ x₁ w) i₂=s2*a5 d*(ρ*x₀+u*x₁):=by
    change f (U (p2 x₀ x₁ w)) i₂=_
    rw[<-w9 f i₂,hrow2,d9,h1]
   rw[heq2,y9,y9,show |s2|=1 by rcases hs2 with rfl | rfl <;> norm_num,one_mul,<-y9] at hm2
   rw[mul_assoc,y9,g8 L3];linarith
  have hf3:2*(1-t) < |2*a5 c*x₀+2*a5 d*(ρ*x₀+u*x₁)|:=by
   have:=hx.2;simpa[p2] using this
  exact ⟨hf1,hf2,hf3⟩
 have hSE_meas:v9 S_E :=
  (F8 f').inter
   (cQ continuous_const (((continuous_const.mul (B4 (0:Fin (k''+2))).continuous).add
    (continuous_const.mul ((continuous_const.mul (B4 (0:Fin (k''+2))).continuous).add
     (continuous_const.mul (B4 (1:Fin (k''+2))).continuous)))).abs)).measurableSet
 have hS_fubini:volume S_E<=a9 (R*d6 f)*∫⁻ x₀:a3,volume {x₁:a3 | xT x₀ x₁}:=by
  let S0:Set (Fin (k''+2)->a3):=(e4 2) ⁻¹' S_E
  have hS0_meas:v9 S0:=hSE_meas.preimage (P4 2 _).measurable
  have hvol0:volume S_E=(volume:Measure (Fin (k''+2)->a3)) S0:=by
   rw[(u5 (Fin (k''+2))).measure_preimage hSE_meas.nullMeasurableSet]
  let e1:=m6 (fun _:Fin (k''+2)=>a3) 0
  have hmp1:=q5 (fun _:Fin (k''+2)=>a3) 0
  let e2:=m6 (fun _:Fin (k''+1)=>a3) 0
  have hmp2:=q5 (fun _:Fin (k''+1)=>a3) 0
  have hvol1:(volume:Measure (Fin (k''+2)->a3)) S0 =
    ∫⁻ x₀:a3,(volume:Measure (Fin (k''+1)->a3)) {v | e4 2 (e9 x₀ v)∈S_E}:=by
   rw[<-hmp1.symm.measure_preimage hS0_meas.nullMeasurableSet,y5,
    tZ (e1.symm.measurable hS0_meas)]
   refine bW fun x₀=>?_
   congr 1;ext v;simp only[I4,l5,S0,e1,k1]
  have hvol2:∀ x₀:a3,(volume:Measure (Fin (k''+1)->a3)) {v | e4 2 (e9 x₀ v)∈S_E} ≤
    a9 (R*d6 f)*volume {x₁:a3 | xT x₀ x₁}:=by
   intro x₀
   let S1:Set (Fin (k''+1)->a3):={v | e4 2 (e9 x₀ v)∈S_E}
   have hS1_meas:v9 S1 :=
    hSE_meas.preimage ((P4 2 _).measurable.comp (D0 w4 bK))
   rw[<-hmp2.symm.measure_preimage hS1_meas.nullMeasurableSet,y5,
    tZ (e2.symm.measurable hS1_meas)]
   let E_cut:Set a3:={x₁:a3 | xT x₀ x₁}
   have hP_meas:v9 E_cut:=by
    have hc1:d7 (fun x₁:a3=>|2*a5 d*(ρ*x₀+u*x₁)|):=by fun_prop
    have hc2:d7 (fun x₁:a3=>|2*a5 c*x₀+2*a5 d*(ρ*x₀+u*x₁)|):=by fun_prop
    exact (O3 (continuous_const:d7 fun _:a3=>|2*a5 c*x₀|) continuous_const).measurableSet.inter
     ((O3 hc1 continuous_const).measurableSet.inter (cQ continuous_const hc2).measurableSet)
   calc
    ∫⁻ x₁:a3,(volume:Measure (Fin k''->a3)) (Prod.mk x₁ ⁻¹' (e2.symm ⁻¹' S1))
     ≤ ∫⁻ x₁:a3,E_cut.indicator (fun _=>a9 (R*d6 f)) x₁:=by
      refine nM fun x₁=>?_
      by_cases hP:x₁∈E_cut
      ·rw[l9 hP]
       have zP:Prod.mk x₁ ⁻¹' (e2.symm ⁻¹' S1)⊆(e4 2) ⁻¹' {w:E k'' | p2 x₀ x₁ w∈f' ⁻¹' cube n}:=by
        intro w hw
        have hw':p2 x₀ x₁ (e4 2 w)∈S_E:=by
         simpa only[I4,l5,S1,e2,k1,p2,cS] using hw
        exact hw'.1
       calc
        (volume:Measure (Fin k''->a3)) (Prod.mk x₁ ⁻¹' (e2.symm ⁻¹' S1))
         ≤ (volume:Measure (Fin k''->a3)) ((e4 2) ⁻¹' {w:E k'' | p2 x₀ x₁ w∈f' ⁻¹' cube n}) :=
          v5 zP
        _=volume {w:E k'' | p2 x₀ x₁ w∈f' ⁻¹' cube n}:=by
          rw[(u5 (Fin k'')).measure_preimage]
          have hcl:bM {w:E k'' | p2 x₀ x₁ w∈f' ⁻¹' cube n} :=
           (U6 n).preimage (f'.continuous.comp ((P4 2 _).comp
            (p0 continuous_const (p0 continuous_const (lA 2 _)))))
          exact hcl.measurableSet.nullMeasurableSet
        _<=a9 (R*d6 f):=hfiber_le x₀ x₁
      ·rw[m7 hP]
       have hemp:Prod.mk x₁ ⁻¹' (e2.symm ⁻¹' S1)=∅:=by
        ext w;simp only[I4,iQ,iff_false]
        intro hw
        have hw':p2 x₀ x₁ (e4 2 w)∈S_E:=by
         simpa only[l5,S1,e2,k1,p2,cS] using hw
        exact hP (hSE_imp_P x₀ x₁ (e4 2 w) hw')
       rw[hemp,bJ]
    _=a9 (R*d6 f)*volume E_cut:=by
      rw[lintegral_indicator_const hP_meas]
  rw[hvol0,hvol1]
  calc
   ∫⁻ x₀:a3,(volume:Measure (Fin (k''+1)->a3)) {v | e4 2 (e9 x₀ v)∈S_E}
    ≤ ∫⁻ x₀:a3,a9 (R*d6 f)*volume {x₁:a3 | xT x₀ x₁}:=nM hvol2
   _=a9 (R*d6 f)*∫⁻ x₀:a3,volume {x₁:a3 | xT x₀ x₁} :=
     fJ _ _ D4
 let a0:a3:=2*a5 c
 let a1:a3:=2*a5 d*u
 have ha0:0<a0:=by dsimp only[a0];positivity
 have ha1:0<a1:=by dsimp only[a1];positivity
 let Fz:a3->ℝ≥0∞:=(r0 (-1:a3) 1).indicator (fun z=>a9 (U3 t z))
 have hFz_meas:Measurable Fz:=(lV t).ennreal_ofReal.indicator H7
 have hslice_eq:∀ x₀:a3,volume {x₁:a3 | xT x₀ x₁}=a9 a1⁻¹*Fz (a0*x₀):=by
  intro x₀
  by_cases hx0:a0*x₀∈r0 (-1:a3) 1
  ·have hpre:{x₁:a3 | xT x₀ x₁} =
     (a1*·) ⁻¹' ((·+2*a5 d*ρ*x₀) ⁻¹' {z₂:a3 | |z₂| ≤ 1∧2*(1-t) < |a0*x₀+z₂|}):=by
    ext x₁
    simp only[l5,I4,xT,a0,a1]
    have hlin:2*a5 d*(ρ*x₀+u*x₁)=2*a5 d*u*x₁+2*a5 d*ρ*x₀:=by ring
    have hx0_abs:|2*a5 c*x₀| ≤ 1:=M6.mpr hx0
    rw[hlin];exact ⟨fun h=>h.2,fun h=>⟨hx0_abs,h⟩⟩
   rw[hpre,Real.volume_preimage_mul_left ha1.ne',g8 (x3.mpr ha1),
    measure_preimage_add_right volume (2*a5 d*ρ*x₀),
    oY ht0 ht1 hx0]
   dsimp only[Fz];rw[l9 hx0]
  ·have hemp:{x₁:a3 | xT x₀ x₁}=∅:=by
    ext x₁;simp only[l5,iQ,iff_false,xT]
    intro h;exact hx0 (M6.mp h.1)
   rw[hemp,bJ];dsimp only[Fz];rw[m7 hx0,p7]
 have h2d_area:∫⁻ x₀:a3,volume {x₁:a3 | xT x₀ x₁}=a9 (t^2/(g*u)):=by
  simp_rw[hslice_eq]
  rw[fJ _ _ D4]
  have hscale:∫⁻ x₀:a3,Fz (a0*x₀)=a9 a0⁻¹*a9 (4*t^2):=by
   have hmap:Measure.map (a0*·) volume=a9 a0⁻¹ • volume:=by
    simpa only[g8 (x3.mpr ha0)] using Real.map_volume_mul_left ha0.ne'
   rw[<-lintegral_map hFz_meas (measurable_const_mul a0),hmap,lintegral_smul_measure,l3]
   congr 1
   dsimp only[Fz];rw[lintegral_indicator H7,iG ht0 ht1]
  rw[hscale,<-mul_assoc,<-l1 (x3.mpr ha1).le,
   <-l1 (c7 (x3.mpr ha1).le (x3.mpr ha0).le)]
  congr 1
  have hcd_sq:a5 c*a5 d=g:=(E2 hL.le d).symm
  dsimp only[a0,a1]
  have hsc:a5 c≠0:=(e5.mpr hL).ne'
  have hsd:a5 d≠0:=(e5.mpr p1).ne'
  field_simp[hsc,hsd,vS.ne',wQ.ne']
  rw[<-hcd_sq];ring
 calc
  volume S_E
   ≤ a9 (R*d6 f)*∫⁻ x₀:a3,volume {x₁:a3 | xT x₀ x₁}:=hS_fubini
  _=a9 (R*d6 f)*a9 (t^2/(g*u)):=by rw[h2d_area]
  _=a9 (R*t^2/(g*u))*d5 f:=by
    rw[<-r3 f,
     <-l1 (c7 wN.le vZ.le),
     <-l1 (E5 (c7 wN.le (d2 t)) (c7 wQ.le vS.le))]
    congr 1;ring
set_option maxHeartbeats 600000 in
lemma dR {n k q:a4} (hk:2<=k) (hq:2<=q)
  (hlo:q*k<n) (hhi:n<(q+1)*k)
  (f:E k →ₗᵢ[a3] E n)
  (wW:∀ g:E k →ₗᵢ[a3] E n,d5 g<=d5 f)
  (hV_ge:c3 n k<=d6 f)
  (wE:∀ i:Fin n,1/((q+1:a4):a3)<=‖b8 f i‖^2∧‖b8 f i‖^2<=1/(q:a3))
  (hIH:2<k->∀ (N:a4),2*(k-2)<=N->∀ g:E (k-2) →ₗᵢ[a3] E N,
   d5 g<=l7 N (k-2))
  {C₁ C₂:Finset (Fin n)} (hC₁_ne:C₁.Nonempty) (hC₂_ne:C₂.Nonempty) (xM:J2 C₁ C₂)
  (hm_le:C₁.card<=q) (hl_le:C₂.card<=q)
  {c d:a3} {u₁ u₂:E k} (hu₁:‖u₁‖=1) (hu₂:‖u₂‖=1)
  (hC₁_spec:∀ i∈C₁,‖b8 f i‖^2=c∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 c) • u₁)
  (hC₂_spec:∀ i∈C₂,‖b8 f i‖^2=d∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 d) • u₂)
  (hρ_pos:0<⟪u₁,u₂⟫) (hρ_lt1:⟪u₁,u₂⟫<1) :
  let ρ:a3:=⟪u₁,u₂⟫
  let u:a3:=a5 (1 - ρ^2)
  let g:a3:=a5 (c*d)
  let h:a3:=(c+d)/2
  let L:a3:=h+g*ρ - g^2*u^2
  let R:a3:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-C₁.card-C₂.card))
  L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8:=by
 intro ρ u g h L R
 obtain ⟨i₁,hi₁⟩:=hC₁_ne
 obtain ⟨i₂,hi₂⟩:=hC₂_ne
 have hi₁₂:i₁≠i₂:=fun heq=>W6.mp xM hi₁ (heq ▸ hi₂)
 have xQ:1/((q+1:a4):a3)<=c:=(hC₁_spec i₁ hi₁).1 ▸ (wE i₁).1
 have y1:c<=1/(q:a3):=(hC₁_spec i₁ hi₁).1 ▸ (wE i₁).2
 have hd_lo:1/((q+1:a4):a3)<=d:=(hC₂_spec i₂ hi₂).1 ▸ (wE i₂).1
 have hd_hi:d<=1/(q:a3):=(hC₂_spec i₂ hi₂).1 ▸ (wE i₂).2
 have hq1:1<=q:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have hL:0<c:=e8 (by positivity) xQ
 have p1:0<d:=e8 (by positivity) hd_lo
 have hc_le_half:c<=1/2:=f8 y1 (k6 (by norm_num) (by exact_mod_cast hq))
 have hd_le_half:d<=1/2:=f8 hd_hi (k6 (by norm_num) (by exact_mod_cast hq))
 have vS:0<u:=e5.mpr (by nlinarith)
 have zE:u^2=1 - ρ^2:=i7 (by nlinarith)
 have hu_le1:u<=1:=Real.sqrt_le_one.mpr (by nlinarith [d2 ρ])
 have wQ:0<g:=e5.mpr (g1 hL p1)
 have hg_sq:g^2=c*d:=i7 (g1 hL p1).le
 have hg_le_q:g<=1/(q:a3):=by
  have:g^2<=(1/(q:a3))^2:=by rw[hg_sq];nlinarith
  nlinarith [V4.mpr hQ]
 have hR_ge_q:1/(q:a3)<=R:=by
  dsimp only[R];rw[dI]
  have h1:(1:a3)<=a5 ((((q+1:a4):a3)/(q:a3))^(2*q-C₁.card-C₂.card)):=by
   rw[<-dN]
   exact bX (one_le_pow₀ ((lC hQ).mpr (by push_cast;linarith)))
  nlinarith [x3.mpr hQ]
 have wN:0<R:=e8 (V4.mpr hQ) hR_ge_q
 have hL_pos:0<L:=by
  have hcd:c*d<h:=by dsimp only[h];nlinarith
  have hgu2:g^2*u^2<=c*d:=by rw[hg_sq,zE];nlinarith [d2 ρ]
  dsimp only[L];nlinarith [g1 wQ hρ_pos]
 have hL_le1:L<=1:=by
  have hh_pos:0<h:=by dsimp only[h];linarith
  have hg_le_h:g<=h:=by
   have:g^2<=h^2:=by rw[hg_sq];dsimp only[h];nlinarith [d2 (c-d)]
   nlinarith
  have hgρ:g*ρ<=h:=by nlinarith
  have hh_le:h<=1/2:=by dsimp only[h];linarith
  dsimp only[L];linarith [d2 (g*u)]
 have hcut_vol:∀ t:a3,0<t->t<=1/2 →
   volume {x:E k | x∈f ⁻¹' cube n∧2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|} ≤
    a9 (R*t^2/(g*u))*d5 f:=fun t ht0 ht1 =>
  iT hk hq hlo hhi f hV_ge wE hIH ⟨i₁,hi₁⟩ ⟨i₂,hi₂⟩ xM hm_le hl_le
   hu₁ hu₂ hC₁_spec hC₂_spec hρ_pos hρ_lt1 ht0 ht1
 let t:a3:=L*g*u/(2*R)
 have ht0:0<t:=by dsimp only[t];positivity
 have ht1:t<=1/2:=by
  dsimp only[t];rw[div_le_div_iff₀ (by positivity) L3]
  have h1:L*g*u<=1*R*1 :=
   n7 (n7 hL_le1 (f8 hg_le_q hR_ge_q) wQ.le B1) hu_le1 vS.le (c7 B1 wN.le)
  linarith
 obtain ⟨_,s1,hs1,hrow1⟩:=hC₁_spec i₁ hi₁
 obtain ⟨_,s2,hs2,hrow2⟩:=hC₂_spec i₂ hi₂
 have hs1_sq:s1^2=1:=by rcases hs1 with rfl | rfl <;> norm_num
 have hs2_sq:s2^2=1:=by rcases hs2 with rfl | rfl <;> norm_num
 let v:E k:=a5 c • u₁
 let w:E k:=a5 d • u₂
 have hv_row:b8 f i₁=s1 • v:=by rw[hrow1,F1]
 have hw_row:b8 f i₂=s2 • w:=by rw[hrow2,F1]
 have hv_sq:‖v‖^2=c:=by
  dsimp only[v];rw[G4,t7,d3,v1,i7 hL.le,hu₁];ring
 have hw_sq:‖w‖^2=d:=by
  dsimp only[w];rw[G4,t7,d3,v1,i7 p1.le,hu₂];ring
 have hvw:⟪v,w⟫=g*ρ:=by
  dsimp only[v,w,ρ];rw[d9,j8,<-mul_assoc,<-E2 hL.le d]
 let wV:E k:=(a5 2)⁻¹ • (v+w)
 let vY:E k:=(a5 2)⁻¹ • (v-w)
 have hpp_sq:‖wV‖^2=h+g*ρ:=by
  dsimp only[wV,h]
  rw[G4,t7,d3,v1,inv_pow,i7 (by norm_num),
   eT,hv_sq,hw_sq,hvw];ring
 have hpm_sq:‖vY‖^2=h-g*ρ:=by
  dsimp only[vY,h]
  rw[G4,t7,d3,v1,inv_pow,i7 (by norm_num),
   O4,hv_sq,hw_sq,hvw];ring
 have hpm_pp:⟪vY,wV⟫=(c-d)/2:=by
  dsimp only[vY,wV]
  rw[d9,j8,dL,I1,I1,
   g6,g6,j3 w v,hv_sq,hw_sq]
  have h2:(a5 2)⁻¹*(a5 2)⁻¹=1/2:=by
   rw[<-mul_inv,T4 (by norm_num)];norm_num
  linear_combination ((c-d)/1)*h2
 let α:a3:=(1-t)⁻¹^2-1
 have hα_pos:0<α:=by
  dsimp only[α]
  have h1:1<(1-t)⁻¹:=one_lt_inv_iff₀.mpr ⟨by linarith,by linarith⟩
  nlinarith
 let wD:Fin n->E k:=fun i=>if i=i₁∨i=i₂ then (2*(1-t))⁻¹ • (v+w) else b8 f i
 let M:Matrix (Fin k) (Fin k) a3:=1+(-1:a3) • k0 vY+α • k0 wV
 have hM_eq:∀ r s,M r s=∑ i:Fin n,wD i r*wD i s:=by
  intro r s
  have hfull:(1:Matrix (Fin k) (Fin k) a3) r s=∑ i:Fin n,b8 f i r*b8 f i s:=by
   rw[<-r8 f];simp[k0,z9]
  have hi2_er:i₂∈b4.erase i₁:=p5.mpr ⟨hi₁₂.symm,c6 i₂⟩
  have hsum_new:∑ i:Fin n,wD i r*wD i s =
    (∑ i:Fin n,b8 f i r*b8 f i s)-(b8 f i₁ r*b8 f i₁ s+b8 f i₂ r*b8 f i₂ s) +
     (wD i₁ r*wD i₁ s+wD i₂ r*wD i₂ s):=by
   have hA:=y3 b4 (fun i=>wD i r*wD i s) (c6 i₁)
   have hA2:=y3 (b4.erase i₁) (fun i=>wD i r*wD i s) hi2_er
   have hB:=y3 b4 (fun i=>b8 f i r*b8 f i s) (c6 i₁)
   have hB2:=y3 (b4.erase i₁) (fun i=>b8 f i r*b8 f i s) hi2_er
   have hrest:∑ i∈(b4.erase i₁).erase i₂,wD i r*wD i s =
     ∑ i∈(b4.erase i₁).erase i₂,b8 f i r*b8 f i s :=
    b6 rfl fun i hi=>by
     have hne2:i≠i₂:=(p5.mp hi).1
     have hne1:i≠i₁:=(p5.mp (p5.mp hi).2).1
     simp[wD,hne1,hne2]
   linarith
  rw[hsum_new,<-hfull]
  have hri1:b8 f i₁ r*b8 f i₁ s=v r*v s:=by
   rw[hv_row];simp only[w0,l3];linear_combination (v r*v s)*hs1_sq
  have hri2:b8 f i₂ r*b8 f i₂ s=w r*w s:=by
   rw[hw_row];simp only[w0,l3];linear_combination (w r*w s)*hs2_sq
  have han1:wD i₁ r*wD i₁ s=(2*(1-t))⁻¹^2*((v r+w r)*(v s+w s)):=by
   simp only[wD,true_or,↓v6,w0,fU,l3];ring
  have han2:wD i₂ r*wD i₂ s=(2*(1-t))⁻¹^2*((v r+w r)*(v s+w s)):=by
   simp only[wD,or_true,↓v6,w0,fU,l3];ring
  rw[hri1,hri2,han1,han2]
  simp only[M,Q8,s7,l3,k0,p6,
   vY,wV,w0,fU,PiLp.sub_apply,α]
  have h2:(a5 2)⁻¹*(a5 2)⁻¹=1/2:=by
   rw[<-sq,inv_pow,i7 (by norm_num),dI]
  have h1t:(1-t)≠0:=by linarith
  have h2t:(2*(1-t))⁻¹^2=(1-t)⁻¹^2/4:=by field_simp[h1t];ring
  rw[h2t]
  have hmul2:∀ x y:a3,(a5 2)⁻¹*x*((a5 2)⁻¹*y)=(1/2)*(x*y) :=
   fun x y=>by linear_combination (x*y)*h2
  rw[hmul2,hmul2];ring
 have hM_pd:M.PosDef:=by
  rw[E0]
  refine ⟨by ext r s;simp[M,qJ,k0,cU,eq_comm];ring,fun x hx=>?_⟩
  let xE:E k:=e4 2 x
  have hxE:xE≠0:=fun h0=>hx (by ext j;exact C7 (fun z:E k=>z j) h0)
  have hquad:star x ⬝ᵥ (M *ᵥ x)=‖xE‖^2 - ⟪vY,xE⟫^2+α*⟪wV,xE⟫^2:=by
   dsimp only[M]
   simp only[fZ,U8,fA,nN,
    lX,l3,neg_one_mul]
   have hd:star x ⬝ᵥ x=‖xE‖^2:=by rw[f1];simp[H8,sq,xE]
   have h1:star x ⬝ᵥ (k0 vY *ᵥ x)=⟪vY,xE⟫^2:=by simpa[xE] using t6 vY xE
   have h2:star x ⬝ᵥ (k0 wV *ᵥ x)=⟪wV,xE⟫^2:=by simpa[xE] using t6 wV xE
   rw[hd,h1,h2];ring
  rw[hquad]
  have hcs:⟪vY,xE⟫^2<=‖vY‖^2*‖xE‖^2:=by
   have h1:=q6 vY xE
   have h2:=G5 (f4 _) h1
   simp only[<-sq,v1,t7] at h2;exact h2
  have hpm_lt1:‖vY‖^2<1:=by rw[hpm_sq];dsimp only[h];linarith [g1 wQ hρ_pos]
  have y0:0<‖xE‖^2:=v8 (l6.mpr hxE)
  nlinarith only[hcs,hpm_lt1,y0,c7 hα_pos.le (d2 ⟪wV,xE⟫)]
 have hM_det:M.det=1-h+g*ρ+L*α:=by
  have h1:=eQ (-1:a3) α vY wV
  dsimp only[M]
  rw[h1,hpm_sq,hpp_sq,hpm_pp]
  have hL_id:(1-h+g*ρ)*(h+g*ρ)+((c-d)/2)^2=L:=by
   dsimp only[L,h];rw[zE];linear_combination hg_sq
  linear_combination α*hL_id
 obtain ⟨g_new,_,hg_vol⟩:=x8 wD M hM_eq hM_pd
 let xD:Set (E k):={x:E k | x∈f ⁻¹' cube n∧|2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫| ≤ 2*(1-t)}
 let S_cut:Set (E k):={x:E k | x∈f ⁻¹' cube n∧2*(1-t) < |2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫|}
 have hkeep_sub:xD⊆{x:E k | ∀ i:Fin n,|⟪wD i,x⟫| ≤ 1/2}:=by
  intro x hx i
  dsimp only[wD]
  split_ifs with hi
  ·rw[d9,y9,g8 (x3.mpr (by linarith:0<2*(1-t))),
    inv_mul_le_iff₀ (by linarith:0<2*(1-t))]
   have hvwx:⟪v+w,x⟫=(2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫)/2:=by
    dsimp only[v,w];rw[T7,d9,d9];ring
   rw[hvwx,qP,g8 (by norm_num:(0:a3)<2)];linarith [hx.2]
  ·have hfx:=hx.1;rw[q2] at hfx;exact hfx i
 have hcover:f ⁻¹' cube n⊆xD∪S_cut:=fun x hx=>by
  by_cases hle:|2*a5 c*⟪u₁,x⟫+2*a5 d*⟪u₂,x⟫| ≤ 2*(1-t)
  ·exact Or.inl ⟨hx,hle⟩
  ·exact Or.inr ⟨hx,lD hle⟩
 have hkeep_ge:(1-R*t^2/(g*u))*d6 f<=(volume xD).toReal:=by
  have hadd:d5 f<=volume xD+volume S_cut :=
   f8 (v5 hcover) (measure_union_le xD S_cut)
  have hcut:=hcut_vol t ht0 ht1
  have htot:d5 f<=volume xD+a9 (R*t^2/(g*u))*d5 f :=
   f8 hadd (hZ lE hcut)
  have hfinK:volume xD≠⊤:=ne_of_lt (r4 (v5 (fun _ hx=>hx.1)) (B5 f))
  have hfinC:a9 (R*t^2/(g*u))*d5 f≠⊤ :=
   ENNReal.mul_ne_top D4 (B5 f).ne
  have yA:=K4 (ENNReal.add_ne_top.mpr ⟨hfinK,hfinC⟩) htot
  rw[ENNReal.toReal_add hfinK hfinC,aF,m1 (by positivity)] at yA
  change d6 f<=(volume xD).toReal+R*t^2/(g*u)*d6 f at yA
  linarith
 have hLt_eq:R*t^2/(g*u)=L*t/2:=by
  dsimp only[t];field_simp[wQ.ne',vS.ne',wN.ne']
 have hLt_le:L*t<=1/2:=by
  have:=n7 hL_le1 ht1 ht0.le B1;linarith
 have h1m_pos:0<1-R*t^2/(g*u):=by rw[hLt_eq];linarith
 have h54:M.det*(1-L*t/2)^2<=1:=by
  have zF:a9 (a5 M.det)*volume xD<=d5 f :=
   calc
    a9 (a5 M.det)*volume xD
     ≤ a9 (a5 M.det)*volume {x:E k | ∀ i:Fin n,|⟪wD i,x⟫| ≤ 1/2} :=
      b5 (v5 hkeep_sub) bot_le
    _=d5 g_new:=hg_vol.symm
    _<=d5 f:=wW g_new
  have yA:=K4 (B5 f).ne zF
  rw[aF,m1 (g9 _)] at yA
  change a5 M.det*(volume xD).toReal<=d6 f at yA
  have h1:a5 M.det*((1-R*t^2/(g*u))*d6 f)<=d6 f :=
   f8 (b5 hkeep_ge (g9 _)) yA
  have h2:a5 M.det*(1-R*t^2/(g*u))<=1:=by
   have hVf:=J4 f
   exact le_of_mul_le_mul_right (by linarith) hVf
  have hsq:=G5 (c7 (g9 _) h1m_pos.le) h2
  simp only[<-sq,t7,i7 hM_pd.det_pos.le,O0] at hsq
  rwa[hLt_eq] at hsq
 have hLt_lt1:L*t<1:=by linarith
 have hpen:(1-L*t/2)⁻¹^2-1<=L*t/(1-t):=by
  have hsq_ge:1-L*t<=(1-L*t/2)^2:=by nlinarith only[d2 (L*t)]
  have hinv_le:(1-L*t/2)⁻¹^2<=(1-L*t)⁻¹:=by
   rw[inv_pow]
   exact inv_anti₀ (by linarith) hsq_ge
  have zP:(1-L*t)⁻¹ - 1=L*t/(1-L*t):=by field_simp[(by linarith:1-L*t≠0)];ring
  have xH:L*t/(1-L*t)<=L*t/(1-t) :=
   w3 (g1 hL_pos ht0).le (by linarith) (by nlinarith only[hL_le1,ht0])
  linarith
 have hloss_ge:L*t/(1-t)^2<=h-g*ρ:=by
  have h1:M.det<=(1-L*t/2)⁻¹^2:=by
   rw[inv_pow,<-dI,le_div_iff₀ (v8 (by linarith))]
   exact h54
  rw[hM_det] at h1
  have h2:L*α - ((1-L*t/2)⁻¹^2-1)<=h-g*ρ:=by linarith
  have hid:L*α - L*t/(1-t)=L*t/(1-t)^2:=by
   dsimp only[α];field_simp[(by linarith:1-t≠0)];ring
  linarith
 have hcd_abs:|c-d| ≤ g^2*u^2:=by
  have h1:=B6 f wW i₁ i₂ hi₁₂ (by rw[(hC₁_spec i₁ hi₁).1];linarith)
  have h2:=B6 f wW i₂ i₁ hi₁₂.symm (by rw[(hC₂_spec i₂ hi₂).1];linarith)
  have hip:⟪b8 f i₁,b8 f i₂⟫^2=g^2*ρ^2:=by
   rw[hv_row,hw_row,d9,j8,hvw,t7,t7,hs1_sq,hs2_sq,one_mul,one_mul,t7]
  rw[(hC₁_spec i₁ hi₁).1,(hC₂_spec i₂ hi₂).1,hip] at h1
  rw[(hC₁_spec i₁ hi₁).1,(hC₂_spec i₂ hi₂).1,j3,hip] at h2
  rw[M6];constructor <;> nlinarith only[h1,h2,hg_sq,zE]
 have hmg:h-g<=g^3*u^4/8:=by
  have hgh:g<=h:=by
   have:g^2<=h^2:=by rw[hg_sq];dsimp only[h];nlinarith only[d2 (c-d)]
   nlinarith only[this,wQ,show 0<h by dsimp only[h];linarith]
  have hdiff_id:4*(h+g)*(h-g)=(c-d)^2:=by
   dsimp only[h];linear_combination -4*hg_sq
  have hsq_le:(c-d)^2<=(g^2*u^2)^2:=by
   have hm:=G5 (f4 _) hcd_abs
   simpa only[<-sq,v1] using hm
  have h8g:8*g*(h-g)<=(g^2*u^2)^2:=by nlinarith only[hdiff_id,hsq_le,hgh]
  have xK:=s8 h8g (by positivity:(0:a3)<=8*g)
  have hlhs:8*g*(h-g)/(8*g)=h-g:=by field_simp[wQ.ne']
  have hrhs:(g^2*u^2)^2/(8*g)=g^3*u^4/8:=by field_simp[wQ.ne']
  linarith
 have zK:L*t/(1-t)^2<=g*(1 - ρ)+g^3*u^4/8:=by linarith
 have xK:=s8 zK (g1 wQ vS).le
 have hlhs:L*t/(1-t)^2/(g*u)=L^2/(2*R*(1-L*g*u/(2*R))^2):=by
  dsimp only[t];field_simp[wQ.ne',vS.ne',wN.ne',(by linarith:1-L*g*u/(2*R)≠0)]
 have hrhs:(g*(1 - ρ)+g^3*u^4/8)/(g*u)=(1 - ρ)/u+c*d*u^3/8:=by
  rw[show g^3=g*g^2 by ring,hg_sq];field_simp[wQ.ne',vS.ne']
 linarith
def kY (q:a4) (z:a3):a3 :=
 let a:a3:=1/((q+1:a4):a3)
 (a/2)*(1+(a+z)/3+(a^2+a*z+z^2)/6 +
  (a^3+a^2*z+a*z^2+z^3)/(10*(1-a)))
lemma uG {q:a4} (hq:1<=q) {c:a3}
  (hcl:1/((q+1:a4):a3)<=c) (hch:c<=1/(q:a3)) :
  V0 q c<=(1-(q:a3)*c)*(((q+1:a4):a3)*c-1)*kY q (1-(q:a3)*c):=by
 have hQ:(0:a3)<(q:a4):=i3.mpr hq
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 let a:a3:=1/((q+1:a4):a3)
 let b:a3:=1/(q:a3)
 have yH:0<a:=V4.mpr hR
 have h1a:1-a=(q:a3)/((q+1:a4):a3):=by dsimp only[a];push_cast;field_simp[hR.ne'];ring
 have zG:0<1-a:=by rw[h1a];positivity
 let P:a3->a3:=fun x =>
  let z:=1-(q:a3)*x
  (1/(q:a3))*((a*z-z^2)/2+(a^2*z-z^3)/6 +
   (a^3*z-z^4)/12+(a^4*z-z^5)/(20*(1-a)))
 have hP_eq:∀ x:a3,P x=(1-(q:a3)*x)*(((q+1:a4):a3)*x-1)*kY q (1-(q:a3)*x):=fun x=>by
  dsimp only[P,kY,a]
  have hq1:((q+1:a4):a3)=(q:a3)+1:=by push_cast;rfl
  rw[hq1];field_simp[hQ.ne',(show (q:a3)+1≠0 by linarith)];ring
 rw[<-hP_eq c]
 let g:a3->a3:=fun x=>P x-V0 q x
 let g':a3->a3:=fun x =>
  -((a-2*(1-(q:a3)*x))/2+(a^2-3*(1-(q:a3)*x)^2)/6 +
   (a^3-4*(1-(q:a3)*x)^3)/12+(a^4-5*(1-(q:a3)*x)^4)/(20*(1-a))) -
  (-b7 ((q:a3)*x)-1+(q:a3)*b7 (1+1/(q:a3)))
 have hpsi_d:∀ x:a3,0<x →
   c9 (V0 q) (-b7 ((q:a3)*x)-1+(q:a3)*b7 (1+1/(q:a3))) x:=fun x hx=>by
  unfold V0
  have hqx:0<(q:a3)*x:=g1 hQ hx
  have wR:c9 (fun t:a3=>(q:a3)*t) (q:a3) x :=
   b1 (b2 ((f6 x).const_mul (q:a3)) (by ring)) (by ext t;rfl)
  have hlog:c9 (fun t:a3=>b7 ((q:a3)*t)) (1/x) x :=
   b1 (b2 (wR.log hqx.ne') (by field_simp[hQ.ne',hx.ne'])) (by ext t;rfl)
  have hd1:c9 (fun t:a3=>-t*b7 ((q:a3)*t)) (-b7 ((q:a3)*x)-1) x:=by
   have hm:=(f6 x).neg.mul hlog
   exact b1 (b2 hm (by simp only[Pi.neg_apply,id_eq];field_simp[hx.ne'];ring)) (by ext t;rfl)
  have hd2:c9 (fun t:a3=>(1-(q:a3)*t)*b7 (1+1/(q:a3)))
    (-(q:a3)*b7 (1+1/(q:a3))) x:=by
   have hlin:c9 (fun t:a3=>1-(q:a3)*t) (-(q:a3)) x :=
    b1 (b2 ((j9 x (1:a3)).sub ((f6 x).const_mul (q:a3))) (by ring)) (by ext t;rfl)
   exact b1 (hlin.mul_const _) (by ext t;rfl)
  exact b1 (b2 (hd1.sub hd2) (by ring)) (by ext t;rfl)
 have hP_d:∀ x:a3,c9 P
   (-((a-2*(1-(q:a3)*x))/2+(a^2-3*(1-(q:a3)*x)^2)/6 +
    (a^3-4*(1-(q:a3)*x)^3)/12+(a^4-5*(1-(q:a3)*x)^4)/(20*(1-a)))) x:=fun x=>by
  have hz:c9 (fun t:a3=>1-(q:a3)*t) (-(q:a3)) x :=
   b1 (b2 ((j9 x (1:a3)).sub ((f6 x).const_mul (q:a3))) (by ring)) (by ext t;rfl)
  have hp1:c9 (fun t:a3=>(a*(1-(q:a3)*t)-(1-(q:a3)*t)^2)/2)
    (-(q:a3)*(a-2*(1-(q:a3)*x))/2) x :=
   b1 (b2 (((hz.const_mul a).sub (hz.pow 2)).div_const 2) (by ring)) (by ext t;rfl)
  have hp2:c9 (fun t:a3=>(a^2*(1-(q:a3)*t)-(1-(q:a3)*t)^3)/6)
    (-(q:a3)*(a^2-3*(1-(q:a3)*x)^2)/6) x :=
   b1 (b2 (((hz.const_mul (a^2)).sub (hz.pow 3)).div_const 6) (by ring)) (by ext t;rfl)
  have hp3:c9 (fun t:a3=>(a^3*(1-(q:a3)*t)-(1-(q:a3)*t)^4)/12)
    (-(q:a3)*(a^3-4*(1-(q:a3)*x)^3)/12) x :=
   b1 (b2 (((hz.const_mul (a^3)).sub (hz.pow 4)).div_const 12) (by ring)) (by ext t;rfl)
  have hp4:c9 (fun t:a3=>(a^4*(1-(q:a3)*t)-(1-(q:a3)*t)^5)/(20*(1-a)))
    (-(q:a3)*(a^4-5*(1-(q:a3)*x)^4)/(20*(1-a))) x :=
   b1 (b2 (((hz.const_mul (a^4)).sub (hz.pow 5)).div_const (20*(1-a))) (by ring)) (by ext t;rfl)
  have htot:=(((hp1.add hp2).add hp3).add hp4).const_mul (1/(q:a3))
  exact b1 (b2 htot (by field_simp[hQ.ne',zG.ne'];ring)) (by ext t;rfl)
 have hg_d:∀ x:a3,0<x->c9 g (g' x) x:=fun x hx=>(hP_d x).sub (hpsi_d x hx)
 have hg'_d:∀ x:a3,0<x →
   c9 g' (1/x-(q:a3)*(1+(1-(q:a3)*x)+(1-(q:a3)*x)^2+(1-(q:a3)*x)^3/(1-a))) x:=fun x hx=>by
  have hz:c9 (fun t:a3=>1-(q:a3)*t) (-(q:a3)) x :=
   b1 (b2 ((j9 x (1:a3)).sub ((f6 x).const_mul (q:a3))) (by ring)) (by ext t;rfl)
  have hq1:c9 (fun t:a3=>(a-2*(1-(q:a3)*t))/2) (q:a3) x :=
   b1 (b2 (((j9 x a).sub (hz.const_mul 2)).div_const 2) (by ring)) (by ext t;rfl)
  have hq2:c9 (fun t:a3=>(a^2-3*(1-(q:a3)*t)^2)/6) ((q:a3)*(1-(q:a3)*x)) x :=
   b1 (b2 (((j9 x (a^2)).sub ((hz.pow 2).const_mul 3)).div_const 6) (by ring)) (by ext t;rfl)
  have hq3:c9 (fun t:a3=>(a^3-4*(1-(q:a3)*t)^3)/12) ((q:a3)*(1-(q:a3)*x)^2) x :=
   b1 (b2 (((j9 x (a^3)).sub ((hz.pow 3).const_mul 4)).div_const 12) (by ring)) (by ext t;rfl)
  have hq4:c9 (fun t:a3=>(a^4-5*(1-(q:a3)*t)^4)/(20*(1-a)))
    ((q:a3)*(1-(q:a3)*x)^3/(1-a)) x :=
   b1 (b2 (((j9 x (a^4)).sub ((hz.pow 4).const_mul 5)).div_const (20*(1-a))) (by field_simp[zG.ne'];ring)) (by ext t;rfl)
  have hlog:c9 (fun t:a3=>-b7 ((q:a3)*t)-1+(q:a3)*b7 (1+1/(q:a3))) (-(1/x)) x:=by
   have hm:c9 (fun t:a3=>(q:a3)*t) (q:a3) x :=
    b1 (b2 ((f6 x).const_mul (q:a3)) (by ring)) (by ext t;rfl)
   have hl:c9 (fun t:a3=>b7 ((q:a3)*t)) (1/x) x :=
    b1 (b2 (hm.log (g1 hQ hx).ne') (by field_simp[hQ.ne',hx.ne'])) (by ext t;rfl)
   exact b1 ((hl.neg.sub_const 1).add_const _) (by ext t;rfl)
  exact b1 (b2 ((((hq1.add hq2).add hq3).add hq4).neg.sub hlog) (by field_simp[zG.ne'];ring)) (by ext t;rfl)
 have hg'_anti:AntitoneOn g' (r0 a b):=by
  refine hV (cE a b)
   (fun x hx=>(hg'_d x (e8 yH hx.1)).continuousAt.continuousWithinAt)
   (fun x hx=>(hg'_d x (e8 yH (A6 hx).1)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hxm:=A6 hx
  have vQ:0<x:=e8 yH hxm.1
  rw[(hg'_d x vQ).deriv]
  set z:=1-(q:a3)*x
  have hz_nn:0<=z:=by
   have:=b5 hxm.2 hQ.le
   dsimp only[b] at this;rw[g2 hQ.ne'] at this;linarith
  have hz_le_a:z<=a:=by
   have h1:(q:a3)*a<=(q:a3)*x:=b5 hxm.1 hQ.le
   have hqa:1-(q:a3)*a=a:=by dsimp only[a];push_cast;field_simp[hR.ne'];ring
   linarith
  have h1z_pos:0<1-z:=by dsimp only[z];linarith [g1 hQ vQ]
  have hid:1/x-(q:a3)*(1+z+z^2+z^3/(1-a)) =
    (q:a3)*z^3*(1/(1-z)-1/(1-a)):=by
   have hqx:1-z=(q:a3)*x:=by dsimp only[z];ring
   rw[hqx];field_simp[hQ.ne',vQ.ne',zG.ne'];ring
  rw[hid]
  have zS:1/(1-z)-1/(1-a)<=0:=by
   have:1/(1-z)<=1/(1-a):=k6 zG (by linarith)
   linarith
  exact T6 (c7 hQ.le (pO hz_nn 3)) zS
 have hga:g a=0:=by
  dsimp only[g];rw[hP_eq a]
  have hpa:V0 q a=0:=by
   have hb:=bA hq (lF a) (k6 hQ (by push_cast;linarith))
   rw[show ((q+1:a4):a3)*a-1=0 by dsimp only[a];rw[g2 hR.ne',J0],p7,p7] at hb
   linarith
  rw[hpa,show ((q+1:a4):a3)*a-1=0 by dsimp only[a];rw[g2 hR.ne',J0]];ring
 have hgb:g b=0:=by
  dsimp only[g];rw[hP_eq b]
  have hpb:V0 q b=0:=by
   have hb:=bA hq (k6 hQ (by push_cast;linarith)) (lF b)
   rw[show 1-(q:a3)*b=0 by dsimp only[b];rw[g2 hQ.ne',J0],N0,p7] at hb
   linarith
  rw[hpb,show 1-(q:a3)*b=0 by dsimp only[b];rw[g2 hQ.ne',J0]];ring
 suffices hnn:0<=g c by dsimp only[g] at hnn;linarith
 by_contra hlt;push_neg at hlt
 have hca:a<c:=k7 hcl (fun heq=>by rw[<-heq,hga] at hlt;linarith)
 have hcb:c<b:=k7 hch (fun heq=>by rw[heq,hgb] at hlt;linarith)
 obtain ⟨x1,hx1,hgx1⟩:=aB g g' hca
  (fun x hx=>(hg_d x (e8 yH hx.1)).continuousAt.continuousWithinAt)
  (fun x hx=>hg_d x (v2 yH hx.1))
 obtain ⟨x2,hx2,hgx2⟩:=aB g g' hcb
  (fun x hx=>(hg_d x (e8 yH (f8 hca.le hx.1))).continuousAt.continuousWithinAt)
  (fun x hx=>hg_d x (v2 yH (v2 hca hx.1)))
 have h1neg:g' x1<0:=by rw[hgx1,hga,sub_zero];exact div_neg_of_neg_of_pos hlt (I7.mpr hca)
 have h2pos:0<g' x2:=by rw[hgx2,hgb,zero_sub];exact div_pos (neg_pos.mpr hlt) (I7.mpr hcb)
 have hanti:=hg'_anti ⟨hx1.1.le,f8 hx1.2.le hcb.le⟩ ⟨f8 hca.le hx2.1.le,hx2.2.le⟩ (f8 hx1.2.le hx2.1.le)
 linarith
end
structure Q where
 n:Int
 d:Nat
def tJ:Nat->Nat->Nat->Nat
 | 0,_,_=>1
 | _+1,a,0=>a
 | k+1,a,b=>tJ k b (a % b)
def Q.oJ (a:Q):Q :=
 if a.d<=1000000 then a else
 let g:=tJ 24 a.n.natAbs a.d
 if g<=1 then a
 else if a.n % (g:Int) == 0 && a.d % g == 0 then ⟨a.n/(g:Int),a.d/g⟩
 else a
def Q.D5 (k:Nat):Q:=⟨(k:Int),1⟩
def Q.mk' (n:Int) (d:Nat):Q:=Q.oJ ⟨n,d⟩
def Q.kA (a b:Q):Q:=Q.oJ ⟨a.n*(b.d:Int)+b.n*(a.d:Int),a.d*b.d⟩
def Q.eJ (a b:Q):Q:=Q.oJ ⟨a.n*(b.d:Int)-b.n*(a.d:Int),a.d*b.d⟩
def Q.H6 (a b:Q):Q:=Q.oJ ⟨a.n*b.n,a.d*b.d⟩
def Q.kZ (a b:Q):Q :=
 if b.n<0 then Q.oJ ⟨-a.n*(b.d:Int),a.d*b.n.natAbs⟩
 else Q.oJ ⟨a.n*(b.d:Int),a.d*b.n.natAbs⟩
def Q.sq (a:Q):Q:=Q.H6 a a
def Q.lt (a b:Q):Bool:=decide (a.n*(b.d:Int)<b.n*(a.d:Int))
def Q.le (a b:Q):Bool:=decide (a.n*(b.d:Int)<=b.n*(a.d:Int))
def Q.vL (a b:Q):Q:=if Q.le a b then a else b
def Q.vK (a b:Q):Q:=if Q.le a b then b else a
def Q.vM (a:Q):Nat->Q
 | 0=>⟨1,1⟩
 | k+1=>Q.H6 a (Q.vM a k)
inductive l8
 | P
 | R (tn:a4)
 | X (l r:l8)
 | Y (l r:l8)
def Y7:Q:=⟨2453,10000⟩
def kH:Nat->Q
 | 2=>⟨485,396⟩
 | 3=>⟨265,229⟩
 | _=>⟨161,144⟩
def tB (q:Nat) (z:Q):Q :=
 let a:Q:=⟨1,q+1⟩
 let a2:=Q.sq a
 let z2:=Q.sq z
 let t1:=Q.kZ (Q.kA a z) ⟨3,1⟩
 let t2:=Q.kZ (Q.kA (Q.kA a2 (Q.H6 a z)) z2) ⟨6,1⟩
 let t3:=Q.kZ (Q.kA (Q.kA (Q.H6 a2 a) (Q.H6 a2 z)) (Q.kA (Q.H6 a z2) (Q.H6 z2 z)))
  (Q.H6 ⟨10,1⟩ (Q.eJ ⟨1,1⟩ a))
 Q.H6 (Q.kZ a ⟨2,1⟩) (Q.kA (Q.kA ⟨1,1⟩ t1) (Q.kA t2 t3))
def tI (q:Nat) (lo hi:Q):Q :=
 let wK:Q:=Q.mk' (2*q+1:Nat) (2*q*(q+1))
 let cEv:Q:=if Q.lt wK lo then lo else if Q.lt hi wK then hi else wK
 Q.H6 (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 q) cEv)) (Q.eJ (Q.H6 (Q.D5 (q+1)) cEv) ⟨1,1⟩)
def iY (q j:Nat) (lo hi:Q):Q :=
 let zHi:=Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 q) lo)
 let C:=tB q zHi
 let q1inv:=Q.eJ (Q.D5 (q+1)) (Q.kZ ⟨1,1⟩ hi)
 if j == q then Q.H6 (Q.H6 ⟨1,2⟩ C) q1inv
 else
  let hp:=Q.H6 (Q.H6 (Q.H6 ⟨1,2⟩ C) (Q.kZ zHi (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo)))) q1inv
  let denom:=Q.vL (Q.H6 lo (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo))) (Q.H6 hi (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) hi)))
  let hq2:=Q.kZ (Q.H6 C (tI q lo hi)) (Q.H6 ⟨2,1⟩ denom)
  Q.vL hp hq2
def q3 (q m l:Nat):Q :=
 let b:Q:=⟨1,q⟩
 let e:=2*q-m - l
 let j:=e/2
 let i:=e % 2
 Q.H6 (Q.H6 b (Q.vM (Q.kA ⟨1,1⟩ b) j)) (if i == 1 then kH q else ⟨1,1⟩)
def nU (S K v:Q):Bool :=
 Q.lt (Q.H6 ⟨5,1⟩ (Q.sq (Q.H6 (Q.H6 S K) (Q.kA ⟨15,1⟩ v)))) (Q.H6 ⟨3,1⟩ (Q.sq v))
def k5 (q m l:Nat) (Rp:Q):l8->Q->Q->Q->Q->Bool
 | .X cl cr,x,X,y,Y =>
   let mid:=if x.d == X.d then ⟨x.n+X.n,2*x.d⟩ else Q.oJ ⟨x.n*(X.d:Int)+X.n*(x.d:Int),2*x.d*X.d⟩
   k5 q m l Rp cl x mid y Y && k5 q m l Rp cr mid X y Y
 | .Y cl cr,x,X,y,Y =>
   let mid:=if y.d == Y.d then ⟨y.n+Y.n,2*y.d⟩ else Q.oJ ⟨y.n*(Y.d:Int)+Y.n*(y.d:Int),2*y.d*Y.d⟩
   k5 q m l Rp cl x X y mid && k5 q m l Rp cr x X mid Y
 | .P,x,X,y,Y =>
   let S:=Q.kA (iY q m x X) (iY q l y Y)
   let K:=Q.kA ⟨2,9⟩ (Q.H6 Y7 (Q.eJ (Q.eJ ⟨2,1⟩ (Q.H6 (Q.D5 m) x)) (Q.H6 (Q.D5 l) y)))
   let vp:=Q.eJ ⟨1,1⟩ (Q.kZ (Q.H6 (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 m) x)) (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 l) y)))
    (Q.H6 (Q.H6 (Q.D5 m) (Q.D5 l)) (Q.H6 x y)))
   let v0:=Q.vK (Q.vK ⟨0,1⟩ vp) (Q.vK (Q.eJ (Q.kZ ⟨1,1⟩ X) (Q.kZ ⟨1,1⟩ y)) (Q.eJ (Q.kZ ⟨1,1⟩ Y) (Q.kZ ⟨1,1⟩ x)))
   nU S K v0
 | .R tn,x,X,y,Y =>
   let S:=Q.kA (iY q m x X) (iY q l y Y)
   let K:=Q.kA ⟨2,9⟩ (Q.H6 Y7 (Q.eJ (Q.eJ ⟨2,1⟩ (Q.H6 (Q.D5 m) x)) (Q.H6 (Q.D5 l) y)))
   let T:Q:=Q.mk' (tn:Int) 256
   let T2:=Q.sq T
   let U:=Q.kZ (Q.H6 ⟨2,1⟩ T) (Q.kA ⟨1,1⟩ T2)
   let U2:=Q.sq U
   let zC:=Q.kZ (Q.eJ ⟨1,1⟩ T2) (Q.kA ⟨1,1⟩ T2)
   let gm:=Q.kZ (Q.H6 ⟨2,1⟩ (Q.H6 x y)) (Q.kA x y)
   let Lm:=Q.eJ (Q.kA (Q.kZ (Q.kA x y) ⟨2,1⟩) (Q.H6 gm zC)) (Q.H6 (Q.H6 X Y) U2)
   let eta:=Q.kZ (Q.H6 Lm gm) (Q.H6 ⟨2,1⟩ Rp)
   decide (0<tn∧tn<=256) && nU S K U2 &&
    Q.lt ⟨0,1⟩ Lm && Q.le ⟨0,1⟩ eta && Q.le eta ⟨1,2⟩ &&
    Q.lt (Q.H6 (Q.H6 (Q.H6 ⟨2,1⟩ Rp) T) (Q.H6 (Q.kA ⟨1,1⟩ (Q.kZ (Q.H6 (Q.H6 X Y) U2) ⟨4,1⟩)) (Q.sq (Q.eJ ⟨1,1⟩ (Q.H6 eta U))))) (Q.sq Lm)
section
open l8
def sG:l8:=(X (Y (X (Y (X (Y (R 59) (R 69)) (Y (R 69) (X (R 74) (Y (R 73) (R 77))))) (X (Y (R 74) P) (Y (X (Y (R 76) (R 77)) (Y (R 79) (R 81))) (X (R 78) (R 82))))) (Y (X (Y (R 74) (X (Y (R 76) (R 79)) (Y (R 77) (R 81)))) (Y P (X (Y (R 78) (R 82)) (R 82)))) (X (Y (X (Y (X (R 80) (R 82)) (X (R 82) (R 83))) (Y (X (R 82) (R 83)) (X (R 84) (R 85)))) (X (R 84) (Y (R 86) (R 85)))) (Y (X (Y (R 84) (R 86)) (Y (R 84) (R 85))) (R 87))))) (X (Y (X P (R 81)) P) (Y (X (R 85) (R 86)) (R 78)))) (Y (X (Y (X (Y P (R 81)) P) (X (Y (R 85) (R 86)) (R 84))) (R 82)) (R 84)))
def mP:l8:=(X (Y (R 66) (R 79)) (R 83))
def mO:l8:=(Y (X (R 81) (Y (R 82) (R 88))) (X (Y (X (R 80) (R 85)) (X (R 85) (Y (R 87) (X (R 87) (R 89))))) (Y (X (R 89) (Y (R 89) (X (R 90) (R 91)))) (X (Y (X (R 89) (R 91)) (X (R 91) (Y (R 92) (X (R 92) (Y P P))))) (Y (X (R 92) (Y (R 92) (R 93))) (X (Y (X (R 92) (R 93)) (X (Y P P) P)) (Y (X P P) (X P P))))))))
def mN:l8:=(Y (X (Y (R 86) (R 91)) (R 91)) (X (Y (X (Y (R 91) (X (R 92) P)) (Y P P)) (X (Y (X (Y P P) P) (X (Y P P) P)) (Y P P))) (Y P P)))
def mM:l8:=(Y P (X (Y P P) P))
def mL:l8:=(Y (X (Y (R 87) (X (R 86) (R 89))) (Y (X (R 89) (Y (R 90) (X (R 90) (R 91)))) (X (Y (R 90) (X P P)) (Y (X (R 91) (Y P P)) (X (Y P P) (Y P P)))))) (X (Y (X (R 88) (Y (X P P) (X P P))) (X (Y P P) (Y (X P P) P))) (Y (X (Y (X P P) (X P P)) (Y (X P (Y P P)) (X P P))) (X (Y (X P P) (X P P)) (Y (X P P) (X P P))))))
def mK:l8:=(Y (X (Y (X (R 91) (R 92)) (X (Y P P) (Y P P))) (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P)))) (X (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))) (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P)))))
def mJ:l8:=(Y (X (Y (X (Y P P) P) (X (Y P P) P)) (Y (X P P) (X P P))) (X (Y (X (Y P P) P) (X P P)) (Y (X P P) (X P P))))
def mI:l8:=(X (Y (X (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))) (Y (X (Y P P) P) (X P P))) (X (Y (X P P) (X P P)) (Y (X P P) (X P P)))) (Y (X (Y (X P P) (X P P)) (Y (X P P) (X P P))) (X (Y (X P P) (X P P)) (Y (X P P) (X P P)))))
def mH:l8:=(Y (X (Y (X (Y P P) (Y P P)) (X P (Y P P))) (Y (X (Y (X P P) (X P P)) (Y (X P P) (X P P))) (X (Y P P) (Y (X P P) (X P P))))) (X (Y (X P P) (X P P)) (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P)))))
def kX:l8:=(X (Y (X (Y (X P P) (X P P)) (Y (X P P) (X P P))) (X (Y (X P P) (X P P)) (Y (X P P) (X P P)))) (Y (X (Y (X P P) (X P P)) (Y P P)) (X (Y (X P P) (X P P)) (Y P P))))
def kW:l8:=(X (Y (X (Y (X P P) P) (Y (X P P) P)) (X (Y P P) (Y P P))) (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))))
def kV:l8:=(Y (X (Y (X (Y (X (Y P P) P) (X (Y P P) P)) (Y P P)) (X (Y (X (Y P P) P) (X (Y P P) P)) (Y P P))) (Y P P)) (X (Y (X (Y (X (Y P P) P) (X (Y P P) P)) (Y P P)) (X (Y (X (Y P P) P) (X P P)) (Y P P))) (Y P P)))
def kU:l8:=(X (Y (X (Y (X P P) (X P P)) (Y (X P (Y P P)) (X P P))) (X (Y P P) (Y (X P P) (X P P)))) (Y (X (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))) (Y (X (Y P P) (Y P P)) (X (Y P P) P))) (X (Y (X P P) (X P P)) (Y (X P P) (X P P)))))
def kT:l8:=(X (Y (X (Y P P) (Y (X P P) P)) (X P (Y P P))) (Y (X (Y (X P P) (X P P)) (Y (X P P) (X P P))) (X (Y P P) (Y P P))))
def kS:l8:=(Y (X (Y (X (Y (X P P) (X P P)) (Y P P)) (X (Y (X P P) (X P P)) (Y P P))) (Y P P)) (X (Y (X (Y P P) (Y P P)) (X (Y P P) P)) (Y P P)))
def kR:l8:=(Y (X (Y P P) P) (X (Y P P) P))
def kQ:l8:=(X (Y (X (Y (X (Y (X P P) (X P P)) (Y (X (Y P P) (Y P P)) (X P P))) (X (Y (X P P) P) (Y (X P P) (X P P)))) (Y (X (Y (X (Y P P) P) (X P P)) (Y P P)) (X (Y (X P P) P) P))) (X (Y (X (Y P P) (Y P P)) (X P P)) (Y (X (Y P P) P) (X P P)))) (Y (X (Y P P) P) P))
def kP:l8:=(X (Y (X (Y (X P P) P) (Y P P)) (X P P)) (Y P P))
def sE:l8:=(Y (Y (X (Y mP (X mO mN)) mM) (X (Y (X (Y (X mL (Y (X mK mJ) mI)) (X mH (Y kX kW))) kV) (X (Y kU kT) kS)) kR)) (Y kQ kP))
def sC:l8:=(X (Y (X (Y P P) (Y P P)) (X (Y P P) (Y (X P P) (X P P)))) (Y (X (Y P (X P P)) (Y P (X P P))) (X (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))) (Y (X (Y P P) (Y P P)) (X (Y P P) (Y P P))))))
def sA:l8:=(X (Y (X (Y (R 51) (R 54)) (Y (R 54) (R 57))) (R 57)) (R 57))
def rY:l8:=(X (Y (X (Y (R 55) (R 60)) (Y (R 57) (R 62))) (R 64)) (R 64))
def rW:l8:=(X (Y (X (Y (X (Y (R 51) (R 68)) (Y (R 55) (R 71))) (X (Y (X (Y P P) P) P) (Y (X P P) P))) (Y (X (Y (R 57) (R 72)) (Y P P)) (X (Y P P) (Y P P)))) (X (Y P P) (Y P P))) (Y (X (Y (R 73) P) (Y P P)) (X (Y P P) P)))
def rU:l8:=(X (Y (X (R 62) (R 66)) P) P)
def rS:l8:=(X (Y P P) P)
def rQ:l8:=(X P P)
def rO:l8:=(X (Y (X (Y (R 38) (R 40)) (R 43)) (R 42)) (R 42))
def rL:l8:=(X (Y (X (R 43) (R 45)) (R 44)) (R 44))
def rJ:l8:=(X (Y (X (R 49) (R 51)) (R 53)) (R 53))
def rH:l8:=(X (Y (X (Y (X (R 56) (Y (R 44) P)) (X (Y P P) P)) (Y (X (R 59) (R 60)) P)) P) (Y (X (Y P P) (Y P P)) P))
def rF:l8:=(R 47)
def rD:l8:=(R 54)
def rA:l8:=P
def qY:l8:=P
def qW:l8:=P
def qU:l8:=P
end
set_option maxHeartbeats 4000000 in
lemma sF:k5 2 1 1 (q3 2 1 1) sG ⟨2,6⟩ ⟨3,6⟩ ⟨2,6⟩ ⟨3,6⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oI:k5 2 1 2 (q3 2 1 2) mP ⟨2,6⟩ ⟨5,12⟩ ⟨2,6⟩ ⟨612,1728⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oH:k5 2 1 2 (q3 2 1 2) mO ⟨2,6⟩ ⟨54,144⟩ ⟨612,1728⟩ ⟨54,144⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oG:k5 2 1 2 (q3 2 1 2) mN ⟨54,144⟩ ⟨5,12⟩ ⟨612,1728⟩ ⟨54,144⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oF:k5 2 1 2 (q3 2 1 2) mM ⟨5,12⟩ ⟨3,6⟩ ⟨2,6⟩ ⟨54,144⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oE:k5 2 1 2 (q3 2 1 2) mL ⟨2,6⟩ ⟨612,1728⟩ ⟨54,144⟩ ⟨383616,995328⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oD:k5 2 1 2 (q3 2 1 2) mK ⟨612,1728⟩ ⟨181440,497664⟩ ⟨54,144⟩ ⟨73,192⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oC:k5 2 1 2 (q3 2 1 2) mJ ⟨181440,497664⟩ ⟨54,144⟩ ⟨54,144⟩ ⟨73,192⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oB:k5 2 1 2 (q3 2 1 2) mI ⟨612,1728⟩ ⟨54,144⟩ ⟨73,192⟩ ⟨383616,995328⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma oA:k5 2 1 2 (q3 2 1 2) mH ⟨2,6⟩ ⟨612,1728⟩ ⟨383616,995328⟩ ⟨1368,3456⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nF:k5 2 1 2 (q3 2 1 2) kX ⟨612,1728⟩ ⟨54,144⟩ ⟨383616,995328⟩ ⟨25,64⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nE:k5 2 1 2 (q3 2 1 2) kW ⟨612,1728⟩ ⟨54,144⟩ ⟨25,64⟩ ⟨1368,3456⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nD:k5 2 1 2 (q3 2 1 2) kV ⟨54,144⟩ ⟨5,12⟩ ⟨54,144⟩ ⟨1368,3456⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nC:k5 2 1 2 (q3 2 1 2) kU ⟨2,6⟩ ⟨54,144⟩ ⟨1368,3456⟩ ⟨33696,82944⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nB:k5 2 1 2 (q3 2 1 2) kT ⟨2,6⟩ ⟨54,144⟩ ⟨33696,82944⟩ ⟨5,12⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma nA:k5 2 1 2 (q3 2 1 2) kS ⟨54,144⟩ ⟨5,12⟩ ⟨1368,3456⟩ ⟨5,12⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma mZ:k5 2 1 2 (q3 2 1 2) kR ⟨5,12⟩ ⟨3,6⟩ ⟨54,144⟩ ⟨5,12⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma mY:k5 2 1 2 (q3 2 1 2) kQ ⟨2,6⟩ ⟨3,6⟩ ⟨5,12⟩ ⟨66,144⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma mX:k5 2 1 2 (q3 2 1 2) kP ⟨2,6⟩ ⟨3,6⟩ ⟨66,144⟩ ⟨3,6⟩=true:=rfl
lemma sD:k5 2 1 2 (q3 2 1 2) sE ⟨2,6⟩ ⟨3,6⟩ ⟨2,6⟩ ⟨3,6⟩=true:=(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨oI,(n9 _ _).mpr ⟨oH,oG⟩⟩,oF⟩,(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨oE,(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨oD,oC⟩,oB⟩⟩,(n9 _ _).mpr ⟨oA,(n9 _ _).mpr ⟨nF,nE⟩⟩⟩,nD⟩,(n9 _ _).mpr ⟨(n9 _ _).mpr ⟨nC,nB⟩,nA⟩⟩,mZ⟩⟩,(n9 _ _).mpr ⟨mY,mX⟩⟩
set_option maxHeartbeats 4000000 in
lemma sB:k5 2 2 2 (q3 2 2 2) sC ⟨2,6⟩ ⟨3,6⟩ ⟨2,6⟩ ⟨3,6⟩=true:=rfl
lemma rZ:k5 3 1 1 (q3 3 1 1) sA ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
lemma rX:k5 3 1 2 (q3 3 1 2) rY ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
set_option maxHeartbeats 4000000 in
lemma rV:k5 3 1 3 (q3 3 1 3) rW ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
lemma rT:k5 3 2 2 (q3 3 2 2) rU ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
lemma rR:k5 3 2 3 (q3 3 2 3) rS ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
lemma rP:k5 3 3 3 (q3 3 3 3) rQ ⟨3,12⟩ ⟨4,12⟩ ⟨3,12⟩ ⟨4,12⟩=true:=rfl
lemma rM:k5 4 1 1 (q3 4 1 1) rO ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma rK:k5 4 1 2 (q3 4 1 2) rL ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma rI:k5 4 1 3 (q3 4 1 3) rJ ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma rG:k5 4 1 4 (q3 4 1 4) rH ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma rE:k5 4 2 2 (q3 4 2 2) rF ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma rB:k5 4 2 3 (q3 4 2 3) rD ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma qZ:k5 4 2 4 (q3 4 2 4) rA ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma qX:k5 4 3 3 (q3 4 3 3) qY ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma qV:k5 4 3 4 (q3 4 3 4) qW ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
lemma qT:k5 4 4 4 (q3 4 4 4) qU ⟨4,20⟩ ⟨5,20⟩ ⟨4,20⟩ ⟨5,20⟩=true:=rfl
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Matrix
open OMA.S_arxiv_2611_30144
def Q.r (a:Q):a3:=(a.n:a3)/(a.d:a3)
lemma Q.dF {a:Q} (ha:0<a.d):0<(Q.oJ a).d∧(Q.oJ a).r=a.r:=by
 unfold Q.oJ
 by_cases h1:a.d<=1000000
 ·rw[E4 h1];exact ⟨ha,rfl⟩
 ·rw[A0 h1];dsimp only[]
  set g:=tJ 24 a.n.natAbs a.d
  by_cases h2:g<=1
  ·rw[E4 h2];exact ⟨ha,rfl⟩
  ·rw[A0 h2]
   by_cases h3:(a.n % (g:Int) == 0 && a.d % g == 0)=true
   ·rw[E4 h3]
    simp only[n9,pS] at h3
    have hg0:0<g:=by omega
    have hgd:g ∣ a.d:=Nat.dvd_of_mod_eq_zero h3.2
    have hgn:(g:Int) ∣ a.n:=Int.dvd_of_emod_eq_zero h3.1
    have p1:0<a.d/g:=gW (Nat.le_of_dvd ha hgd) hg0
    refine ⟨p1,?_⟩
    simp only[Q.r]
    have hn_mul:((a.n/(g:Int):Int):a3)*(g:a3)=(a.n:a3):=by
     have h:=Int.ediv_mul_cancel hgn;exact_mod_cast h
    have hd_mul:((a.d/g:Nat):a3)*(g:a3)=(a.d:a3):=by
     have h:=Nat.div_mul_cancel hgd;exact_mod_cast h
    have hadr:(a.d:a3)≠0:=A2.mpr ha.ne'
    have hdg:((a.d/g:Nat):a3)≠0:=A2.mpr p1.ne'
    rw[div_eq_div_iff hdg hadr]
    calc
     ((a.n/(g:Int):Int):a3)*(a.d:a3)
      = ((a.n/(g:Int):Int):a3)*(((a.d/g:Nat):a3)*(g:a3)):=by rw[hd_mul]
     _=(((a.n/(g:Int):Int):a3)*(g:a3))*((a.d/g:Nat):a3):=by ring
     _=(a.n:a3)*((a.d/g:Nat):a3):=by rw[hn_mul]
   ·rw[A0 h3];exact ⟨ha,rfl⟩
lemma Q.o9 (k:Nat):0<(Q.D5 k).d∧(Q.D5 k).r=(k:a3):=by
 refine ⟨k4,?_⟩;simp[Q.D5,Q.r]
lemma Q.uJ (n:Int) {d:Nat} (hd:0<d) :
  0<(Q.mk' n d).d∧(Q.mk' n d).r=(n:a3)/(d:a3) :=
 Q.dF (a:=⟨n,d⟩) hd
lemma Q.z8 {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  0<(Q.kA a b).d∧(Q.kA a b).r=a.r+b.r:=by
 have h:=Q.dF (a:=⟨a.n*(b.d:Int)+b.n*(a.d:Int),a.d*b.d⟩) (gV ha hb)
 refine ⟨h.1,?_⟩
 rw[Q.kA,h.2];simp only[Q.r];push_cast
 have had:(a.d:a3)≠0:=A2.mpr ha.ne'
 have hbd:(b.d:a3)≠0:=A2.mpr hb.ne'
 field_simp[had,hbd]
lemma Q.E1 {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  0<(Q.eJ a b).d∧(Q.eJ a b).r=a.r-b.r:=by
 have h:=Q.dF (a:=⟨a.n*(b.d:Int)-b.n*(a.d:Int),a.d*b.d⟩) (gV ha hb)
 refine ⟨h.1,?_⟩
 rw[Q.eJ,h.2];simp only[Q.r];push_cast
 have had:(a.d:a3)≠0:=A2.mpr ha.ne'
 have hbd:(b.d:a3)≠0:=A2.mpr hb.ne'
 field_simp[had,hbd]
lemma Q.l0 {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  0<(Q.H6 a b).d∧(Q.H6 a b).r=a.r*b.r:=by
 have h:=Q.dF (a:=⟨a.n*b.n,a.d*b.d⟩) (gV ha hb)
 refine ⟨h.1,?_⟩
 rw[Q.H6,h.2];simp only[Q.r];push_cast;ring
lemma Q.gI {a:Q} (ha:0<a.d) :
  0<(Q.sq a).d∧(Q.sq a).r=a.r^2:=by
 have h:=Q.l0 ha ha;exact ⟨h.1,by rw[Q.sq,h.2,pow_two]⟩
lemma Q.H1 {a b:Q} (ha:0<a.d) (hb:0<b.d) (hbn:b.r≠0) :
  0<(Q.kZ a b).d∧(Q.kZ a b).r=a.r/b.r:=by
 have had:(a.d:a3)≠0:=A2.mpr ha.ne'
 have hbd:(b.d:a3)≠0:=A2.mpr hb.ne'
 have hbnI:b.n≠0:=fun h0=>hbn (by simp[Q.r,h0])
 have hbnR:(b.n:a3)≠0:=Int.cast_ne_zero.mpr hbnI
 have hba:0<b.n.natAbs:=Int.natAbs_pos.mpr hbnI
 unfold Q.kZ;split_ifs with hneg
 ·have h:=Q.dF (a:=⟨-a.n*(b.d:Int),a.d*b.n.natAbs⟩) (gV ha hba)
  refine ⟨h.1,?_⟩
  rw[h.2];simp only[Q.r];push_cast
  have habs:(b.n.natAbs:a3)=-(b.n:a3):=by
   have hi:(b.n.natAbs:Int)=-b.n:=by rw[Int.natCast_natAbs,cF hneg]
   have hr:((b.n.natAbs:Int):a3)=((-b.n:Int):a3):=C7 Int.cast hi
   simpa using hr
  rw[habs];field_simp[had,hbd,hbnR]
 ·have h:=Q.dF (a:=⟨a.n*(b.d:Int),a.d*b.n.natAbs⟩) (gV ha hba)
  refine ⟨h.1,?_⟩
  rw[h.2];simp only[Q.r];push_cast
  have habs:(b.n.natAbs:a3)=(b.n:a3):=by
   have hi:(b.n.natAbs:Int)=b.n:=by rw[Int.natCast_natAbs,j7 (F3.mp hneg)]
   have hr:((b.n.natAbs:Int):a3)=(b.n:a3):=C7 Int.cast hi
   simpa using hr
  rw[habs];field_simp[had,hbd,hbnR]
lemma Q.vJ {a:Q} (ha:0<a.d) (k:Nat) :
  0<(Q.vM a k).d∧(Q.vM a k).r=a.r^k:=by
 induction k with
 | zero=>exact ⟨k4,by simp[Q.vM,Q.r]⟩
 | succ k ih =>
  have h:=Q.l0 ha ih.1
  exact ⟨h.1,by rw[Q.vM,h.2,ih.2,pow_succ']⟩
lemma Q.pG {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  Q.le a b=true↔a.r<=b.r:=by
 simp only[Q.le,jD,Q.r]
 rw[div_le_div_iff₀ (i3.mpr ha) (i3.mpr hb)]
 constructor <;> intro h <;> exact_mod_cast h
lemma Q.sI {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  Q.lt a b=true↔a.r<b.r:=by
 simp only[Q.lt,jD,Q.r]
 rw[div_lt_div_iff₀ (i3.mpr ha) (i3.mpr hb)]
 constructor <;> intro h <;> exact_mod_cast h
lemma Q.uK {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  0<(Q.vL a b).d∧(Q.vL a b).r=Min.min a.r b.r:=by
 unfold Q.vL;split_ifs with h
 ·exact ⟨ha,(G7 ((Q.pG ha hb).mp h)).symm⟩
 ·have hgt:b.r<a.r:=lD fun hle=>h ((Q.pG ha hb).mpr hle)
  exact ⟨hb,(D7 hgt.le).symm⟩
lemma Q.sH {a b:Q} (ha:0<a.d) (hb:0<b.d) :
  0<(Q.vK a b).d∧(Q.vK a b).r=Max.max a.r b.r:=by
 unfold Q.vK;split_ifs with h
 ·exact ⟨hb,(dJ ((Q.pG ha hb).mp h)).symm⟩
 ·have hgt:b.r<a.r:=lD fun hle=>h ((Q.pG ha hb).mpr hle)
  exact ⟨ha,(fI hgt.le).symm⟩
lemma Q.uL {x X:Q} (hx:0<x.d) (hX:0<X.d) :
  let mid:Q:=if x.d == X.d then ⟨x.n+X.n,2*x.d⟩
   else Q.oJ ⟨x.n*(X.d:Int)+X.n*(x.d:Int),2*x.d*X.d⟩
  0< mid.d∧mid.r=(x.r+X.r)/2:=by
 intro mid;dsimp only[mid];split_ifs with hEq
 ·have hd:x.d=X.d:=pS.mp hEq
  refine ⟨by dsimp;omega,?_⟩
  simp only[Q.r,hd];push_cast
  have hXd:(X.d:a3)≠0:=A2.mpr hX.ne'
  field_simp[hXd]
 ·have h:=Q.dF (a:=⟨x.n*(X.d:Int)+X.n*(x.d:Int),2*x.d*X.d⟩) (by positivity)
  refine ⟨h.1,?_⟩
  rw[h.2];simp only[Q.r];push_cast
  have hxd:(x.d:a3)≠0:=A2.mpr hx.ne'
  have hXd:(X.d:a3)≠0:=A2.mpr hX.ne'
  field_simp[hxd,hXd]
lemma U0:2/(3*a7 1)<=Y7.r:=by
 have he:(2.7182818283:a3)<a7 1:=Real.exp_one_gt_d9
 have hg:Y7.r=2453/10000:=by unfold Y7 Q.r;norm_num
 rw[hg,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
lemma mF {q:a4} (hq:q=2∨q=3∨q=4) :
  0<(kH q).d∧a5 (((q+1:a4):a3)/(q:a3))<=(kH q).r:=by
 rcases hq with rfl | rfl | rfl <;> unfold kH Q.r <;>
  refine ⟨by decide,?_⟩ <;> (rw[oL (by norm_num)];norm_num)
lemma tM {q m l:a4} (hq:q=2∨q=3∨q=4) :
  0<(q3 q m l).d ∧
  (q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))<=(q3 q m l).r:=by
 have hQ:0<q:=by rcases hq with rfl | rfl | rfl <;> omega
 have hqR:(0:a3)<(q:a4):=i3.mpr hQ
 set e:=2*q-m - l
 have hb:0<(⟨1,q⟩:Q).d:=hQ
 have h1b:=Q.z8 (a:=⟨1,1⟩) (b:=⟨1,q⟩) k4 hb
 have hpow:=Q.vJ h1b.1 (e/2)
 have hbm:=Q.l0 hb hpow.1
 have hsq:0<(if (e % 2 == 1) then kH q else ⟨1,1⟩).d:=by
  by_cases h1:e % 2=1
  ·simp only[h1,sP,↓v6];exact (mF hq).1
  ·simp only[pS,h1,↓v6];exact k4
 have yT:=Q.l0 hbm.1 hsq
 refine ⟨yT.1,?_⟩
 rw[q3,yT.2,hbm.2,hpow.2,h1b.2]
 have hbR:(⟨1,q⟩:Q).r=(q:a3)⁻¹:=by simp[Q.r]
 have h1R:(⟨1,1⟩:Q).r=1:=by simp[Q.r]
 rw[hbR,h1R]
 have hrat_eq:((q+1:a4):a3)/(q:a3)=1+(q:a3)⁻¹:=by push_cast;field_simp[hqR.ne']
 have he:e=2*(e/2)+e % 2:=(B7 e 2).symm
 have hsqrt:a5 ((((q+1:a4):a3)/(q:a3))^e) =
   (1+(q:a3)⁻¹)^(e/2)*(if e % 2=1 then a5 (((q+1:a4):a3)/(q:a3)) else 1):=by
  have h1:(((q+1:a4):a3)/(q:a3))^e =
    ((1+(q:a3)⁻¹)^(e/2))^2*(((q+1:a4):a3)/(q:a3))^(e % 2):=by
   rw[<-hrat_eq];conv_lhs=>rw[he,pow_add,s4 2 (e/2),pow_mul]
  rw[h1,E2 (by positivity),B9 (by positivity)]
  have hmod:e % 2=0∨e % 2=1:=by omega
  rcases hmod with h0 | h1'
  ·simp[h0]
  ·simp[h1']
 rw[hsqrt,<-mul_assoc]
 refine b5 ?_ (by positivity)
 by_cases h1:e % 2=1
 ·simp only[h1,↓v6,sP];exact (mF hq).2
 ·simp only[h1,↓v6,pS,h1R,lF]
lemma vI {q:a4} (hq:1<=q) {z1 z2:a3} (hz1:0<=z1) (h12:z1<=z2) :
  kY q z1<=kY q z2:=by
 unfold kY
 have hqp:(0:a3)<((q+1:a4):a3):=by positivity
 have ha:0<1/((q+1:a4):a3):=V4.mpr hqp
 have h1a:0<1-1/((q+1:a4):a3):=by
  have:1/((q+1:a4):a3)<1:=by rw[M5 hqp];push_cast;linarith [show (1:a3)<=q by exact_mod_cast hq]
  linarith
 have hz2:0<=z2:=f8 hz1 h12
 have hsq:z1^2<=z2^2:=by nlinarith
 have hcb:z1^3<=z2^3:=by nlinarith
 refine b5 ?_ (by positivity)
 have hA:(1/((q+1:a4):a3)+z1)/3<=(1/((q+1:a4):a3)+z2)/3:=by linarith
 have hB:((1/((q+1:a4):a3))^2+1/((q+1:a4):a3)*z1+z1^2)/6 ≤
   ((1/((q+1:a4):a3))^2+1/((q+1:a4):a3)*z2+z2^2)/6:=by nlinarith
 have hC:((1/((q+1:a4):a3))^3+(1/((q+1:a4):a3))^2*z1+1/((q+1:a4):a3)*z1^2+z1^3)/(10*(1-1/((q+1:a4):a3))) ≤
   ((1/((q+1:a4):a3))^3+(1/((q+1:a4):a3))^2*z2+1/((q+1:a4):a3)*z2^2+z2^3)/(10*(1-1/((q+1:a4):a3))) :=
  s8 (by nlinarith) (by positivity)
 linarith
lemma vH {q:a4} (hq:1<=q) {z:Q} (hz:0<z.d) :
  0<(tB q z).d∧(tB q z).r=kY q z.r:=by
 have ha:0<(⟨1,q+1⟩:Q).d:=jS q
 have haR:(⟨1,q+1⟩:Q).r=1/((q+1:a4):a3):=by simp[Q.r]
 have ha2:=Q.gI ha
 have hz2:=Q.gI hz
 have haz:=Q.z8 ha hz
 have ht1:=Q.H1 haz.1 (b:=⟨3,1⟩) k4 (by simp[Q.r])
 have hmz:=Q.l0 ha hz
 have hs2:=Q.z8 (Q.z8 ha2.1 hmz.1).1 hz2.1
 have ht2:=Q.H1 hs2.1 (b:=⟨6,1⟩) k4 (by simp[Q.r])
 have ha3:=Q.l0 ha2.1 ha
 have ha2z:=Q.l0 ha2.1 hz
 have haz2:=Q.l0 ha hz2.1
 have hz3:=Q.l0 hz2.1 hz
 have hs3:=Q.z8 (Q.z8 ha3.1 ha2z.1).1 (Q.z8 haz2.1 hz3.1).1
 have h1a:=Q.E1 (a:=⟨1,1⟩) k4 ha
 have zT:=Q.l0 (a:=⟨10,1⟩) k4 h1a.1
 have hden_ne:(Q.H6 ⟨10,1⟩ (Q.eJ ⟨1,1⟩ ⟨1,q+1⟩)).r≠0:=by
  rw[zT.2,h1a.2,haR]
  have hqp:(0:a3)<((q+1:a4):a3):=by positivity
  have hlt:1/((q+1:a4):a3)<1:=by rw[M5 hqp];push_cast;linarith [show (1:a3)<=q by exact_mod_cast hq]
  have h10:(⟨10,1⟩:Q).r=10:=by simp[Q.r]
  have h1:(⟨1,1⟩:Q).r=1:=by simp[Q.r]
  rw[h10,h1];linarith
 have ht3:=Q.H1 hs3.1 zT.1 hden_ne
 have ha_half:=Q.H1 ha (b:=⟨2,1⟩) k4 (by simp[Q.r])
 have hsum:=Q.z8 (Q.z8 (a:=⟨1,1⟩) k4 ht1.1).1 (Q.z8 ht2.1 ht3.1).1
 have yT:=Q.l0 ha_half.1 hsum.1
 refine ⟨yT.1,?_⟩
 unfold tB kY
 rw[yT.2,ha_half.2,hsum.2,(Q.z8 (a:=⟨1,1⟩) k4 ht1.1).2,(Q.z8 ht2.1 ht3.1).2,
  ht1.2,ht2.2,ht3.2,haz.2,hs2.2,(Q.z8 ha2.1 hmz.1).2,hmz.2,hs3.2,
  (Q.z8 ha3.1 ha2z.1).2,(Q.z8 haz2.1 hz3.1).2,ha3.2,ha2z.2,haz2.2,hz3.2,
  ha2.2,hz2.2,zT.2,h1a.2,haR]
 have h1:(⟨1,1⟩:Q).r=1:=by simp[Q.r]
 have h2:(⟨2,1⟩:Q).r=2:=by simp[Q.r]
 have h3:(⟨3,1⟩:Q).r=3:=by simp[Q.r]
 have h6:(⟨6,1⟩:Q).r=6:=by simp[Q.r]
 have h10:(⟨10,1⟩:Q).r=10:=by simp[Q.r]
 rw[h1,h2,h3,h6,h10];ring
lemma uI {q:a4} (hq:1<=q) {lo hi:Q} (hlo:0<lo.d) (hhi:0<hi.d)
  {c:a3} (xQ:lo.r<=c) (y1:c<=hi.r) :
  0<(tI q lo hi).d ∧
  (1-(q:a3)*c)*(((q+1:a4):a3)*c-1)<=(tI q lo hi).r:=by
 have hQ:(0:a3)<(q:a4):=i3.mpr hq
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have hdStar:0<2*q*(q+1):=by positivity
 have hcStar:=Q.uJ (2*q+1:Nat) hdStar
 set wK:=Q.mk' (2*q+1:Nat) (2*q*(q+1))
 set cEv:=if Q.lt wK lo then lo else if Q.lt hi wK then hi else wK
 have zU:0<cEv.d:=by dsimp only[cEv];split_ifs <;> [exact hlo;exact hhi;exact hcStar.1]
 have hf1:=Q.E1 (a:=⟨1,1⟩) k4 (Q.l0 (Q.o9 q).1 zU).1
 have hf2:=Q.E1 (Q.l0 (Q.o9 (q+1)).1 zU).1 (b:=⟨1,1⟩) k4
 have yT:=Q.l0 hf1.1 hf2.1
 refine ⟨yT.1,?_⟩
 have hval:(tI q lo hi).r=(1-(q:a3)*cEv.r)*(((q+1:a4):a3)*cEv.r-1):=by
  change (Q.H6 _ _).r=_
  rw[yT.2,hf1.2,hf2.2,(Q.l0 (Q.o9 q).1 zU).2,
   (Q.l0 (Q.o9 (q+1)).1 zU).2,(Q.o9 q).2,(Q.o9 (q+1)).2]
  have h1:(⟨1,1⟩:Q).r=1:=by simp[Q.r]
  rw[h1]
 rw[hval]
 have hTquad:∀ x:a3,(1-(q:a3)*x)*(((q+1:a4):a3)*x-1) =
   -(q:a3)*((q+1:a4):a3)*(x-wK.r)^2+1/(4*(q:a3)*((q+1:a4):a3)):=fun x=>by
  have hcS:wK.r=(2*(q:a3)+1)/(2*(q:a3)*((q+1:a4):a3)):=by
   dsimp only[wK];rw[hcStar.2];push_cast;ring
  rw[hcS];push_cast;field_simp[hQ.ne',(show (q:a3)+1≠0 by linarith)];ring
 have hqprod:0<(q:a3)*((q+1:a4):a3):=g1 hQ hR
 have hquad_le:∀ x y:a3,(y-wK.r)^2<=(x-wK.r)^2 →
   (1-(q:a3)*x)*(((q+1:a4):a3)*x-1)<=(1-(q:a3)*y)*(((q+1:a4):a3)*y-1):=by
  intro x y hsq;rw[hTquad x,hTquad y]
  have:=b5 hsq hqprod.le;linarith
 dsimp only[cEv];split_ifs with h1 h2
 ·have h1r:wK.r<lo.r:=(Q.sI hcStar.1 hlo).mp h1
  exact hquad_le c lo.r (pow_le_pow_left₀ (by linarith) (by linarith) 2)
 ·have h2r:hi.r<wK.r:=(Q.sI hhi hcStar.1).mp h2
  have hsq:(wK.r-hi.r)^2<=(wK.r-c)^2:=pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact hquad_le c hi.r (by linarith [show (hi.r-wK.r)^2=(wK.r-hi.r)^2 by ring,show (c-wK.r)^2=(wK.r-c)^2 by ring])
 ·exact hquad_le c wK.r (by rw[J0,T5 C4];exact d2 _)
lemma pF {q j:a4} (hq:1<=q) (hjq:j<=q)
  {lo hi c mT:a3}
  (hlo_a:1/((q+1:a4):a3)<=lo) (hhi_b:hi<=1/(q:a3))
  (xQ:lo<=c) (y1:c<=hi) (hjc:(j:a3)*c<1)
  (hmT:(1-(q:a3)*c)*(((q+1:a4):a3)*c-1)<= mT) :
  0<=R7 q j c ∧
  (j=q->R7 q j c<=(1/2)*kY q (1-(q:a3)*lo)*(((q+1:a4):a3)-1/hi)) ∧
  (j<q->R7 q j c<= min
   ((1/2)*kY q (1-(q:a3)*lo)*((1-(q:a3)*lo)/(1-(j:a3)*lo))*(((q+1:a4):a3)-1/hi))
   (kY q (1-(q:a3)*lo)*mT/(2*min (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi))))):=by
 set C:=kY q (1-(q:a3)*lo)
 have hQ:(0:a3)<(q:a4):=i3.mpr hq
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have yS:0<lo:=e8 (by positivity) hlo_a
 have hL:0<c:=e8 yS xQ
 have yR:0<hi:=e8 hL y1
 have hca:1/((q+1:a4):a3)<=c:=f8 hlo_a xQ
 have hcb:c<=1/(q:a3):=f8 y1 hhi_b
 have hH_nn:0<=R7 q j c:=E5 (bA hq hca hcb).1 (by nlinarith)
 have hz_nn:0<=1-(q:a3)*c:=by
  have:=b5 hcb hQ.le
  rw[g2 hQ.ne'] at this;linarith
 have hC_le:kY q (1-(q:a3)*c)<=C:=vI hq hz_nn (by nlinarith)
 have hC_pos:0<C:=by
  dsimp only[C];unfold kY
  have ha:0<1/((q+1:a4):a3):=V4.mpr hR
  have h1a:0<1-1/((q+1:a4):a3):=by
   have:1/((q+1:a4):a3)<1:=by rw[M5 hR];push_cast;linarith [show (1:a3)<=q by exact_mod_cast hq]
   linarith
  have hz_lo:0<=1-(q:a3)*lo:=by nlinarith
  have h1:0<=(1/((q+1:a4):a3)+(1-(q:a3)*lo))/3:=by positivity
  have h2:0<=((1/((q+1:a4):a3))^2+1/((q+1:a4):a3)*(1-(q:a3)*lo)+(1-(q:a3)*lo)^2)/6:=by positivity
  have h3:0<=((1/((q+1:a4):a3))^3+(1/((q+1:a4):a3))^2*(1-(q:a3)*lo) +
    1/((q+1:a4):a3)*(1-(q:a3)*lo)^2+(1-(q:a3)*lo)^3)/(10*(1-1/((q+1:a4):a3))):=by positivity
  nlinarith
 have hT_nn:0<=(1-(q:a3)*c)*(((q+1:a4):a3)*c-1):=by
  have h2:0<=((q+1:a4):a3)*c-1:=by
   have:=b5 hca hR.le
   rw[g2 hR.ne'] at this;linarith
  exact c7 hz_nn h2
 have zV:R7 q j c<=C*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1))/(2*c*(1-(j:a3)*c)):=by
  unfold R7
  have h1:=uG hq hca hcb
  have h2:(1-(q:a3)*c)*(((q+1:a4):a3)*c-1)*kY q (1-(q:a3)*c) ≤
    C*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1)):=by nlinarith
  exact s8 (f8 h1 h2) (by nlinarith)
 have hq1_inv:0<=((q+1:a4):a3)-1/c∧((q+1:a4):a3)-1/c<=((q+1:a4):a3)-1/hi:=by
  have h1:1/c<=((q+1:a4):a3):=by
   rw[div_le_iff₀ hL];have:=b5 hca hR.le
   rw[g2 hR.ne'] at this;linarith
  have h2:1/hi<=1/c:=k6 hL y1
  exact ⟨by linarith,by linarith⟩
 refine ⟨hH_nn,fun hjq_eq=>?_,fun yN=>?_⟩
 ·subst hjq_eq
  have hrew:C*((1-(j:a3)*c)*(((j+1:a4):a3)*c-1))/(2*c*(1-(j:a3)*c)) =
    (1/2)*C*(((j+1:a4):a3)-1/c):=by
   field_simp[hL.ne',(show 1-(j:a3)*c≠0 by linarith)]
  rw[hrew] at zV
  exact f8 zV (b5 hq1_inv.2 (by positivity))
 ·have zY:0<1-(j:a3)*lo:=by
   have hjR:(j:a3)<(q:a3):=by exact_mod_cast yN
   have:(j:a3)*lo<(q:a3)*(1/(q:a3)):=by nlinarith
   rw[g2 hQ.ne'] at this;linarith
  have h1j_hi:0<1-(j:a3)*hi:=by
   have hjR:(j:a3)<(q:a3):=by exact_mod_cast yN
   have:(j:a3)*hi<(q:a3)*(1/(q:a3)):=by nlinarith
   rw[g2 hQ.ne'] at this;linarith
  refine le_min ?_ ?_
  ·have hfrac:(1-(q:a3)*c)/(1-(j:a3)*c)<=(1-(q:a3)*lo)/(1-(j:a3)*lo):=by
    rw[div_le_div_iff₀ (by linarith) zY]
    nlinarith [show (j:a3)<(q:a3) by exact_mod_cast yN]
   have hrew:C*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1))/(2*c*(1-(j:a3)*c)) =
     (1/2)*C*((1-(q:a3)*c)/(1-(j:a3)*c))*(((q+1:a4):a3)-1/c):=by
    field_simp[hL.ne',(show 1-(j:a3)*c≠0 by linarith)]
   rw[hrew] at zV
   have h1:=b5 hfrac (by positivity:0<=(1/2)*C)
   have hfrac_nn:0<=(1-(q:a3)*lo)/(1-(j:a3)*lo):=E5 (by nlinarith) zY.le
   exact f8 zV (n7 h1 hq1_inv.2 hq1_inv.1 (c7 (by positivity) hfrac_nn))
  ·have hden_pos:0< min (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi)) :=
    lt_min (g1 yS zY) (g1 yR h1j_hi)
   have hden_le:min (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi))<=c*(1-(j:a3)*c):=by
    by_cases heq:lo=hi
    ·have hce:c=lo:=by linarith
     rw[hce];exact G6 _ _
    ·have hlt:lo<hi:=k7 (f8 xQ y1) heq
     let lam:a3:=(c-lo)/(hi-lo)
     have hlam0:0<=lam:=E5 (by linarith) (by linarith)
     have hlam1:lam<=1:=(lJ (by linarith)).mpr (by linarith)
     have hc_comb:c=(1-lam)*lo+lam*hi:=by
      dsimp only[lam];field_simp[(by linarith:hi-lo≠0)];ring
     have hconc:(1-lam)*(lo*(1-(j:a3)*lo))+lam*(hi*(1-(j:a3)*hi))<=c*(1-(j:a3)*c):=by
      rw[hc_comb]
      have hid:((1-lam)*lo+lam*hi)*(1-(j:a3)*((1-lam)*lo+lam*hi)) -
        ((1-lam)*(lo*(1-(j:a3)*lo))+lam*(hi*(1-(j:a3)*hi))) =
        (j:a3)*lam*(1-lam)*(hi-lo)^2:=by ring
      have hnn:0<=(j:a3)*lam*(1-lam)*(hi-lo)^2:=by positivity
      linarith
     have hmin:min (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi)) ≤
       (1-lam)*(lo*(1-(j:a3)*lo))+lam*(hi*(1-(j:a3)*hi)):=by
      have h1:=b5 (G6 (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi))) (by linarith:0<=1-lam)
      have h2:=b5 (R2 (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi))) hlam0
      linarith
     exact f8 hmin hconc
   have hnum_le:C*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1))<=C*mT :=
    b5 hmT hC_pos.le
   calc
    R7 q j c
     ≤ C*((1-(q:a3)*c)*(((q+1:a4):a3)*c-1))/(2*c*(1-(j:a3)*c)):=zV
    _<=C*mT/(2*c*(1-(j:a3)*c)):=s8 hnum_le (by nlinarith)
    _<=C*mT/(2*min (lo*(1-(j:a3)*lo)) (hi*(1-(j:a3)*hi))) :=
      w3 (c7 hC_pos.le (f8 hT_nn hmT)) (by positivity) (by linarith)
lemma eZ {q j:a4} (hq:1<=q) (hjq:j<=q)
  {lo hi:Q} (hlo:0<lo.d) (hhi:0<hi.d)
  (hlo_a:1/((q+1:a4):a3)<=lo.r) (hhi_b:hi.r<=1/(q:a3))
  {c:a3} (xQ:lo.r<=c) (y1:c<=hi.r) (hjc:(j:a3)*c<1) :
  0<(iY q j lo hi).d∧0<=R7 q j c∧R7 q j c<=(iY q j lo hi).r:=by
 have yS:0<lo.r:=e8 (by positivity) hlo_a
 have yR:0<hi.r:=e8 (e8 yS xQ) y1
 have hmaxT:=uI hq hlo hhi xQ y1
 have yA:=pF hq hjq hlo_a hhi_b xQ y1 hjc hmaxT.2
 have hzHi:=Q.E1 (a:=⟨1,1⟩) k4 (Q.l0 (Q.o9 q).1 hlo).1
 have hzHiR:(Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 q) lo)).r=1-(q:a3)*lo.r:=by
  rw[hzHi.2,(Q.l0 (Q.o9 q).1 hlo).2,(Q.o9 q).2];simp[Q.r]
 have hC:=vH hq hzHi.1
 have hCR:(tB q (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 q) lo))).r=kY q (1-(q:a3)*lo.r):=by
  rw[hC.2,hzHiR]
 have hq1inv:=Q.E1 (Q.o9 (q+1)).1 (Q.H1 (a:=⟨1,1⟩) k4 hhi yR.ne').1
 have hq1invR:(Q.eJ (Q.D5 (q+1)) (Q.kZ ⟨1,1⟩ hi)).r=((q+1:a4):a3)-1/hi.r:=by
  rw[hq1inv.2,(Q.o9 (q+1)).2,(Q.H1 (a:=⟨1,1⟩) k4 hhi yR.ne').2];simp[Q.r]
 have hhalfC:=Q.l0 (a:=⟨1,2⟩) (by decide) hC.1
 have hhalfCR:(Q.H6 ⟨1,2⟩ (tB q (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 q) lo)))).r =
   (1/2)*kY q (1-(q:a3)*lo.r):=by rw[hhalfC.2,hCR];simp[Q.r]
 unfold iY;dsimp only[]
 by_cases hjq_eq:j=q
 ·subst hjq_eq
  simp only[sP,↓v6]
  have hres:=Q.l0 hhalfC.1 hq1inv.1
  refine ⟨hres.1,yA.1,?_⟩
  rw[hres.2,hhalfCR,hq1invR];exact yA.2.1 rfl
 ·simp only[pS,hjq_eq,↓v6]
  have yN:j<q:=k7 hjq hjq_eq
  have hQ:(0:a3)<(q:a4):=i3.mpr hq
  have hjR:(j:a3)<(q:a3):=by exact_mod_cast yN
  have zY:0<1-(j:a3)*lo.r:=by
   have h1:(j:a3)*lo.r<(q:a3)*lo.r:=L4 hjR yS
   have h2:(q:a3)*lo.r<=(q:a3)*(1/(q:a3)):=b5 (f8 (f8 xQ y1) hhi_b) hQ.le
   rw[g2 hQ.ne'] at h2;linarith
  have h1j_hi:0<1-(j:a3)*hi.r:=by
   have h1:(j:a3)*hi.r<(q:a3)*hi.r:=L4 hjR yR
   have h2:(q:a3)*hi.r<=(q:a3)*(1/(q:a3)):=b5 hhi_b hQ.le
   rw[g2 hQ.ne'] at h2;linarith
  have h1jlo:=Q.E1 (a:=⟨1,1⟩) k4 (Q.l0 (Q.o9 j).1 hlo).1
  have h1jloR:(Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo)).r=1-(j:a3)*lo.r:=by
   rw[h1jlo.2,(Q.l0 (Q.o9 j).1 hlo).2,(Q.o9 j).2];simp[Q.r]
  have h1jhi:=Q.E1 (a:=⟨1,1⟩) k4 (Q.l0 (Q.o9 j).1 hhi).1
  have h1jhiR:(Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) hi)).r=1-(j:a3)*hi.r:=by
   rw[h1jhi.2,(Q.l0 (Q.o9 j).1 hhi).2,(Q.o9 j).2];simp[Q.r]
  have hdiv1:=Q.H1 hzHi.1 h1jlo.1 (by rw[h1jloR];exact zY.ne')
  have hhp1:=Q.l0 hhalfC.1 hdiv1.1
  have hhp:=Q.l0 hhp1.1 hq1inv.1
  have hdlo:=Q.l0 hlo h1jlo.1
  have hdhi:=Q.l0 hhi h1jhi.1
  have zT:=Q.uK hdlo.1 hdhi.1
  have hdenR:(Q.vL (Q.H6 lo (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo)))
    (Q.H6 hi (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) hi)))).r =
    min (lo.r*(1-(j:a3)*lo.r)) (hi.r*(1-(j:a3)*hi.r)):=by
   rw[zT.2,hdlo.2,hdhi.2,h1jloR,h1jhiR]
  have h2den:=Q.l0 (a:=⟨2,1⟩) k4 zT.1
  have h2denR:(Q.H6 ⟨2,1⟩ (Q.vL (Q.H6 lo (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo)))
    (Q.H6 hi (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) hi))))).r =
    2*min (lo.r*(1-(j:a3)*lo.r)) (hi.r*(1-(j:a3)*hi.r)):=by
   rw[h2den.2,hdenR];simp[Q.r]
  have h2den_ne:(Q.H6 ⟨2,1⟩ (Q.vL (Q.H6 lo (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) lo)))
    (Q.H6 hi (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 j) hi))))).r≠0:=by
   rw[h2denR];exact (g1 L3 (lt_min (g1 yS zY) (g1 yR h1j_hi))).ne'
  have hnum:=Q.l0 hC.1 hmaxT.1
  have hhq2:=Q.H1 hnum.1 h2den.1 h2den_ne
  have hres:=Q.uK hhp.1 hhq2.1
  refine ⟨hres.1,yA.1,?_⟩
  rw[hres.2,hhp.2,hhp1.2,hhalfCR,hdiv1.2,hzHiR,h1jloR,hq1invR,hhq2.2,hnum.2,hCR,h2denR]
  exact yA.2.2 yN
lemma kG {S K v:Q} (hS:0<S.d) (hK:0<K.d) (hv:0<v.d)
  (hok:nU S K v=true) :
  5*(S.r*K.r*(15+v.r))^2<3*v.r^2:=by
 unfold nU at hok
 have h15v:=Q.z8 (a:=⟨15,1⟩) k4 hv
 have hSK:=Q.l0 hS hK
 have hprod:=Q.l0 hSK.1 h15v.1
 have hsq1:=Q.gI hprod.1
 have hlhs:=Q.l0 (a:=⟨5,1⟩) k4 hsq1.1
 have hsq2:=Q.gI hv
 have hrhs:=Q.l0 (a:=⟨3,1⟩) k4 hsq2.1
 have hlt:=(Q.sI hlhs.1 hrhs.1).mp hok
 rw[hlhs.2,hrhs.2,hsq1.2,hsq2.2,hprod.2,hSK.2,h15v.2] at hlt
 have h5:(⟨5,1⟩:Q).r=5:=by simp[Q.r]
 have h3:(⟨3,1⟩:Q).r=3:=by simp[Q.r]
 have h15:(⟨15,1⟩:Q).r=15:=by simp[Q.r]
 rwa[h5,h3,h15] at hlt
lemma eP {q m l:a4} {c d ρ S K v0:a3}
  (hH_le:R7 q m c+R7 q l d<=S) (hH_nn:0<=R7 q m c+R7 q l d)
  (hmc:(m:a3)*c<1) (hld:(l:a3)*d<1)
  (hK_le:2/9+2/(3*a7 1)*(2-(m:a3)*c-(l:a3)*d)<=K)
  (hv0_nn:0<=v0) (hv0_le:v0<=1 - ρ^2) (hρ1:ρ^2<1)
  (hA1:5*(S*K*(15+v0))^2<3*v0^2) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 have hS_nn:0<=S:=f8 hH_nn hH_le
 have hK_act_pos:0<2/9+2/(3*a7 1)*(2-(m:a3)*c-(l:a3)*d):=by
  have:0<2-(m:a3)*c-(l:a3)*d:=by linarith
  positivity
 have hK_pos:0<K:=e8 hK_act_pos hK_le
 have hv0_pos:0<v0:=by
  by_contra h0;push_neg at h0
  have:v0=0:=C5 h0 hv0_nn
  rw[this] at hA1;nlinarith [d2 (S*K*15)]
 have hS_lt:S<dU*v0/((15+v0)*K):=by
  unfold dU
  have hRHS_pos:0<a5 (3/5)*v0/((15+v0)*K):=by positivity
  have hsq:S^2<(a5 (3/5)*v0/((15+v0)*K))^2:=by
   rw[T0,t7,i7 (by norm_num),lt_div_iff₀ (by positivity)]
   nlinarith
  nlinarith
 have hv_mono:v0/(15+v0)<=(1 - ρ^2)/(15+(1 - ρ^2)):=by
  rw[div_le_div_iff₀ (by linarith) (by linarith)];linarith
 have hL_ge:dU*v0/((15+v0)*K)<=Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
  unfold Z5
  rw[show 16 - ρ^2=15+(1 - ρ^2) by ring]
  calc
   dU*v0/((15+v0)*K)
    = (dU/K)*(v0/(15+v0)):=by rw[div_mul_div_comm,s4 K (15+v0)]
   _<=(dU/K)*((1 - ρ^2)/(15+(1 - ρ^2))) :=
     b5 hv_mono (by unfold dU;positivity)
   _=dU*(1 - ρ^2)/((15+(1 - ρ^2))*K):=by rw[div_mul_div_comm,s4 K]
   _<=dU*(1 - ρ^2)/((15+(1 - ρ^2))*(2/9+2/(3*a7 1)*(2-(m:a3)*c-(l:a3)*d))) :=
     w3 (by unfold dU;nlinarith [g9 (3/5)])
      (g1 (by linarith) hK_act_pos) (b5 hK_le (by linarith))
 linarith
lemma lR {η:a3} (hη0:0<=η) (hη1:η<=1/2) {t T:a3}
  (ht0:0<=t) (htT:t<=T) (hT1:T<=1) :
  t*(1 - η*(2*t/(1+t^2)))^2<=T*(1 - η*(2*T/(1+T^2)))^2:=by
 let φ:a3->a3:=fun s=>s*(1 - η*(2*s/(1+s^2)))^2
 have hderiv:∀ s∈r0 (0:a3) 1,
   c9 φ ((1 - η*(2*s/(1+s^2))) *
    (1 - η*(2*s/(1+s^2)+2*(2*s/(1+s^2))*((1-s^2)/(1+s^2))))) s:=by
  intro s _
  have zT:(1+s^2)≠0:=by positivity
  have hu:c9 (fun x:a3=>2*x/(1+x^2)) (2*(1-s^2)/(1+s^2)^2) s:=by
   have h1:c9 (fun x:a3=>2*x) 2 s :=
    b1 (b2 ((f6 s).const_mul 2) (by ring)) (by ext x;rfl)
   have h2:c9 (fun x:a3=>1+x^2) (2*s) s :=
    b1 (b2 ((j9 s 1).add (i5 2 s)) (by ring)) (by ext x;rfl)
   exact b1 (b2 (h1.div h2 zT) (by field_simp[zT];ring)) (by ext x;rfl)
  have hfac:c9 (fun x:a3=>(1 - η*(2*x/(1+x^2)))^2)
    (2*(1 - η*(2*s/(1+s^2)))*(-η*(2*(1-s^2)/(1+s^2)^2))) s:=by
   have zP:c9 (fun x:a3=>1 - η*(2*x/(1+x^2))) (-(η*(2*(1-s^2)/(1+s^2)^2))) s :=
    b1 (b2 ((j9 s 1).sub (hu.const_mul η)) (by ring)) (by ext x;rfl)
   exact b1 (b2 (zP.pow 2) (by ring)) (by ext x;rfl)
  have hprod:=(f6 s).mul hfac
  exact b1 (b2 hprod (by simp only[id_eq];field_simp[zT];ring)) (by ext x;rfl)
 have xH:MonotoneOn φ (r0 0 1):=by
  refine y4 (cE 0 1)
   (fun s hs=>(hderiv s hs).continuousAt.continuousWithinAt)
   (fun s hs=>(hderiv s (A6 hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  have hsm:=A6 hs
  rw[(hderiv s hsm).deriv]
  set u:=2*s/(1+s^2)
  set r:=(1-s^2)/(1+s^2)
  have hu_le1:u<=1:=by
   dsimp only[u];rw[lJ (by positivity)];nlinarith [d2 (1-s)]
  have hu_nn:0<=u:=E5 (by linarith [hsm.1]) (by positivity)
  have hur:u^2+r^2=1:=by dsimp only[u,r];field_simp[(by positivity:1+s^2≠0)];ring
  have h2ur:2*u*r<=1:=by nlinarith [d2 (u-r)]
  exact c7 (by nlinarith) (by nlinarith)
 exact xH ⟨ht0,f8 htT hT1⟩ ⟨f8 ht0 htT,hT1⟩ htT
lemma pD {q m l:a4} (hm1:1<= m) (hl1:1<=l)
  {x X y Y c d ρ S K gam:a3}
  (vQ:0<x) (wH:0<y) (hxc:x<=c) (hcX:c<=X) (hyd:y<=d) (hdY:d<=Y)
  (hρ0:0<ρ) (hρ1:ρ<1) (hmc:(m:a3)*c<1) (hld:(l:a3)*d<1)
  (hH_nn:0<=R7 q m c+R7 q l d) (hH_le:R7 q m c+R7 q l d<=S)
  (hgam_ge:2/(3*a7 1)<=gam) (yL:K=2/9+gam*(2-(m:a3)*x-(l:a3)*y))
  (wF:((m:a3)*c)*((l:a3)*d)*ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d))
  (h41:|c-d| ≤ c*d*(1 - ρ^2))
  (hA1:let vp:=1-(1-(m:a3)*x)*(1-(l:a3)*y)/((m:a3)*(l:a3)*(x*y))
     let v0:=max (max 0 vp) (max (1/X-1/y) (1/Y-1/x))
     5*(S*K*(15+v0))^2<3*v0^2) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 have hL:0<c:=e8 vQ hxc
 have p1:0<d:=e8 wH hyd
 have hm_pos:(0:a3)<(m:a4):=i3.mpr hm1
 have hl_pos:(0:a3)<(l:a4):=i3.mpr hl1
 set vp:=1-(1-(m:a3)*x)*(1-(l:a3)*y)/((m:a3)*(l:a3)*(x*y))
 set v0:=max (max 0 vp) (max (1/X-1/y) (1/Y-1/x))
 have hv0_nn:0<=v0:=f8 (E9 0 vp) (E9 _ _)
 have hv0_le:v0<=1 - ρ^2:=by
  refine max_le (max_le (by nlinarith) ?_) (max_le ?_ ?_)
  ·have h1:ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d)/((m:a3)*(l:a3)*(c*d)):=by
    rw[le_div_iff₀ (by positivity)];linarith
   have hnum:(1-(m:a3)*c)*(1-(l:a3)*d)<=(1-(m:a3)*x)*(1-(l:a3)*y) :=
    n7 (by nlinarith) (by nlinarith) (by linarith) (by nlinarith)
   have zT:(m:a3)*(l:a3)*(x*y)<=(m:a3)*(l:a3)*(c*d) :=
    b5 (n7 hxc hyd wH.le hL.le) (by positivity)
   have h2:=f8 (s8 hnum (by positivity))
    (w3 (c7 (by nlinarith) (by nlinarith)) (by positivity) zT)
   dsimp only[vp];linarith
  ·have h1:(d-c)/(c*d)<=1 - ρ^2:=by
    rw[div_le_iff₀ (g1 hL p1)];linarith [(M6.mp h41).1]
   have h2:1/c-1/d=(d-c)/(c*d):=by field_simp[hL.ne',p1.ne']
   have h3:1/X<=1/c:=k6 hL hcX
   have h4:1/d<=1/y:=k6 wH hyd
   linarith
  ·have h1:(c-d)/(c*d)<=1 - ρ^2:=by
    rw[div_le_iff₀ (g1 hL p1)];linarith [(M6.mp h41).2]
   have h2:1/d-1/c=(c-d)/(c*d):=by field_simp[hL.ne',p1.ne']
   have h3:1/Y<=1/d:=k6 p1 hdY
   have h4:1/c<=1/x:=k6 vQ hxc
   linarith
 have hK_le:2/9+2/(3*a7 1)*(2-(m:a3)*c-(l:a3)*d)<=K:=by
  rw[yL]
  have h1:0<2-(m:a3)*c-(l:a3)*d:=by linarith
  have h2:2-(m:a3)*c-(l:a3)*d<=2-(m:a3)*x-(l:a3)*y:=by nlinarith
  have hgam_nn:0<=gam:=f8 (by positivity) hgam_ge
  have h3:=n7 hgam_ge h2 h1.le hgam_nn
  linarith
 have hρ2:ρ^2<1:=by rw[sq_lt_one_iff_abs_lt_one,g8 hρ0];exact hρ1
 exact eP hH_le hH_nn hmc hld hK_le hv0_nn hv0_le hρ2 hA1
set_option maxHeartbeats 600000 in
lemma pC {q m l:a4} (hq2:2<=q)
  {x X y Y c d ρ S K gam T Rp:a3}
  (vQ:0<x) (wH:0<y) (hXb:X<=1/(q:a3)) (hYb:Y<=1/(q:a3))
  (hxc:x<=c) (hcX:c<=X) (hyd:y<=d) (hdY:d<=Y)
  (hρ0:0<ρ) (hρ1:ρ<1) (hmc:(m:a3)*c<1) (hld:(l:a3)*d<1)
  (hH_nn:0<=R7 q m c+R7 q l d) (hH_le:R7 q m c+R7 q l d<=S)
  (hgam_ge:2/(3*a7 1)<=gam) (yL:K=2/9+gam*(2-(m:a3)*x-(l:a3)*y))
  (hT0:0<T) (hT1:T<=1)
  (hR_le:(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))<=Rp)
  (hA1:let U:=2*T/(1+T^2)
     5*(S*K*(15+U^2))^2<3*(U^2)^2)
  (zO:let U:=2*T/(1+T^2);let zC:=(1-T^2)/(1+T^2)
       let gm:=2*x*y/(x+y)
       0<(x+y)/2+gm*zC-X*Y*U^2)
  (hη0:let U:=2*T/(1+T^2);let zC:=(1-T^2)/(1+T^2)
     let gm:=2*x*y/(x+y);let Lm:=(x+y)/2+gm*zC-X*Y*U^2
     0<=Lm*gm/(2*Rp))
  (hη1:let U:=2*T/(1+T^2);let zC:=(1-T^2)/(1+T^2)
     let gm:=2*x*y/(x+y);let Lm:=(x+y)/2+gm*zC-X*Y*U^2
     Lm*gm/(2*Rp)<=1/2)
  (hA2:let U:=2*T/(1+T^2);let zC:=(1-T^2)/(1+T^2)
     let gm:=2*x*y/(x+y);let Lm:=(x+y)/2+gm*zC-X*Y*U^2
     let eta:=Lm*gm/(2*Rp)
     2*Rp*T*((1+X*Y*U^2/4)*(1-eta*U)^2)<Lm^2)
  (h55:let u:=a5 (1 - ρ^2);let g:=a5 (c*d);let h:=(c+d)/2
     let L:=h+g*ρ - g^2*u^2
     let R:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
     L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 have hQ:(0:a3)<(q:a4):=by positivity
 have hL:0<c:=e8 vQ hxc
 have p1:0<d:=e8 wH hyd
 have hX_pos:0<X:=e8 hL hcX
 have hY_pos:0<Y:=e8 p1 hdY
 set U:=2*T/(1+T^2)
 set zC:=(1-T^2)/(1+T^2)
 set gm:=2*x*y/(x+y)
 set Lm:=(x+y)/2+gm*zC-X*Y*U^2
 set eta:=Lm*gm/(2*Rp)
 set u:=a5 (1 - ρ^2)
 set g:=a5 (c*d)
 set h:=(c+d)/2
 set L:=h+g*ρ - g^2*u^2
 set R:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
 change 5*(S*K*(15+U^2))^2<3*(U^2)^2 at hA1
 change 0<Lm at zO
 change 0<=eta at hη0
 change eta<=1/2 at hη1
 change 2*Rp*T*((1+X*Y*U^2/4)*(1-eta*U)^2)<Lm^2 at hA2
 change L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8 at h55
 have vS:0<u:=e5.mpr (by nlinarith only[hρ0,hρ1])
 have zE:u^2=1 - ρ^2:=i7 (by nlinarith only[hρ0,hρ1])
 set t:a3:=u/(1+ρ)
 have ht0:0<t:=div_pos vS (by linarith)
 have ht_lt1:t<1:=by
  dsimp only[t];rw[M5 (by linarith)]
  have:u^2<(1+ρ)^2:=by rw[zE];nlinarith only[hρ0,hρ1]
  nlinarith only[this,vS,hρ0]
 have h1t2:1+t^2=2/(1+ρ):=by
  dsimp only[t];field_simp[(by linarith:1+ρ≠0)];linear_combination zE
 have hu_of_t:u=2*t/(1+t^2):=by
  rw[h1t2];dsimp only[t];field_simp[(by linarith:1+ρ≠0)]
 have hρ_of_t:ρ=(1-t^2)/(1+t^2):=by
  have h1mt2:1-t^2=2*ρ / (1+ρ):=by
   have:1-t^2=2-(1+t^2):=by ring
   rw[this,h1t2];field_simp[(by linarith:1+ρ≠0)];ring
  rw[h1mt2,h1t2];field_simp[(by linarith:1+ρ≠0)]
 have h1mρ_u:(1 - ρ)/u=t:=by
  dsimp only[t];field_simp[vS.ne',(by linarith:1+ρ≠0)];linarith
 by_cases htT:T<=t
 ·have hU_le_u:U<=u:=by
   rw[hu_of_t];dsimp only[U]
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith only[c7 (show 0<=t-T by linarith) (show 0<=1-t*T by nlinarith only[hT0,hT1,ht0,ht_lt1])]
  have hU_nn:0<=U:=by dsimp only[U];positivity
  have hK_le:2/9+2/(3*a7 1)*(2-(m:a3)*c-(l:a3)*d)<=K:=by
   rw[yL]
   have h1:0<2-(m:a3)*c-(l:a3)*d:=by linarith
   have h2:2-(m:a3)*c-(l:a3)*d<=2-(m:a3)*x-(l:a3)*y:=by
    nlinarith only[hxc,hyd,p8 (α:=a3) m,p8 (α:=a3) l]
   have h3:=n7 hgam_ge h2 h1.le (f8 (by positivity) hgam_ge)
   linarith
  exact eP hH_le hH_nn hmc hld hK_le (d2 U)
   (by rw[<-zE];nlinarith only[hU_nn,hU_le_u]) (by nlinarith only[hρ0,hρ1]) hA1
 ·exfalso
  have ht_lt_T:t<T:=lD htT
  have hu_le_U:u<=U:=by
   rw[hu_of_t];dsimp only[U]
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith only[c7 (show 0<=T-t by linarith) (show 0<=1-t*T by nlinarith only[hT0,hT1,ht0,ht_lt1])]
  have hρT_le_ρ:zC<=ρ:=by
   rw[hρ_of_t];dsimp only[zC]
   rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith only[hT0,ht0,ht_lt_T]
  have hgm_pos:0<gm:=by dsimp only[gm];positivity
  have hgm_le_g:gm<=g:=by
   dsimp only[gm,g];rw[Real.le_sqrt (by positivity) (c7 hL.le p1.le)]
   have hhm:(2*x*y/(x+y))^2<=x*y:=by
    rw[T0,div_le_iff₀ (by positivity)]
    nlinarith only[d2 (x-y),g1 vQ wH]
   exact f8 hhm (n7 hxc hyd wH.le hL.le)
  have hLm_le_L:Lm<=L:=by
   dsimp only[Lm,L,h]
   have hρT_nn:0<=zC:=E5 (by nlinarith only[hT0,hT1]) (by positivity)
   have h1:gm*zC<=g*ρ:=n7 hgm_le_g hρT_le_ρ hρT_nn (g9 _)
   have h2:g^2*u^2<=X*Y*U^2:=by
    rw[i7 (c7 hL.le p1.le)]
    exact n7 (n7 hcX hdY p1.le hX_pos.le) (by nlinarith only[vS,hu_le_U]) (d2 _) (c7 hX_pos.le hY_pos.le)
   linarith
  have wN:0<R:=by dsimp only[R];positivity
  have hRp_pos:0<Rp:=e8 wN hR_le
  have hη_le:eta<=L*g/(2*R):=by
   dsimp only[eta]
   have hnum:Lm*gm<=L*g:=n7 hLm_le_L hgm_le_g hgm_pos.le (by linarith)
   exact f8 (s8 hnum (by positivity))
    (w3 (c7 (by linarith) (g9 _)) (by positivity) (by linarith))
  have hLgu_lt1:L*g*u/(2*R)<1:=by
   have hg_le_q:g<=1/(q:a3):=by
    have:g^2<=(1/(q:a3))^2:=by
     rw[i7 (c7 hL.le p1.le),sq]
     exact n7 (f8 hcX hXb) (f8 hdY hYb) p1.le (by positivity)
    nlinarith only[this,V4.mpr hQ,g9 (c*d)]
   have hR_ge_q:1/(q:a3)<=R:=by
    dsimp only[R];rw[dI]
    have h1:(1:a3)<=a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l)):=by
     rw[<-dN]
     exact bX (one_le_pow₀ ((lC hQ).mpr (by push_cast;linarith)))
    nlinarith only[h1,x3.mpr hQ]
   have hL_le1:L<=1:=by
    have h1q:1/(q:a3)<=1/2:=k6 (by norm_num) (by exact_mod_cast hq2)
    have hh_le:h<=1/2:=by dsimp only[h];linarith
    have hh_pos:0<h:=by dsimp only[h];linarith
    have hgh:g<=h:=by
     have:g^2<=h^2:=by rw[i7 (c7 hL.le p1.le)];dsimp only[h];nlinarith only[d2 (c-d)]
     nlinarith only[this,hh_pos,g9 (c*d)]
    have hgρ:g*ρ<=h:=by nlinarith only[hgh,hρ0,hρ1,g9 (c*d)]
    dsimp only[L];linarith [d2 (g*u)]
   have hu_le1:u<=1:=Real.sqrt_le_one.mpr (by nlinarith only[hρ0])
   rw[M5 (by positivity)]
   have h1:L*g*u<=1*R*1 :=
    n7 (n7 hL_le1 (f8 hg_le_q hR_ge_q) (g9 _) B1) hu_le1 vS.le (c7 B1 wN.le)
   linarith
  have yB:0<1-L*g*u/(2*R)∧1-L*g*u/(2*R)<=1-eta*u:=by
   refine ⟨by linarith,?_⟩
   have:=i4 hη_le vS.le
   linarith [show L*g/(2*R)*u=L*g*u/(2*R) by ring]
  have hLHS_le:Lm^2/(2*Rp*(1-eta*u)^2)<=L^2/(2*R*(1-L*g*u/(2*R))^2):=by
   have hnum:Lm^2<=L^2:=by nlinarith only[zO,hLm_le_L]
   have zT:2*R*(1-L*g*u/(2*R))^2<=2*Rp*(1-eta*u)^2 :=
    n7 (by linarith) (by nlinarith only[yB.1,yB.2]) (d2 _) (by positivity)
   exact f8 (s8 hnum (by positivity))
    (w3 (d2 L) (g1 (by positivity) (v8 yB.1)) zT)
  have hRHS_le:(1 - ρ)/u+c*d*u^3/8<=t*(1+X*Y*U^2/4):=by
   rw[h1mρ_u]
   have hu_le_2t:u<=2*t:=by
    have:u=t*(1+ρ):=by dsimp only[t];field_simp[(by linarith:1+ρ≠0)]
    nlinarith only[this,ht0,hρ1]
   have hcd_le:c*d<=X*Y:=n7 hcX hdY p1.le hX_pos.le
   have h1:c*d*u^2<=X*Y*U^2 :=
    n7 hcd_le (by nlinarith only[vS,hu_le_U]) (d2 _) (c7 hX_pos.le hY_pos.le)
   have h2:(c*d*u^2)*u<=(X*Y*U^2)*(2*t) :=
    n7 h1 hu_le_2t vS.le (by positivity)
   linarith
  have zK:=f8 (f8 hLHS_le h55) hRHS_le
  have wR:Lm^2<=2*Rp*(1+X*Y*U^2/4)*(t*(1-eta*u)^2):=by
   rw[div_le_iff₀ (g1 (by positivity) (v8 (e8 yB.1 yB.2)))] at zK
   linarith
  have xH:=lR hη0 hη1 ht0.le ht_lt_T.le hT1
  rw[<-hu_of_t] at xH
  have hstep:=b5 xH (by positivity:0<=2*Rp*(1+X*Y*U^2/4))
  have hrew:2*Rp*(1+X*Y*U^2/4)*(T*(1-eta*U)^2) =
    2*Rp*T*((1+X*Y*U^2/4)*(1-eta*U)^2):=by ring
  linarith
lemma iV {q m l:a4} (hq:q=2∨q=3∨q=4)
  (hm1:1<= m) (hmq:m<=q) (hl1:1<=l) (hlq:l<=q)
  {x X y Y:Q} (hx:0<x.d) (hX:0<X.d) (hy:0<y.d) (hY:0<Y.d)
  (hxa:1/((q+1:a4):a3)<=x.r) (hXb:X.r<=1/(q:a3))
  (hya:1/((q+1:a4):a3)<=y.r) (hYb:Y.r<=1/(q:a3))
  (hok:k5 q m l (q3 q m l) .P x X y Y=true)
  {c d ρ:a3} (hxc:x.r<=c) (hcX:c<=X.r) (hyd:y.r<=d) (hdY:d<=Y.r)
  (hρ0:0<ρ) (hρ1:ρ<1)
  (wF:((m:a3)*c)*((l:a3)*d)*ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d))
  (h41:|c-d| ≤ c*d*(1 - ρ^2)) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 have hq1:1<=q:=by rcases hq with rfl | rfl | rfl <;> omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have vQ:0<x.r:=e8 (by positivity) hxa
 have wH:0<y.r:=e8 (by positivity) hya
 have hL:0<c:=e8 vQ hxc
 have p1:0<d:=e8 wH hyd
 have hX_pos:0<X.r:=e8 hL hcX
 have hY_pos:0<Y.r:=e8 p1 hdY
 have hm_pos:(0:a3)<(m:a4):=i3.mpr hm1
 have hl_pos:(0:a3)<(l:a4):=i3.mpr hl1
 have zQ:(m:a3)*c<1:=by
  have hle:(m:a3)*c<=1:=by
   have:=n7 (by exact_mod_cast hmq:(m:a3)<=q) (f8 hcX hXb) hL.le hQ.le
   rwa[g2 hQ.ne'] at this
  by_contra hge;push_neg at hge
  have h1:1-(m:a3)*c=0:=by linarith
  rw[h1,N0] at wF;nlinarith [show 0<((m:a3)*c)*((l:a3)*d)*ρ^2 by positivity]
 have zL:(l:a3)*d<1:=by
  have hle:(l:a3)*d<=1:=by
   have:=n7 (by exact_mod_cast hlq:(l:a3)<=q) (f8 hdY hYb) p1.le hQ.le
   rwa[g2 hQ.ne'] at this
  by_contra hge;push_neg at hge
  have h1:1-(l:a3)*d=0:=by linarith
  rw[h1,p7] at wF;nlinarith [show 0<((m:a3)*c)*((l:a3)*d)*ρ^2 by positivity]
 have hHm:=eZ hq1 hmq hx hX hxa hXb hxc hcX zQ
 have hHl:=eZ hq1 hlq hy hY hya hYb hyd hdY zL
 have hS:=Q.z8 hHm.1 hHl.1
 have hmx:=Q.l0 (Q.o9 m).1 hx
 have hly:=Q.l0 (Q.o9 l).1 hy
 have h2m:=Q.E1 (Q.E1 (a:=⟨2,1⟩) k4 hmx.1).1 hly.1
 have hK:=Q.z8 (a:=⟨2,9⟩) (by decide) (Q.l0 (a:=Y7) (by decide) h2m.1).1
 have hKR:(Q.kA ⟨2,9⟩ (Q.H6 Y7 (Q.eJ (Q.eJ ⟨2,1⟩ (Q.H6 (Q.D5 m) x)) (Q.H6 (Q.D5 l) y)))).r =
   2/9+Y7.r*(2-(m:a3)*x.r-(l:a3)*y.r):=by
  rw[hK.2,(Q.l0 (a:=Y7) (by decide) h2m.1).2,h2m.2,
   (Q.E1 (a:=⟨2,1⟩) k4 hmx.1).2,hmx.2,hly.2,(Q.o9 m).2,(Q.o9 l).2]
  have h29:(⟨2,9⟩:Q).r=2/9:=by simp[Q.r]
  have h21:(⟨2,1⟩:Q).r=2:=by simp[Q.r]
  rw[h29,h21]
 have h1mx:=Q.E1 (a:=⟨1,1⟩) k4 hmx.1
 have h1ly:=Q.E1 (a:=⟨1,1⟩) k4 hly.1
 have hml:=Q.l0 (Q.o9 m).1 (Q.o9 l).1
 have hxy:=Q.l0 hx hy
 have hmlxy:=Q.l0 hml.1 hxy.1
 have hmlxyR:(Q.H6 (Q.H6 (Q.D5 m) (Q.D5 l)) (Q.H6 x y)).r=(m:a3)*(l:a3)*(x.r*y.r):=by
  rw[hmlxy.2,hml.2,hxy.2,(Q.o9 m).2,(Q.o9 l).2]
 have hvp_div:=Q.H1 (Q.l0 h1mx.1 h1ly.1).1 hmlxy.1 (by rw[hmlxyR];exact (g1 (g1 hm_pos hl_pos) (g1 vQ wH)).ne')
 have hvp:=Q.E1 (a:=⟨1,1⟩) k4 hvp_div.1
 have hvpR:(Q.eJ ⟨1,1⟩ (Q.kZ (Q.H6 (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 m) x)) (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 l) y)))
   (Q.H6 (Q.H6 (Q.D5 m) (Q.D5 l)) (Q.H6 x y)))).r =
   1-(1-(m:a3)*x.r)*(1-(l:a3)*y.r)/((m:a3)*(l:a3)*(x.r*y.r)):=by
  rw[hvp.2,hvp_div.2,(Q.l0 h1mx.1 h1ly.1).2,h1mx.2,h1ly.2,hmx.2,hly.2,
   (Q.o9 m).2,(Q.o9 l).2,hmlxyR];simp[Q.r]
 have hiX:=Q.H1 (a:=⟨1,1⟩) k4 hX hX_pos.ne'
 have hiy:=Q.H1 (a:=⟨1,1⟩) k4 hy wH.ne'
 have hiY:=Q.H1 (a:=⟨1,1⟩) k4 hY hY_pos.ne'
 have hix:=Q.H1 (a:=⟨1,1⟩) k4 hx vQ.ne'
 have hd1:=Q.E1 hiX.1 hiy.1
 have hd2:=Q.E1 hiY.1 hix.1
 have hm1':=Q.sH (a:=⟨0,1⟩) k4 hvp.1
 have hm2':=Q.sH hd1.1 hd2.1
 have hv0:=Q.sH hm1'.1 hm2'.1
 have hA1:=kG hS.1 hK.1 hv0.1 hok
 have hv0R:(Q.vK (Q.vK ⟨0,1⟩ (Q.eJ ⟨1,1⟩ (Q.kZ (Q.H6 (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 m) x)) (Q.eJ ⟨1,1⟩ (Q.H6 (Q.D5 l) y)))
   (Q.H6 (Q.H6 (Q.D5 m) (Q.D5 l)) (Q.H6 x y)))))
   (Q.vK (Q.eJ (Q.kZ ⟨1,1⟩ X) (Q.kZ ⟨1,1⟩ y)) (Q.eJ (Q.kZ ⟨1,1⟩ Y) (Q.kZ ⟨1,1⟩ x)))).r =
   max (max 0 (1-(1-(m:a3)*x.r)*(1-(l:a3)*y.r)/((m:a3)*(l:a3)*(x.r*y.r))))
    (max (1/X.r-1/y.r) (1/Y.r-1/x.r)):=by
  rw[hv0.2,hm1'.2,hm2'.2,hvpR,hd1.2,hd2.2,hiX.2,hiy.2,hiY.2,hix.2];simp[Q.r]
 rw[hv0R] at hA1
 exact pD hm1 hl1 vQ wH hxc hcX hyd hdY hρ0 hρ1 zQ zL
  (aD hHm.2.1 hHl.2.1) (by rw[hS.2];exact hZ hHm.2.2 hHl.2.2)
  U0 hKR wF h41 hA1
lemma iU {q m l tn:a4} (hq:q=2∨q=3∨q=4)
  (hm1:1<= m) (hmq:m<=q) (hl1:1<=l) (hlq:l<=q)
  {x X y Y:Q} (hx:0<x.d) (hX:0<X.d) (hy:0<y.d) (hY:0<Y.d)
  (hxa:1/((q+1:a4):a3)<=x.r) (hXb:X.r<=1/(q:a3))
  (hya:1/((q+1:a4):a3)<=y.r) (hYb:Y.r<=1/(q:a3))
  (hok:k5 q m l (q3 q m l) (.R tn) x X y Y=true)
  {c d ρ:a3} (hxc:x.r<=c) (hcX:c<=X.r) (hyd:y.r<=d) (hdY:d<=Y.r)
  (hρ0:0<ρ) (hρ1:ρ<1)
  (wF:((m:a3)*c)*((l:a3)*d)*ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d))
  (h55 :
   let u:=a5 (1 - ρ^2)
   let g:=a5 (c*d)
   let h:=(c+d)/2
   let L:=h+g*ρ - g^2*u^2
   let R:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
   L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 have hq2:2<=q:=by rcases hq with rfl | rfl | rfl <;> omega
 have hq1:1<=q:=by omega
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have vQ:0<x.r:=e8 (by positivity) hxa
 have wH:0<y.r:=e8 (by positivity) hya
 have hL:0<c:=e8 vQ hxc
 have p1:0<d:=e8 wH hyd
 have hm_pos:(0:a3)<(m:a4):=i3.mpr hm1
 have hl_pos:(0:a3)<(l:a4):=i3.mpr hl1
 have zQ:(m:a3)*c<1:=by
  have hle:(m:a3)*c<=1:=by
   have:=n7 (by exact_mod_cast hmq:(m:a3)<=q) (f8 hcX hXb) hL.le hQ.le
   rwa[g2 hQ.ne'] at this
  by_contra hge;push_neg at hge
  have h1:1-(m:a3)*c=0:=by linarith
  rw[h1,N0] at wF;nlinarith [show 0<((m:a3)*c)*((l:a3)*d)*ρ^2 by positivity]
 have zL:(l:a3)*d<1:=by
  have hle:(l:a3)*d<=1:=by
   have:=n7 (by exact_mod_cast hlq:(l:a3)<=q) (f8 hdY hYb) p1.le hQ.le
   rwa[g2 hQ.ne'] at this
  by_contra hge;push_neg at hge
  have h1:1-(l:a3)*d=0:=by linarith
  rw[h1,p7] at wF;nlinarith [show 0<((m:a3)*c)*((l:a3)*d)*ρ^2 by positivity]
 have hHm:=eZ hq1 hmq hx hX hxa hXb hxc hcX zQ
 have hHl:=eZ hq1 hlq hy hY hya hYb hyd hdY zL
 simp only[k5,n9,jD] at hok
 rcases hok with ⟨⟨⟨⟨⟨⟨htn0,htn256⟩,hA1_b⟩,hLm_b⟩,hη0_b⟩,hη1_b⟩,hA2_b⟩
 have hS:=Q.z8 hHm.1 hHl.1
 have hmx:=Q.l0 (Q.o9 m).1 hx
 have hly:=Q.l0 (Q.o9 l).1 hy
 have h2m:=Q.E1 (Q.E1 (a:=⟨2,1⟩) k4 hmx.1).1 hly.1
 have hK:=Q.z8 (a:=⟨2,9⟩) (by decide) (Q.l0 (a:=Y7) (by decide) h2m.1).1
 have hKR:(Q.kA ⟨2,9⟩ (Q.H6 Y7 (Q.eJ (Q.eJ ⟨2,1⟩ (Q.H6 (Q.D5 m) x)) (Q.H6 (Q.D5 l) y)))).r =
   2/9+Y7.r*(2-(m:a3)*x.r-(l:a3)*y.r):=by
  rw[hK.2,(Q.l0 (a:=Y7) (by decide) h2m.1).2,h2m.2,
   (Q.E1 (a:=⟨2,1⟩) k4 hmx.1).2,hmx.2,hly.2,(Q.o9 m).2,(Q.o9 l).2]
  have h29:(⟨2,9⟩:Q).r=2/9:=by simp[Q.r]
  have h21:(⟨2,1⟩:Q).r=2:=by simp[Q.r]
  rw[h29,h21]
 have hTQ:=Q.uJ (tn:Int) (by omega:0<256)
 have hTR:(Q.mk' (tn:Int) 256).r=(tn:a3)/256:=by rw[hTQ.2];push_cast;rfl
 have hTR_pos:0<(Q.mk' (tn:Int) 256).r:=by rw[hTR];exact div_pos (i3.mpr htn0) (by norm_num)
 have hTR_le1:(Q.mk' (tn:Int) 256).r<=1:=by rw[hTR,lJ (by norm_num)];exact_mod_cast htn256
 have hT2:=Q.gI hTQ.1
 have h1T2:=Q.z8 (a:=⟨1,1⟩) k4 hT2.1
 have h1T2R:(Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))).r=1+(Q.mk' (tn:Int) 256).r^2:=by
  rw[h1T2.2,hT2.2];simp[Q.r]
 have h1T2_ne:(Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))).r≠0:=by
  rw[h1T2R];exact (uW one_pos (d2 _)).ne'
 have h2T:=Q.l0 (a:=⟨2,1⟩) k4 hTQ.1
 have hUQ:=Q.H1 h2T.1 h1T2.1 h1T2_ne
 have hUR:(Q.kZ (Q.H6 ⟨2,1⟩ (Q.mk' (tn:Int) 256)) (Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256)))).r =
   2*(Q.mk' (tn:Int) 256).r/(1+(Q.mk' (tn:Int) 256).r^2):=by
  rw[hUQ.2,h2T.2,h1T2R];simp[Q.r]
 have hU2:=Q.gI hUQ.1
 have hA1:=kG hS.1 hK.1 hU2.1 hA1_b
 rw[hU2.2,hUR] at hA1
 have h1mT2:=Q.E1 (a:=⟨1,1⟩) k4 hT2.1
 have hrhoT:=Q.H1 h1mT2.1 h1T2.1 h1T2_ne
 have hrhoTR:(Q.kZ (Q.eJ ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))) (Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256)))).r =
   (1-(Q.mk' (tn:Int) 256).r^2)/(1+(Q.mk' (tn:Int) 256).r^2):=by
  rw[hrhoT.2,h1mT2.2,hT2.2,h1T2R];simp[Q.r]
 have zR:=Q.z8 hx hy
 have hxy_mul:=Q.l0 hx hy
 have h2xy:=Q.l0 (a:=⟨2,1⟩) k4 hxy_mul.1
 have hgm:=Q.H1 h2xy.1 zR.1 (by rw[zR.2];exact (add_pos vQ wH).ne')
 have hgmR:(Q.kZ (Q.H6 ⟨2,1⟩ (Q.H6 x y)) (Q.kA x y)).r=2*x.r*y.r/(x.r+y.r):=by
  rw[hgm.2,h2xy.2,hxy_mul.2,zR.2];simp[Q.r];ring
 have hXY:=Q.l0 hX hY
 have hXYU2:=Q.l0 hXY.1 hU2.1
 have havg:=Q.H1 zR.1 (b:=⟨2,1⟩) k4 (by simp[Q.r])
 have hgmrho:=Q.l0 hgm.1 hrhoT.1
 have hLm:=Q.E1 (Q.z8 havg.1 hgmrho.1).1 hXYU2.1
 have hLmR:(Q.eJ (Q.kA (Q.kZ (Q.kA x y) ⟨2,1⟩) (Q.H6 (Q.kZ (Q.H6 ⟨2,1⟩ (Q.H6 x y)) (Q.kA x y))
    (Q.kZ (Q.eJ ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))) (Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))))))
   (Q.H6 (Q.H6 X Y) (Q.sq (Q.kZ (Q.H6 ⟨2,1⟩ (Q.mk' (tn:Int) 256)) (Q.kA ⟨1,1⟩ (Q.sq (Q.mk' (tn:Int) 256))))))).r =
   (x.r+y.r)/2+(2*x.r*y.r/(x.r+y.r))*((1-(Q.mk' (tn:Int) 256).r^2)/(1+(Q.mk' (tn:Int) 256).r^2)) -
   X.r*Y.r*(2*(Q.mk' (tn:Int) 256).r/(1+(Q.mk' (tn:Int) 256).r^2))^2:=by
  rw[hLm.2,(Q.z8 havg.1 hgmrho.1).2,havg.2,zR.2,hgmrho.2,hgmR,hrhoTR,hXYU2.2,hXY.2,hU2.2,hUR]
  simp[Q.r]
 have zO:=(Q.sI (a:=⟨0,1⟩) k4 hLm.1).mp hLm_b
 rw[show (⟨0,1⟩:Q).r=0 by simp[Q.r],hLmR] at zO
 have hRp:=tM hq (m:=m) (l:=l)
 have hRp_pos:0<(q3 q m l).r:=e8 (g1 (x3.mpr hQ) (e5.mpr (jA (div_pos (by positivity) hQ) _))) hRp.2
 have h2Rp:=Q.l0 (a:=⟨2,1⟩) k4 hRp.1
 have h2RpR:(Q.H6 ⟨2,1⟩ (q3 q m l)).r=2*(q3 q m l).r:=by rw[h2Rp.2];simp[Q.r]
 have heta:=Q.H1 (Q.l0 hLm.1 hgm.1).1 h2Rp.1 (by rw[h2RpR];exact (g1 L3 hRp_pos).ne')
 have hetaR:=heta.2
 rw[(Q.l0 hLm.1 hgm.1).2,hLmR,hgmR,h2RpR] at hetaR
 have hη0:=(Q.pG (a:=⟨0,1⟩) k4 heta.1).mp hη0_b
 rw[show (⟨0,1⟩:Q).r=0 by simp[Q.r],hetaR] at hη0
 have hη1:=(Q.pG heta.1 (b:=⟨1,2⟩) (by decide)).mp hη1_b
 rw[show (⟨1,2⟩:Q).r=1/2 by simp[Q.r],hetaR] at hη1
 have h2RpT:=Q.l0 h2Rp.1 hTQ.1
 have hXYU2_4:=Q.H1 hXYU2.1 (b:=⟨4,1⟩) k4 (by simp[Q.r])
 have h1XYU2:=Q.z8 (a:=⟨1,1⟩) k4 hXYU2_4.1
 have h1eU:=Q.E1 (a:=⟨1,1⟩) k4 (Q.l0 heta.1 hUQ.1).1
 have h1eU2:=Q.gI h1eU.1
 have hfac2:=Q.l0 h1XYU2.1 h1eU2.1
 have hlhsA2:=Q.l0 h2RpT.1 hfac2.1
 have hrhsA2:=Q.gI hLm.1
 have hA2R:=(Q.sI hlhsA2.1 hrhsA2.1).mp hA2_b
 rw[hlhsA2.2,hrhsA2.2,h2RpT.2,h2RpR,hfac2.2,h1XYU2.2,hXYU2_4.2,hXYU2.2,hXY.2,hU2.2,
  h1eU2.2,h1eU.2,(Q.l0 heta.1 hUQ.1).2,hetaR,hLmR,hUR,
  show (⟨1,1⟩:Q).r=1 by simp[Q.r],show (⟨4,1⟩:Q).r=4 by simp[Q.r]] at hA2R
 exact pC hq2 vQ wH hXb hYb hxc hcX hyd hdY hρ0 hρ1 zQ zL
  (aD hHm.2.1 hHl.2.1) (by rw[hS.2];exact hZ hHm.2.2 hHl.2.2)
  U0 hKR hTR_pos hTR_le1 hRp.2 hA1 zO hη0 hη1 hA2R h55
lemma pE {q m l:a4} (hq:q=2∨q=3∨q=4)
  (hm1:1<= m) (hmq:m<=q) (hl1:1<=l) (hlq:l<=q)
  (cert:l8) :
  ∀ (x X y Y:Q),
   0<x.d->0<X.d->0<y.d->0<Y.d →
   1/((q+1:a4):a3)<=x.r->X.r<=1/(q:a3) →
   1/((q+1:a4):a3)<=y.r->Y.r<=1/(q:a3) →
   k5 q m l (q3 q m l) cert x X y Y=true →
   ∀ {c d ρ:a3},
    x.r<=c->c<=X.r->y.r<=d->d<=Y.r →
    0<ρ->ρ<1 →
    let u:a3:=a5 (1 - ρ^2)
    let g:a3:=a5 (c*d)
    let h:a3:=(c+d)/2
    let L:a3:=h+g*ρ - g^2*u^2
    let R:a3:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
    ((m:a3)*c)*((l:a3)*d)*ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d) →
    |c-d| ≤ c*d*(1 - ρ^2) →
    L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8 →
    R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 induction cert with
 | X cl cr ihl ihr =>
  intro x X y Y hx hX hy hY hxa hXb hya hYb hok c d ρ hxc hcX hyd hdY hρ0 hρ1 u g h L R wF h41 h55
  simp only[k5,n9] at hok
  have hm:=Q.uL hx hX
  set mid:=if x.d == X.d then ⟨x.n+X.n,2*x.d⟩ else Q.oJ ⟨x.n*(X.d:Int)+X.n*(x.d:Int),2*x.d*X.d⟩
  by_cases hle:c<= mid.r
  ·exact ihl x mid y Y hx hm.1 hy hY hxa (by rw[hm.2];linarith) hya hYb hok.1 hxc hle hyd hdY hρ0 hρ1 wF h41 h55
  ·exact ihr mid X y Y hm.1 hX hy hY (by rw[hm.2];linarith) hXb hya hYb hok.2 (lG hle) hcX hyd hdY hρ0 hρ1 wF h41 h55
 | Y cl cr ihl ihr =>
  intro x X y Y hx hX hy hY hxa hXb hya hYb hok c d ρ hxc hcX hyd hdY hρ0 hρ1 u g h L R wF h41 h55
  simp only[k5,n9] at hok
  have hm:=Q.uL hy hY
  set mid:=if y.d == Y.d then ⟨y.n+Y.n,2*y.d⟩ else Q.oJ ⟨y.n*(Y.d:Int)+Y.n*(y.d:Int),2*y.d*Y.d⟩
  by_cases hle:d<= mid.r
  ·exact ihl x X y mid hx hX hy hm.1 hxa hXb hya (by rw[hm.2];linarith) hok.1 hxc hcX hyd hle hρ0 hρ1 wF h41 h55
  ·exact ihr x X mid Y hx hX hm.1 hY hxa hXb (by rw[hm.2];linarith) hYb hok.2 hxc hcX (lG hle) hdY hρ0 hρ1 wF h41 h55
 | P =>
  intro x X y Y hx hX hy hY hxa hXb hya hYb hok c d ρ hxc hcX hyd hdY hρ0 hρ1 _ _ _ _ _ wF h41 _
  exact iV hq hm1 hmq hl1 hlq hx hX hy hY hxa hXb hya hYb hok hxc hcX hyd hdY hρ0 hρ1 wF h41
 | R tn =>
  intro x X y Y hx hX hy hY hxa hXb hya hYb hok c d ρ hxc hcX hyd hdY hρ0 hρ1 _ _ _ _ _ wF _ h55
  exact iU hq hm1 hmq hl1 hlq hx hX hy hY hxa hXb hya hYb hok hxc hcX hyd hdY hρ0 hρ1 wF h55
theorem pZ {q m l:a4} (hq:q=2∨q=3∨q=4)
  (hm1:1<= m) (hmq:m<=q) (hl1:1<=l) (hlq:l<=q)
  {c d ρ:a3}
  (hcl:1/((q+1:a4):a3)<=c) (hch:c<=1/(q:a3))
  (hdl:1/((q+1:a4):a3)<=d) (hdh:d<=1/(q:a3))
  (hρ0:0<ρ) (hρ1:ρ<1)
  (wF:((m:a3)*c)*((l:a3)*d)*ρ^2<=(1-(m:a3)*c)*(1-(l:a3)*d))
  (h41:|c-d| ≤ c*d*(1 - ρ^2))
  (h55 :
   let u:=a5 (1 - ρ^2)
   let g:=a5 (c*d)
   let h:=(c+d)/2
   let L:=h+g*ρ - g^2*u^2
   let R:=(q:a3)⁻¹*a5 ((((q+1:a4):a3)/(q:a3))^(2*q-m - l))
   L^2/(2*R*(1-L*g*u/(2*R))^2)<=(1 - ρ)/u+c*d*u^3/8) :
  R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
 wlog hml:m<=l generalizing m l c d
 ·have hsym:Z5 ((l:a3)*d) ((m:a3)*c) (ρ^2)=Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=by
   unfold Z5;ring
  rw[qO,<-hsym]
  refine this hl1 hlq hm1 hmq hdl hdh hcl hch (by linarith) (by rwa[aR,s4 d c]) ?_ (by omega)
  have wR:d*c=c*d:=s4 d c
  have hadd:d+c=c+d:=qO d c
  have zP:2*q-l - m=2*q-m - l:=by omega
  simpa only[wR,hadd,zP] using h55
 have run:∀ (cert:l8),
   k5 q m l (q3 q m l) cert ⟨q,q*(q+1)⟩ ⟨q+1,q*(q+1)⟩ ⟨q,q*(q+1)⟩ ⟨q+1,q*(q+1)⟩=true →
   R7 q m c+R7 q l d<Z5 ((m:a3)*c) ((l:a3)*d) (ρ^2):=fun cert hok=>by
  have hQ:0<q:=by rcases hq with rfl | rfl | rfl <;> omega
  have p1:0<q*(q+1):=by positivity
  have hloR:(⟨q,q*(q+1)⟩:Q).r=1/((q+1:a4):a3):=by
   simp only[Q.r];push_cast;field_simp[(i3.mpr hQ).ne',(by positivity:((q:a3)+1)≠0)]
  have hhiR:(⟨q+1,q*(q+1)⟩:Q).r=1/(q:a3):=by
   simp only[Q.r];push_cast;field_simp[(i3.mpr hQ).ne',(by positivity:((q:a3)+1)≠0)]
  exact pE hq hm1 hmq hl1 hlq cert _ _ _ _ p1 p1 p1 p1
   hloR.ge hhiR.le hloR.ge hhiR.le hok (hloR.le.trans hcl) (hch.trans hhiR.ge)
   (hloR.le.trans hdl) (hdh.trans hhiR.ge) hρ0 hρ1 wF h41 h55
 rcases hq with rfl | rfl | rfl
 ·have:(m=1∧l=1)∨(m=1∧l=2)∨(m=2∧l=2):=by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact run sG sF
  ·exact run sE sD
  ·exact run sC sB
 ·have:(m=1∧l=1)∨(m=1∧l=2)∨(m=1∧l=3) ∨
    (m=2∧l=2)∨(m=2∧l=3)∨(m=3∧l=3):=by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact run sA rZ
  ·exact run rY rX
  ·exact run rW rV
  ·exact run rU rT
  ·exact run rS rR
  ·exact run rQ rP
 ·have:(m=1∧l=1)∨(m=1∧l=2)∨(m=1∧l=3)∨(m=1∧l=4) ∨
    (m=2∧l=2)∨(m=2∧l=3)∨(m=2∧l=4) ∨
    (m=3∧l=3)∨(m=3∧l=4)∨(m=4∧l=4):=by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact run rO rM
  ·exact run rL rK
  ·exact run rJ rI
  ·exact run rH rG
  ·exact run rF rE
  ·exact run rD rB
  ·exact run rA qZ
  ·exact run qY qX
  ·exact run qW qV
  ·exact run qU qT
lemma uH {m c p:a3} (hc:c≠0) (h1:1-m*c≠0) :
  m*p/2=m*c*(1-m*c)*(p/(2*c*(1-m*c))):=by
 field_simp[hc,h1]
set_option maxHeartbeats 800000 in
lemma Z3 {n k q:a4} (hk:2<=k) (hq:q=2∨q=3∨q=4)
  (hlo:q*k<n) (hhi:n<(q+1)*k)
  (f:E k →ₗᵢ[a3] E n)
  (hmax:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
   d6 g/c3 m k<=d6 f/c3 n k)
  (hIH:2<k->∀ (N:a4),2*(k-2)<=N->∀ g:E (k-2) →ₗᵢ[a3] E N,
   d5 g<=l7 N (k-2)) :
  d6 f<=c3 n k ∧
  (d6 f=c3 n k->R6 k f.toLinearMap.range):=by
 have hk1:1<=k:=by omega
 have hq2:2<=q:=by rcases hq with rfl | rfl | rfl <;> omega
 have hq1:1<=q:=by omega
 have hkn:k<=n:=by nlinarith
 have hQ:(0:a3)<(q:a4):=i3.mpr hq1
 have hR:(0:a3)<((q+1:a4):a3):=by positivity
 have s0:0<c3 n k:=m5 hk1 hkn
 have vZ:0<d6 f:=J4 f
 have hV_ge:c3 n k<=d6 f:=by
  obtain ⟨g0,_,hg0⟩:=P9 hk1 hkn
  have yC:=hmax n hlo.le hhi.le g0
  rw[O2 s0] at yC
  have hVg0:d6 g0=c3 n k:=by
   unfold d6;rw[hg0,m9,m1 s0.le]
  linarith
 have wW:∀ g:E k →ₗᵢ[a3] E n,d5 g<=d5 f:=fun g=>by
  have h1:=hmax n hlo.le hhi.le g
  rw[O2 s0] at h1
  rw[<-r3 g,<-r3 f]
  exact n4 h1
 have wE:=V5 hk1 hq2 hlo hhi f hmax
 let c:Fin n->a3:=fun i=>‖b8 f i‖^2
 have hL:∀ i,0<c i:=fun i=>e8 (by positivity) (wE i).1
 have zB:∀ i,c i<1:=fun i=>r4 (wE i).2 (by
  have:1/(q:a3)<=1/2:=k6 (by norm_num) (by exact_mod_cast hq2)
  linarith)
 have vU:∀ i,b8 f i≠0:=fun i h=>by
  have:=hL i;dsimp only[c] at this;rw[h,kD,T5 C4] at this;linarith
 let u:Fin n->E k:=fun i=>(‖b8 f i‖)⁻¹ • b8 f i
 have vP:∀ i,‖u i‖=1:=fun i=>by
  dsimp only[u];rw[G4,d3,g8 (x3.mpr (l6.mpr (vU i))),
   inv_mul_cancel₀ (l6.mpr (vU i)).ne']
 have wT:∀ i j:Fin n,⟪u i,u j⟫^2=1->u j=⟪u i,u j⟫ • u i:=by
  intro i j h1
  have hsq:‖u j - ⟪u i,u j⟫ • u i‖^2=0:=by
   rw[O4,vP j,G4,t7,d3,v1,vP i,
    Y2,j3 (u i) (u j)]
   linear_combination -h1
  exact fH.mp (aP.mp (O7.mp hsq))
 have hpar_c_eq:∀ i j:Fin n,⟪u i,u j⟫^2=1->c j=c i:=by
  intro i j h1
  by_cases hij:i=j
  ·subst hij;rfl
  ·have hip:⟪b8 f i,b8 f j⟫^2=c i*c j:=by
    have hri:b8 f i=‖b8 f i‖ • u i:=by
     dsimp only[u];rw[F1,mul_inv_cancel₀ (l6.mpr (vU i)).ne',W9]
    have hrj:b8 f j=‖b8 f j‖ • u j:=by
     dsimp only[u];rw[F1,mul_inv_cancel₀ (l6.mpr (vU j)).ne',W9]
    rw[hri,hrj,d9,j8,t7,t7,h1,m2]
   have h1':=B6 f wW i j hij (zB i)
   have h2':=B6 f wW j i (Ne.symm hij) (zB j)
   rw[j3] at h2'
   dsimp only[c] at hip ⊢;linarith
 let cls:Fin n->Finset (Fin n):=fun i=>b4.filter fun j:Fin n=>⟪u i,u j⟫^2=1
 have wB:∀ i,i∈cls i:=fun i =>
  c8.mpr ⟨c6 i,by rw[g6,vP i];norm_num⟩
 have vV:∀ i j:Fin n,cls i=cls j∨J2 (cls i) (cls j):=by
  intro i j
  by_cases hpar:⟪u i,u j⟫^2=1
  ·left;ext l
   have hj:=wT i j hpar
   have hin:⟪u j,u l⟫^2=⟪u i,u l⟫^2:=by
    conv_lhs=>rw[hj]
    rw[d9,t7,hpar,one_mul]
   simp only[cls,c8,c6,hE,hin]
  ·right;rw[W6];intro l hli hlj
   have h1:=(c8.mp hli).2
   have h2:=(c8.mp hlj).2
   have hl1:=wT i l h1
   have hl2:=wT j l h2
   have hdot:⟪u i,u j⟫^2=1:=by
    have h3:⟪u i,u l⟫^2=⟪u j,u l⟫^2*⟪u i,u j⟫^2:=by
     conv_lhs=>rw[hl2]
     rw[j8,t7]
    rw[h1,h2,one_mul] at h3;exact h3.symm
   exact hpar hdot
 let hT:Finset (Finset (Fin n)):=b4.image cls
 have vN:uZ (hT:Set (Finset (Fin n))) id:=by
  intro C1 hC1 C2 hC2 hne
  obtain ⟨i1,_,rfl⟩:=F2.mp hC1
  obtain ⟨i2,_,rfl⟩:=F2.mp hC2
  exact (vV i1 i2).resolve_left hne
 have vT:hT.biUnion id=b4:=by
  ext i;simp only[uP,c6,id_eq,iff_true]
  exact ⟨cls i,K1 cls (c6 i),wB i⟩
 let M:a4:=hT.card
 let eC:hT ≃ Fin M:=hT.equivFinOfCardEq rfl
 let C:Fin M->Finset (Fin n):=fun α=>(eC.symm α).1
 have yZ:∀ α:Fin M,C α∈hT:=fun α=>(eC.symm α).2
 have hC_ne:∀ α:Fin M,(C α).Nonempty:=fun α=>by
  obtain ⟨i,_,hi⟩:=F2.mp (yZ α)
  exact ⟨i,hi ▸ wB i⟩
 let rep:Fin M->Fin n:=fun α=>Classical.choose (hC_ne α)
 have wJ:∀ α:Fin M,rep α∈C α:=fun α=>Classical.choose_spec (hC_ne α)
 have hC_eq_cls:∀ α:Fin M,C α=cls (rep α):=fun α=>by
  obtain ⟨i,_,hi⟩:=F2.mp (yZ α)
  have hri:rep α∈cls i:=hi ▸ wJ α
  have hnotd:¬ J2 (cls i) (cls (rep α)):=gZ.mpr ⟨rep α,hri,wB _⟩
  rw[<-hi];exact (vV i (rep α)).resolve_right hnotd
 have hC_disj:∀ {α β:Fin M},α≠β->J2 (C α) (C β):=fun hne =>
  vN (yZ _) (yZ _) (fun h=>hne (eC.symm.injective (aS.ext h)))
 let cC:Fin M->a3:=fun α=>c (rep α)
 let uC:Fin M->E k:=fun α=>u (rep α)
 let aC:Fin M->a3:=fun α=>((C α).card:a3)*cC α
 let rC:Fin M->a3:=fun α=>1/(2*a5 (cC α))
 have vX:∀ α,0<aC α:=fun α =>
  g1 (i3.mpr (pL.card_pos (hC_ne α))) (hL (rep α))
 have yE:∀ α,‖uC α‖=1:=fun α=>vP (rep α)
 have hrC_pos:∀ α,0< rC α:=fun α=>div_pos one_pos (g1 L3 (e5.mpr (hL (rep α))))
 have xA:∀ α (i:Fin n),i∈C α →
   ‖b8 f i‖^2=cC α∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 (cC α)) • uC α:=by
  intro α i hi
  have hi_cls:i∈cls (rep α):=hC_eq_cls α ▸ hi
  have hpar:⟪u (rep α),u i⟫^2=1:=(c8.mp hi_cls).2
  have hci:c i=cC α:=hpar_c_eq (rep α) i hpar
  refine ⟨hci,⟪u (rep α),u i⟫,sq_eq_one_iff.mp hpar,?_⟩
  have hui:u i=⟪u (rep α),u i⟫ • u (rep α):=wT (rep α) i hpar
  have hnorm:‖b8 f i‖=a5 (cC α):=by
   rw[<-hci];exact (B9 (n6 _)).symm
  have hri:b8 f i=‖b8 f i‖ • u i:=by
   dsimp only[u];rw[F1,mul_inv_cancel₀ (l6.mpr (vU i)).ne',W9]
  conv_lhs=>rw[hri,hnorm,hui]
  rw[F1,s4]
 have yK:l2 aC uC:=by
  refine ⟨vX,yE,?_⟩
  rw[<-r8 f];unfold m8
  have hsum_part:∑ i:Fin n,k0 (b8 f i)=∑ α:Fin M,∑ i∈C α,k0 (b8 f i):=by
   have h1:∑ i:Fin n,k0 (b8 f i)=∑ S∈hT,∑ i∈id S,k0 (b8 f i):=by
    rw[<-mB vN,vT]
   rw[h1]
   exact M8 (fun S hS=>eC ⟨S,hS⟩) (fun _ _=>c6 _)
    (fun S1 h1 S2 h2 h=>C7 aS.val (eC.injective h))
    (fun α _=>⟨C α,yZ α,by simp[C]⟩) (fun S hS=>by simp[C])
  rw[hsum_part]
  refine b6 rfl fun α _=>?_
  have hterm:∀ i∈C α,k0 (b8 f i)=cC α • k0 (uC α):=fun i hi=>by
   obtain ⟨_,s,hs,hrow⟩:=xA α i hi
   have hs2:s^2=1:=by rcases hs with rfl | rfl <;> norm_num
   ext r s';simp only[k0,p6,s7,l3,hrow,w0]
   have hsq:(a5 (cC α))^2=cC α:=i7 (hL (rep α)).le
   linear_combination (uC α r*uC α s')*(a5 (cC α)^2*hs2+hsq-a5 (cC α)^2)
  rw[b6 rfl hterm,x4,<-Nat.cast_smul_eq_nsmul a3,F1]
  simp only[aC,m2]
 have hK_cls:{x:E k | ∀ α:Fin M,|⟪uC α,x⟫| ≤ rC α}=f ⁻¹' cube n:=by
  rw[q2];ext x;simp only[l5]
  constructor
  ·intro h i
   let α:Fin M:=eC ⟨cls i,K1 cls (c6 i)⟩
   have hiα:i∈C α:=by dsimp only[C,α];simp[wB i]
   obtain ⟨_,s,hs,hrow⟩:=xA α i hiα
   rw[hrow,d9,y9,y9,
    show |s|=1 by rcases hs with rfl | rfl <;> norm_num,one_mul,
    g8 (e5.mpr (hL (rep α)))]
   have hle:=b5 (h α) (e5.mpr (hL (rep α))).le
   have h1:a5 (cC α)*rC α=1/2:=by
    dsimp only[rC,cC];field_simp[(e5.mpr (hL (rep α))).ne']
   linarith
  ·intro h α
   obtain ⟨_,s,hs,hrow⟩:=xA α (rep α) (wJ α)
   have hri:=h (rep α)
   rw[hrow,d9,y9,y9,
    show |s|=1 by rcases hs with rfl | rfl <;> norm_num,one_mul,
    g8 (e5.mpr (hL (rep α)))] at hri
   dsimp only[rC]
   rw[le_div_iff₀ (g1 L3 (e5.mpr (hL (rep α))))];linarith
 let B:a3:=∏ i:Fin n,(c i)^(-(c i)/2)
 have wS:0<B:=z5 fun i _=>k8 (hL i) _
 have hB_cls:∏ α:Fin M,(2*rC α)^(aC α)=B:=by
  have xV:B=∏ α:Fin M,∏ i∈C α,(c i)^(-(c i)/2):=by
   have h1:B=∏ S∈hT,∏ i∈id S,(c i)^(-(c i)/2):=by
    dsimp only[B];rw[<-uD vN,vT]
   rw[h1]
   exact pK (fun S hS=>eC ⟨S,hS⟩) (fun _ _=>c6 _)
    (fun S1 h1 S2 h2 h=>C7 aS.val (eC.injective h))
    (fun α _=>⟨C α,yZ α,by simp[C]⟩) (fun S hS=>by simp[C])
  rw[xV]
  refine x7 rfl fun α _=>?_
  have h2r:2*rC α=(cC α)^(-(1/2:a3)):=by
   dsimp only[rC]
   rw[show 2*(1/(2*a5 (cC α)))=(a5 (cC α))⁻¹ by field_simp[(e5.mpr (hL (rep α))).ne'],
    D8,<-E3 (hL (rep α)).le]
  have hprod_i:∏ i∈C α,(c i)^(-(c i)/2)=∏ _i∈C α,(cC α)^(-(cC α)/2) :=
   x7 rfl fun i hi=>by have hci:=(xA α i hi).1;dsimp only[c];rw[hci]
  rw[h2r,<-v3 (hL (rep α)).le,hprod_i,U9,
   <-K3,<-v3 (hL (rep α)).le]
  congr 1;dsimp only[aC];ring
 have xO:n/k=q:=by
  have h1:q<=n/k:=(A7 (by omega)).mpr hlo.le
  have h2:n/k<q+1:=(I0 (by omega)).mpr hhi
  omega
 have hmod_n:n % k=n-q*k:=by
  have:=B7 n k;rw[xO,s4 k q] at this;omega
 have hW_eq:c3 n k =
   a5 (((q:a3)^(k-(n-q*k)))*(((q+1:a4):a3)^(n-q*k))):=by
  unfold c3;rw[xO,hmod_n]
 have hlogBW_sum:b7 (B/c3 n k)=∑ α:Fin M,((C α).card:a3)*V0 q (cC α)/2:=by
  have h2:=Z2 hk1 hq1 hlo.le hhi c hL (G9 f)
  rw[<-hW_eq,<-bZ wS.ne' s0.ne'] at h2
  have xV:∑ i:Fin n,V0 q (c i)=∑ α:Fin M,∑ i∈C α,V0 q (c i):=by
   have h1:∑ i:Fin n,V0 q (c i)=∑ S∈hT,∑ i∈id S,V0 q (c i):=by
    rw[<-mB vN,vT]
   rw[h1]
   exact M8 (fun S hS=>eC ⟨S,hS⟩) (fun _ _=>c6 _)
    (fun S1 h1 S2 h2 h=>C7 aS.val (eC.injective h))
    (fun α _=>⟨C α,yZ α,by simp[C]⟩) (fun S hS=>by simp[C])
  have hcls_psi:∀ α:Fin M,∑ i∈C α,V0 q (c i)=((C α).card:a3)*V0 q (cC α):=fun α=>by
   have h1:∑ i∈C α,V0 q (c i)=∑ _i∈C α,V0 q (cC α) :=
    b6 rfl fun i hi=>C7 (V0 q) (xA α i hi).1
   rw[h1,x4,K2]
  rw[xV] at h2;simp_rw[hcls_psi] at h2
  rw[<-Finset.sum_div];linarith
 let wC:Fin M->Fin M->a3:=fun α β=>aC α*aC β*⟪uC α,uC β⟫^2
 let xL:Fin M->a3:=fun α=>if aC α<1 then R7 q (C α).card (cC α) else 0
 have haC_le1:∀ α:Fin M,aC α<=1:=fun α=>lU yK α
 have h51:b7 (B/c3 n k) =
   ∑ α:Fin M,∑ β∈b4.filter (fun β:Fin M=>α<β),wC α β*(xL α+xL β):=by
  have hrow_eq:∀ α:Fin M,((C α).card:a3)*V0 q (cC α)/2 =
    ∑ β∈b4.erase α,wC α β*xL α:=fun α=>by
   have xN:=t0 yK α
   rcases lt_or_eq_of_le (haC_le1 α) with hlt | heq1
   ·dsimp only[xL];rw[E4 hlt,<-q1]
    change ((C α).card:a3)*V0 q (cC α)/2=(∑ β∈b4.erase α,aC α*aC β*⟪uC α,uC β⟫^2)*R7 q (C α).card (cC α)
    rw[xN];unfold R7;dsimp only[aC]
    exact uH (hL (rep α)).ne' (by dsimp only[aC] at hlt;linarith)
   ·dsimp only[xL];rw[A0 (F3.mpr heq1.ge)]
    simp only[p7,jH]
    have hcard_ge:q<=(C α).card:=by
     have h1:1=((C α).card:a3)*cC α:=heq1.symm
     have h2:((C α).card:a3)*cC α<=((C α).card:a3)*(1/(q:a3)) :=
      b5 (wE (rep α)).2 (p8 _)
     have h3:(q:a3)<=((C α).card:a3):=by
      have:=b5 h2 hQ.le
      rw[<-h1,m2,show (q:a3)*(((C α).card:a3)*(1/(q:a3)))=((C α).card:a3) by rw[X6,g2 hQ.ne',m2]] at this
      exact this
     exact_mod_cast h3
    have hcard_le:(C α).card<=q+1:=by
     have h1:1=((C α).card:a3)*cC α:=heq1.symm
     have h2:((C α).card:a3)*(1/((q+1:a4):a3))<=((C α).card:a3)*cC α :=
      b5 (wE (rep α)).1 (p8 _)
     have h3:((C α).card:a3)<=((q+1:a4):a3):=by
      have:=b5 h2 hR.le
      rw[<-h1,m2,show ((q+1:a4):a3)*(((C α).card:a3)*(1/((q+1:a4):a3)))=((C α).card:a3) by rw[X6,g2 hR.ne',m2]] at this
      exact this
     exact_mod_cast h3
    have hpsi0:V0 q (cC α)=0:=by
     have hb:=bA hq1 (wE (rep α)).1 (wE (rep α)).2
     rcases (show (C α).card=q∨(C α).card=q+1 by omega) with hm | hm
     ·dsimp only[aC] at heq1;rw[hm] at heq1
      have:1-(q:a3)*cC α=0:=by linarith
      rw[this,N0,p7] at hb;linarith
     ·dsimp only[aC] at heq1;rw[hm] at heq1
      have:((q+1:a4):a3)*cC α - 1=0:=by linarith
      rw[this,p7,p7] at hb;linarith
    rw[hpsi0,p7,fF]
  rw[hlogBW_sum];simp_rw[hrow_eq]
  have wG:∑ α:Fin M,∑ β∈b4.erase α,wC α β*xL α =
    ∑ α:Fin M,∑ β∈b4.filter (fun β:Fin M=>α<β),(wC α β*xL α+wC β α*xL β):=by
   have xV:∀ α:Fin M,∑ β∈b4.erase α,wC α β*xL α =
     (∑ β∈b4.filter (fun β:Fin M=>α<β),wC α β*xL α) +
     (∑ β∈b4.filter (fun β:Fin M=>β<α),wC α β*xL α):=fun α=>by
    have xM:J2 (b4.filter fun β:Fin M=>α<β) (b4.filter fun β:Fin M=>β<α):=by
     rw[S3];intro β _ h1 h2;exact lt_asymm h1 h2
    rw[<-cW xM];congr 1;ext β
    simp only[p5,c6,and_true,Y1,c8,hE,
     fW,or_comm]
   simp_rw[xV,g4]
   congr 1
   simp_rw[O6];rw[u8]
  rw[wG]
  refine b6 rfl fun α _=>b6 rfl fun β _=>?_
  have hsym:wC β α=wC α β:=by dsimp only[wC];rw[j3];ring
  rw[hsym];ring
 have horth_all:∀ α β:Fin M,α≠β->⟪uC α,uC β⟫=0:=by
  by_contra hnot
  push_neg at hnot
  obtain ⟨α1,β1,hne1,hip1⟩:=hnot
  obtain ⟨α0,β0,hlt0,hip0⟩:∃ α0 β0:Fin M,α0<β0∧⟪uC α0,uC β0⟫≠0:=by
   rcases lt_or_gt_of_ne hne1 with hlt | hgt
   ·exact ⟨α1,β1,hlt,hip1⟩
   ·exact ⟨β1,α1,hgt,by rwa[j3]⟩
  have xX:∀ α β:Fin M,α<β->⟪uC α,uC β⟫≠0 →
    xL α+xL β<Z5 (aC α) (aC β) (⟪uC α,uC β⟫^2):=by
   intro α β hlt hip
   have hw_pos:0<wC α β:=g1 (g1 (vX α) (vX β)) (sq_pos_of_ne_zero hip)
   have haα_lt1:aC α<1:=by
    have xN:=t0 yK α
    have hle:wC α β<=∑ γ∈b4.erase α,wC α γ :=
     u6 (f:=fun γ=>wC α γ) (fun γ _=>c7 (c7 (vX α).le (vX γ).le) (d2 _))
      (p5.mpr ⟨hlt.ne',c6 β⟩)
    nlinarith [vX α]
   have haβ_lt1:aC β<1:=by
    have xN:=t0 yK β
    have hle:wC β α<=∑ γ∈b4.erase β,wC β γ :=
     u6 (f:=fun γ=>wC β γ) (fun γ _=>c7 (c7 (vX β).le (vX γ).le) (d2 _))
      (p5.mpr ⟨hlt.ne,c6 α⟩)
    have hsym:wC β α=wC α β:=by dsimp only[wC];rw[j3];ring
    rw[hsym] at hle;nlinarith [vX β]
   have hm_le_q:(C α).card<=q:=by
    have h1:((C α).card:a3)*(1/((q+1:a4):a3))<1:=by
     have:=b5 (wE (rep α)).1 (p8 (C α).card)
     dsimp only[aC] at haα_lt1;linarith
    have h2:((C α).card:a3)<((q+1:a4):a3):=by
     have:=D6 h1 hR
     rw[m2,show ((q+1:a4):a3)*(((C α).card:a3)*(1/((q+1:a4):a3)))=((C α).card:a3) by rw[X6,g2 hR.ne',m2]] at this
     exact this
    have h3:(C α).card<q+1:=by exact_mod_cast h2
    omega
   have hl_le_q:(C β).card<=q:=by
    have h1:((C β).card:a3)*(1/((q+1:a4):a3))<1:=by
     have:=b5 (wE (rep β)).1 (p8 (C β).card)
     dsimp only[aC] at haβ_lt1;linarith
    have h2:((C β).card:a3)<((q+1:a4):a3):=by
     have:=D6 h1 hR
     rw[m2,show ((q+1:a4):a3)*(((C β).card:a3)*(1/((q+1:a4):a3)))=((C β).card:a3) by rw[X6,g2 hR.ne',m2]] at this
     exact this
    have h3:(C β).card<q+1:=by exact_mod_cast h2
    omega
   have hs_lt1:⟪uC α,uC β⟫^2<1:=by
    have hle1:⟪uC α,uC β⟫^2<=1:=by
     have h:=q6 (uC α) (uC β);rw[yE α,yE β,m2] at h
     nlinarith [v1 ⟪uC α,uC β⟫,f4 ⟪uC α,uC β⟫]
    refine k7 hle1 fun heq=>?_
    have xY:rep β∈cls (rep α):=c8.mpr ⟨c6 _,heq⟩
    rw[<-hC_eq_cls α] at xY
    exact W6.mp (hC_disj hlt.ne) xY (wJ β)
   let sgn:a3:=if 0<⟪uC α,uC β⟫ then 1 else -1
   have hsgn_pm:sgn=1∨sgn=-1:=by dsimp only[sgn];split_ifs <;> [exact Or.inl rfl;exact Or.inr rfl]
   let u₂:E k:=sgn • uC β
   have hu₂_norm:‖u₂‖=1:=by
    dsimp only[u₂];rw[G4,d3,
     show |sgn|=1 by rcases hsgn_pm with h | h <;> rw[h] <;> norm_num,one_mul,yE β]
   have hρ_eq:⟪uC α,u₂⟫=|⟪uC α,uC β⟫|:=by
    dsimp only[u₂,sgn];rw[j8]
    split_ifs with wZ
    ·rw[one_mul,g8 wZ]
    ·rw[neg_one_mul,cF (k7 (F3.mp wZ) hip)]
   have hρ_pos:0<⟪uC α,u₂⟫:=by rw[hρ_eq];exact abs_pos.mpr hip
   have hρ_sq:⟪uC α,u₂⟫^2=⟪uC α,uC β⟫^2:=by rw[hρ_eq,v1]
   have hρ_lt1:⟪uC α,u₂⟫<1:=by nlinarith
   have hCβ_spec2:∀ i∈C β,‖b8 f i‖^2=cC β∧∃ s:a3,(s=1∨s=-1)∧b8 f i=(s*a5 (cC β)) • u₂:=fun i hi=>by
    obtain ⟨h1,s,hs,hrow⟩:=xA β i hi
    refine ⟨h1,s*sgn,by rcases hs with rfl | rfl <;> rcases hsgn_pm with h | h <;> rw[h] <;> norm_num,?_⟩
    dsimp only[u₂];rw[F1,hrow]
    congr 1;rcases hsgn_pm with h | h <;> rw[h] <;> ring
   have wF:=pA yK hlt.ne hs_lt1
   rw[<-hρ_sq] at wF
   have h41:|cC α - cC β| ≤ cC α*cC β*(1 - ⟪uC α,u₂⟫^2):=by
    have hne_rep:rep α≠rep β:=fun h=>W6.mp (hC_disj hlt.ne) (wJ α) (h ▸ wJ β)
    have h1:=B6 f wW (rep α) (rep β) hne_rep (zB (rep α))
    have h2:=B6 f wW (rep β) (rep α) hne_rep.symm (zB (rep β))
    have hip_rep:⟪b8 f (rep α),b8 f (rep β)⟫^2=cC α*cC β*⟪uC α,u₂⟫^2:=by
     obtain ⟨_,s1,hs1,hr1⟩:=xA α (rep α) (wJ α)
     obtain ⟨_,s2,hs2,hr2⟩:=hCβ_spec2 (rep β) (wJ β)
     rw[hr1,hr2,d9,j8,t7,t7,t7,t7,
      show s1^2=1 by rcases hs1 with rfl | rfl <;> norm_num,
      show s2^2=1 by rcases hs2 with rfl | rfl <;> norm_num,
      i7 (hL (rep α)).le,i7 (hL (rep β)).le];ring
    rw[hip_rep] at h1;rw[j3,hip_rep] at h2
    rw[M6];constructor <;> [nlinarith;nlinarith]
   have h55:=dR hk hq2 hlo hhi f wW hV_ge wE hIH
    (hC_ne α) (hC_ne β) (hC_disj hlt.ne) hm_le_q hl_le_q (yE α) hu₂_norm
    (xA α) hCβ_spec2 hρ_pos hρ_lt1
   have hprop:=pZ hq (pL.card_pos (hC_ne α)) hm_le_q
    (pL.card_pos (hC_ne β)) hl_le_q
    (wE (rep α)).1 (wE (rep α)).2 (wE (rep β)).1 (wE (rep β)).2
    hρ_pos hρ_lt1 wF h41 h55
   dsimp only[xL];rw[E4 haα_lt1,E4 haβ_lt1,<-hρ_sq];exact hprop
  have hsum_lt:b7 (B/c3 n k) <
    ∑ α:Fin M,∑ β∈b4.filter (fun β:Fin M=>α<β),
     wC α β*Z5 (aC α) (aC β) (⟪uC α,uC β⟫^2):=by
   rw[h51]
   refine nJ (fun α _=>j5 fun β hβ=>?_) ⟨α0,c6 α0,?_⟩
   ·have hlt:=(c8.mp hβ).2
    by_cases hip:⟪uC α,uC β⟫=0
    ·dsimp only[wC];rw[hip,T5 C4,p7,N0,N0]
    ·exact b5 (xX α β hlt hip).le
      (c7 (c7 (vX α).le (vX β).le) (d2 _))
   ·refine nJ (fun β hβ=>?_) ⟨β0,c8.mpr ⟨c6 β0,hlt0⟩,?_⟩
    ·have hlt:=(c8.mp hβ).2
     by_cases hip:⟪uC α0,uC β⟫=0
     ·dsimp only[wC];rw[hip,T5 C4,p7,N0,N0]
     ·exact b5 (xX α0 β hlt hip).le
       (c7 (c7 (vX α0).le (vX β).le) (d2 _))
    ·exact D6 (xX α0 β0 hlt0 hip0)
      (g1 (g1 (vX α0) (vX β0)) (sq_pos_of_ne_zero hip0))
  have hth:=(N5 yK rC hrC_pos).1
  rw[hK_cls,hB_cls] at hth
  have hlog_lt:b7 (B/c3 n k)<b7 (B/d6 f):=e8 hsum_lt hth
  have hdiv_lt:B/c3 n k<B/d6 f :=
   (Real.log_lt_log_iff (div_pos wS s0) (div_pos wS vZ)).mp hlog_lt
  rw[div_lt_div_iff₀ s0 vZ] at hdiv_lt
  nlinarith
 have haC_eq1:∀ α:Fin M,aC α=1:=fun α=>by
  have xN:=t0 yK α
  have h0:∑ β∈b4.erase α,aC α*aC β*⟪uC α,uC β⟫^2=0 :=
   R9 fun β hβ=>by
    rw[horth_all α β (p5.mp hβ).1.symm,T5 C4,p7]
  rw[h0] at xN
  have:1-aC α=0:=(mul_eq_zero.mp xN.symm).resolve_left (vX α).ne'
  linarith
 have yF:∀ i:Fin n,‖b8 f i‖^2=1/((n/k:a4):a3)∨‖b8 f i‖^2=1/((n/k+1:a4):a3):=by
  intro i
  let α:Fin M:=eC ⟨cls i,K1 cls (c6 i)⟩
  have hiα:i∈C α:=by dsimp only[C,α];simp[wB i]
  have hci:‖b8 f i‖^2=cC α:=(xA α i hiα).1
  have h1:=haC_eq1 α
  have hcard_ge:q<=(C α).card:=by
   have h2:((C α).card:a3)*cC α<=((C α).card:a3)*(1/(q:a3)) :=
    b5 (wE (rep α)).2 (p8 _)
   have h3:(q:a3)<=((C α).card:a3):=by
    have:=b5 h2 hQ.le
    rw[show ((C α).card:a3)*cC α=1 from h1,m2,
     show (q:a3)*(((C α).card:a3)*(1/(q:a3)))=((C α).card:a3) by rw[X6,g2 hQ.ne',m2]] at this
    exact this
   exact_mod_cast h3
  have hcard_le:(C α).card<=q+1:=by
   have h2:((C α).card:a3)*(1/((q+1:a4):a3))<=((C α).card:a3)*cC α :=
    b5 (wE (rep α)).1 (p8 _)
   have h3:((C α).card:a3)<=((q+1:a4):a3):=by
    have:=b5 h2 hR.le
    rw[show ((C α).card:a3)*cC α=1 from h1,m2,
     show ((q+1:a4):a3)*(((C α).card:a3)*(1/((q+1:a4):a3)))=((C α).card:a3) by rw[X6,g2 hR.ne',m2]] at this
    exact this
   exact_mod_cast h3
  rw[xO,hci]
  rcases (show (C α).card=q∨(C α).card=q+1 by omega) with hm | hm
  ·left;dsimp only[aC] at h1;rw[hm] at h1;field_simp[hQ.ne'];linarith
  ·right;dsimp only[aC] at h1;rw[hm] at h1;field_simp[hR.ne'];linarith
 have zJ:B=c3 n k:=by
  have hlog0:b7 (B/c3 n k)=0:=by
   rw[h51]
   refine R9 fun α _=>R9 fun β hβ=>?_
   dsimp only[wC];rw[horth_all α β (c8.mp hβ).2.ne,T5 C4,p7,N0]
  have h1:B/c3 n k=1:=by
   have:=C7 a7 hlog0
   rwa[jE (div_pos wS s0),aO] at this
  exact (div_eq_one_iff_eq s0.ne').mp h1
 have hVf_le_B:d6 f<=B:=by
  obtain ⟨_,hVB,_,hopen,_⟩:=z6 yK rC hrC_pos
  unfold d6 d5;rw[<-hK_cls,<-hopen,<-hB_cls];exact hVB
 refine ⟨by linarith,fun heq=>?_⟩
 refine r7 hk1 hkn f yF ?_
 rw[<-r3 f,heq,<-zJ]
theorem lQ :
  ∀ (k:a4),1<=k->∀ (n:a4),2*k<=n →
   ∀ f:E k →ₗᵢ[a3] E n,
    d5 f<=l7 n k ∧
    (d5 f=l7 n k↔R6 k f.toLinearMap.range):=by
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro hk n h2k f
  by_cases hk1:k=1
  ·subst hk1
   exact mV (by omega) f
  ·have hk2:2<=k:=by omega
   have hkn:k<=n:=by omega
   obtain ⟨q,hq_eq⟩:∃ q,q=n/k:=⟨n/k,rfl⟩
   have hq2:2<=q:=by rw[hq_eq];exact (A7 (by omega)).mpr (by omega)
   have hq1:1<=q:=by omega
   have hlo_n:q*k<=n:=by rw[hq_eq];exact Nat.div_mul_le_self n k
   have hhi_n:n<(q+1)*k:=by
    rw[hq_eq,add_mul,one_mul];exact Nat.lt_div_mul_add (a:=n) (b:=k) (by omega)
   have hIH_k2:2<k->∀ (N:a4),2*(k-2)<=N->∀ g:E (k-2) →ₗᵢ[a3] E N,
     d5 g<=l7 N (k-2):=fun hkgt N hN g =>
    (ih (k-2) (by omega) (by omega) N hN g).1
   let Iwin:Finset a4:=Finset.Icc (q*k) ((q+1)*k)
   have hIwin_ne:Iwin.Nonempty:=⟨n,fC.mpr ⟨hlo_n,hhi_n.le⟩⟩
   let ratio:a4->a3:=fun m =>
    if hm:q*k<= m then
     d6 (Classical.choose (I6 hk (by nlinarith:k<= m)))/c3 m k
    else 0
   obtain ⟨xZ,hmstar_mem,hmstar_max⟩:=Finset.exists_max_image Iwin ratio hIwin_ne
   have hmstar_lo:q*k<=xZ:=(fC.mp hmstar_mem).1
   have hmstar_hi:xZ<=(q+1)*k:=(fC.mp hmstar_mem).2
   let fstar:E k →ₗᵢ[a3] E xZ:=Classical.choose (I6 hk (by nlinarith:k<=xZ))
   have yV:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
     d6 g/c3 m k<=d6 fstar/c3 xZ k:=by
    intro m hmlo hmhi g
    have hm_mem:m∈Iwin:=fC.mpr ⟨hmlo,hmhi⟩
    have h1:ratio m<= ratio xZ:=hmstar_max m hm_mem
    simp only[ratio,hmlo,hmstar_lo,↓reduceDIte] at h1
    have hg_le:d6 g<=d6 (Classical.choose (I6 hk (by nlinarith:k<= m))):=by
     have hspec:=Classical.choose_spec (I6 hk (by nlinarith:k<= m)) g
     exact K4 (B5 _).ne hspec
    have hWm_pos:0<c3 m k:=m5 hk (by nlinarith)
    exact f8 (s8 hg_le hWm_pos.le) h1
   have hfstar_le:d6 fstar<=c3 xZ k:=by
    by_cases hleft:xZ=q*k
    ·subst hleft
     have xK:=(G2 hk hq1 fstar).1
     have zX:0<c3 (q*k) k:=m5 hk (by nlinarith)
     have h1:=K4 (by rw[m9];exact D4) xK
     rwa[m9,m1 zX.le] at h1
    ·by_cases hright:xZ=(q+1)*k
     ·subst hright
      have xK:=(G2 hk (by omega:1<=q+1) fstar).1
      have zX:0<c3 ((q+1)*k) k:=m5 hk (by nlinarith)
      have h1:=K4 (by rw[m9];exact D4) xK
      rwa[m9,m1 zX.le] at h1
     ·have hlt_lo:q*k<xZ:=k7 hmstar_lo (Ne.symm hleft)
      have hlt_hi:xZ<(q+1)*k:=k7 hmstar_hi hright
      by_cases hq5:5<=q
      ·exact (Z4 hk hq5 hlt_lo hlt_hi fstar yV).1
      ·have hq234:q=2∨q=3∨q=4:=by omega
       exact (Z3 hk2 hq234 hlt_lo hlt_hi fstar yV hIH_k2).1
   have hwin_le:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
     d6 g/c3 m k<=1:=fun m hmlo hmhi g=>by
    have hWstar_pos:0<c3 xZ k:=m5 hk (by nlinarith)
    exact f8 (yV m hmlo hmhi g) ((lJ hWstar_pos).mpr hfstar_le)
   have s0:0<c3 n k:=m5 hk hkn
   have hVf_le:d6 f<=c3 n k :=
    (lJ s0).mp (hwin_le n hlo_n hhi_n.le f)
   have zF:d5 f<=l7 n k:=by
    rw[<-r3 f,m9];exact n4 hVf_le
   refine ⟨zF,⟨fun heq=>?_,n2 hk hkn f⟩⟩
   by_cases hleft:n=q*k
   ·subst hleft
    exact (G2 hk hq1 f).2.mp heq
   ·have hlt_lo:q*k<n:=k7 hlo_n (Ne.symm hleft)
    have hVf_eq:d6 f=c3 n k:=by
     unfold d6;rw[heq,m9,m1 s0.le]
    have hf_wmax:∀ (m:a4),q*k<= m->m<=(q+1)*k->∀ g:E k →ₗᵢ[a3] E m,
      d6 g/c3 m k<=d6 f/c3 n k:=fun m hmlo hmhi g=>by
     rw[hVf_eq,div_self s0.ne'];exact hwin_le m hmlo hmhi g
    by_cases hq5:5<=q
    ·exact (Z4 hk hq5 hlt_lo hhi_n f hf_wmax).2 hVf_eq
    ·have hq234:q=2∨q=3∨q=4:=by omega
     exact (Z3 hk2 hq234 hlt_lo hhi_n f hf_wmax hIH_k2).2 hVf_eq
lemma aZ {t:a3} (ht:t≠0) :
  |d4 (b3*t)| ≤ (b3 * |t|)⁻¹:=by
 have hne:b3*t≠0:=E8 n3 ht
 rw[q8 hne,qP,y9,g8 q9,div_eq_mul_inv]
 exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
lemma o4 {p:a3} (hp:1<p) :
  d8 (fun t:a3=>|d4 (b3*t)|^p):=by
 have hcont:d7 (fun t:a3=>|d4 (b3*t)|^p) :=
  ((Y0.comp (continuous_const.mul i8)).abs).rpow_const fun _=>Or.inr (by linarith)
 rw[<-integrableOn_univ]
 have huniv:(A9:Set a3)=r0 (-1:a3) 1∪(fL (-1:a3)∪P5 (1:a3)):=by
  ext x;simp only[z3,nG,qB,lN,bE,true_iff]
  by_cases h1:x < -1
  ·exact Or.inr (Or.inl h1)
  ·by_cases h2:1<x
   ·exact Or.inr (Or.inr h2)
   ·exact Or.inl ⟨by linarith,by linarith⟩
 rw[huniv,integrableOn_union,integrableOn_union]
 have hIoi:gK (fun t:a3=>|d4 (b3*t)|^p) (P5 (1:a3)):=by
  refine ((tO (by linarith:-p < -1) fE).const_mul (b3^(-p))).mono'
   hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1:(1:a3)<t:=ht
  have ht0:0<t:=v2 fE ht1
  rw[Real.norm_of_nonneg (C0 (f4 _) _)]
  have h1:=aZ ht0.ne'
  rw[g8 ht0] at h1
  calc
   |d4 (b3*t)|^p
    ≤ ((b3*t)⁻¹)^p:=D9 (f4 _) h1 (by linarith)
   _=b3^(-p)*t^(-p):=by
     rw[mul_inv,sW (hG.mpr q9.le) (hG.mpr ht0.le),
      aN q9.le,aN ht0.le,E3 q9.le,E3 ht0.le]
 have hIio:gK (fun t:a3=>|d4 (b3*t)|^p) (fL (-1:a3)):=by
  have hmp:=(oO (volume:Measure a3))
  have hpre:Neg.neg ⁻¹' fL (-1:a3)=P5 (1:a3):=by ext x;simp[lt_neg]
  have h1:=(hmp.integrableOn_comp_preimage (Homeomorph.neg a3).measurableEmbedding (s:=fL (-1:a3))
   (f:=fun t:a3=>|d4 (b3*t)|^p)).mp
  rw[hpre] at h1
  exact h1 (hIoi.congr_fun (fun t _=>by simp[mA,mul_neg,aM]) measurableSet_Ioi)
 exact ⟨hcont.continuousOn.integrableOn_Icc,hIio,hIoi⟩
lemma K6 {p:a3} (hp:1<p) :
  ∫ t:a3,|d4 (b3*t)|^p =
   (∫ t in r0 (-1:a3) 1,|d4 (b3*t)|^p) +
   2*∫ t in P5 (1:a3),|d4 (b3*t)|^p:=by
 have hint:=o4 hp
 rw[<-integral_add_compl H7 hint]
 congr 1
 have hcompl:(r0 (-1:a3) 1)ᶜ=fL (-1:a3)∪P5 (1:a3):=by
  ext x;simp only[Set.mem_compl_iff,qB,nG,lN,bE,not_and_or,not_le]
 have xM:J2 (fL (-1:a3)) (P5 (1:a3)) :=
  cI.mpr fun x h1 h2=>by linarith [lN.mp h1,bE.mp h2]
 rw[hcompl,iZ xM measurableSet_Ioi hint.integrableOn hint.integrableOn]
 have hneg:∫ t in fL (-1:a3),|d4 (b3*t)|^p =
   ∫ t in P5 (1:a3),|d4 (b3*t)|^p:=by
  have hmp:=(oO (volume:Measure a3))
  have hpre:Neg.neg ⁻¹' fL (-1:a3)=P5 (1:a3):=by ext x;simp[lt_neg]
  rw[<-hmp.setIntegral_preimage_emb (Homeomorph.neg a3).measurableEmbedding,hpre]
  exact B2 measurableSet_Ioi fun t _=>by simp[mul_neg,aM]
 rw[hneg];ring
lemma dD {p:a3} (hp:1<p) :
  ∫ t in P5 (1:a3),|d4 (b3*t)|^p<=1/((p-1)*b3^p):=by
 have hIoi:=(o4 hp).integrableOn (s:=P5 (1:a3))
 have hdom:gK (fun t:a3=>b3^(-p)*t^(-p)) (P5 (1:a3)) :=
  (tO (by linarith:-p < -1) fE).const_mul _
 have hle:∫ t in P5 (1:a3),|d4 (b3*t)|^p ≤
   ∫ t in P5 (1:a3),b3^(-p)*t^(-p):=by
  refine bC hIoi hdom measurableSet_Ioi fun t ht=>?_
  have ht0:0<t:=v2 fE ht
  have h1:=aZ ht0.ne'
  rw[g8 ht0] at h1
  calc
   |d4 (b3*t)|^p
    ≤ ((b3*t)⁻¹)^p:=D9 (f4 _) h1 (by linarith)
   _=b3^(-p)*t^(-p):=by
     rw[mul_inv,sW (hG.mpr q9.le) (hG.mpr ht0.le),
      aN q9.le,aN ht0.le,E3 q9.le,E3 ht0.le]
 rw[f7,integral_Ioi_rpow_of_lt (by linarith:-p < -1) fE,Real.one_rpow] at hle
 have heq:b3^(-p)*(-1/(-p+1))=1/((p-1)*b3^p):=by
  rw[E3 q9.le]
  field_simp[(k8 q9 p).ne',(by linarith:p-1≠0),(by linarith:-p+1≠0)]
  ring
 linarith
lemma eO:∫ t:a3,(d4 (b3*t))^2=1:=by
 let tent:a3->ℂ:=fun x=>((max (0:a3) (1 - |x|):a3):ℂ)
 have htent_cont:d7 tent :=
  qL.comp (continuous_const.max (continuous_const.sub C6))
 have htent_supp:HasCompactSupport tent :=
  HasCompactSupport.of_support_subset_isCompact (pH (a:=(-1:a3)) (b:=1)) fun x hx=>by
   simp only[Function.mem_support,tent,ne_eq,Complex.ofReal_eq_zero] at hx
   have wZ:0<1 - |x|:=by by_contra h;push_neg at h;exact hx (fI h)
   exact M6.mp (by linarith)
 have htent_int:d8 tent:=htent_cont.integrable_of_hasCompactSupport htent_supp
 have hfour:∀ t:a3,𝓕 tent t=(((d4 (b3*t))^2:a3):ℂ):=by
  intro t
  rw[Real.fourier_eq']
  have hzero:∀ x ∉ r0 (-1:a3) 1,
    p3 (↑(-2*b3*⟪x,t⟫)*s3) • tent x=0:=fun x hx=>by
   have hge:1 ≤ |x|:=by
    simp only[qB,not_and_or,not_le] at hx
    rcases hx with h | h
    ·rw[cF (by linarith)];linarith
    ·rw[g8 (by linarith)];linarith
   simp[tent,fI (by linarith:1 - |x| ≤ 0)]
  rw[<-setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
   t5,
   <-g3 (by norm_num:(-1:a3)<=1)]
  have xC:∀ x∈iO (-1:a3) 1,
    p3 (↑(-2*b3*⟪x,t⟫)*s3) • tent x =
    p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ):=fun x hx=>by
   rw[sR (by norm_num:(-1:a3)<=1)] at hx
   have habs:|x| ≤ 1:=M6.mpr hx
   simp only[tent,dJ (by linarith:0<=1 - |x|),l3,o1,F9]
   congr 2;ring_nf
  rw[Z0 xC]
  have hint1:w7 (fun x:a3=>p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ)) volume (-1) 0 :=
   (n0 (by fun_prop) _ _)
  have hint2:w7 (fun x:a3=>p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ)) volume 0 1 :=
   (n0 (by fun_prop) _ _)
  rw[<-q0 hint1 hint2]
  have hleft:∫ x in (-1:a3)..0,p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ) =
    ∫ x in (0:a3)..1,p3 (↑(2*b3*x*t)*s3)*((1-x:a3):ℂ):=by
   have h1:=gQ (f:=fun x:a3=>p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ)) (a:=(0:a3)) (b:=1)
   simp only[kE,abs_neg] at h1
   have h2:∫ x in (-1:a3)..0,p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ) =
     ∫ x in (0:a3)..1,p3 (↑(-2*b3*(-x)*t)*s3)*((1 - |x|:a3):ℂ):=by
    simpa using h1.symm
   rw[h2]
   refine Z0 fun x hx=>?_
   rw[sR B1] at hx
   rw[j7 hx.1];congr 2;ring_nf
  have hright:∫ x in (0:a3)..1,p3 (↑(-2*b3*x*t)*s3)*((1 - |x|:a3):ℂ) =
    ∫ x in (0:a3)..1,p3 (↑(-2*b3*x*t)*s3)*((1-x:a3):ℂ) :=
   Z0 fun x hx=>by
    rw[sR B1] at hx;rw[j7 hx.1]
  rw[hleft,hright,<-jP (n0 (by fun_prop) _ _)
   (n0 (by fun_prop) _ _)]
  have hcos:∀ x:a3,p3 (↑(2*b3*x*t)*s3)*((1-x:a3):ℂ) +
    p3 (↑(-2*b3*x*t)*s3)*((1-x:a3):ℂ) =
    ((2*(1-x)*r2 (2*b3*x*t):a3):ℂ):=fun x=>by
   have h1:p3 (↑(2*b3*x*t)*s3)+p3 (↑(-2*b3*x*t)*s3) =
     ((2*r2 (2*b3*x*t):a3):ℂ):=by
    rw[uS,uS,show (↑(-2*b3*x*t):ℂ)=-↑(2*b3*x*t) by push_cast;ring,
     Complex.cos_neg,Complex.sin_neg,uF 2,Complex.ofReal_cos]
    norm_num;ring
   calc
    p3 (↑(2*b3*x*t)*s3)*((1-x:a3):ℂ) +
      p3 (↑(-2*b3*x*t)*s3)*((1-x:a3):ℂ)
     = (p3 (↑(2*b3*x*t)*s3)+p3 (↑(-2*b3*x*t)*s3))*((1-x:a3):ℂ):=by ring
    _=((2*r2 (2*b3*x*t):a3):ℂ)*((1-x:a3):ℂ):=by rw[h1]
    _=((2*(1-x)*r2 (2*b3*x*t):a3):ℂ):=by rw[<-uF];congr 1;ring
  simp_rw[hcos,intervalIntegral.integral_ofReal]
  congr 1
  by_cases ht0:t=0
  ·subst ht0
   simp only[p7,Real.cos_zero,m2,sL,O0]
   have hd:∀ x∈iO (0:a3) 1,c9 (fun x:a3=>2*x-x^2) (2*(1-x)) x:=fun x _ =>
    b1 (b2 (((f6 x).const_mul 2).sub (i5 2 x)) (by ring)) (by ext s;rfl)
   rw[l4 hd (n0 (by fun_prop) _ _)];norm_num
  ·set c:a3:=2*b3*t
   have hc0:c≠0:=E8 (E8 C4 n3) ht0
   have hd:∀ x∈iO (0:a3) 1,
     c9 (fun x:a3=>2*(1-x)*r1 (c*x)/c-2*r2 (c*x)/c^2)
      (2*(1-x)*r2 (2*b3*x*t)) x:=fun x _=>by
    have hcx:c9 (fun s:a3=>c*s) c x :=
     b1 (b2 ((f6 x).const_mul c) (by ring)) (by ext s;rfl)
    have h1:c9 (fun s:a3=>2*(1-s)) (-2) x :=
     b1 (b2 (((j9 x 1).sub (f6 x)).const_mul 2) (by ring)) (by ext s;rfl)
    have h2:c9 (fun s:a3=>r1 (c*s)) (r2 (c*x)*c) x:=hcx.sin
    have h3:c9 (fun s:a3=>r2 (c*s)) (-r1 (c*x)*c) x:=hcx.cos
    have yT:=((h1.mul h2).div_const c).sub ((h3.const_mul 2).div_const (c^2))
    refine b1 (b2 yT ?_) (by ext s;rfl)
    have heq:c*x=2*b3*x*t:=by dsimp only[c];ring
    rw[heq];field_simp[hc0];ring
   rw[l4 hd (n0 (by fun_prop) _ _)]
   rw[q8 (E8 n3 ht0)]
   have hcos2:1-r2 c=2*r1 (b3*t)^2:=by
    have hc2:c=2*(b3*t):=by dsimp only[c];ring
    rw[hc2,pI,tP];ring
   simp only[J0,p7,N0,fF,sub_zero,m2,Real.sin_zero,Real.cos_zero]
   have zK:0-2*r2 c/c^2-(0-2/c^2)=2*(1-r2 c)/c^2:=by ring
   rw[zK,hcos2];dsimp only[c];field_simp[n3,ht0]
 have hint_sq:d8 (fun t:a3=>d4 (b3*t)^2) :=
  (o4 (by norm_num:(1:a3)<2)).congr (cR _ fun t=>by simp[dO,v1])
 have zZ:d8 (𝓕 tent) :=
  hint_sq.ofReal.congr (cR _ fun t=>(hfour t).symm)
 have zS:=nO (htent_cont.fourierInv_fourier_eq htent_int zZ) 0
 rw[vC] at zS
 simp only[inner_zero_right,p7,tS,N0,vG,W9,
  hfour,tent,abs_zero,sub_zero,dJ B1,Complex.ofReal_one] at zS
 have hcomm:=fV.integral_comp_comm hint_sq
 change ∫ v:a3,((d4 (b3*v)^2:a3):ℂ)=((∫ v:a3,d4 (b3*v)^2:a3):ℂ) at hcomm
 rw[hcomm] at zS
 exact qR (by simpa using zS)
lemma X0 {x:a3} (hx0:0<=x) (hxpi:x<=b3) :
  d4 x<=a7 (-(x^2)/6):=by
 rcases eq_or_lt_of_le hx0 with rfl | vQ
 ·simp
 rcases eq_or_lt_of_le hxpi with rfl | hx_lt
 ·rw[q8 n3,Real.sin_pi,fF];positivity
 have hM:∀ t∈r0 (0:a3) b3,0<= r1 t-t*r2 t:=by
  have xH:MonotoneOn (fun t:a3=>r1 t-t*r2 t) (r0 0 b3):=by
   have hd:∀ t:a3,c9 (fun s:a3=>r1 s-s*r2 s) (t*r1 t) t:=fun t =>
    b1 (b2 ((D3 t).sub ((f6 t).mul (R4 t))) (by simp only[id_eq];ring)) (by ext s;rfl)
   refine y4 (cE 0 b3)
    (fun t _=>(hd t).continuousAt.continuousWithinAt)
    (fun t _=>(hd t).differentiableAt.differentiableWithinAt) fun t ht=>?_
   rw[(hd t).deriv];exact c7 (A6 ht).1 (X8 ⟨(A6 ht).1,(A6 ht).2⟩)
  intro t ht;simpa using xH ⟨lF 0,q9.le⟩ ht ht.1
 have hN:∀ t∈r0 (0:a3) b3,3*t*r2 t-3*r1 t+t^2*r1 t<=0:=by
  have hanti:AntitoneOn (fun t:a3=>3*t*r2 t-3*r1 t+t^2*r1 t) (r0 0 b3):=by
   have hd:∀ t:a3,c9 (fun s:a3=>3*s*r2 s-3*r1 s+s^2*r1 s)
     (-t*(r1 t-t*r2 t)) t:=fun t=>by
    have h1:=((f6 t).const_mul 3).mul (R4 t)
    have h2:=(D3 t).const_mul 3
    have h3:=(i5 2 t).mul (D3 t)
    exact b1 (b2 ((h1.sub h2).add h3) (by simp only[id_eq];ring)) (by ext s;rfl)
   refine hV (cE 0 b3)
    (fun t _=>(hd t).continuousAt.continuousWithinAt)
    (fun t _=>(hd t).differentiableAt.differentiableWithinAt) fun t ht=>?_
   rw[(hd t).deriv];have hm:=A6 ht
   have:=hM t hm;nlinarith [hm.1]
  intro t ht;simpa using hanti ⟨lF 0,q9.le⟩ ht ht.1
 let h:a3->a3:=fun t=>b7 (d4 t)+t^2/6
 have hh_deriv:∀ t∈M7 (0:a3) b3,
   c9 h ((3*t*r2 t-3*r1 t+t^2*r1 t)/(3*t*r1 t)) t:=by
  intro t ht
  have hst:0< r1 t:=eM ht.1 ht.2
  have xK:c9 (fun s:a3=>r1 s/s) ((r2 t*t-r1 t)/t^2) t :=
   b1 (b2 ((D3 t).div (f6 t) ht.1.ne') (by simp only[id_eq];ring)) (by ext s;rfl)
  have hsinc_d:c9 d4 ((r2 t*t-r1 t)/t^2) t :=
   xK.congr_of_eventuallyEq (by filter_upwards [eventually_ne_nhds ht.1.ne'] with s hs;exact q8 hs)
  have hlog_d:=hsinc_d.log (by rw[q8 ht.1.ne'];exact (div_pos hst ht.1).ne')
  have hsq_d:c9 (fun s:a3=>s^2/6) (t/3) t :=
   b1 (b2 ((i5 2 t).div_const 6) (by ring)) (by ext s;rfl)
  refine b1 (b2 (hlog_d.add hsq_d) ?_) (by ext s;rfl)
  rw[q8 ht.1.ne'];field_simp[ht.1.ne',hst.ne']
 have hanti:AntitoneOn h (M7 0 b3):=by
  refine hV (convex_Ioo 0 b3)
   (fun t ht=>(hh_deriv t ht).continuousAt.continuousWithinAt)
   (fun t ht=>(hh_deriv t (A6 ht)).differentiableAt.differentiableWithinAt) fun t ht=>?_
  have hm:=A6 ht
  rw[(hh_deriv t hm).deriv]
  have ht_pos:0<t:=hm.1
  have hsp:=eM hm.1 hm.2
  exact sN (hN t ⟨hm.1.le,hm.2.le⟩) (by positivity)
 have hcont0:ContinuousAt h 0:=by
  dsimp only[h]
  exact ((Y0.continuousAt.log (by simp:d4 0≠0)).add ((tW 2).div_const 6).continuousAt)
 have htend:Tendsto h (𝓝[>] 0) (𝓝 0):=by
  have h0:h 0=0:=by simp[h]
  conv_rhs=>rw[<-h0]
  exact hcont0.tendsto.mono_left V9
 have hhx_le:h x<=0:=by
  refine ge_of_tendsto htend ?_
  filter_upwards [tX vQ] with t ht
  exact hanti ⟨ht.1,v2 ht.2 hx_lt⟩ ⟨vQ,hx_lt⟩ ht.2.le
 have hsinc_pos:0<d4 x:=by rw[q8 vQ.ne'];exact div_pos (eM vQ hx_lt) vQ
 have hlog_le:b7 (d4 x)<=-(x^2)/6:=by dsimp only[h] at hhx_le;linarith
 calc
  d4 x=a7 (b7 (d4 x)):=(jE hsinc_pos).symm
  _<=a7 (-(x^2)/6):=O9.mpr hlog_le
lemma qS {x:a3} (hx:0<=x) :
  r1 x<=x-x^3/6+x^5/120-x^7/5040+x^9/362880:=by
 have step:∀ (f f':a3->a3),(∀ t,c9 f (f' t) t)->f 0=0 →
   (∀ t ≥ 0,0<=f' t)->∀ t ≥ 0,0<=f t:=fun f f' hd h0 hnn t ht=>by
  have xH:=y4 (tV 0) (fun s _=>(hd s).continuousAt.continuousWithinAt)
   (fun s _=>(hd s).differentiableAt.differentiableWithinAt) fun s hs=>by
    rw[(hd s).deriv];exact hnn s (A6 hs)
  simpa[h0] using xH (iP) ht ht
 have h0:∀ t ≥ 0,0<=1-r2 t:=fun t _=>L9.mpr (Real.cos_le_one t)
 have h1:∀ t ≥ 0,0<=t-r1 t:=step _ _ (fun t =>
  b1 (b2 ((f6 t).sub (D3 t)) (by ring)) (by ext s;rfl)) (by simp) h0
 have h2:∀ t ≥ 0,0<= r2 t-(1-t^2/2):=step _ _ (fun t =>
  b1 (b2 ((R4 t).sub ((j9 t 1).sub ((i5 2 t).div_const 2))) (by ring)) (by ext s;rfl)) (by simp) h1
 have h3:∀ t ≥ 0,0<= r1 t-(t-t^3/6):=step _ _ (fun t =>
  b1 (b2 ((D3 t).sub ((f6 t).sub ((i5 3 t).div_const 6))) (by ring)) (by ext s;rfl)) (by simp) h2
 have h4:∀ t ≥ 0,0<=(1-t^2/2+t^4/24)-r2 t:=step _ _ (fun t =>
  b1 (b2 ((((j9 t 1).sub ((i5 2 t).div_const 2)).add ((i5 4 t).div_const 24)).sub (R4 t)) (by ring)) (by ext s;rfl)) (by simp) h3
 have h5:∀ t ≥ 0,0<=(t-t^3/6+t^5/120)-r1 t:=step _ _ (fun t =>
  b1 (b2 ((((f6 t).sub ((i5 3 t).div_const 6)).add ((i5 5 t).div_const 120)).sub (D3 t)) (by ring)) (by ext s;rfl)) (by simp) h4
 have h6:∀ t ≥ 0,0<= r2 t-(1-t^2/2+t^4/24-t^6/720):=step _ _ (fun t =>
  b1 (b2 ((R4 t).sub ((((j9 t 1).sub ((i5 2 t).div_const 2)).add ((i5 4 t).div_const 24)).sub ((i5 6 t).div_const 720))) (by ring)) (by ext s;rfl)) (by simp) h5
 have h7:∀ t ≥ 0,0<= r1 t-(t-t^3/6+t^5/120-t^7/5040):=step _ _ (fun t =>
  b1 (b2 ((D3 t).sub ((((f6 t).sub ((i5 3 t).div_const 6)).add ((i5 5 t).div_const 120)).sub ((i5 7 t).div_const 5040))) (by ring)) (by ext s;rfl)) (by simp) h6
 have h8:∀ t ≥ 0,0<=(1-t^2/2+t^4/24-t^6/720+t^8/40320)-r2 t:=step _ _ (fun t =>
  b1 (b2 ((((((j9 t 1).sub ((i5 2 t).div_const 2)).add ((i5 4 t).div_const 24)).sub ((i5 6 t).div_const 720)).add ((i5 8 t).div_const 40320)).sub (R4 t)) (by ring)) (by ext s;rfl)) (by simp) h7
 have h9:∀ t ≥ 0,0<=(t-t^3/6+t^5/120-t^7/5040+t^9/362880)-r1 t:=step _ _ (fun t =>
  b1 (b2 ((((((f6 t).sub ((i5 3 t).div_const 6)).add ((i5 5 t).div_const 120)).sub ((i5 7 t).div_const 5040)).add ((i5 9 t).div_const 362880)).sub (D3 t)) (by ring)) (by ext s;rfl)) (by simp) h8
 linarith [h9 x hx]
lemma mS:∫ t in r0 (-1:a3) 1,(d4 (b3*t))^2<=181/200:=by
 let Q9:a3->a3:=fun x=>1-x^2/6+x^4/120-x^6/5040+x^8/362880
 have heven:∫ t in r0 (-1:a3) 1,(d4 (b3*t))^2 =
   2*∫ t in (0:a3)..1,(d4 (b3*t))^2:=by
  rw[t5,<-g3 (by norm_num:(-1:a3)<=1)]
  have hc:d7 (fun t:a3=>(d4 (b3*t))^2) :=
   (Y0.comp (continuous_const.mul i8)).pow 2
  have h1:=q0
   (hc.intervalIntegrable (μ:=volume) (-1) 0) (hc.intervalIntegrable (μ:=volume) 0 1)
  rw[<-h1]
  have hneg:∫ t in (-1:a3)..0,(d4 (b3*t))^2=∫ t in (0:a3)..1,(d4 (b3*t))^2:=by
   have hc:=gQ (f:=fun t:a3=>(d4 (b3*t))^2) (a:=(0:a3)) (b:=1)
   simp only[kE,mul_neg,aM] at hc
   exact hc.symm
  rw[hneg];ring
 rw[heven]
 have hle:∫ t in (0:a3)..1,(d4 (b3*t))^2<=∫ t in (0:a3)..1,(Q9 (b3*t))^2:=by
  refine W2 B1
   (n0 (by fun_prop) _ _) (n0 (by fun_prop) _ _) fun t ht=>?_
  have hnn:0<=d4 (b3*t):=by
   rcases eq_or_lt_of_le ht.1 with rfl | wZ
   ·simp
   ·rw[q8 (E8 n3 wZ.ne')]
    exact E5 (X8 ⟨by positivity,by nlinarith [q9,ht.2]⟩) (by positivity)
  have hup:d4 (b3*t)<=Q9 (b3*t):=by
   rcases eq_or_lt_of_le ht.1 with rfl | wZ
   ·simp[Q9]
   ·rw[q8 (E8 n3 wZ.ne'),div_le_iff₀ (g1 q9 wZ)]
    have h9:=qS (g1 q9 wZ).le
    dsimp only[Q9];linarith [show (1-(b3*t)^2/6+(b3*t)^4/120-(b3*t)^6/5040+(b3*t)^8/362880)*(b3*t) =
     b3*t-(b3*t)^3/6+(b3*t)^5/120-(b3*t)^7/5040+(b3*t)^9/362880 by ring]
  exact eS (by linarith) hup
 set y:a3:=b3^2
 have heval:2*∫ t in (0:a3)..1,(Q9 (b3*t))^2 =
   2-2/9*y+4/225*y^2-2/2205*y^3+4/127575*y^4 -
   23/29937600*y^5+1/76204800*y^6-1/6858432000*y^7+1/1119296102400*y^8:=by
  let F:a3->a3:=fun t =>
   2*t-2/9*y*t^3+4/225*y^2*t^5-2/2205*y^3*t^7 +
   4/127575*y^4*t^9-23/29937600*y^5*t^11+1/76204800*y^6*t^13 -
   1/6858432000*y^7*t^15+1/1119296102400*y^8*t^17
  have hd:∀ t∈iO (0:a3) 1,c9 F (2*(Q9 (b3*t))^2) t:=fun t _=>by
   have h1:=((f6 t).const_mul 2)
   have h3:=((i5 3 t).const_mul (2/9*y))
   have h5:=((i5 5 t).const_mul (4/225*y^2))
   have h7:=((i5 7 t).const_mul (2/2205*y^3))
   have h9:=((i5 9 t).const_mul (4/127575*y^4))
   have h11:=((i5 11 t).const_mul (23/29937600*y^5))
   have h13:=((i5 13 t).const_mul (1/76204800*y^6))
   have h15:=((i5 15 t).const_mul (1/6858432000*y^7))
   have h17:=((i5 17 t).const_mul (1/1119296102400*y^8))
   refine b1 (b2 ((((((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13).sub h15).add h17) ?_) (by ext s;rfl)
   dsimp only[Q9,y];ring
  rw[<-U5,
   l4 hd (n0 (by fun_prop) _ _)]
  dsimp only[F];ring
 have hpi_lo:(3.1415:a3)<b3:=mQ
 have hpi_hi:b3<(3.1416:a3):=Real.pi_lt_d4
 have hy_lo:(3.1415:a3)^2<=y:=by dsimp only[y];nlinarith
 have hy_hi:y<=(3.1416:a3)^2:=by dsimp only[y];nlinarith
 have hp_lo:∀ k:a4,((3.1415:a3)^2)^k<=y^k:=fun k=>pow_le_pow_left₀ (by norm_num) hy_lo k
 have hp_hi:∀ k:a4,y^k<=((3.1416:a3)^2)^k:=fun k=>pow_le_pow_left₀ (by positivity) hy_hi k
 have h1:=hp_lo 1;have h2:=hp_hi 2;have h3:=hp_lo 3;have h4:=hp_hi 4
 have h5:=hp_lo 5;have h6:=hp_hi 6;have h7:=hp_lo 7;have h8:=hp_hi 8
 norm_num at h1 h2 h3 h4 h5 h6 h7 h8
 linarith
lemma qA:(57/50:a3)<=b7 b3:=by
 rw[Real.le_log_iff_exp_le q9]
 have hb:=Real.exp_bound' (x:=(19/50:a3)) (by norm_num) (by norm_num) (n:=5) (by norm_num)
 have h19:a7 (19/50:a3)<=1463/1000:=by
  simp[Finset.sum_range_succ,Nat.factorial] at hb;linarith
 have h57:a7 (57/50:a3)=(a7 (19/50:a3))^3:=by
  rw[<-I3];congr 1;norm_num
 have hpow:(a7 (19/50:a3))^3<=(1463/1000:a3)^3 :=
  pow_le_pow_left₀ (f9 _).le h19 3
 have hpi:=mQ
 rw[h57];norm_num at hpow;linarith
set_option maxHeartbeats 800000 in
theorem H5 {p:a3} (hp:2<=p) :
  d8 (fun t:a3=>|d4 (b3*t)|^p) ∧
  (∫ t:a3,|d4 (b3*t)|^p)<=a5 (2/p) ∧
  ((∫ t:a3,|d4 (b3*t)|^p)=a5 (2/p)↔p=2):=by
 have hint:d8 (fun t:a3=>|d4 (b3*t)|^p):=o4 (by linarith)
 refine ⟨hint,?_⟩
 have h_eq2:∫ t:a3,|d4 (b3*t)|^(2:a3)=1:=by
  have xC:(fun t:a3=>|d4 (b3*t)|^(2:a3))=fun t:a3=>(d4 (b3*t))^2:=by
   ext t;rw[dO,v1]
  rw[xC,eO]
 have hReg1:∀ ε:a3,0<ε->ε<=1 →
   (∫ t:a3,|d4 (b3*t)|^(2+ε)) ≤
    1 - ε / 6+39/1000*ε^2 -
     19/200*((57/50*ε+(57/50*ε)^2/2)/(1+57/50*ε+(57/50*ε)^2/2)):=by
  intro ε hε0 hε1
  have hp1:(1:a3)<2+ε:=by linarith
  rw[K6 hp1]
  set A:a3:=∫ t in r0 (-1:a3) 1,(d4 (b3*t))^2
  have htail_eq:2*∫ t in P5 (1:a3),(d4 (b3*t))^2=1-A:=by
   have hs:=K6 (p:=2) (by norm_num)
   have hc:(fun t:a3=>|d4 (b3*t)|^(2:a3))=fun t:a3=>(d4 (b3*t))^2:=by
    ext t;rw[dO,v1]
   rw[hc,eO] at hs;linarith
  set a:a3:=ε*b3^2/6
  have yH:0<a:=by dsimp only[a];positivity
  have hcent:∫ t in r0 (-1:a3) 1,|d4 (b3*t)|^(2+ε) ≤
    A - ε / 6+39/1000*ε^2:=by
   have hpw:∀ t∈r0 (-1:a3) 1,
     |d4 (b3*t)|^(2+ε) ≤
      (d4 (b3*t))^2-a*(t^2*(d4 (b3*t))^2) +
      (a^2/2)*(t^4*(d4 (b3*t))^2):=fun t ht=>by
    have ht_abs:|t| ≤ 1:=M6.mpr ht
    have hpi_t:b3 * |t| ≤ b3:=mul_le_of_le_one_right q9.le ht_abs
    have yM:0<=d4 (b3 * |t|):=by
     rcases eq_or_lt_of_le (f4 t) with h0 | wZ
     ·rw[<-h0,p7,sL];exact B1
     ·rw[q8 (E8 n3 wZ.ne')]
      exact E5 (X8 ⟨by positivity,hpi_t⟩) (by positivity)
    have habs_eq:|d4 (b3*t)|=d4 (b3 * |t|):=by
     rcases le_or_gt 0 t with h | h
     ·rw[j7 h,j7 (by rwa[j7 h] at yM)]
     ·rw[cF h,mul_neg,aM,j7 (by rwa[cF h,mul_neg,aM] at yM)]
    have hexp_le:|d4 (b3*t)|^ε<=a7 (-(a*t^2)):=by
     have h1:|d4 (b3*t)| ≤ a7 (-(b3 * |t|)^2/6):=by
      rw[habs_eq];exact X0 (by positivity) hpi_t
     calc
      |d4 (b3*t)|^ε
       ≤ (a7 (-(b3 * |t|)^2/6))^ε:=D9 (f4 _) h1 hε0.le
      _=a7 (-(a*t^2)):=by
        rw[<-Real.exp_mul];congr 1;dsimp only[a];rw[t7,v1];ring
    have hexp_q:a7 (-(a*t^2))<=1-a*t^2+(a*t^2)^2/2:=by
     have hq:∀ u:a3,0<=u->a7 (-u)<=1-u+u^2/2:=fun u hu=>by
      have h1:∀ s ≥ 0,0<=1-a7 (-s):=fun s hs=>by linarith [m3.mpr (neg_nonpos.mpr hs)]
      have h2:∀ s ≥ 0,0<=a7 (-s)-(1-s):=fun s _=>by linarith [R5 (-s)]
      have hd:∀ s:a3,c9 (fun r:a3=>1-r+r^2/2-a7 (-r)) (a7 (-s)-(1-s)) s:=fun s =>
       b1 (b2 ((((j9 s 1).sub (f6 s)).add ((i5 2 s).div_const 2)).sub ((f6 s).neg.exp)) (by simp only[Pi.neg_apply,id_eq];ring)) (by ext r;rfl)
      have xH:=y4 (tV 0) (fun s _=>(hd s).continuousAt.continuousWithinAt)
       (fun s _=>(hd s).differentiableAt.differentiableWithinAt) fun s hs=>by rw[(hd s).deriv];exact h2 s (A6 hs)
      have:=xH iP hu hu;simp at this;linarith
     exact hq (a*t^2) (by positivity)
    have wG:|d4 (b3*t)|^(2+ε)=(d4 (b3*t))^2 * |d4 (b3*t)|^ε:=by
     rcases eq_or_lt_of_le (f4 (d4 (b3*t))) with h0 | wZ
     ·rw[<-h0,X7 (by linarith),X7 hε0.ne',p7]
     ·rw[sV wZ,dO,v1]
    rw[wG]
    have:=b5 (f8 hexp_le hexp_q) (d2 (d4 (b3*t)))
    linarith [show (d4 (b3*t))^2*(1-a*t^2+(a*t^2)^2/2) =
     (d4 (b3*t))^2-a*(t^2*(d4 (b3*t))^2) +
     (a^2/2)*(t^4*(d4 (b3*t))^2) by ring]
   have hI1:∫ t in r0 (-1:a3) 1,t^2*(d4 (b3*t))^2=1/b3^2:=by
    rw[t5,<-g3 (by norm_num:(-1:a3)<=1)]
    have xC:∀ t∈iO (-1:a3) 1,t≠0 →
      t^2*(d4 (b3*t))^2=(1-r2 (2*b3*t))/(2*b3^2):=fun t _ ht0=>by
     rw[q8 (E8 n3 ht0),T0,t7]
     have hcos2:1-r2 (2*b3*t)=2*r1 (b3*t)^2:=by
      rw[show 2*b3*t=2*(b3*t) by ring,pI,tP];ring
     rw[hcos2];field_simp[n3,ht0]
    have hae:∀ᵐ t ∂volume,t∈Set.uIoc (-1:a3) 1 →
      t^2*(d4 (b3*t))^2=(1-r2 (2*b3*t))/(2*b3^2):=by
     filter_upwards [sO.mpr (measure_singleton (0:a3))] with t ht xY
     exact xC t (Set.uIoc_subset_uIcc xY) ht
    rw[gP hae]
    have hd:∀ t∈iO (-1:a3) 1,
      c9 (fun s:a3=>(s-r1 (2*b3*s)/(2*b3))/(2*b3^2))
       ((1-r2 (2*b3*t))/(2*b3^2)) t:=fun t _=>by
     have hs:c9 (fun s:a3=>r1 (2*b3*s)) (r2 (2*b3*t)*(2*b3)) t :=
      (b1 (b2 ((f6 t).const_mul (2*b3)) (by ring)) (by ext s;rfl)).sin
     exact b1 (b2 (((f6 t).sub (hs.div_const (2*b3))).div_const (2*b3^2))
      (by field_simp[n3])) (by ext s;rfl)
    rw[l4 hd (n0 (by fun_prop) _ _)]
    have hs1:r1 (2*b3*1)=0:=by rw[m2];exact jQ
    have hs2:r1 (2*b3*(-1))=0:=by rw[mul_neg_one,Real.sin_neg,jQ,kE]
    rw[hs1,hs2];field_simp[n3];ring
   have hI2:∫ t in r0 (-1:a3) 1,t^4*(d4 (b3*t))^2 =
     (1/3-1/(2*b3^2))/b3^2:=by
    rw[t5,<-g3 (by norm_num:(-1:a3)<=1)]
    have hae:∀ᵐ t ∂volume,t∈Set.uIoc (-1:a3) 1 →
      t^4*(d4 (b3*t))^2=(t^2-t^2*r2 (2*b3*t))/(2*b3^2):=by
     filter_upwards [sO.mpr (measure_singleton (0:a3))] with t ht _
     rw[q8 (E8 n3 ht),T0,t7]
     have hcos2:1-r2 (2*b3*t)=2*r1 (b3*t)^2:=by
      rw[show 2*b3*t=2*(b3*t) by ring,pI,tP];ring
     have hnum:t^2-t^2*r2 (2*b3*t)=t^2*(1-r2 (2*b3*t)):=by ring
     rw[hnum,hcos2];field_simp[n3,ht]
    rw[gP hae]
    set c:=2*b3
    have hc:c≠0:=E8 C4 n3
    have hd:∀ t∈iO (-1:a3) 1,
      c9 (fun s:a3=>(s^3/3-(s^2*r1 (c*s)/c+2*s*r2 (c*s)/c^2-2*r1 (c*s)/c^3))/(2*b3^2))
       ((t^2-t^2*r2 (2*b3*t))/(2*b3^2)) t:=fun t _=>by
     have hcs:c9 (fun s:a3=>c*s) c t :=
      b1 (b2 ((f6 t).const_mul c) (by ring)) (by ext s;rfl)
     have h1:=((i5 2 t).mul hcs.sin).div_const c
     have h2:=(((f6 t).const_mul 2).mul hcs.cos).div_const (c^2)
     have h3:=(hcs.sin.const_mul 2).div_const (c^3)
     exact b1 (b2 ((((i5 3 t).div_const 3).sub ((h1.add h2).sub h3)).div_const (2*b3^2))
      (by dsimp only[c];simp only[id_eq];field_simp[n3];ring)) (by ext s;rfl)
    rw[l4 hd (n0 (by fun_prop) _ _)]
    have hs1:r1 (c*1)=0:=by dsimp only[c];rw[m2];exact jQ
    have hs2:r1 (c*(-1))=0:=by dsimp only[c];rw[mul_neg_one,Real.sin_neg,jQ,kE]
    have hc1:r2 (c*1)=1:=by dsimp only[c];rw[m2];exact Real.cos_two_pi
    have hc2:r2 (c*(-1))=1:=by dsimp only[c];rw[mul_neg_one,Real.cos_neg,Real.cos_two_pi]
    rw[hs1,hs2,hc1,hc2];dsimp only[c];field_simp[n3];ring
   have xH:=bC
    ((o4 hp1).integrableOn (s:=r0 (-1:a3) 1))
    (E6 (by fun_prop)) H7 hpw
   have hrhs:∫ t in r0 (-1:a3) 1,
     ((d4 (b3*t))^2-a*(t^2*(d4 (b3*t))^2) +
      (a^2/2)*(t^4*(d4 (b3*t))^2)) =
     A-a*(1/b3^2)+(a^2/2)*((1/3-1/(2*b3^2))/b3^2):=by
    rw[integral_add (E6 (by fun_prop)) (E6 (by fun_prop)),
     lH (E6 (by fun_prop)) (E6 (by fun_prop)),
     f7,f7,hI1,hI2]
   rw[hrhs] at xH
   have ha1:a*(1/b3^2)=ε / 6:=by dsimp only[a];field_simp[n3]
   have ha2:(a^2/2)*((1/3-1/(2*b3^2))/b3^2)<=39/1000*ε^2:=by
    have hrew:(a^2/2)*((1/3-1/(2*b3^2))/b3^2) =
      (b3^2/216-1/144)*ε^2:=by dsimp only[a];field_simp[n3];ring
    rw[hrew]
    have hpi_hi:b3^2<(3.1416:a3)^2:=by nlinarith [Real.pi_lt_d4,q9]
    have hcoeff:b3^2/216-1/144<=39/1000:=by norm_num at hpi_hi;linarith
    exact i4 hcoeff (d2 ε)
   linarith
  have htail:2*∫ t in P5 (1:a3),|d4 (b3*t)|^(2+ε) ≤
    b3^(-ε)*(1-A):=by
   have hle:∫ t in P5 (1:a3),|d4 (b3*t)|^(2+ε) ≤
     ∫ t in P5 (1:a3),b3^(-ε)*(d4 (b3*t))^2:=by
    refine bC (o4 hp1).integrableOn
     (((o4 (by norm_num:(1:a3)<2)).congr (cR _ fun t=>by simp[dO,v1])).const_mul _).integrableOn
     measurableSet_Ioi fun t ht=>?_
    have ht1:(1:a3)<t:=ht
    have ht0:0<t:=v2 fE ht1
    have hs1:|d4 (b3*t)| ≤ b3⁻¹:=by
     calc
      |d4 (b3*t)| ≤ (b3 * |t|)⁻¹:=aZ ht0.ne'
      _<=b3⁻¹:=inv_anti₀ q9 (by rw[g8 ht0];nlinarith [q9])
    have wG:|d4 (b3*t)|^(2+ε)=(d4 (b3*t))^2 * |d4 (b3*t)|^ε:=by
     rcases eq_or_lt_of_le (f4 (d4 (b3*t))) with h0 | wZ
     ·rw[<-h0,X7 (by linarith),X7 hε0.ne',p7]
     ·rw[sV wZ,dO,v1]
    rw[wG,s4]
    refine i4 ?_ (d2 _)
    calc
     |d4 (b3*t)|^ε
      ≤ (b3⁻¹)^ε:=D9 (f4 _) hs1 hε0.le
     _=b3^(-ε):=by rw[aN q9.le,E3 q9.le]
   rw[f7] at hle
   have h2:=b5 hle K7
   rw[<-mul_assoc,s4 2 (b3^(-ε)),mul_assoc,htail_eq] at h2;exact h2
  set u:a3:=57/50*ε
  have vS:0<u:=by dsimp only[u];positivity
  have h1m_pi:(u+u^2/2)/(1+u+u^2/2)<=1-b3^(-ε):=by
   have hexp_ge:1+u+u^2/2<=a7 u:=by
    have h1:∀ s ≥ 0,0<=a7 s-(1+s):=fun s _=>by linarith [R5 s]
    have hd:∀ s:a3,c9 (fun r:a3=>a7 r-(1+r+r^2/2)) (a7 s-(1+s)) s:=fun s =>
     b1 (b2 ((R3 s).sub (((j9 s 1).add (f6 s)).add ((i5 2 s).div_const 2))) (by ring)) (by ext r;rfl)
    have xH:=y4 (tV 0) (fun s _=>(hd s).continuousAt.continuousWithinAt)
     (fun s _=>(hd s).differentiableAt.differentiableWithinAt) fun s hs=>by rw[(hd s).deriv];exact h1 s (A6 hs)
    have:=xH iP vS.le vS.le;simp at this;linarith
   have hpi_ge:a7 u<=b3^ε:=by
    rw[X9 q9]
    exact O9.mpr (by dsimp only[u];nlinarith [qA])
   have zS:b3^(-ε)<=(1+u+u^2/2)⁻¹:=by
    rw[E3 q9.le]
    exact inv_anti₀ (by positivity) (f8 hexp_ge hpi_ge)
   have hid:1-(1+u+u^2/2)⁻¹=(u+u^2/2)/(1+u+u^2/2):=by
    field_simp[(by positivity:1+u+u^2/2≠0)];ring
   linarith
  have h1mA:(19/200:a3)<=1-A:=by linarith [mS]
  have hprod_le:(19/200:a3)*((u+u^2/2)/(1+u+u^2/2))<=(1-A)*(1-b3^(-ε)) :=
   n7 h1mA h1m_pi (by positivity) (by linarith)
  linarith
 have hReg2:∀ q:a3,18/5<=q →
   (∫ t:a3,|d4 (b3*t)|^q)<=a5 (3/b3)*a5 (2/q)+2/((q-1)*b3^q):=by
  intro q hq
  rw[K6 (by linarith)]
  have hcent:∫ t in r0 (-1:a3) 1,|d4 (b3*t)|^q<=a5 (3/b3)*a5 (2/q):=by
   have hb:0<q*b3^2/6:=by positivity
   have hle1:∫ t in r0 (-1:a3) 1,|d4 (b3*t)|^q ≤
     ∫ t in r0 (-1:a3) 1,a7 (-(q*b3^2/6)*t^2):=by
    refine bC (o4 (by linarith)).integrableOn
     (E6 (by fun_prop)) H7 fun t ht=>?_
    have ht_abs:|t| ≤ 1:=M6.mpr ht
    have hpi_t:b3 * |t| ≤ b3:=mul_le_of_le_one_right q9.le ht_abs
    have yM:0<=d4 (b3 * |t|):=by
     rcases eq_or_lt_of_le (f4 t) with h0 | wZ
     ·rw[<-h0,p7,sL];exact B1
     ·rw[q8 (E8 n3 wZ.ne')]
      exact E5 (X8 ⟨by positivity,hpi_t⟩) (by positivity)
    have habs_eq:|d4 (b3*t)|=d4 (b3 * |t|):=by
     rcases le_or_gt 0 t with h | h
     ·rw[j7 h,j7 (by rwa[j7 h] at yM)]
     ·rw[cF h,mul_neg,aM,j7 (by rwa[cF h,mul_neg,aM] at yM)]
    calc
     |d4 (b3*t)|^q
      ≤ (a7 (-(b3 * |t|)^2/6))^q:=D9 (f4 _)
        (by rw[habs_eq];exact X0 (by positivity) hpi_t) (by linarith)
     _=a7 (-(q*b3^2/6)*t^2):=by
       rw[<-Real.exp_mul];congr 1;rw[t7,v1];ring
   have hle2:∫ t in r0 (-1:a3) 1,a7 (-(q*b3^2/6)*t^2) ≤
     ∫ t:a3,a7 (-(q*b3^2/6)*t^2) :=
    kC (iN hb) (cR _ fun _=>(f9 _).le)
   rw[jC] at hle2
   have hsq:a5 (b3/(q*b3^2/6))=a5 (3/b3)*a5 (2/q):=by
    rw[<-E2 (by positivity)]
    congr 1;field_simp[n3,(by linarith:q≠0)];ring
   linarith
  have htail:=dD (p:=q) (by linarith)
  have h2t:2*(1/((q-1)*b3^q))=2/((q-1)*b3^q):=by ring
  linarith
 have hpi185:(60:a3)<=b3^(18/5:a3):=by
  have h1:(60:a3)^5<=b3^18:=by
   have h2:(3.1415:a3)^18<=b3^18:=pow_le_pow_left₀ (by norm_num) mQ.le 18
   norm_num at h2 ⊢;linarith
  have h3:((60:a3)^(5:a3))^(1/5:a3)<=(b3^(18:a3))^(1/5:a3) :=
   D9 (by positivity) (by simpa[K3] using h1) (by norm_num)
  rw[<-v3 (by norm_num),<-v3 q9.le] at h3
  norm_num at h3;exact h3
 have hsqrt3pi:a5 (3/b3)<=978/1000:=by
  rw[oL (by norm_num),div_le_iff₀ q9]
  have:=mQ;linarith
 have hstrict:∀ q:a3,2<q->(∫ t:a3,|d4 (b3*t)|^q)<a5 (2/q):=by
  intro q hq2
  by_cases hq3:q<=3
  ·
   set ε:a3:=q-2
   have hε0:0<ε:=by linarith
   have hε1:ε<=1:=by linarith
   have hU:=hReg1 ε hε0 hε1
   rw[show 2+ε=q by dsimp only[ε];ring] at hU
   set D:a3:=1+57/50*ε+(57/50*ε)^2/2
   set N:a3:=(1 - ε / 6+39/1000*ε^2)*D-19/200*(57/50*ε+(57/50*ε)^2/2)
   have hD_pos:0<D:=by dsimp only[D];positivity
   have hU_eq:1 - ε / 6+39/1000*ε^2 -
     19/200*((57/50*ε+(57/50*ε)^2/2)/D)=N/D:=by
    dsimp only[N];field_simp[hD_pos.ne']
   rw[hU_eq] at hU
   have hP_neg:(2+ε)*N^2-2*D^2<0:=by
    set r:a3:=1 - ε
    have hr0:0<= r:=by linarith
    have hbern:(2+ε)*N^2-2*D^2=ε*(
      -(749/7500)*r^8-460091399/450000000*ε*r^7 -
      4166644657/937500000*ε^2*r^6-16112394371017/1500000000000*ε^3*r^5 -
      141556886469581/9000000000000*ε^4*r^4-53076676529183/3750000000000*ε^5*r^3 -
      9368300104551/1250000000000*ε^6*r^2-28751660574187/14062500000000*ε^7*r -
      910554515711/4687500000000*ε^8):=by
     dsimp only[N,D,r];ring
    rw[hbern]
    have hneg_inner:-(749/7500)*r^8-460091399/450000000*ε*r^7 -
      4166644657/937500000*ε^2*r^6-16112394371017/1500000000000*ε^3*r^5 -
      141556886469581/9000000000000*ε^4*r^4-53076676529183/3750000000000*ε^5*r^3 -
      9368300104551/1250000000000*ε^6*r^2-28751660574187/14062500000000*ε^7*r -
      910554515711/4687500000000*ε^8<0:=by
     have hlast:0<910554515711/4687500000000*ε^8:=by positivity
     have ht0:0<=749/7500*r^8:=by positivity
     have ht1:0<=460091399/450000000*ε*r^7:=by positivity
     have ht2:0<=4166644657/937500000*ε^2*r^6:=by positivity
     have ht3:0<=16112394371017/1500000000000*ε^3*r^5:=by positivity
     have ht4:0<=141556886469581/9000000000000*ε^4*r^4:=by positivity
     have ht5:0<=53076676529183/3750000000000*ε^5*r^3:=by positivity
     have ht6:0<=9368300104551/1250000000000*ε^6*r^2:=by positivity
     have ht7:0<=28751660574187/14062500000000*ε^7*r:=by positivity
     linarith
    exact eK hε0 hneg_inner
   have hND_lt:N/D<a5 (2/q):=by
    by_cases hN_nn:N<=0
    ·exact r4 (sN hN_nn hD_pos.le) (e5.mpr (by positivity))
    ·push_neg at hN_nn
     have hsq:(N/D)^2<2/q:=by
      rw[T0,div_lt_div_iff₀ (v8 hD_pos) (by linarith)]
      rw[show q=2+ε by dsimp only[ε];ring];linarith
     have:=oK (d2 (N/D)) hsq
     rwa[B9 (div_pos hN_nn hD_pos).le] at this
   exact r4 hU hND_lt
  ·push_neg at hq3
   by_cases hq18:18/5<=q
   ·
    have hB:=hReg2 q hq18
    have hpiq:(60:a3)<=b3^q:=f8 hpi185 (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hq18)
    have hrat:a5 (q/2)/(q-1)<=52/100:=by
     rw[div_le_iff₀ (by linarith)]
     have hsq:q/2<=(52/100*(q-1))^2:=by
      have hfac:0<=(5*q-18)*(18*q-5):=c7 (by linarith) (by linarith)
      nlinarith
     have:=bX hsq
     rwa[B9 (by linarith)] at this
    have htail_lt:2/((q-1)*b3^q)<(1-a5 (3/b3))*a5 (2/q):=by
     have h1:2/((q-1)*b3^q)<=(2*(52/100)/60)*a5 (2/q):=by
      have wR:a5 (q/2)*a5 (2/q)=1:=by
       rw[<-E2 (by positivity),show q/2*(2/q)=1 by field_simp[(by linarith:q≠0)],dN]
      have h1a:2/((q-1)*b3^q)=(2/b3^q)*(a5 (q/2)/(q-1))*a5 (2/q):=by
       have:(2/b3^q)*(a5 (q/2)/(q-1))*a5 (2/q) =
         (2/((q-1)*b3^q))*(a5 (q/2)*a5 (2/q)):=by
        field_simp[(by linarith:q-1≠0),(k8 q9 q).ne']
       rw[this,wR,m2]
      rw[h1a]
      refine i4 ?_ (g9 _)
      have h2pi:2/b3^q<=2/60:=w3 K7 (by norm_num) hpiq
      have hrat_nn:0<=a5 (q/2)/(q-1):=E5 (g9 _) (by linarith)
      have h2:=n7 h2pi hrat hrat_nn (by norm_num)
      linarith
     have hcoeff:2*(52/100:a3)/60<1-a5 (3/b3):=by linarith [hsqrt3pi]
     exact r4 h1 (L4 hcoeff (e5.mpr (by positivity)))
    linarith
   ·
    push_neg at hq18
    set θ:a3:=(q-3)/(3/5)
    have hθ0:0<θ:=div_pos (by linarith) (by norm_num)
    have hθ1:θ<1:=(M5 (by norm_num)).mpr (by linarith)
    have hq_eq:q=(1 - θ)*3+θ*(18/5):=by dsimp only[θ];ring
    have hI3:∫ t:a3,|d4 (b3*t)|^(3:a3)<=812/1000:=by
     have h1:=hReg1 1 fE (lF 1)
     norm_num at h1 ⊢;linarith
    have hI185:∫ t:a3,|d4 (b3*t)|^(18/5:a3)<=742/1000:=by
     have h1:=hReg2 (18/5) (lF _)
     have hs5:a5 (2/(18/5:a3))<=7454/10000:=by
      rw[oL (by norm_num)];norm_num
     have ht_le:2/((18/5-1:a3)*b3^(18/5:a3))<=2/((13/5:a3)*60) :=
      w3 K7 (by norm_num) (by linarith [hpi185])
     have hprod:a5 (3/b3)*a5 (2/(18/5:a3))<=978/1000*(7454/10000) :=
      n7 hsqrt3pi hs5 (g9 _) (by norm_num)
     norm_num at h1 hprod ht_le ⊢;linarith
    have hinterp:∫ t:a3,|d4 (b3*t)|^q ≤
      (1 - θ)*(812/1000)+θ*(742/1000):=by
     have hpw:∀ t:a3,|d4 (b3*t)|^q ≤
       (1 - θ) * |d4 (b3*t)|^(3:a3)+θ * |d4 (b3*t)|^(18/5:a3):=fun t=>by
      set s:=|d4 (b3*t)|
      rcases eq_or_lt_of_le (f4 (d4 (b3*t))) with h0 | wZ
      ·have hs0:s=0:=h0.symm
       change s^q<=(1 - θ)*s^(3:a3)+θ*s^(18/5:a3)
       rw[hs0,X7 (by linarith),X7 (by norm_num),X7 (by norm_num)];norm_num
      ·change s^q<=(1 - θ)*s^(3:a3)+θ*s^(18/5:a3)
       have hgm:=Real.geom_mean_le_arith_mean2_weighted (by linarith:0<=1 - θ) hθ0.le
        (C0 wZ.le 3) (C0 wZ.le (18/5)) (by ring)
       rw[<-v3 wZ.le,<-v3 wZ.le,<-sV wZ] at hgm
       rwa[show 3*(1 - θ)+18/5*θ=q by rw[hq_eq];ring] at hgm
     have hi3:=(o4 (by norm_num:(1:a3)<3)).const_mul (1 - θ)
     have hi18:=(o4 (by norm_num:(1:a3)<18/5)).const_mul θ
     have hle:=bL (o4 (by linarith)) (hi3.add hi18) hpw
     change ∫ t:a3,|d4 (b3*t)|^q<=∫ t:a3,((1 - θ) * |d4 (b3*t)|^(3:a3)+θ * |d4 (b3*t)|^(18/5:a3)) at hle
     rw[integral_add hi3 hi18,f7,f7] at hle
     nlinarith
    have hlin_pos:0<(1 - θ)*(812/1000)+θ*(742/1000):=by nlinarith
    have hsq:((1 - θ)*(812/1000)+θ*(742/1000))^2<2/q:=by
     rw[lt_div_iff₀ (by linarith),hq_eq]
     set r:a3:=1 - θ
     have hr0:0< r:=by linarith
     have hbern:((1 - θ)*(812/1000)+θ*(742/1000))^2*((1 - θ)*3+θ*(18/5))-2 =
       -(1373/62500)*r^3-3543/312500*θ*r^2-12849/1250000*θ^2*r-11231/625000*θ^3:=by
      dsimp only[r];ring
     have ht0:0<1373/62500*r^3:=by positivity
     have ht1:0<=3543/312500*θ*r^2:=by positivity
     have ht2:0<=12849/1250000*θ^2*r:=by positivity
     have ht3:0<=11231/625000*θ^3:=by positivity
     linarith
    have hlt:=oK (d2 _) hsq
    rw[B9 hlin_pos.le] at hlt
    exact r4 hinterp hlt
 rcases eq_or_lt_of_le hp with rfl | hp_gt
 ·rw[h_eq2,show (2/2:a3)=1 by norm_num,dN];exact ⟨lF 1,⟨fun _=>rfl,fun _=>rfl⟩⟩
 ·have hlt:=hstrict p hp_gt
  exact ⟨hlt.le,⟨fun heq=>nP heq hlt.ne,fun heq=>nP heq hp_gt.ne'⟩⟩
lemma cL {n k d:a4} (hnd:k+d=n) (f:E k →ₗᵢ[a3] E n) :
  ∃ U:E d →ₗᵢ[a3] E n,
   (∀ x:E k,∀ y:E d,⟪f x,U y⟫=0) ∧
   (∀ i:Fin n,‖b8 f i‖^2+‖b8 U i‖^2=1):=by
 let S:Submodule a3 (E n):=f.toLinearMap.range
 have hfinS:Module.finrank a3 S=k:=by
  rw[LinearMap.finrank_range_of_inj f.injective,hI]
 have hfinOrth:Module.finrank a3 (Sᗮ)=d:=by
  have hsum:=Submodule.finrank_add_finrank_orthogonal S
  rw[hfinS,hI] at hsum;omega
 let b:aT (Fin d) a3 (Sᗮ):=(stdOrthonormalBasis a3 (Sᗮ)).reindex (finCongr hfinOrth)
 let U:E d →ₗᵢ[a3] E n:=(Sᗮ).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
 have wY:∀ x:E k,∀ y:E d,⟪f x,U y⟫=0:=fun x y=>by
  have xY:U y∈Sᗮ:=(b.repr.symm y).2
  exact xY (f x) ⟨x,rfl⟩
 refine ⟨U,wY,fun i=>?_⟩
 let ei:E n:=e7 i 1
 have hei_norm:‖ei‖^2=1:=by simp[ei,Z1]
 have hdiff_orth:∀ z:E n,⟪ei-(f (b8 f i)+U (b8 U i)),z⟫=0:=by
  intro z
  have xY:z∈S ⊔ Sᗮ:=by rw[Submodule.sup_orthogonal_of_hasOrthogonalProjection];trivial
  obtain ⟨z1,hz1,z2,hz2,rfl⟩:=Submodule.mem_sup.mp xY
  obtain ⟨x,rfl⟩:=hz1
  have h2:∃ y:E d,U y=z2:=⟨b.repr ⟨z2,hz2⟩,by simp[U]⟩
  obtain ⟨y,rfl⟩:=h2
  have h1:⟪ei-(f (b8 f i)+U (b8 U i)),f x⟫=0:=by
   rw[dL,T7,f.inner_map_map,j3 (f x) (U (b8 U i)),wY x (b8 U i),N3,
    w9 f i x]
   simp[ei,f2]
  have h2':⟪ei-(f (b8 f i)+U (b8 U i)),U y⟫=0:=by
   rw[dL,T7,U.inner_map_map,wY (b8 f i) y,fG,w9 U i y]
   simp[ei,f2]
  change ⟪ei-(f (b8 f i)+U (b8 U i)),f x+U y⟫=0
  rw[I1,h1,h2',N3]
 have hei_eq:ei=f (b8 f i)+U (b8 U i) :=
  fH.mp (inner_self_eq_zero.mp (hdiff_orth _))
 calc
  ‖b8 f i‖^2+‖b8 U i‖^2
   = ‖f (b8 f i)‖^2+‖U (b8 U i)‖^2:=by rw[f.norm_map,U.norm_map]
  _=‖f (b8 f i)+U (b8 U i)‖^2:=by
    rw[eT,wY (b8 f i) (b8 U i)];ring
  _=‖ei‖^2:=by rw[<-hei_eq]
  _=1:=hei_norm
lemma bR (a:a3) :
  ∫ s:a3,(r0 (-(1/2:a3)) (1/2)).indicator
   (fun s=>p3 (↑(-2*b3*a*s)*s3)) s =
  ((d4 (b3*a):a3):ℂ):=by
 rw[G3 H7,t5,
  <-g3 (by norm_num:-(1/2:a3)<=1/2)]
 by_cases ha:a=0
 ·subst ha;simp;norm_num
 ·set c:ℂ:=↑(-2*b3*a)*s3
  have hc:c≠0:=E8 (Complex.ofReal_ne_zero.mpr (E8 (E8 (by norm_num) n3) ha)) uT
  have hd:∀ s∈iO (-(1/2:a3)) (1/2),
    c9 (fun x:a3=>p3 (c*(x:ℂ))/c) (p3 (↑(-2*b3*a*s)*s3)) s:=fun s _=>by
   have h1:c9 (fun x:a3=>c*(x:ℂ)) c s:=by
    simpa using (fV.hasDerivAt (x:=s)).const_mul c
   have h2:=h1.cexp.div_const c
   refine h2.congr_deriv ?_
   have heq:c*(s:ℂ)=↑(-2*b3*a*s)*s3:=by dsimp only[c];push_cast;ring
   rw[heq];field_simp[hc]
  rw[l4 hd (n0 (by fun_prop) _ _)]
  rw[q8 (E8 n3 ha),Complex.ofReal_div (r1 (b3*a)) (b3*a),
   Complex.ofReal_sin,Complex.sin]
  have h1:c*((1/2:a3):ℂ)=-(↑(b3*a)*s3):=by dsimp only[c];push_cast;ring
  have h2:c*((-(1/2:a3):a3):ℂ)=↑(b3*a)*s3:=by dsimp only[c];push_cast;ring
  rw[h1,h2];dsimp only[c];push_cast;field_simp[uT,n3,ha];rw[Complex.I_sq];ring
lemma aG {n k d:a4} (hnd:k+d=n)
  (f:E k →ₗᵢ[a3] E n) (U:E d →ₗᵢ[a3] E n)
  (wY:∀ x:E k,∀ y:E d,⟪f x,U y⟫=0)
  (hint:d8 (fun t:E d=>∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫))) :
  d6 f=∫ t:E d,∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫):=by
 subst hnd
 let n:a4:=k+d
 let splitL:E (k+d) →ₗ[a3] E (k+d) :=
  {toFun:=fun z =>
    f (e4 2 (fun i:Fin k=>z (r5 (oT i)))) +
    U (e4 2 (fun j:Fin d=>z (r5 (oS j))))
   map_add':=fun z1 z2=>by
    have h1:(e4 2 (fun i:Fin k=>(z1+z2) (r5 (oT i))):E k) =
      e4 2 (fun i=>z1 (r5 (oT i)))+e4 2 (fun i=>z2 (r5 (oT i))):=by ext i;simp
    have h2:(e4 2 (fun j:Fin d=>(z1+z2) (r5 (oS j))):E d) =
      e4 2 (fun j=>z1 (r5 (oS j)))+e4 2 (fun j=>z2 (r5 (oS j))):=by ext j;simp
    rw[h1,h2,map_add,map_add];abel
   map_smul':=fun s z=>by
    have h1:(e4 2 (fun i:Fin k=>(s • z) (r5 (oT i))):E k) =
      s • e4 2 (fun i=>z (r5 (oT i))):=by ext i;simp
    have h2:(e4 2 (fun j:Fin d=>(s • z) (r5 (oS j))):E d) =
      s • e4 2 (fun j=>z (r5 (oS j))):=by ext j;simp
    rw[h1,h2,aA,aA,smul_add];rfl }
 have hsplit_norm:∀ z:E (k+d),‖splitL z‖=‖z‖:=fun z=>by
  have hsq:‖splitL z‖^2=‖z‖^2:=by
   dsimp only[splitL,W1,dC]
   rw[eT,wY _ _,p7,N3,f.norm_map,U.norm_map,
    f1,f1,f1]
   have hsum:=Equiv.sum_comp r5 (fun idx:Fin (k+d)=>(z idx)^2)
   rw[Fintype.sum_sum_type] at hsum
   simp only[cS];linarith
  nlinarith [n6 (splitL z),n6 z]
 let Ψ_li:E (k+d) →ₗᵢ[a3] E (k+d):=jF splitL hsplit_norm
 have hΨ_surj:Function.Surjective Ψ_li :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp Ψ_li.injective
 let Ψ:E (k+d) ≃ₗᵢ[a3] E (k+d):=gL Ψ_li hΨ_surj
 let e0:E k × E d ≃ᵐ (Fin k->a3) × (Fin d->a3) :=
  (p9 2 (Fin k->a3)).symm.prodCongr (p9 2 (Fin d->a3)).symm
 let e1:(Fin k->a3) × (Fin d->a3) ≃ᵐ (Fin k ⊕ Fin d->a3) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin k ⊕ Fin d=>a3)).symm
 let e2:(Fin k ⊕ Fin d->a3) ≃ᵐ (Fin (k+d)->a3) :=
  MeasurableEquiv.piCongrLeft (fun _:Fin (k+d)=>a3) r5
 let e3:(Fin (k+d)->a3) ≃ᵐ E (k+d):=p9 2 (Fin (k+d)->a3)
 let Φ:E k × E d ≃ᵐ E (k+d):=(((e0.trans e1).trans e2).trans e3).trans Ψ.toHomeomorph.toMeasurableEquiv
 have hΦ_apply:∀ p:E k × E d,Φ p=f p.1+U p.2:=fun ⟨x,y⟩=>by
  change Ψ (e4 2 (nT (fun _=>a3) r5 (Sum.elim x.ofLp y.ofLp)))=f x+U y
  change f (e4 2 (fun i:Fin k=>(nT (fun _=>a3) r5 (Sum.elim x.ofLp y.ofLp)) (r5 (oT i)))) +
   U (e4 2 (fun j:Fin d=>(nT (fun _=>a3) r5 (Sum.elim x.ofLp y.ofLp)) (r5 (oS j))))=f x+U y
  simp only[Equiv.piCongrLeft_apply_apply,Sum.elim_inl,Sum.elim_inr,WithLp.toLp_ofLp]
 have hΦ_mp:w6 Φ volume volume:=by
  have h0:w6 e0 volume volume :=
   (A8 (Fin k)).prod (A8 (Fin d))
  have h1:w6 e1 volume volume :=
   MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin k ⊕ Fin d=>a3)
  have h2:w6 e2 volume volume :=
   MeasureTheory.volume_measurePreserving_piCongrLeft (fun _:Fin (k+d)=>a3) r5
  have h3:w6 e3 volume volume:=u5 (Fin (k+d))
  have h4:w6 Ψ.toHomeomorph.toMeasurableEquiv volume volume:=by
   simpa using s9 Ψ
  exact h4.comp (h3.comp (h2.comp (h1.comp h0)))
 let g:E d->a3:=fun y=>∫ x:E k,(cube n).indicator (fun _=>(1:a3)) (f x+U y)
 have hg0:g 0=d6 f:=by
  dsimp only[g];simp only[map_zero,N3]
  have hpre:(fun x:E k=>(cube n).indicator (fun _=>(1:a3)) (f x))=(f ⁻¹' cube n).indicator (fun _=>(1:a3)):=by
   ext x;by_cases hx:f x∈cube n <;> simp[hx]
  rw[hpre,integral_indicator_const (1:a3) (F8 f),l3,m2];rfl
 let B:Set (E k):=J7 (0:E k) (a5 n/2)
 let bnd:E k->a3:=B.indicator (fun _=>(1:a3))
 have hbnd_int:d8 bnd :=
  (jN qE.measurableSet).mpr (cD (hs:=I8.ne))
 have yU:∀ (y:E d) (x:E k),‖(cube n).indicator (fun _=>(1:a3)) (f x+U y)‖<=bnd x:=fun y x=>by
  by_cases xY:f x+U y∈cube n
  ·have hxB:x∈B:=by
    rw[A1,I2]
    have hsq:‖x‖^2<=(a5 n/2)^2:=by
     have h1:‖f x‖^2<=‖f x+U y‖^2:=by
      rw[eT,wY x y];nlinarith [d2 ‖U y‖]
     have h2:‖f x+U y‖^2<=(n:a3)/4:=by
      rw[f1]
      calc
       ∑ i:Fin n,((f x+U y) i)^2<=∑ _i:Fin n,(1/4:a3):=by
         refine j5 fun i _=>?_
         have hi:=xY i;rw[M6] at hi;nlinarith
       _=(n:a3)/4:=by simp[K2];ring
     rw[f.norm_map] at h1;rw[T0,i7 (p8 n)];linarith
    nlinarith [n6 x,g9 n]
   simp[l9 xY,bnd,l9 hxB]
  ·simp[m7 xY,bnd,uY]
 have hslice_int:∀ y:E d,d8 (fun x:E k=>(cube n).indicator (fun _=>(1:a3)) (f x+U y)):=fun y =>
  hbnd_int.mono'
   (((w4.indicator (U6 n).measurableSet).comp (f.continuous.add continuous_const).measurable).aestronglyMeasurable)
   (cR _ (yU y))
 have hg_cont0:ContinuousAt g 0:=by
  refine MeasureTheory.continuousAt_of_dominated (bound:=bnd) ?_ ?_ hbnd_int ?_
  ·exact Eventually.of_forall fun y=>(hslice_int y).aestronglyMeasurable
  ·exact Eventually.of_forall fun y=>cR _ (yU y)
  ·
   let bad:Set (E k):=⋃ i:Fin n,({x:E k | ⟪b8 f i,x⟫=1/2}∪{x:E k | ⟪b8 f i,x⟫=-(1/2)})
   have hbad0:volume bad=0:=by
    refine oP fun i=>pP ?_ ?_
    ·by_cases hi:b8 f i=0
     ·have:{x:E k | ⟪b8 f i,x⟫=1/2}=∅:=by ext x;simp[hi]
      rw[this,bJ]
     ·exact y8 (b8 f i) hi (1/2)
    ·by_cases hi:b8 f i=0
     ·have:{x:E k | ⟪b8 f i,x⟫=-(1/2)}=∅:=by ext x;simp[hi]
      rw[this,bJ]
     ·exact y8 (b8 f i) hi (-(1/2))
   filter_upwards [sO.mpr hbad0] with x hx
   have hne:∀ i:Fin n,|f x i|≠1/2:=fun i heq=>by
    refine hx (cH.mpr ⟨i,?_⟩)
    rw[<-w9 f i x] at heq
    rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> [exact Or.inl h;exact Or.inr h]
   by_cases hfx:f x∈cube n
   ·have hopen:sQ {y:E d | ∀ i:Fin n,|(f x+U y) i| < 1/2}:=by
     have:{y:E d | ∀ i:Fin n,|(f x+U y) i| < 1/2} =
       ⋂ i:Fin n,{y:E d | |(f x+U y) i| < 1/2}:=by ext y;simp
     rw[this]
     exact isOpen_iInter_of_finite fun i =>
      cQ (uR ((B4 i).continuous.comp (continuous_const.add U.continuous))) continuous_const
    have h0mem:(0:E d)∈{y:E d | ∀ i:Fin n,|(f x+U y) i| < 1/2}:=fun i=>by
     simp only[map_zero,N3];exact k7 (hfx i) (hne i)
    exact (pR (y:=(1:a3))).congr (mD.mpr
     ⟨_,hopen.mem_nhds h0mem,fun y hy=>(l9 (show f x+U y∈cube n from fun i=>(hy i).le) (fun _=>(1:a3))).symm⟩)
   ·obtain ⟨i,hi⟩:∃ i:Fin n,1/2 < |f x i|:=by
     by_contra yT;push_neg at yT;exact hfx yT
    have hopen:sQ {y:E d | 1/2 < |(f x+U y) i|} :=
     cQ continuous_const (uR ((B4 i).continuous.comp (continuous_const.add U.continuous)))
    have h0mem:(0:E d)∈{y:E d | 1/2 < |(f x+U y) i|}:=by simpa using hi
    exact (pR (y:=(0:a3))).congr (mD.mpr
     ⟨_,hopen.mem_nhds h0mem,fun y hy=>(m7 (fun (hm:f x+U y∈cube n)=>F3.mpr (hm i) hy) _).symm⟩)
 have hcube_fin:volume (cube n)≠⊤:=by
  have zP:cube n⊆J7 (0:E n) (a5 n/2):=fun z hz=>by
   rw[A1,I2]
   have hsq:‖z‖^2<=(a5 n/2)^2:=by
    rw[f1,T0,i7 (p8 n)]
    have hsum:∑ i:Fin n,(z i)^2<=(n:a3)/4 :=
     calc
      ∑ i:Fin n,(z i)^2<=∑ _i:Fin n,(1/4:a3) :=
        j5 fun i _=>by have hi:=M6.mp (hz i);nlinarith
      _=(n:a3)/4:=by simp[K2];ring
    linarith
   nlinarith [n6 z,g9 n]
  exact ne_of_lt (r4 (v5 zP) I8)
 have hg_int:d8 g:=by
  have hcomp_int:d8 (fun p:E k × E d=>(cube n).indicator (fun _=>(1:a3)) (Φ p)):=by
   have hcube_int:d8 ((cube n).indicator (fun _=>(1:a3))) :=
    (jN (U6 n).measurableSet).mpr (cD (C:=(1:a3)) (hs:=hcube_fin))
   exact (hΦ_mp.integrable_comp_emb Φ.measurableEmbedding).mpr hcube_int
  have hswap:d8 (fun p:E d × E k=>(cube n).indicator (fun _=>(1:a3)) (f p.2+U p.1)):=by
   have:=hcomp_int.swap
   exact this.congr (cR _ fun ⟨y,x⟩=>by simp[hΦ_apply])
  exact hswap.integral_prod_left
 have hfour:∀ t:E d,𝓕 (fun y:E d=>(g y:ℂ)) t =
   (((∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫):a3):ℂ)):=by
  intro t
  let H:E n->ℂ:=(cube n).indicator (fun z=>p3 (↑(-2*b3*⟪z,U t⟫)*s3))
  have hH_int:d8 H:=by
   refine ((jN (U6 n).measurableSet).mpr (cD (C:=(1:a3)) (hs:=hcube_fin))).mono' ?_ ?_
   ·exact ((d7.measurable (by fun_prop)).indicator (U6 n).measurableSet).aestronglyMeasurable
   ·filter_upwards with z
    by_cases hz:z∈cube n
    ·simp only[H,l9 hz,Complex.norm_exp_ofReal_mul_I,lF]
    ·simp[H,hz]
  have hH_prod:d8 (fun p:E d × E k=>H (Φ (p.2,p.1))) :=
   ((hΦ_mp.integrable_comp_emb Φ.measurableEmbedding).mpr hH_int).swap
  have hlhs':𝓕 (fun y:E d=>(g y:ℂ)) t=∫ z:E n,H z:=by
   rw[Real.fourier_eq']
   have hinner:∀ y:E d,
     p3 (↑(-2*b3*⟪y,t⟫)*s3) • (g y:ℂ) =
      ∫ x:E k,H (Φ (x,y)):=fun y=>by
    dsimp only[g]
    have hcomm:=fV.integral_comp_comm (hslice_int y)
    change ∫ x:E k,(((cube n).indicator (fun _=>(1:a3)) (f x+U y):a3):ℂ) =
      ((∫ x:E k,(cube n).indicator (fun _=>(1:a3)) (f x+U y):a3):ℂ) at hcomm
    rw[l3,<-hcomm,<-f7]
    refine integral_congr_ae (cR _ fun x=>?_)
    dsimp only[]
    rw[hΦ_apply]
    have hip:⟪f x+U y,U t⟫=⟪y,t⟫:=by
     rw[T7,wY x t,fG,U.inner_map_map]
    by_cases xY:f x+U y∈cube n
    ·simp[H,l9 xY,hip]
    ·simp[H,m7 xY]
   simp_rw[hinner]
   rw[<-MeasureTheory.integral_prod (fun p:E d × E k=>H (Φ (p.2,p.1))) hH_prod]
   have hswap_mp:=Measure.measurePreserving_swap (μ:=(volume:Measure (E d))) (ν:=(volume:Measure (E k)))
   have hsw:∫ p:E d × E k,H (Φ (p.2,p.1))=∫ p:E k × E d,H (Φ p) :=
    hswap_mp.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding) (fun p=>H (Φ p))
   rw[<-y5,hsw]
   exact hΦ_mp.integral_comp Φ.measurableEmbedding H
  rw[hlhs',<-(u5 (Fin n)).integral_comp (p9 2 (Fin n->a3)).measurableEmbedding H]
  have hfactor:∀ z:Fin n->a3,H (e4 2 z) =
    ∏ i:Fin n,(r0 (-(1/2:a3)) (1/2)).indicator
     (fun s=>p3 (↑(-2*b3*⟪b8 U i,t⟫*s)*s3)) (z i):=fun z=>by
   by_cases hz:e4 2 z∈cube n
   ·have hzi:∀ i:Fin n,z i∈r0 (-(1/2:a3)) (1/2):=fun i=>M6.mp (hz i)
    simp only[H,l9 hz]
    have hprod:∏ i:Fin n,(r0 (-(1/2:a3)) (1/2)).indicator
      (fun s=>p3 (↑(-2*b3*⟪b8 U i,t⟫*s)*s3)) (z i) =
      ∏ i:Fin n,p3 (↑(-2*b3*⟪b8 U i,t⟫*z i)*s3) :=
     x7 rfl fun i _=>l9 (hzi i) _
    rw[hprod,<-Complex.exp_sum]
    congr 1
    have hip:⟪(e4 2 z:E n),U t⟫=∑ i:Fin n,⟪b8 U i,t⟫*z i:=by
     rw[q4];refine b6 rfl fun i _=>?_
     rw[o1,F9,w9 U i t]
    rw[hip,f3,Complex.ofReal_sum,q1]
    refine b6 rfl fun i _=>by push_cast;ring
   ·simp only[H,m7 hz]
    obtain ⟨i₀,hi₀⟩:∃ i₀:Fin n,z i₀ ∉ r0 (-(1/2:a3)) (1/2):=by
     by_contra yT;push_neg at yT
     exact hz fun i=>M6.mpr (yT i)
    symm
    exact dZ (c6 i₀) (m7 hi₀ _)
  simp_rw[hfactor]
  change ∫ x:Fin n->a3,∏ i:Fin n,(r0 (-(1/2:a3)) (1/2)).indicator
   (fun s=>p3 (↑(-2*b3*⟪b8 U i,t⟫*s)*s3)) (x i) ∂iA (fun _=>volume)=_
  rw[MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw[bR,Complex.ofReal_prod]
 have zZ:d8 (𝓕 (fun y:E d=>(g y:ℂ))) :=
  (hint.ofReal).congr (cR _ fun t=>(hfour t).symm)
 have zS:=(hg_int.ofReal).fourierInv_fourier_eq zZ (qL.continuousAt.comp hg_cont0)
 rw[vC] at zS
 simp only[inner_zero_right,p7,tS,N0,vG,W9,
  hfour,hg0] at zS
 have hcomm:=fV.integral_comp_comm hint
 change ∫ v:E d,((∏ i:Fin n,d4 (b3*⟪b8 U i,v⟫):a3):ℂ) =
   ((∫ v:E d,∏ i:Fin n,d4 (b3*⟪b8 U i,v⟫):a3):ℂ) at hcomm
 rw[hcomm] at zS
 exact (qR zS).symm
lemma U4 {n k:a4} (hk:1<=k) (hkn:k<=n) (hn2k:n<=2*k) :
  c3 n k=a5 (2^(n-k)):=by
 unfold c3
 rcases eq_or_lt_of_le hn2k with rfl | hlt
 ·have xK:(2*k)/k=2:=Nat.mul_div_left 2 (by omega)
  have hmod:(2*k) % k=0:=pT 2 k
  rw[xK,hmod,Nat.sub_zero,pow_zero,m2,show 2*k-k=k by omega];norm_cast
 ·have xK:n/k=1:=by
   have h1:1<=n/k:=(A7 (by omega)).mpr (by omega)
   have h2:n/k<2:=(I0 (by omega)).mpr (by omega)
   omega
  have hmod:n % k=n-k:=by
   have:=B7 n k;rw[xK,m2] at this;omega
  rw[xK,hmod];norm_num
theorem kO :
  ∀ (d:a4) (k:a4),1<=k->d<=k->∀ (f:E k →ₗᵢ[a3] E (k+d)),
   d5 f<=l7 (k+d) k ∧
   (d5 f=l7 (k+d) k↔R6 k f.toLinearMap.range):=by
 intro d
 induction d with
 | zero =>
  intro k hk _ f
  simpa using pB hk f
 | succ d ih =>
  intro k hk hd f
  let n:=k+(d+1)
  have hkn:k<=n:=by omega
  have hn2k:n<=2*k:=by omega
  have hW_eq:c3 n k=a5 (2^(d+1)):=by
   rw[U4 hk hkn hn2k];congr 2;omega
  have zX:0<c3 n k:=m5 hk hkn
  by_cases hsmall:∃ i₀:Fin n,‖b8 f i₀‖^2<1/2
  ·obtain ⟨i₀,hi₀⟩:=hsmall
   have hlt1:‖b8 f i₀‖^2<1:=by linarith
   obtain ⟨g,hg⟩:=gH (n:=k+d) f i₀ hlt1
   have hIH_g:=(ih k hk (by omega) g).1
   have hWprev:c3 (k+d) k=a5 (2^d):=by
    rw[U4 hk (by omega) (by omega)];congr 2;omega
   have hle_real:a5 (1 - ‖b8 f i₀‖^2)*d6 f<=a5 (2^d):=by
    have h1:a9 (a5 (1 - ‖b8 f i₀‖^2))*d5 f<=l7 (k+d) k :=
     f8 hg hIH_g
    have h2:=K4 (by rw[m9];exact D4) h1
    rw[aF,m1 (g9 _),m9,
     m1 (m5 hk (by omega)).le,hWprev] at h2
    exact h2
   have hcoeff_gt:a5 (1/2)<a5 (1 - ‖b8 f i₀‖^2) :=
    oK (by norm_num) (by linarith)
   have hstrict:d6 f<c3 n k:=by
    rw[hW_eq]
    have vZ:0<d6 f:=J4 f
    have h1:a5 (1/2)*d6 f<a5 (2^d) :=
     e8 (L4 hcoeff_gt vZ) hle_real
    have h2:a5 (1/2)*a5 (2^(d+1))=a5 (2^d):=by
     rw[<-E2 (by norm_num),pow_succ];congr 1;ring
    rw[<-h2] at h1
    exact lt_of_mul_lt_mul_left h1 (g9 _)
   have hvol_lt:d5 f<l7 n k:=by
    rw[<-r3 f,m9]
    exact (ENNReal.ofReal_lt_ofReal_iff zX).mpr hstrict
   refine ⟨hvol_lt.le,⟨fun heq=>nP heq hvol_lt.ne,fun hbal=>?_⟩⟩
   have heq:=n2 hk hkn f hbal
   exact nP heq hvol_lt.ne
  ·
   push_neg at hsmall
   obtain ⟨U,wY,xS⟩:=cL (n:=n) (k:=k) (d:=d+1) rfl f
   let b:Fin n->a3:=fun i=>‖b8 U i‖^2
   have hb_le_half:∀ i:Fin n,b i<=1/2:=fun i=>by
    dsimp only[b];linarith [xS i,hsmall i]
   have hb_sum:∑ i:Fin n,b i=((d+1:a4):a3):=G9 U
   let xJ:Finset (Fin n):=b4.filter fun i:Fin n=>0<b i
   let m:a4:=xJ.card
   let eI:Fin m ≃ xJ:=(xJ.equivFinOfCardEq rfl).symm
   let b':Fin m->a3:=fun j=>b (eI j).1
   have vW:∀ j:Fin m,0<b' j:=fun j=>(c8.mp (eI j).2).2
   have hb'_le:∀ j:Fin m,b' j<=1/2:=fun j=>hb_le_half (eI j).1
   let v':Fin m->E (d+1):=fun j=>(a5 (b' j))⁻¹ • b8 U (eI j).1
   have hv'_norm:∀ j:Fin m,‖v' j‖=1:=fun j=>by
    dsimp only[v',b',b]
    rw[G4,d3,g8 (x3.mpr (e5.mpr (vW j))),
     B9 (n6 _),inv_mul_cancel₀ (by
      have h1:=vW j;dsimp only[b',b] at h1
      exact (sq_pos_iff.mp h1))]
   have hF':l2 b' v':=by
    refine ⟨vW,hv'_norm,?_⟩
    rw[<-r8 U];unfold m8
    have wG:∑ i:Fin n,k0 (b8 U i)=∑ i∈xJ,k0 (b8 U i):=by
     rw[<-J9 (y7 xJ)]
     intro i _ hi
     have hb0:‖b8 U i‖^2=0:=C5 (F3.mp (by simpa[xJ,b] using hi)) (d2 _)
     have hr0:b8 U i=0:=aP.mp (O7.mp hb0)
     ext r s;simp[k0,hr0]
    rw[wG]
    refine M8 (fun j _=>(eI j).1) (fun j _=>(eI j).2)
     (fun j1 _ j2 _ h=>eI.injective (aS.ext h))
     (fun i hi=>⟨eI.symm ⟨i,hi⟩,c6 _,by simp⟩) fun j _=>?_
    ext r s
    simp only[s7,l3,k0,p6,m2,v',w0]
    have hne:a5 (b' j)≠0:=(e5.mpr (vW j)).ne'
    have hsq:a5 (b' j)^2=b' j:=i7 (vW j).le
    field_simp[hne];linear_combination -((b8 U (eI j).1 r*b8 U (eI j).1 s))*hsq
   have hb'_sum:∑ j:Fin m,b' j=((d+1:a4):a3):=by
    have h1:∑ j:Fin m,b' j=∑ i∈xJ,b i :=
     M8 (fun j _=>(eI j).1) (fun j _=>(eI j).2)
      (fun j1 _ j2 _ h=>eI.injective (aS.ext h))
      (fun i hi=>⟨eI.symm ⟨i,hi⟩,c6 _,by simp⟩) (fun _ _=>rfl)
    rw[h1,<-hb_sum]
    refine J9 (y7 xJ) fun i _ hi=>?_
    exact C5 (F3.mp (by simpa[xJ] using hi)) (d2 _)
   let gj:Fin m->a3->a3:=fun j s=>|d4 (b3*a5 (b' j)*s)|^(1/b' j)
   have hp_ge2:∀ j:Fin m,2<=1/b' j:=fun j=>by
    rw[le_div_iff₀ (vW j)];linarith [hb'_le j]
   have hgj_cont:∀ j:Fin m,d7 (gj j):=fun j =>
    ((Y0.comp (continuous_const.mul i8)).abs).rpow_const fun _=>Or.inr (by linarith [hp_ge2 j])
   have hgj_nn:∀ j s,0<=gj j s:=fun j s=>C0 (f4 _) _
   have yY:∀ j:Fin m,d8 (gj j) ∧
     ∫ s:a3,gj j s=(a5 (b' j))⁻¹*∫ u:a3,|d4 (b3*u)|^(1/b' j):=fun j=>by
    have hs_pos:0<a5 (b' j):=e5.mpr (vW j)
    have hball:=(H5 (hp_ge2 j)).1
    have yC:gj j=fun s=>(fun u:a3=>|d4 (b3*u)|^(1/b' j)) (a5 (b' j)*s):=by
     ext s;dsimp only[gj];congr 2;ring
    rw[yC]
    refine ⟨hball.comp_mul_left' hs_pos.ne',?_⟩
    rw[Measure.integral_comp_mul_left (fun u:a3=>|d4 (b3*u)|^(1/b' j)) (a5 (b' j)),
     g8 (x3.mpr hs_pos),l3]
   have hBL:=iH hF' gj hgj_cont hgj_nn (fun j=>(yY j).1)
   have yD:∀ t:E (d+1),
     |∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)|=∏ j:Fin m,(gj j ⟪v' j,t⟫)^(b' j):=fun t=>by
    rw[Finset.abs_prod]
    have wG:∏ i:Fin n,|d4 (b3*⟪b8 U i,t⟫)| =
      ∏ i∈xJ,|d4 (b3*⟪b8 U i,t⟫)|:=by
     rw[<-uO (y7 xJ)]
     intro i _ hi
     have hb0:‖b8 U i‖^2=0:=C5 (F3.mp (by simpa[xJ,b] using hi)) (d2 _)
     have hr0:b8 U i=0:=aP.mp (O7.mp hb0)
     simp[hr0]
    rw[wG]
    refine pK (fun i hi=>eI.symm ⟨i,hi⟩) (fun _ _=>c6 _)
     (fun i1 h1 i2 h2 h=>C7 aS.val (eI.symm.injective h))
     (fun j _=>⟨(eI j).1,(eI j).2,by simp⟩) fun i hi=>?_
    set j:=eI.symm ⟨i,hi⟩
    have hij:(eI j).1=i:=by simp[j]
    dsimp only[gj,v']
    rw[hij,d9,<-v3 (f4 _),one_div_mul_cancel (vW j).ne',sU]
    congr 2
    have hne:a5 (b' j)≠0:=(e5.mpr (vW j)).ne'
    field_simp[hne]
   have hfac_le:∀ j:Fin m,(∫ s:a3,gj j s)^(b' j)<=(a5 2)^(b' j):=fun j=>by
    rw[(yY j).2]
    refine D9 (c7 (hG.mpr (g9 _)) (integral_nonneg fun u=>C0 (f4 (d4 (b3*u))) _)) ?_ (vW j).le
    have hball:=(H5 (hp_ge2 j)).2.1
    calc
     (a5 (b' j))⁻¹*∫ u:a3,|d4 (b3*u)|^(1/b' j)
      ≤ (a5 (b' j))⁻¹*a5 (2/(1/b' j)):=b5 hball (by positivity)
     _=a5 2:=by
       rw[show 2/(1/b' j)=2*b' j by field_simp[(vW j).ne'],E2 K7,s4 (a5 2),<-mul_assoc,inv_mul_cancel₀ (e5.mpr (vW j)).ne',one_mul]
   have hprod_bound:∏ j:Fin m,(∫ s:a3,gj j s)^(b' j)<=a5 (2^(d+1)):=by
    calc
     ∏ j:Fin m,(∫ s:a3,gj j s)^(b' j)
      ≤ ∏ j:Fin m,(a5 2)^(b' j) :=
       C8 (fun j _=>C0 (integral_nonneg (hgj_nn j)) _) (fun j _=>hfac_le j)
     _=(a5 2)^(∑ j:Fin m,b' j):=(dV (e5.mpr L3) _ _).symm
     _=(a5 2)^((d+1:a4):a3):=by rw[hb'_sum]
     _=a5 (2^(d+1)):=by
        rw[D8,<-v3 K7,D8,<-K3,<-v3 K7]
        congr 1;ring
   have yQ:d8 (fun t:E (d+1)=>∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)):=by
    have hcont:d7 (fun t:E (d+1)=>∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)):=by
     refine W0 _ fun i _=>Y0.comp (continuous_const.mul (continuous_const.inner i8))
    refine ⟨hcont.aestronglyMeasurable,?_⟩
    have heq:∫⁻ t:E (d+1),‖∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)‖ₑ =
      ∫⁻ t:E (d+1),a9 (∏ j:Fin m,(gj j ⟪v' j,t⟫)^(b' j)):=by
     refine bW fun t=>?_
     rw[<-ofReal_norm_eq_enorm,d3,yD t]
    rw[hasFiniteIntegral_iff_enorm,heq]
    exact r4 (f8 hBL (n4 hprod_bound)) H4
   have hfour_vol:=aG rfl f U wY yQ
   have hV_le_prod:d6 f<=∏ j:Fin m,(∫ s:a3,gj j s)^(b' j):=by
    have h1:d6 f<=∫ t:E (d+1),|∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)|:=by
     rw[hfour_vol];exact bL yQ yQ.abs fun t=>le_abs_self _
    have h2:a9 (∫ t:E (d+1),|∏ i:Fin n,d4 (b3*⟪b8 U i,t⟫)|) ≤
      a9 (∏ j:Fin m,(∫ s:a3,gj j s)^(b' j)):=by
     rw[j4 yQ.abs (cR _ fun _=>f4 _)]
     simp_rw[yD]
     exact hBL
    have hnn:0<=∏ j:Fin m,(∫ s:a3,gj j s)^(b' j) :=
     mC fun j _=>C0 (integral_nonneg (hgj_nn j)) _
    have h3:=(dP hnn).mp h2
    exact f8 h1 h3
   have hV_le_W:d6 f<=c3 n k:=by rw[hW_eq];exact f8 hV_le_prod hprod_bound
   have zF:d5 f<=l7 n k:=by
    rw[<-r3 f,m9];exact n4 hV_le_W
   refine ⟨zF,⟨fun heq=>?_,fun hbal=>n2 hk hkn f hbal⟩⟩
   have hV_eq_W:d6 f=a5 (2^(d+1)):=by
    have h1:d6 f=c3 n k:=by
     unfold d6;rw[heq,m9,m1 zX.le]
    rwa[hW_eq] at h1
   have hprod_eq_W:∏ j:Fin m,(∫ s:a3,gj j s)^(b' j)=∏ j:Fin m,(a5 2)^(b' j):=by
    have h1:∏ j:Fin m,(a5 2)^(b' j)=a5 (2^(d+1)):=by
     rw[<-dV (e5.mpr L3),hb'_sum,
      D8,<-v3 K7,D8,<-K3,<-v3 K7]
     congr 1;ring
    linarith
   have zM:∀ j:Fin m,b' j=1/2:=fun j=>by
    by_contra hne
    have hlt_half:b' j<1/2:=k7 (hb'_le j) hne
    have hp_gt2:2<1/b' j:=by rw[lt_div_iff₀ (vW j)];linarith
    have hball_lt:(∫ u:a3,|d4 (b3*u)|^(1/b' j))<a5 (2/(1/b' j)) :=
     k7 (H5 (hp_ge2 j)).2.1
      (fun he=>hp_gt2.ne' ((H5 (hp_ge2 j)).2.2.mp he))
    have hfac_lt:(∫ s:a3,gj j s)^(b' j)<(a5 2)^(b' j):=by
     rw[(yY j).2]
     refine Real.rpow_lt_rpow (c7 (hG.mpr (g9 _)) (integral_nonneg fun u=>C0 (f4 (d4 (b3*u))) _)) ?_ (vW j)
     calc
      (a5 (b' j))⁻¹*∫ u:a3,|d4 (b3*u)|^(1/b' j)
       < (a5 (b' j))⁻¹*a5 (2/(1/b' j)) :=
        D6 hball_lt (x3.mpr (e5.mpr (vW j)))
      _=a5 2:=by
        rw[show 2/(1/b' j)=2*b' j by field_simp[(vW j).ne'],E2 K7,s4 (a5 2),<-mul_assoc,inv_mul_cancel₀ (e5.mpr (vW j)).ne',one_mul]
    have hprod_lt:∏ j':Fin m,(∫ s:a3,gj j' s)^(b' j')<∏ j':Fin m,(a5 2)^(b' j'):=by
     rw[<-N4 b4 _ (c6 j),
      <-N4 b4 _ (c6 j)]
     have zN:∏ j'∈b4.erase j,(∫ s:a3,gj j' s)^(b' j') ≤
       ∏ j'∈b4.erase j,(a5 2)^(b' j') :=
      C8 (fun j' _=>C0 (integral_nonneg (hgj_nn j')) _) (fun j' _=>hfac_le j')
     have yP:0<∏ j'∈b4.erase j,(a5 2)^(b' j') :=
      z5 fun j' _=>k8 (e5.mpr L3) _
     have hgj_nn':0<=(∫ s:a3,gj j s)^(b' j):=C0 (integral_nonneg (hgj_nn j)) _
     exact r4 (b5 zN hgj_nn') (L4 hfac_lt yP)
    linarith
   have ha_01:∀ i:Fin n,‖b8 f i‖^2=1∨‖b8 f i‖^2=1/2:=fun i=>by
    by_cases hi:i∈xJ
    ·right
     have zH:b i=1/2:=by
      have:=zM (eI.symm ⟨i,hi⟩);simpa[b'] using this
     dsimp only[b] at zH;linarith [xS i]
    ·left
     have hb0:b i=0:=C5 (F3.mp (by simpa[xJ] using hi)) (d2 _)
     dsimp only[b] at hb0;linarith [xS i]
   have hcard_Ipos:xJ.card=2*(d+1):=by
    have hsum_half:∑ j:Fin m,b' j=(m:a3)*(1/2):=by
     simp_rw[zM,x4,L6,s6,K2]
    have hm_eq:(m:a3)=2*((d+1:a4):a3):=by linarith
    exact_mod_cast hm_eq
   have yF:∀ i:Fin n,‖b8 f i‖^2=1/((n/k:a4):a3)∨‖b8 f i‖^2=1/((n/k+1:a4):a3):=by
    rcases eq_or_lt_of_le hn2k with h2k | hlt
    ·have xK:n/k=2:=by rw[h2k];exact Nat.mul_div_left 2 (by omega)
     have hIpos_all:xJ=b4:=Finset.eq_univ_of_card xJ (by rw[s6,hcard_Ipos];omega)
     intro i;left;rw[xK]
     have hi:i∈xJ:=by rw[hIpos_all];exact c6 i
     have zH:b i=1/2:=by have:=zM (eI.symm ⟨i,hi⟩);simpa[b'] using this
     dsimp only[b] at zH;push_cast;linarith [xS i]
    ·have xK:n/k=1:=by
      have h1:1<=n/k:=(A7 (by omega)).mpr (by omega)
      have h2:n/k<2:=(I0 (by omega)).mpr hlt
      omega
     intro i;rw[xK];simp only[Nat.cast_one,div_one,Nat.reduceAdd,Nat.cast_ofNat];exact ha_01 i
   have zJ:(∏ i:Fin n,(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2))=c3 n k:=by
    rw[hW_eq]
    have xV:∏ i:Fin n,(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2) =
      ∏ i∈xJ,(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2):=by
     rw[<-uO (y7 xJ)]
     intro i _ hi
     have hb0:b i=0:=C5 (F3.mp (by simpa[xJ] using hi)) (d2 _)
     have ha1:‖b8 f i‖^2=1:=by dsimp only[b] at hb0;linarith [xS i]
     rw[ha1,Real.one_rpow]
    rw[xV]
    have hterm:∀ i∈xJ,(‖b8 f i‖^2)^(-(‖b8 f i‖^2)/2)=(2:a3)^(1/4:a3):=fun i hi=>by
     have zH:b i=1/2:=by have:=zM (eI.symm ⟨i,hi⟩);simpa[b'] using this
     have ha_half:‖b8 f i‖^2=1/2:=by dsimp only[b] at zH;linarith [xS i]
     rw[ha_half,dI,aN K7,<-E3 K7]
     congr 1;norm_num
    rw[x7 rfl hterm,U9,hcard_Ipos,<-K3,
     <-v3 K7,D8,<-K3,<-v3 K7]
    congr 1;push_cast;ring
   refine r7 hk hkn f yF ?_
   rw[heq,m9,<-zJ]
end
end CubeProof
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30144.main := by
  intro n k hk hkn
  obtain ⟨f0, _, hf0⟩ := CubeProof.P9 hk hkn
  refine ⟨⟨f0, hf0⟩, fun f => ?_⟩
  by_cases h2k : 2 * k ≤ n
  · exact CubeProof.lQ k hk n h2k f
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    exact CubeProof.kO d k hk (by omega) f
