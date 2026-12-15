module
public import RealChartResidualCorrection
public import EllipticPdes.Sobolev.WeakDerivClassical
public import JSPPenrose.ScalarSourceL2Bound
public import JSPPenrose.NonlinearEvansEnergy

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Metric Set TopologicalSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans
open scoped ENNReal ContDiff

private theorem gradCLM_coordinates (T : SpatialPoint → SpatialPoint →L[ℝ] ℝ) :
    gradCLM (fun i x => T x (EuclideanSpace.single i 1)) = T := by
  funext x
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact gradCLM_apply_single (fun i x => T x (EuclideanSpace.single i 1)) x i

/-- Subtract the screened solution with its Fourier scale. All signs are for
the convention principalValue = minus the coefficient-weighted Hessian trace. -/
theorem RealChartCorrection.signed_remainder {center : SpatialPoint} {r ε S : ℝ}
    {U : Set SpatialPoint} (hU : IsOpen U) (hI : closedBall center r ⊆ U)
    {w χ s : SpatialPoint → ℝ} (hw : ContDiffOn ℝ 2 w U) (d : SpatialPoint)
    (hs : ∀ x ∈ ball center r, |s x|≤S)
    (hc : RealChartCorrection (closedBall center r) d χ (fun x =>
      principalValue (fun y => axialPrincipalMatrix (χ y) d) w x - s x) ε) :
    let c := ((2*Real.pi)^2 : ℝ)⁻¹
    let Q : Opens SpatialPoint := ⟨ball center r,isOpen_ball⟩
    ∃ (q correction : SpatialPoint → ℝ) (first : Fin 3 → SpatialPoint → ℝ)
      (second : Fin 3 → SpatialPoint → SpatialPoint →L[ℝ] ℝ),
      q = (fun x => w x - c*correction x) ∧ Continuous correction ∧ ContinuousOn q Q ∧
      (∀ x, |correction x|≤ε) ∧ (∀ x, |q x - w x| ≤ c*ε) ∧
      EllipticPdes.HasWeakFDerivOn Q q (gradCLM first) volume ∧
      (∀ j, EllipticPdes.HasWeakFDerivOn Q (first j) (second j) volume) ∧
      (∀ j, MemLp (first j) 2 (volume.restrict (Q : Set SpatialPoint))) ∧
      (∀ j i, MemLp (fun x => second j x (EuclideanSpace.single i 1)) 2
        (volume.restrict (Q : Set SpatialPoint))) ∧
      (∃ graph : H1amb (Q : Set SpatialPoint), graph ∈ W12 (Q : Set SpatialPoint) ∧
        ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (Q : Set SpatialPoint)] q) ∧
        (∀ j, (graph j.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (Q : Set SpatialPoint)] first j) ∧
        ∀ D : ℝ, (∫ x in closedBall center r, ‖gradient w x‖^2) ≤ D →
          let L := Real.sqrt D + c*((2*Real.pi)*ε)
          (∀ j : Fin 3, ‖graph j.succ‖ ≤ L) ∧ ‖vectorOfClasses (fun j => graph j.succ)‖ ≤ 2*L) ∧
      (∀ᵐ x ∂volume.restrict (Q : Set SpatialPoint),
        -(∑ i, ∑ j, axialPrincipalMatrix (χ x) d i j * second j x (EuclideanSpace.single i 1)) =
          s x + correction x) ∧
      (∀ x ∈ Q, |s x + correction x| ≤ S + ε) := by
  intro c Q
  obtain ⟨v,V,H,hv,hsize,hV,hweak,hweak2,_,hEq⟩ := hc
  let T := fun x => fderiv ℝ w x - c • gradCLM (fun i y => (V i y).re) x
  let first := fun j x => T x (EuclideanSpace.single j 1)
  let second := fun j x => fderiv ℝ (partialD j w) x - c • gradCLM (fun i y => (H i j y).re) x
  let q := fun x => w x - c*v x
  have hqU : (Q : Set SpatialPoint) ⊆ U := ball_subset_closedBall.trans hI
  have hwm : ∀ j, ContDiffOn ℝ 1 (partialD j w) U := fun j =>
    (hw.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hQ : Q ≤ (⊤ : Opens SpatialPoint) := le_top
  have hqweak : EllipticPdes.HasWeakFDerivOn Q q (gradCLM first) volume := by
    rw [show gradCLM first = T from gradCLM_coordinates T]
    exact (EllipticPdes.hasWeakFDerivOn_fderiv
      (show ContDiffOn ℝ 1 w (Q : Set SpatialPoint) from (hw.of_le (by norm_num)).mono hqU)).sub
        ((hweak.mono hQ).const_smul c)
  have hfr (j : Fin 3) : first j = (fun x => partialD j w x - c * (V j x).re) := by
    funext x
    simp [first,T,partialD,gradCLM_apply_single]
  have hentry (x : SpatialPoint) (i j : Fin 3) : second j x (EuclideanSpace.single i 1) =
      partialD i (partialD j w) x - c*(H i j x).re := by
    simp [second,partialD,gradCLM_apply_single]
  have onBall (u : SpatialPoint → ℝ) (hu : ContinuousOn u U) :
      MemLp u 2 (volume.restrict (Q : Set SpatialPoint)) := by
    letI : IsFiniteMeasure (volume.restrict (Q : Set SpatialPoint)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    obtain ⟨bound,hbound⟩ := (isCompact_closedBall center r).exists_bound_of_continuousOn (hu.mono hI)
    exact MemLp.of_bound ((hu.mono hqU).aestronglyMeasurable isOpen_ball.measurableSet) bound
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun x hx => hbound x (ball_subset_closedBall hx))
  have partLp (z : ScreenedLaplacian.EnergySpace) :
      MemLp (fun x => c*(z x).re) 2 (volume.restrict (Q : Set SpatialPoint)) := by
    simpa only [RCLike.re_eq_complex_re] using (((Lp.memLp z).re.mono_measure Measure.restrict_le_self).const_mul c)
  have hFLp (j : Fin 3) : MemLp (first j) 2 (volume.restrict (Q : Set SpatialPoint)) := by
    rw [hfr]
    exact (onBall _ (hwm j).continuousOn).sub (partLp (V j))
  have hqLp := onBall q (hw.continuousOn.sub (continuousOn_const.mul hv.continuousOn))
  have hwgrad : ContinuousOn (fun x => ‖gradient w x‖^2) U := by
    simp only [gradient,LinearIsometryEquiv.norm_map]
    exact (hw.continuousOn_fderiv_of_isOpen hU (by norm_num)).norm.pow 2
  refine ⟨q,v,first,second,rfl,hv,(hw.continuousOn.mono hqU).sub (continuousOn_const.mul hv.continuousOn),
    hsize,?_,hqweak,?_,hFLp,?_,?_,?_,fun x hx => (abs_add_le _ _).trans (add_le_add (hs x hx) (hsize x))⟩
  · intro x
    have hpos : 0 ≤ c := by dsimp [c]; positivity
    simp only [q,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hsize x) hpos
  · intro j
    rw [hfr]
    exact (EllipticPdes.hasWeakFDerivOn_fderiv ((hwm j).mono hqU)).sub (((hweak2 j).mono hQ).const_smul c)
  · intro j i
    simp_rw [hentry]
    exact (onBall _ (((hwm j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).sub (partLp (H i j))
  · have hqw : HasWeakGradOn (ball center r) q first :=
      (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hqLp.locallyIntegrable (by norm_num)))
        (fun j => locallyIntegrableOn_of_locallyIntegrable_restrict ((hFLp j).locallyIntegrable (by norm_num)))).mpr hqweak
    let G : H1amb (ball center r) := WithLp.toLp 2 (Fin.cons (hqLp.toLp q) (fun j => (hFLp j).toLp (first j)))
    refine ⟨G,EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hqLp hFLp hqw,?_,?_,?_⟩
    · simpa only [G,PiLp.toLp_apply,Fin.cons_zero] using hqLp.coeFn_toLp
    · intro j
      simpa only [G,PiLp.toLp_apply,Fin.cons_succ] using (hFLp j).coeFn_toLp
    · intro D hD L
      have hcg : IntegrableOn (fun x => ‖gradient w x‖^2) (closedBall center r) :=
        (hwgrad.mono hI).integrableOn_compact (isCompact_closedBall _ _)
      have hcap : (∫ x in ball center r, ‖gradient w x‖^2) ≤ D :=
        (integral_mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
          (Eventually.of_forall fun _ => sq_nonneg _) hcg).trans hD
      have hcp : 0 ≤ c := by dsimp [c]; positivity
      have hbound (j : Fin 3) : ‖G j.succ‖ ≤ L := by
        let μ := volume.restrict (Q : Set SpatialPoint)
        have hclass := onBall _ (hwm j).continuousOn
        have hcl : ‖hclass.toLp (partialD j w)‖ ≤ Real.sqrt D := by
          have hnorm : ∀ x, |partialD j w x| ≤ ‖gradient w x‖ := fun x => by
            simpa only [gradient,LinearIsometryEquiv.norm_map,partialD,Real.norm_eq_abs,
              PiLp.norm_single,norm_one,mul_one] using (fderiv ℝ w x).le_opNorm (EuclideanSpace.single j 1)
          have hsq : ‖hclass.toLp (partialD j w)‖^2 ≤ D := by
            rw [lp_norm_sq_eq_integral_sq hclass]
            apply le_trans _ hcap
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
              (hcg.mono_set ball_subset_closedBall)
            exact Eventually.of_forall fun x => by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hnorm x) 2
          exact Real.le_sqrt_of_sq_le hsq
        have hrnorm : lpNorm (fun x => (V j x).re) 2 μ ≤ ‖V j‖ := by
          rw [← toReal_eLpNorm,Lp.norm_def]
          apply ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
          exact (eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (V j)).restrict) (fun x => Complex.abs_re_le_norm (V j x))).trans
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
        change ‖(hFLp j).toLp (first j)‖ ≤ _
        rw [Lp.norm_toLp,toReal_eLpNorm,hfr]
        change lpNorm (partialD j w - c • (fun x => (V j x).re)) 2 μ ≤ _
        apply (lpNorm_sub_le hclass (by norm_num)).trans
        rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg hcp]
        exact add_le_add (by simpa only [Lp.norm_toLp,toReal_eLpNorm] using hcl)
          (mul_le_mul_of_nonneg_left (hrnorm.trans (hV j)) hcp)
      refine ⟨hbound,?_⟩
      have hL : 0 ≤ L := (norm_nonneg _).trans (hbound 0)
      have hsum : ‖vectorOfClasses (fun j => G j.succ)‖ ^ 2 ≤ 3*L^2 := by
        rw [← real_inner_self_eq_norm_sq,vectorOfClasses_inner]
        simp only [real_inner_self_eq_norm_sq]
        exact (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hbound j) 2)).trans_eq (by simp)
      nlinarith only [hsum,hL,sq_nonneg L,norm_nonneg (vectorOfClasses (fun j => G j.succ))]
  · have hr := ae_restrict_of_ae (s := (Q : Set SpatialPoint)) hEq
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,hr] with x hx he
    have hi : x ∈ closedBall center r := ball_subset_closedBall hx
    change v x - c * _ = _ at he
    simp only [Set.indicator_of_mem hi,show 1+(χ x-1) = χ x by ring] at he
    let A := axialPrincipalMatrix (χ x) d
    have hsum :
        (∑ i, ∑ j, A i j * second j x (EuclideanSpace.single i 1)) =
        (∑ i, ∑ j, A i j * partialD i (partialD j w) x) -
          c*(∑ i, ∑ j, A i j * (H i j x).re) := by
      simp only [hentry,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    change -(∑ i, ∑ j, A i j * second j x (EuclideanSpace.single i 1)) = _
    rw [hsum]
    change v x - c*(∑ i, ∑ j, A i j * (H i j x).re) =
      -(∑ i, ∑ j, A i j * partialD i (partialD j w) x) - s x at he
    linarith only [he]

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.RealChartCorrection.signed_remainder
