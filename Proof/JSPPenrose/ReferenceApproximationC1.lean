module

public import JSPPenrose.NormalizedCoefficientBounds
public import JSPPenrose.LinearAffineDivergence
public import JSPPenrose.DivergenceFreeGradientExcess
public import JSPPenrose.AffineDivergenceFreeApproximation
public import JSPPenrose.GeometricExcessC2
public import JSPPenrose.CampanatoGradientHolder
public import JSPPenrose.UniformPrincipalSourceHolder

/-!
A continuous scalar represented by a W12 graph is C1 for a symmetric
positive Holder coefficient when its forcing has uniform divergence-free
local approximations. The affine normalization and excess estimates
retain the scalar and its original weak equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 900000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private theorem affine_pullback_ae (linear : SpatialPoint ≃L[ℝ] SpatialPoint)
    (center : SpatialPoint) (region : Set SpatialPoint) {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (linearAffineHomeomorph linear center '' region)] second) :
    first ∘ linearAffineHomeomorph linear center =ᵐ[volume.restrict region]
      second ∘ linearAffineHomeomorph linear center := by
  have mapped : first =ᵐ[(volume.restrict region).map (linearAffineHomeomorph linear center)] second := by
    rw [map_restrict_linearAffineHomeomorph]
    exact Measure.ae_smul_measure hequal _
  exact (linearAffineHomeomorph linear center).toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp mapped

private theorem restrict_affine_equation
    (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (center : SpatialPoint)
    {domain region : Set SpatialPoint} (hdomain : MeasurableSet domain) (hregion : IsOpen region)
    (hsubset : linearAffineHomeomorph linear center '' region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict domain))
    (hflux : flux =ᵐ[volume.restrict domain] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 domain,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb domain) index.succ)) = 0) :
    ∃ transformed : H1amb region,
      ∃ transformedFlux transformedForcing : Lp SpatialPoint 2 (volume.restrict region),
        transformed ∈ W12 region ∧
        ((transformed 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          (graph 0 : SpatialPoint → ℝ) ∘ linearAffineHomeomorph linear center) ∧
        (transformedForcing =ᵐ[volume.restrict region]
          fun point => linear.symm (forcing (linearAffineHomeomorph linear center point))) ∧
        (transformedFlux =ᵐ[volume.restrict region] (fun point =>
          linearAffineCoefficient linear center coefficient point
            (vectorOfClasses (fun index => transformed index.succ) point) - transformedForcing point)) ∧
        ∀ test : H01 region,
          inner ℝ transformedFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  let image := linearAffineHomeomorph linear center '' region
  have himageOpen : IsOpen image := (linearAffineHomeomorph linear center).isOpenMap region hregion
  let restricted := localGraphRestriction hdomain image graph
  have hrestricted := localGraphRestriction_mem_W12 hdomain himageOpen.measurableSet hsubset graph hgraph
  have hcomponents := localGraphRestriction_ae hdomain himageOpen.measurableSet hsubset graph
  have hfluxMem := (Lp.memLp flux).mono_measure (Measure.restrict_mono hsubset le_rfl)
  have hforcingMem := (Lp.memLp forcing).mono_measure (Measure.restrict_mono hsubset le_rfl)
  let restrictedFlux := hfluxMem.toLp flux
  let restrictedForcing := hforcingMem.toLp forcing
  have hrestrictedFlux : restrictedFlux =ᵐ[volume.restrict image] fun point =>
      coefficient point (vectorOfClasses (fun index => restricted index.succ) point) -
        restrictedForcing point := by
    filter_upwards [hfluxMem.coeFn_toLp, hforcingMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hflux,
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun index => graph index.succ)),
      vectorOfClasses_ae (fun index => restricted index.succ),
      ae_all_iff.mpr (fun index : SpatialIndex => hcomponents index.succ)]
      with point hnewFlux hnewForcing hformula hold hnew hentries
    have hvector : vectorOfClasses (fun index => restricted index.succ) point =
        vectorOfClasses (fun index => graph index.succ) point := by
      rw [hnew, hold]
      ext index
      exact hentries index
    rw [hnewFlux, hnewForcing, hvector, hformula]
  have hrestrictedWeak : ∀ test : H01 image,
      inner ℝ restrictedFlux (vectorOfClasses (fun index => (test : H1amb image) index.succ)) = 0 := by
    apply vector_flux_equation_of_test_functions restrictedFlux
    intro test htest
    calc
      _ = ∫ point in image, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [hfluxMem.coeFn_toLp] with point hpoint
        rw [hpoint]
      _ = ∫ point in domain, inner ℝ (flux point) (gradient test point) := by
        have hzero (point : SpatialPoint) (hpoint : point ∉ image) :
            inner ℝ (flux point) (gradient test point) = 0 := by
          have hderivative := fderiv_of_notMem_tsupport ℝ (fun h => hpoint (htest.2.2 h))
          simp only [gradient, hderivative, map_zero, inner_zero_right]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
          setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun point hpoint => hzero point (fun h => hpoint (hsubset h)))]
      _ = 0 := vector_flux_test_identity flux hweak test (htest.mono hsubset)
  obtain ⟨transformed, newFlux, newForcing, hmem, hvalue, _, _, hforcing, hformula, hnewWeak⟩ :=
    exists_linear_affine_divergence_solution linear center region hregion restricted hrestricted
      coefficient restrictedFlux restrictedForcing hrestrictedFlux hrestrictedWeak
  refine ⟨transformed, newFlux, newForcing, hmem, ?_, ?_, hformula, hnewWeak⟩
  · exact hvalue.trans (affine_pullback_ae linear center region (hcomponents 0))
  · have hsource : restrictedForcing =ᵐ[volume.restrict image] forcing := hforcingMem.coeFn_toLp
    have hpulled : (restrictedForcing : SpatialPoint → SpatialPoint) ∘ linearAffineHomeomorph linear center
        =ᵐ[volume.restrict region] (forcing : SpatialPoint → SpatialPoint) ∘
          linearAffineHomeomorph linear center := by
      have mapped : (restrictedForcing : SpatialPoint → SpatialPoint)
          =ᵐ[(volume.restrict region).map (linearAffineHomeomorph linear center)]
          (forcing : SpatialPoint → SpatialPoint) := by
        rw [map_restrict_linearAffineHomeomorph]
        exact Measure.ae_smul_measure hsource _
      exact (linearAffineHomeomorph linear center).toMeasurableEquiv.measurableEmbedding.ae_map_iff.mp mapped
    exact hforcing.trans (hpulled.mono fun point hpoint => congrArg linear.symm hpoint)

theorem exists_holder_gradient_neighborhood_of_reference_approximation
    (center : SpatialPoint) (radius : ℝ) (point : SpatialPoint)
    (hpoint : point ∈ ball center radius)
    (scalar : SpatialPoint → ℝ) (hscalar : ContinuousOn scalar (ball center radius))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0)
    (hsymmetric : ∀ point ∈ ball center radius,
      (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (coefficientConstant sourceConstant exponent : ℝ≥0) (hexponent : 0 < exponent)
    (hcoefficientHolder : HolderOnWith coefficientConstant exponent coefficient (ball center radius))
    (hsourceApproximation : ∀ current ∈ ball center radius, ∀ currentRadius : ℝ, 0 < currentRadius →
      ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
        (∀ test : H01 (ball center radius),
          inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
        ∀ᵐ other ∂volume.restrict (ball center radius), other ∈ ball current currentRadius →
          ‖forcing other - reference other‖ ≤ (sourceConstant : ℝ) * currentRadius ^ (exponent : ℝ)) :
    ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      neighborhood ⊆ ball center radius ∧ ContDiffOn ℝ 1 scalar neighborhood ∧
      ∃ constant exponent : ℝ≥0, 0 < exponent ∧
        HolderOnWith constant exponent (gradient scalar) neighborhood := by
  classical
  have hcontinuous : ContinuousAt coefficient point :=
    (hcoefficientHolder.continuousOn hexponent).continuousAt (isOpen_ball.mem_nhds hpoint)
  obtain ⟨linear, normalizedRadius, hnormalizedRadius, _, _, hnormalized⟩ :=
    exists_normalized_coefficient_bounds coefficient point (ball center radius) isOpen_ball
      hpoint hcontinuous hsymmetric ellipticity hellipticity hcoercive
  obtain ⟨middleRadius, hmiddleRadius, rfl⟩ : ∃ middleRadius : ℝ,
      0 < middleRadius ∧ normalizedRadius = 2 * middleRadius :=
    ⟨normalizedRadius / 2, half_pos hnormalizedRadius, by ring⟩
  let transform := linearAffineHomeomorph linear point
  let region := ball (0 : SpatialPoint) (2 * middleRadius)
  have himage : transform '' region ⊆ ball center radius := by
    rintro _ ⟨other, hother, rfl⟩
    exact (hnormalized other hother).1
  obtain ⟨transformed, transformedFlux, transformedForcing, htransformed, htransformedValue,
      htransformedForcing, htransformedFlux, htransformedWeak⟩ :=
    restrict_affine_equation linear point isOpen_ball.measurableSet isOpen_ball himage
      graph hgraph coefficient flux forcing hflux hweak
  have hvalues : (transformed 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      scalar ∘ transform :=
    htransformedValue.trans (affine_pullback_ae linear point region
      (ae_restrict_of_ae_restrict_of_subset himage hvalue))
  let matrixCoefficient : TensorField := fun other =>
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).symm
      (linearAffineCoefficient linear point coefficient other)
  have hmatrix (other : SpatialPoint) : Elliptic.matrixCLM (matrixCoefficient other) =
      linearAffineCoefficient linear point coefficient other :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).apply_symm_apply _
  have hfluxValue : transformedFlux =ᵐ[volume.restrict region] fun other =>
      Elliptic.matrixCLM (matrixCoefficient other)
        (vectorOfClasses (fun index => transformed index.succ) other) - transformedForcing other := by
    simpa only [hmatrix] using htransformedFlux
  let normalizedCoefficientConstant : ℝ≥0 :=
    ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ 2 * coefficientConstant *
      ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ (exponent : ℝ)
  let normalizedSourceConstant : ℝ :=
    ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ * (sourceConstant : ℝ) *
      (‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖ + 1) ^ (exponent : ℝ)
  have hzeroSource : HolderOnWith (0 : ℝ≥0) exponent
      (fun _ : SpatialPoint => (0 : SpatialPoint)) (transform '' region) :=
    (HolderWith.const (C := (0 : ℝ≥0)) (r := exponent)).holderOnWith _
  have hnormalizedHolder := (linearAffine_holder_bounds linear point region coefficient
    (fun _ : SpatialPoint => (0 : SpatialPoint)) coefficientConstant 0 exponent
      (hcoefficientHolder.mono himage) hzeroSource).1
  have hnormalizedApproximation := affine_divergence_free_approximations linear point
    (ball center radius) region isOpen_ball isOpen_ball himage forcing transformedForcing
    htransformedForcing sourceConstant exponent sourceConstant.coe_nonneg exponent.coe_nonneg hsourceApproximation
  have hmatrices : ∀ other ∈ region,
      (∀ row column, |matrixCoefficient other row column| ≤ (2 : ℝ)) ∧
      (∀ row column, |matrixCoefficient other row column -
        (1 : CovariantTensor) row column| ≤ (1 / 6 : ℝ)) ∧
      (∀ vector : SpatialPoint, (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM (matrixCoefficient other) vector) vector) ∧
      ‖Elliptic.matrixCLM (matrixCoefficient other)‖ ≤ (2 : ℝ) ∧
      (Elliptic.matrixCLM (matrixCoefficient other) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    intro other hother
    obtain ⟨_, hsymmetric, _, hcoercive, hnorm, hentries, hdifference⟩ := hnormalized other hother
    refine ⟨hentries, ?_, ?_, ?_, ?_⟩
    · intro row column
      simpa only [Pi.sub_apply] using! hdifference row column
    · simpa only [hmatrix] using hcoercive
    · simpa only [hmatrix] using hnorm
    · simpa only [hmatrix] using hsymmetric
  obtain ⟨scale, hscale, hscaleSmall, rate, hrate, hrateSmall, holderExponent,
      hholderExponent, hpower, excessBound, hexcessBound, hexcess⟩ :=
    CompactFlatHessian.exists_uniform_gradient_excess_of_divergence_free_approximation
      (I := Unit) (0 : SpatialPoint) middleRadius hmiddleRadius
      (fun _ => transformed) (fun _ => htransformed) matrixCoefficient
      (fun _ => transformedFlux) (fun _ => transformedForcing)
      (fun _ => hfluxValue) (fun _ => htransformedWeak)
      (1 / 2) 2 normalizedCoefficientConstant normalizedSourceConstant exponent
      (by norm_num) (by norm_num)
      normalizedCoefficientConstant.coe_nonneg (by dsimp [normalizedSourceConstant]; positivity)
      (by exact_mod_cast hexponent) hmatrices
      (by
        intro first hfirst second hsecond
        simpa only [hmatrix, dist_eq_norm] using hnormalizedHolder.dist_le hfirst hsecond)
      (by
        intro _ current hcurrent currentRadius hcurrentRadius hcurrentRadiusUpper
        apply hnormalizedApproximation current ?_ currentRadius hcurrentRadius ?_
        · exact ball_subset_ball (by linarith : middleRadius ≤ 2 * middleRadius) hcurrent
        · intro other hother
          apply mem_ball.mpr
          have htriangle := dist_triangle other current 0
          have hfirst : dist other current < currentRadius := hother
          have hsecond : dist current 0 < middleRadius := hcurrent
          change dist other 0 < 2 * middleRadius
          linarith)

  let smallRegion := ball (0 : SpatialPoint) ((1 - scale) * middleRadius / 2)
  have hsmallPositive : 0 < (1 - scale) * middleRadius / 2 :=
    div_pos (mul_pos (sub_pos.mpr hscaleSmall) hmiddleRadius) (by norm_num)
  have hscalarPull : ContinuousOn (scalar ∘ transform) region :=
    hscalar.comp transform.continuous.continuousOn
      (fun other hother => himage ⟨other, hother, rfl⟩)
  obtain ⟨hpulledC1, hpulledHolder⟩ :=
    Campanato.gradient_holder_of_graph_geometric_excess (0 : SpatialPoint)
      middleRadius scale rate excessBound holderExponent hmiddleRadius hscale hscaleSmall
      hrate hrateSmall hexcessBound hholderExponent hpower
      (scalar ∘ transform) hscalarPull transformed htransformed hvalues (hexcess ())
  let neighborhood := transform '' smallRegion
  have hneighborhood : IsOpen neighborhood := transform.isOpenMap _ isOpen_ball
  have hpointNeighborhood : point ∈ neighborhood := by
    refine ⟨0, mem_ball_self hsmallPositive, ?_⟩
    simp only [transform, linearAffineHomeomorph_apply, map_zero, zero_add]
  have hinverse : ContDiff ℝ 1 (transform.symm : SpatialPoint → SpatialPoint) := by
    change ContDiff ℝ 1 (fun other => linear.symm (other - point))
    exact linear.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hresult : ContDiffOn ℝ 1 scalar neighborhood := by
    have hcompose : ContDiffOn ℝ 1 ((scalar ∘ transform) ∘ transform.symm) neighborhood :=
      hpulledC1.comp hinverse.contDiffOn (by
        rintro _ ⟨other, hother, rfl⟩
        simpa only [transform.symm_apply_apply] using hother)
    apply hcompose.congr
    intro other _
    simp only [Function.comp_apply, transform.apply_symm_apply]
  have hsmallSubset : smallRegion ⊆ region := by
    apply ball_subset_ball
    nlinarith [mul_pos hscale hmiddleRadius]
  have hsubset : neighborhood ⊆ ball center radius :=
    (image_mono hsmallSubset).trans himage
  have hinverseDerivative (other : SpatialPoint) :
      HasFDerivAt (transform.symm : SpatialPoint → SpatialPoint)
        (linear.symm : SpatialPoint →L[ℝ] SpatialPoint) other := by
    change HasFDerivAt (fun value => linear.symm (value - point)) _ other
    exact ((linear.symm : SpatialPoint →L[ℝ] SpatialPoint).hasFDerivAt.comp other
      ((hasFDerivAt_id other).sub_const point)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
  have hderivative (other : SpatialPoint) (hother : other ∈ neighborhood) :
      fderiv ℝ scalar other =
        (fderiv ℝ (scalar ∘ transform) (transform.symm other)).comp
          (linear.symm : SpatialPoint →L[ℝ] SpatialPoint) := by
    have hinside : transform.symm other ∈ smallRegion := by
      rcases hother with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hpulled := (hpulledC1.contDiffAt (isOpen_ball.mem_nhds hinside)).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hcompose := hpulled.hasFDerivAt.comp other (hinverseDerivative other)
    have hequal : (scalar ∘ transform) ∘ transform.symm = scalar := by
      funext value
      simp only [Function.comp_apply, transform.apply_symm_apply]
    rw [hequal] at hcompose
    exact hcompose.fderiv
  let pulledConstant := Real.toNNReal
    (2 * (Real.sqrt ((scale ^ 3)⁻¹) * excessBound / (1 - rate)) /
      (scale * (1 - scale) * middleRadius) ^ holderExponent)
  let exponent := Real.toNNReal holderExponent
  let inverseNorm := ‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊
  let constant := pulledConstant * inverseNorm ^ (exponent : ℝ) * inverseNorm
  have hexponentPositive : 0 < exponent := Real.toNNReal_pos.mpr hholderExponent
  have hbound : ∀ first ∈ neighborhood, ∀ second ∈ neighborhood,
      dist (gradient scalar first) (gradient scalar second) ≤
        (constant : ℝ) * dist first second ^ (exponent : ℝ) := by
    intro first hfirst second hsecond
    have hfirstInside : transform.symm first ∈ smallRegion := by
      rcases hfirst with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hsecondInside : transform.symm second ∈ smallRegion := by
      rcases hsecond with ⟨value, hvalue, rfl⟩
      simpa only [transform.symm_apply_apply] using hvalue
    have hpulledBound : dist (gradient (scalar ∘ transform) (transform.symm first))
        (gradient (scalar ∘ transform) (transform.symm second)) ≤
          (pulledConstant : ℝ) * dist (transform.symm first) (transform.symm second) ^ (exponent : ℝ) :=
      hpulledHolder.dist_le hfirstInside hsecondInside
    have hinverseBound : dist (transform.symm first) (transform.symm second) ≤
        (inverseNorm : ℝ) * dist first second := by
      change dist (linear.symm (first - point)) (linear.symm (second - point)) ≤ _
      have hsub : (first - point) - (second - point) = first - second := by abel
      simpa only [dist_eq_norm, hsub] using!
        (linear.symm : SpatialPoint →L[ℝ] SpatialPoint).dist_le_opNorm (first - point) (second - point)
    have hpowerBound := Real.rpow_le_rpow dist_nonneg hinverseBound exponent.coe_nonneg
    calc
      dist (gradient scalar first) (gradient scalar second) =
          ‖fderiv ℝ scalar first - fderiv ℝ scalar second‖ := by
        rw [dist_eq_norm, CompactFlatHessian.norm_gradient_sub_eq_norm_fderiv_sub]
      _ = ‖(fderiv ℝ (scalar ∘ transform) (transform.symm first) -
          fderiv ℝ (scalar ∘ transform) (transform.symm second)).comp
            (linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖ := by
        rw [hderivative first hfirst, hderivative second hsecond, ← ContinuousLinearMap.sub_comp]
      _ ≤ ‖fderiv ℝ (scalar ∘ transform) (transform.symm first) -
          fderiv ℝ (scalar ∘ transform) (transform.symm second)‖ * (inverseNorm : ℝ) :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ = dist (gradient (scalar ∘ transform) (transform.symm first))
          (gradient (scalar ∘ transform) (transform.symm second)) * (inverseNorm : ℝ) := by
        rw [dist_eq_norm, CompactFlatHessian.norm_gradient_sub_eq_norm_fderiv_sub]
      _ ≤ ((pulledConstant : ℝ) *
          dist (transform.symm first) (transform.symm second) ^ (exponent : ℝ)) * (inverseNorm : ℝ) :=
        mul_le_mul_of_nonneg_right hpulledBound inverseNorm.coe_nonneg
      _ ≤ ((pulledConstant : ℝ) *
          ((inverseNorm : ℝ) * dist first second) ^ (exponent : ℝ)) * (inverseNorm : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowerBound pulledConstant.coe_nonneg) inverseNorm.coe_nonneg
      _ = (constant : ℝ) * dist first second ^ (exponent : ℝ) := by
        rw [Real.mul_rpow inverseNorm.coe_nonneg dist_nonneg]
        simp only [constant, NNReal.coe_mul, NNReal.coe_rpow]
        ring
  have hholder : HolderOnWith constant exponent (gradient scalar) neighborhood := by
    simpa only [Real.toNNReal_coe] using
      (CompactFlatHessian.holderOnWith_of_real_distance_bound
        (constant : ℝ) constant.coe_nonneg exponent hbound)
  exact ⟨neighborhood, hneighborhood, hpointNeighborhood, hsubset, hresult,
    constant, exponent, hexponentPositive, hholder⟩

end

end JSPPenrose.NonlinearEvans
