module

public import JSPPenrose.InteriorScalarFirstJet
public import JSPPenrose.ScalarSourceGeometry
public import JSPPenrose.BoundarySemilinearBootstrap

/-!
An actual normalized scalar equation in a smooth interior chart gives a
uniform first-jet bound and a one-half Holder bound. Energy, source H1
control, and the fixed higher coefficient data are constructed before
the scalar unknown and its normalization scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem memLp_toLp_norm_le_of_measure_le
    {firstMeasure secondMeasure : Measure SpatialPoint} (hle : firstMeasure ≤ secondMeasure)
    {function : SpatialPoint → ℝ} (hfirst : MemLp function 2 firstMeasure)
    (hsecond : MemLp function 2 secondMeasure) :
    ‖hfirst.toLp function‖ ≤ ‖hsecond.toLp function‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hsecond.eLpNorm_ne_top (eLpNorm_mono_measure function hle)

theorem exists_interior_firstJetCoefficients_of_smooth_matrix
    (operator : FullEllipticOp 3) (matrix : TensorField) (hequal : operator.a = matrix)
    (hsmooth : ContDiff ℝ ∞ matrix) (bound : ℕ → ℝ) (hboundNonnegative : ∀ order, 0 ≤ bound order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order matrix point‖ ≤ bound order)
    (base : SpatialPoint) (radius : ℝ) :
    Nonempty (InteriorFirstJetCoefficients operator base radius) := by
  have hclassical : IsCkCoeff operator.toEllipticCoeff 2 := by
    refine {
      contDiff := ?_
      bound := bound
      bound_nonneg := hboundNonnegative
      iteratedFDeriv_bdd := ?_
    }
    · intro row column
      rw [hequal]
      exact ((tensorEntryMap row column).contDiff.comp hsmooth).of_le (by simp)
    · intro row column order _ _ point
      rw [hequal]
      apply ContinuousMultilinearMap.opNorm_le_bound (hboundNonnegative order)
      intro directions
      rw [iteratedFDeriv_tensorEntry hsmooth.contDiffAt order (by simp) directions row column]
      exact (Matrix.norm_apply_le_norm _).trans
        (((iteratedFDeriv ℝ order matrix point).le_opNorm directions).trans
          (mul_le_mul_of_nonneg_right (hbound order point) (by positivity)))
  let hweak := hclassical.toIsWkInftyCoeff
  refine ⟨{
    firstCoefficient := fun direction row column => hweak.D [direction] row column
    secondCoefficient := fun direction row column => hweak.D [column, direction] row column
    firstBound := hweak.bound 1
    secondBound := hweak.bound 2
    firstBound_nonneg := hweak.bound_nonneg 1
    secondBound_nonneg := hweak.bound_nonneg 2
    firstCoefficient_eq := ?_
    coefficientPair := ?_
    firstCoefficient_bound := ?_
    secondCoefficient_bound := ?_
  }⟩
  · intro direction row column
    exact Eventually.of_forall fun point => rfl
  · intro direction row column
    exact {
      measurable := hweak.D_meas row column [direction] (by simp)
      measurable_deriv := hweak.D_meas row column [column, direction] (by simp)
      hasWeakPartial := hweak.D_step row column column [direction] (by simp)
      bdd := ⟨hweak.bound 1, hweak.ess_bdd row column [direction] (by simp)⟩
      bdd_deriv := ⟨hweak.bound 2, hweak.ess_bdd row column [column, direction] (by simp)⟩
    }
  · intro direction row column
    exact hweak.ess_bdd row column [direction] (by simp)
  · intro direction row column
    exact hweak.ess_bdd row column [column, direction] (by simp)

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

set_option maxHeartbeats 1600000 in
theorem exists_uniform_normalized_interior_scalar_firstJet
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff)
    (hsupport : HasCompactSupport cutoff) (hnonempty : (tsupport cutoff).Nonempty)
    (htarget : tsupport cutoff ⊆ chart.chart.target)
    (base : SpatialPoint) {radius h3Radius middleRadius outerRadius collarRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hsecond : h3Radius < middleRadius)
    (hthird : middleRadius < outerRadius) (hcollar : outerRadius < collarRadius)
    (hone : ∀ point ∈ closedBall base collarRadius, cutoff point = 1) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport cutoff,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff,
        -data.laplacian function (chart.chart.symm point) =
          data.regularizedLaplacianSource function drift (fun other => scale * regularizer other)
            (fun other => scale * forcing other) (chart.chart.symm point)) →
      (∀ point ∈ tsupport cutoff, |function (chart.chart.symm point)| ≤ bound) →
      (∀ point ∈ closedBall base radius,
        ‖scalarFirstJetWithin (closedBall base radius) (function ∘ chart.chart.symm) point‖ ≤
          constant * (1 + bound)) ∧
      ∀ first ∈ closedBall base radius, ∀ last ∈ closedBall base radius,
        dist (fderivWithin ℝ (function ∘ chart.chart.symm) (closedBall base radius) first)
          (fderivWithin ℝ (function ∘ chart.chart.symm) (closedBall base radius) last) ≤
          constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  have houterPositive : 0 < outerRadius := ((hradius.trans hfirst).trans hsecond).trans hthird
  have hcollarSupport : closedBall base collarRadius ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hone point hpoint]
    exact one_ne_zero
  have houterSupport : closedBall base outerRadius ⊆ tsupport cutoff :=
    (closedBall_subset_closedBall hcollar.le).trans hcollarSupport
  obtain ⟨matrix, neighborhood, ellipticity, matrixBound, hmatrix,
      _, _, hsupportNeighborhood, _, _, hequal, _, helliptic, hmatrixBoundNonnegative, hmatrixBound⟩ :=
    chart.exists_smooth_elliptic_density_extension data (tsupport cutoff) hsupport hnonempty htarget
  let operator := Elliptic.fullOpOfMatrixExtension matrix hmatrix ellipticity helliptic
    matrixBound hmatrixBoundNonnegative hmatrixBound
  have hoperator : IsLipCoeff operator.toEllipticCoeff :=
    (Elliptic.isC1Coeff_of_smooth_matrix operator.toEllipticCoeff matrix rfl hmatrix
      matrixBound hmatrixBoundNonnegative hmatrixBound).toIsLipCoeff
  obtain ⟨coefficients⟩ := exists_interior_firstJetCoefficients_of_smooth_matrix operator matrix rfl
    hmatrix matrixBound hmatrixBoundNonnegative hmatrixBound base middleRadius
  obtain ⟨firstJetConstant, hfirstJetConstant, hfirstJet⟩ := exists_uniform_interior_scalar_firstJet
    operator hoperator rfl rfl base hradius hfirst hsecond hthird coefficients
  obtain ⟨sourceConstant, hsourceConstant, hsourceEstimate⟩ :=
    chart.exists_uniform_source_L2_on_cutoff_one data drift regularizer forcing hdrift.continuous
      hregularizer.continuous hforcing.continuous cutoff hcutoff hsupport hnonempty htarget
      (ball base outerRadius) isOpen_ball.measurableSet (fun point hpoint => hone point
        (closedBall_subset_closedBall hcollar.le (ball_subset_closedBall hpoint)))
  obtain ⟨gradientConstant, hgradientConstant, hgradientEstimate⟩ :=
    chart.exists_uniform_cutoff_gradient_L2_bound data drift regularizer forcing hdrift.continuous
      hregularizer.continuous hforcing.continuous cutoff hcutoff hsupport hnonempty htarget
  obtain ⟨sourceGradientConstant, hsourceGradientConstant, hsourceGradientEstimate⟩ :=
    chart.exists_uniform_source_gradient_L2_of_smooth_data data drift regularizer forcing
      hdrift hregularizer hforcing hregularizerNonzero cutoff hcutoff hsupport hnonempty htarget
      (ball base collarRadius) isOpen_ball (fun point hpoint => hone point (ball_subset_closedBall hpoint))
      base outerRadius houterPositive (closedBall_subset_ball hcollar)
  let region := ball base outerRadius
  let oneMem : MemLp (fun _ : SpatialPoint => (1 : ℝ)) 2 (volume.restrict region) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall base outerRadius) ball_subset_closedBall continuousOn_const
  let valueConstant := ‖oneMem.toLp (fun _ : SpatialPoint => (1 : ℝ))‖
  let lowConstant := Real.sqrt sourceConstant + valueConstant +
    Real.sqrt gradientConstant + Real.sqrt sourceGradientConstant
  have hlowConstant : 0 ≤ lowConstant := by dsimp only [lowConstant, valueConstant]; positivity
  refine ⟨firstJetConstant * lowConstant, mul_nonneg hfirstJetConstant hlowConstant, ?_⟩
  intro function scale bound hbound hscale hscaleNonzero hfunction hequation hvalue
  let coordinate := function ∘ chart.chart.symm
  let source := chart.scaledCoordinateSource data function drift regularizer forcing scale
  have hcoordinate (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) :
      ContDiffAt ℝ 2 coordinate point :=
    chart.scalar_contDiffAt_of_contMDiffAt_two function (htarget hpoint) (hfunction point hpoint)
  have hregionSupport : region ⊆ tsupport cutoff := ball_subset_closedBall.trans houterSupport
  have hcoordinateRegion : ContDiffOn ℝ 2 coordinate region :=
    fun point hpoint => (hcoordinate point (hregionSupport hpoint)).contDiffWithinAt
  obtain ⟨hfunctionL2, hgradientL2⟩ := chart.coordinate_memLp_on_cutoff_one function cutoff hsupport htarget
    region isOpen_ball.measurableSet (fun point hpoint => hone point
      (closedBall_subset_closedBall hcollar.le (ball_subset_closedBall hpoint))) hfunction
  obtain ⟨hsourceL2, hsourceSquare⟩ := hsourceEstimate function scale bound hbound hscale hfunction hequation hvalue
  obtain ⟨_hsourceClosed, hsourceWeak, hsourceDerivatives⟩ :=
    hsourceGradientEstimate function scale bound hbound hscale hscaleNonzero hfunction hequation hvalue
  have hsourceDerivative (index : SpatialIndex) :
      ∃ hmem : MemLp (partialD index source) 2 (volume.restrict region),
        ‖hmem.toLp (partialD index source)‖ ≤ Real.sqrt sourceGradientConstant * (1 + bound) := by
    obtain ⟨hclosed, hsquare⟩ := hsourceDerivatives index
    have hmem : MemLp (partialD index source) 2 (volume.restrict region) :=
      MemLp.mono_measure (Measure.restrict_mono_set volume ball_subset_closedBall) hclosed
    have hnorm := memLp_toLp_norm_le_of_measure_le
      (Measure.restrict_mono_set volume ball_subset_closedBall) hmem hclosed
    have hclosedNorm : ‖hclosed.toLp (partialD index source)‖ ≤
        Real.sqrt sourceGradientConstant * (1 + bound) := by
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      rwa [mul_pow, Real.sq_sqrt hsourceGradientConstant]
    exact ⟨hmem, hnorm.trans hclosedNorm⟩
  choose hsourceDerivativeL2 hsourceDerivativeNorm using hsourceDerivative
  obtain ⟨henergyIntegrable, henergyBound⟩ :=
    hgradientEstimate function scale bound hbound hscale hfunction hequation hvalue
  have hgradientNorm (index : SpatialIndex) :
      ‖(hgradientL2 index).toLp (partialD index coordinate)‖ ≤ Real.sqrt gradientConstant * (1 + bound) := by
    have hsquare : ‖(hgradientL2 index).toLp (partialD index coordinate)‖ ^ 2 ≤
        gradientConstant * (1 + bound ^ 2) := by
      rw [lp_norm_sq_eq_integral_sq]
      have hpointwise : ∀ point ∈ region, (partialD index coordinate point) ^ 2 ≤
          cutoff point ^ 2 * ‖gradient coordinate point‖ ^ 2 := by
        intro point hpoint
        rw [hone point (closedBall_subset_closedBall hcollar.le (ball_subset_closedBall hpoint)), one_pow, one_mul]
        have h := PiLp.norm_apply_le (gradient coordinate point) index
        rw [gradient_coordinate_apply] at h
        have hpartial : ‖partialD index coordinate point‖ ≤ ‖gradient coordinate point‖ := by
          simpa only [partialD, partialDerivative, spatialDirection] using h
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpartial
      have hle := setIntegral_mono_on (hgradientL2 index).integrable_sq henergyIntegrable.integrableOn
        isOpen_ball.measurableSet hpointwise
      exact (hle.trans (setIntegral_le_integral henergyIntegrable
        (Eventually.of_forall fun point => mul_nonneg (sq_nonneg _) (sq_nonneg _)))).trans henergyBound
    exact nonnegative_le_linear_of_square_bound _ gradientConstant bound (norm_nonneg _)
      hgradientConstant hbound hsquare
  let valueClass := hfunctionL2.toLp coordinate
  let sourceClass := hsourceL2.toLp source
  let gradientClass := fun index => (hgradientL2 index).toLp (partialD index coordinate)
  let sourceGradientClass := fun index => (hsourceDerivativeL2 index).toLp (partialD index source)
  have hvalueNorm : ‖valueClass‖ ≤ valueConstant * (1 + bound) := by
    have hle : ‖valueClass‖ ≤ bound * valueConstant := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hfunctionL2.coeFn_toLp, oneMem.coeFn_toLp, ae_restrict_mem isOpen_ball.measurableSet]
        with point hfunctionPoint honePoint hpoint
      rw [hfunctionPoint, honePoint]
      simpa only [Real.norm_eq_abs, abs_one, mul_one, coordinate, Function.comp_apply] using
        hvalue point (hregionSupport hpoint)
    have hvalueNonnegative : 0 ≤ valueConstant := norm_nonneg _
    nlinarith
  have hsourceNorm : ‖sourceClass‖ ≤ Real.sqrt sourceConstant * (1 + bound) :=
    nonnegative_le_linear_of_square_bound _ sourceConstant bound (norm_nonneg _)
      hsourceConstant hbound hsourceSquare
  have hweakRaw : LocalWeakSol region operator.a operator.b operator.c source coordinate
      (fun index => partialD index coordinate) :=
    chart.normalized_scalar_localWeakSol data function drift regularizer forcing scale
      hdrift.continuous hregularizer.continuous hforcing.continuous region isOpen_ball
      (hregionSupport.trans htarget) matrix hmatrix (hequal.mono (hregionSupport.trans hsupportNeighborhood))
      (fun point hpoint => hfunction point (hregionSupport hpoint))
      (fun point hpoint => hequation point (hregionSupport hpoint))
  have hweak : LocalWeakSol region operator.a operator.b operator.c sourceClass valueClass
      (fun index => gradientClass index) :=
    localWeakSol_congr_representatives operator hfunctionL2.coeFn_toLp.symm hsourceL2.coeFn_toLp.symm
      (fun index => (hgradientL2 index).coeFn_toLp.symm) hweakRaw
  have hgradientWeak (index : SpatialIndex) : HasWeakDerivOn region index valueClass (gradientClass index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hfunctionL2 hgradientL2
      (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (hcoordinateRegion.of_le (by norm_num))) index
  have hsourceGradientWeak (index : SpatialIndex) :
      HasWeakDerivOn region index sourceClass (sourceGradientClass index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hsourceL2 hsourceDerivativeL2 hsourceWeak index
  have hsmallRegion : ball base h3Radius ⊆ region := ball_subset_ball (hsecond.trans hthird).le
  have hvalueEqual : (valueClass : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base h3Radius)] coordinate :=
    ae_restrict_of_ae_restrict_of_subset hsmallRegion hfunctionL2.coeFn_toLp
  have hgradientEqual (index : SpatialIndex) :
      (gradientClass index : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base h3Radius)] partialD index coordinate :=
    ae_restrict_of_ae_restrict_of_subset hsmallRegion (hgradientL2 index).coeFn_toLp
  have hvalueSource : ‖sourceClass‖ + ‖valueClass‖ ≤ lowConstant * (1 + bound) := by
    refine (add_le_add hsourceNorm hvalueNorm).trans ?_
    dsimp only [lowConstant]
    have hscaleBound : 0 ≤ 1 + bound := by linarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg gradientConstant) hscaleBound,
      mul_nonneg (Real.sqrt_nonneg sourceGradientConstant) hscaleBound]
  have hfirstBound (index : SpatialIndex) : ‖gradientClass index‖ ≤ lowConstant * (1 + bound) := by
    refine (hgradientNorm index).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp only [lowConstant]
    have hvalueNonnegative : 0 ≤ valueConstant := norm_nonneg _
    nlinarith [Real.sqrt_nonneg sourceConstant, Real.sqrt_nonneg sourceGradientConstant]
  have hforcingBound (index : SpatialIndex) : ‖sourceGradientClass index‖ ≤ lowConstant * (1 + bound) := by
    refine (hsourceDerivativeNorm index).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    dsimp only [lowConstant]
    have hvalueNonnegative : 0 ≤ valueConstant := norm_nonneg _
    nlinarith [Real.sqrt_nonneg sourceConstant, Real.sqrt_nonneg gradientConstant]
  have hresult := hfirstJet coordinate ((hcoordinateRegion.mono hsmallRegion).of_le (by norm_num))
    valueClass sourceClass gradientClass sourceGradientClass hgradientWeak hsourceGradientWeak
    hweak hvalueEqual hgradientEqual (lowConstant * (1 + bound)) (mul_nonneg hlowConstant (by linarith))
    hvalueSource hfirstBound hforcingBound
  simpa only [mul_assoc] using hresult

end SmoothCoordinateChart

end JSPPenrose
