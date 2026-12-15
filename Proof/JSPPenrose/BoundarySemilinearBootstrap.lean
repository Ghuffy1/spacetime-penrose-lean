module

public import JSPPenrose.BoundaryScalarFirstJet
public import JSPPenrose.BoundaryScalarH2
public import JSPPenrose.BoundaryThirdDerivativeCoefficients
public import JSPPenrose.ShiftedScalarSourceH1

/-!
The normalized homogeneous-Neumann scalar has a source evaluated at
w+s*l. Local energy and source L2 bounds, followed by boundary H2,
give H1 control of that actual shifted source and a first-jet bound.
All geometric and estimate constants precede the scalar and its scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection RegularizedNorm BoundaryH3

theorem nonnegative_le_linear_of_square_bound
    (value coefficient bound : ℝ) (hvalue : 0 ≤ value) (hcoefficient : 0 ≤ coefficient)
    (hbound : 0 ≤ bound) (hsquare : value ^ 2 ≤ coefficient * (1 + bound ^ 2)) :
    value ≤ Real.sqrt coefficient * (1 + bound) := by
  apply (sq_le_sq₀ hvalue (mul_nonneg (Real.sqrt_nonneg _) (by linarith))).mp
  rw [mul_pow, Real.sq_sqrt hcoefficient]
  exact hsquare.trans (mul_le_mul_of_nonneg_left (by nlinarith) hcoefficient)

theorem shiftedWeightedCoordinateSourceWithin_germ
    {firstDomain secondDomain : Set SpatialPoint} {point : SpatialPoint}
    (hfirst : firstDomain ∈ 𝓝 point) (hsecond : secondDomain ∈ 𝓝 point)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ) (scale : ℝ) :
    shiftedWeightedCoordinateSourceWithin firstDomain coefficient weight regularizer forcing lift function scale
      =ᶠ[𝓝 point]
    shiftedWeightedCoordinateSourceWithin secondDomain coefficient weight regularizer forcing lift function scale := by
  filter_upwards [eventually_mem_nhds_iff.mpr hfirst, eventually_mem_nhds_iff.mpr hsecond]
    with other hfirstOther hsecondOther
  simp only [shiftedWeightedCoordinateSourceWithin, weightedCoordinateSourceWithin, gradientWithin,
    fderivWithin_of_mem_nhds hfirstOther, fderivWithin_of_mem_nhds hsecondOther]

theorem localWeakSol_congr_representatives
    {region : Set SpatialPoint} (operator : FullEllipticOp 3)
    {function source firstFunction firstSource : SpatialPoint → ℝ}
    {gradient firstGradient : SpatialIndex → SpatialPoint → ℝ}
    (hfunction : function =ᵐ[volume.restrict region] firstFunction)
    (hsource : source =ᵐ[volume.restrict region] firstSource)
    (hgradient : ∀ index, gradient index =ᵐ[volume.restrict region] firstGradient index)
    (hweak : LocalWeakSol region operator.a operator.b operator.c source function gradient) :
    LocalWeakSol region operator.a operator.b operator.c firstSource firstFunction firstGradient := by
  intro test htest hsupport hsubset
  have hprincipal (row column : SpatialIndex) :
      (∫ point in region, operator.a point row column * gradient row point * partialD column test point) =
        ∫ point in region, operator.a point row column * firstGradient row point * partialD column test point := by
    apply integral_congr_ae
    filter_upwards [hgradient row] with point hpoint
    rw [hpoint]
  have htransport (row : SpatialIndex) :
      (∫ point in region, operator.b point row * gradient row point * test point) =
        ∫ point in region, operator.b point row * firstGradient row point * test point := by
    apply integral_congr_ae
    filter_upwards [hgradient row] with point hpoint
    rw [hpoint]
  have hzero : (∫ point in region, operator.c point * function point * test point) =
      ∫ point in region, operator.c point * firstFunction point * test point := by
    apply integral_congr_ae
    filter_upwards [hfunction] with point hpoint
    rw [hpoint]
  have hforcing : (∫ point in region, source point * test point) =
      ∫ point in region, firstSource point * test point := by
    apply integral_congr_ae
    filter_upwards [hsource] with point hpoint
    rw [hpoint]
  have h := hweak test htest hsupport hsubset
  simp_rw [hprincipal, htransport, hzero, hforcing] at h
  exact h

theorem hasWeakDerivOn_of_hasWeakGradOn_toLp
    {region : Set SpatialPoint} {function : SpatialPoint → ℝ}
    {gradient : SpatialIndex → SpatialPoint → ℝ}
    (hfunction : MemLp function 2 (volume.restrict region))
    (hgradient : ∀ index, MemLp (gradient index) 2 (volume.restrict region))
    (hweak : HasWeakGradOn region function gradient) (index : SpatialIndex) :
    HasWeakDerivOn region index (hfunction.toLp function) ((hgradient index).toLp (gradient index)) := by
  intro test htest hsupport hsubset
  have hleft : (∫ point in region, hfunction.toLp function point * partialD index test point) =
      ∫ point in region, function point * partialD index test point := by
    apply integral_congr_ae
    filter_upwards [hfunction.coeFn_toLp] with point hpoint
    rw [hpoint]
  have hright : (∫ point in region, (hgradient index).toLp (gradient index) point * test point) =
      ∫ point in region, gradient index point * test point := by
    apply integral_congr_ae
    filter_upwards [(hgradient index).coeFn_toLp] with point hpoint
    rw [hpoint]
  rw [hleft, hright]
  exact hweak test htest hsupport hsubset index

theorem evenExtension_congr_of_eqOn_upperHalfBall
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ)
    {first second : SpatialPoint → ℝ}
    (hequal : EqOn first second (ball base radius ∩ upperHalfSpace 0)) :
    evenExtension 0 first =ᵐ[volume.restrict (ball base radius)] evenExtension 0 second := by
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface (0 : SpatialIndex)
  filter_upwards [ae_restrict_of_ae hnonzero, ae_restrict_mem isOpen_ball.measurableSet]
    with point hnonzero hpoint
  rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
  · have hreflected : reflection (0 : SpatialIndex) point ∈ ball base radius := by
      simpa only [mem_ball, reflection_dist_center 0 base hbase] using hpoint
    have hheight : 0 < reflection (0 : SpatialIndex) point 0 := by
      rw [reflection_apply_normal]
      exact neg_pos.mpr hnegative
    simp only [evenExtension, signedExtension_of_neg 0 1 first hnegative,
      signedExtension_of_neg 0 1 second hnegative, one_mul, hequal ⟨hreflected, hheight⟩]
  · simp only [evenExtension, signedExtension_of_nonneg 0 1 first hpositive.le,
      signedExtension_of_nonneg 0 1 second hpositive.le, hequal ⟨hpoint, hpositive⟩]

set_option maxHeartbeats 1200000 in
theorem exists_uniform_boundary_semilinear_firstJet_from_energy
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius h3Radius middleRadius sourceRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hsecond : h3Radius < middleRadius)
    (hthird : middleRadius < sourceRadius) (hfourth : sourceRadius < outerRadius)
    (matrix : TensorField)
    (hmatrix : ∀ row column, ∀ point ∈ closedBall base middleRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 (fun other => matrix other row column) (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hmixed : ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball base sourceRadius, point 0 = 0 → matrix point row column = 0)
    (hprincipal : ∀ point ∈ ball base sourceRadius, operator.a point = reflectedMatrix 0 matrix point)
    (coefficient : TensorField) (weight regularizer forcing lift : SpatialPoint → ℝ)
    (ellipticity coefficientBound energyConstant sourceConstant : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBoundNonnegative : 0 ≤ coefficientBound)
    (henergyConstant : 0 ≤ energyConstant) (hsourceConstant : 0 ≤ sourceConstant)
    (hcoefficient : ContDiffOn ℝ 1 coefficient
      (closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hweight : ContDiffOn ℝ 1 weight (closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hregularizer : ContDiffOn ℝ 1 regularizer (closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hforcing : ContDiffOn ℝ 1 forcing (closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hlift : ContDiffOn ℝ 2 lift (closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hcoercive : ∀ point ∈ closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hoperatorBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0,
      ‖Elliptic.matrixCLM (coefficient point)‖ ≤ coefficientBound)
    (hcoefficientBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0,
      ‖fderiv ℝ coefficient point‖ ≤ coefficientBound)
    (hweightBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0, |weight point| ≤ coefficientBound)
    (hweightDerivativeBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0,
      ‖fderiv ℝ weight point‖ ≤ coefficientBound)
    (hregularizerBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0, |regularizer point| ≤ coefficientBound)
    (hregularizerDerivativeBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0,
      ‖fderiv ℝ regularizer point‖ ≤ coefficientBound)
    (hforcingBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0, |forcing point| ≤ coefficientBound)
    (hforcingDerivativeBound : ∀ point ∈ ball base sourceRadius ∩ upperHalfSpace 0,
      ‖fderiv ℝ forcing point‖ ≤ coefficientBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 →
      ContDiffOn ℝ 2 function (closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0}) →
      (∀ point ∈ closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}, scale * regularizer point ≠ 0) →
      (∀ point ∈ ball base outerRadius, 0 ≤ point 0 → |function point| ≤ bound) →
      (∫ point in ball base sourceRadius ∩ upperHalfSpace 0, ‖gradient function point‖ ^ 2) ≤
        energyConstant * (1 + bound ^ 2) →
      ∀ hsource : MemLp (shiftedWeightedCoordinateSourceWithin
        (closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0})
        coefficient weight regularizer forcing lift function scale) 2
        (volume.restrict (ball base outerRadius ∩ upperHalfSpace 0)),
      ‖hsource.toLp (shiftedWeightedCoordinateSourceWithin
        (closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0})
        coefficient weight regularizer forcing lift function scale)‖ ≤ sourceConstant * (1 + bound) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
        (evenExtension 0 (shiftedWeightedCoordinateSourceWithin
          (closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0})
          coefficient weight regularizer forcing lift function scale))
        (evenExtension 0 function) (gradientExtension 0 (fun index => partialD index function)) →
      (∀ point ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ‖scalarFirstJetWithin (closedBall base radius ∩ range (𝓡∂ 3)) function point‖ ≤ constant * (1 + bound)) ∧
      ∀ first ∈ closedBall base radius ∩ range (𝓡∂ 3),
        ∀ last ∈ closedBall base radius ∩ range (𝓡∂ 3),
          dist (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) first)
              (fderivWithin ℝ function (closedBall base radius ∩ range (𝓡∂ 3)) last) ≤
            constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  classical
  let domain := closedBall base sourceRadius ∩ {point : SpatialPoint | 0 ≤ point 0}
  let upper := ball base sourceRadius ∩ upperHalfSpace (0 : SpatialIndex)
  let outer := ball base outerRadius
  let sourceBall := ball base sourceRadius
  have hsourceRadius : 0 < sourceRadius := ((hradius.trans hfirst).trans hsecond).trans hthird
  have hdomainOuter : domain ⊆ closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0} :=
    fun _ hpoint => ⟨closedBall_subset_closedBall hfourth.le hpoint.1, hpoint.2⟩
  have hupperOpen : IsOpen upper := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hupperDomain : upper ⊆ domain := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  let liftGradientMass := ∫ point in upper, ‖gradient lift point‖ ^ 2
  let liftHessianMass := ∫ point in upper, ∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (partialD first (partialD second lift) point) ^ 2
  let mass := ∫ _point : SpatialPoint in upper, (1 : ℝ)
  have hliftGradientMass : 0 ≤ liftGradientMass := integral_nonneg fun _ => sq_nonneg _
  have hliftHessianMass : 0 ≤ liftHessianMass := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : 0 ≤ mass := integral_nonneg fun _ => zero_le_one
  obtain ⟨hessianConstant, hhessianConstant, hhessian⟩ :=
    exists_uniform_boundary_H2_of_reflected_localWeakSol operator hoperator base hbase
      hsourceRadius hfourth sourceConstant hsourceConstant
  obtain ⟨coefficients⟩ := exists_boundaryThirdDerivativeCoefficients operator hoperator matrix base hbase
    h3Radius middleRadius sourceRadius (hradius.trans hfirst).le hsecond hthird hmatrix hmixed hprincipal
  obtain ⟨firstJetConstant, hfirstJetConstant, hfirstJet⟩ :=
    exists_uniform_boundary_scalar_firstJet operator hoperator htransport hzeroth base hbase
      hradius hfirst hsecond hthird coefficients
  let sourceValueConstant := 8 * (coefficientBound * Real.sqrt coefficientBound) ^ 2 *
      (energyConstant + liftGradientMass) + 4 * (coefficientBound ^ 2 + coefficientBound) ^ 2 * mass
  let sourceDerivativeConstant := 144 * (coefficientBound ^ 2 / Real.sqrt ellipticity) ^ 2 *
      (9 * hessianConstant ^ 2 + liftHessianMass) +
    16 * (‖matrixOperatorMap‖ * coefficientBound ^ 2 / (2 * Real.sqrt ellipticity) +
      coefficientBound * Real.sqrt coefficientBound) ^ 2 * (energyConstant + liftGradientMass) +
    8 * (2 * coefficientBound ^ 2 + coefficientBound) ^ 2 * mass
  let : IsFiniteMeasure (volume.restrict sourceBall) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall base sourceRadius).measure_lt_top⟩
  let oneMem : MemLp (fun _ : SpatialPoint => (1 : ℝ)) 2 (volume.restrict sourceBall) := memLp_const 1
  let valueConstant := ‖oneMem.toLp (fun _ : SpatialPoint => (1 : ℝ))‖
  let lowConstant := Real.sqrt sourceValueConstant + valueConstant +
    2 * Real.sqrt energyConstant + Real.sqrt sourceDerivativeConstant
  refine ⟨firstJetConstant * lowConstant, by dsimp only [lowConstant]; positivity, ?_⟩
  intro function scale bound hbound hscale hfunction hnonzero hfunctionBound henergy hsource hsourceNorm hweak
  let source := shiftedWeightedCoordinateSourceWithin domain coefficient weight regularizer forcing lift function scale
  let sourceOuter := shiftedWeightedCoordinateSourceWithin
    (closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0})
    coefficient weight regularizer forcing lift function scale
  have hfunctionDomain : ContDiffOn ℝ 2 function domain := hfunction.mono hdomainOuter
  have hfunctionUpper : ContDiffOn ℝ 2 function (ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex)) := by
    apply hfunction.mono
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hhessEntries := hhessian function sourceOuter bound hbound (hfunction.of_le (by norm_num))
    hfunctionUpper hfunctionBound hsource hsourceNorm hweak
  have hhessianBound : (∫ point in upper, ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2) ≤
      9 * hessianConstant ^ 2 * (1 + bound) ^ 2 := by
    have hentry (first second : SpatialIndex) :
        (∫ point in upper, (partialD first (partialD second function) point) ^ 2) ≤
          hessianConstant ^ 2 * (1 + bound) ^ 2 := by
      obtain ⟨value, _, hequal, hnorm⟩ := hhessEntries second first
      have hmem : MemLp (value : SpatialPoint → ℝ) 2 (volume.restrict upper) :=
        MemLp.mono_measure (Measure.restrict_mono_set volume
          (show upper ⊆ closedBall base sourceRadius from fun _ hpoint => ball_subset_closedBall hpoint.1))
          (Lp.memLp value)
      have hintegral : (∫ point in upper, (partialD first (partialD second function) point) ^ 2) =
          ∫ point in upper, (value point) ^ 2 :=
        integral_congr_ae (hequal.symm.mono fun _ hpoint => congrArg (fun value : ℝ => value ^ 2) hpoint)
      rw [hintegral, ← lp_norm_sq_eq_integral_sq hmem]
      have hrestrictedNorm : ‖hmem.toLp value‖ ≤ ‖value‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top value)
          (eLpNorm_mono_measure value (Measure.restrict_mono_set volume
            (show upper ⊆ closedBall base sourceRadius from fun _ hpoint => ball_subset_closedBall hpoint.1)))
      have hnonnegative : 0 ≤ hessianConstant * (1 + bound) := by positivity
      have hsquare := (sq_le_sq₀ (norm_nonneg _) hnonnegative).mpr (hrestrictedNorm.trans hnorm)
      simpa only [mul_pow] using hsquare
    have hentries (first second : SpatialIndex) : IntegrableOn
        (fun point => (partialD first (partialD second function) point) ^ 2) upper volume := by
      obtain ⟨value, _, hequal, _⟩ := hhessEntries second first
      exact (IntegrableOn.mono_set (Lp.memLp value).integrable_sq
        (show upper ⊆ closedBall base sourceRadius from fun _ hpoint => ball_subset_closedBall hpoint.1)).congr
          (hequal.mono fun _ hpoint => congrArg (fun value : ℝ => value ^ 2) hpoint)
    rw [integral_finsetSum _ (fun first _ => integrable_finsetSum _ (fun second _ => hentries first second))]
    have hrow (first : SpatialIndex) :
        (∫ point in upper, ∑ second : SpatialIndex, (partialD first (partialD second function) point) ^ 2) =
          ∑ second : SpatialIndex, ∫ point in upper, (partialD first (partialD second function) point) ^ 2 :=
      integral_finsetSum _ (fun second _ => hentries first second)
    simp_rw [hrow]
    calc
      _ ≤ ∑ _ : SpatialIndex, ∑ _ : SpatialIndex, hessianConstant ^ 2 * (1 + bound) ^ 2 :=
        Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => hentry first second
      _ = _ := by simp; ring
  have henergy' : (∫ point in upper, ‖gradient function point‖ ^ 2) ≤ energyConstant * (1 + bound) ^ 2 :=
    henergy.trans (mul_le_mul_of_nonneg_left (by nlinarith) henergyConstant)
  obtain ⟨hsourceWeak, hsourceFull, hsourceFullBound, hsourceDerivative⟩ :=
    shiftedWeightedCoordinateSourceWithin_evenExtension_H1 base sourceRadius ellipticity coefficientBound
      hbase hsourceRadius hellipticity hcoefficientBoundNonnegative coefficient weight regularizer forcing lift
      hcoefficient hweight hregularizer hforcing hlift hcoercive hoperatorBound hcoefficientBound
      hweightBound hweightDerivativeBound hregularizerBound hregularizerDerivativeBound hforcingBound
      hforcingDerivativeBound function scale (energyConstant * (1 + bound) ^ 2)
      (9 * hessianConstant ^ 2 * (1 + bound) ^ 2) liftGradientMass liftHessianMass
      hscale hfunctionDomain hnonzero henergy' hhessianBound le_rfl le_rfl
  have hsourceValueConstant : 0 ≤ sourceValueConstant := by dsimp only [sourceValueConstant]; positivity
  have hsourceDerivativeConstant : 0 ≤ sourceDerivativeConstant := by dsimp only [sourceDerivativeConstant]; positivity
  have hfactor : 1 ≤ (1 + bound) ^ 2 := by nlinarith
  have hsourceSquare : ‖hsourceFull.toLp (evenExtension 0 source)‖ ^ 2 ≤
      sourceValueConstant * (1 + bound) ^ 2 := by
    refine hsourceFullBound.trans ?_
    dsimp only [sourceValueConstant]
    nlinarith [mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ 8 * (coefficientBound * Real.sqrt coefficientBound) ^ 2 * liftGradientMass by positivity),
      mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ 4 * (coefficientBound ^ 2 + coefficientBound) ^ 2 * mass by positivity)]
  have hsourceNorm' : ‖hsourceFull.toLp (evenExtension 0 source)‖ ≤
      Real.sqrt sourceValueConstant * (1 + bound) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    rwa [mul_pow, Real.sq_sqrt hsourceValueConstant]
  have hsourceDerivativeBounds (index : SpatialIndex) :
      ∃ hmem : MemLp (gradientExtension 0 (fun direction => partialD direction source) index) 2
          (volume.restrict sourceBall),
        ‖hmem.toLp (gradientExtension 0 (fun direction => partialD direction source) index)‖ ≤
          Real.sqrt sourceDerivativeConstant * (1 + bound) := by
    obtain ⟨hmem, hmemBound⟩ := hsourceDerivative index
    refine ⟨hmem, ?_⟩
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    rw [mul_pow, Real.sq_sqrt hsourceDerivativeConstant]
    refine hmemBound.trans ?_
    dsimp only [sourceDerivativeConstant]
    nlinarith [mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ 144 * (coefficientBound ^ 2 / Real.sqrt ellipticity) ^ 2 * liftHessianMass by positivity),
      mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ 16 * (‖matrixOperatorMap‖ * coefficientBound ^ 2 / (2 * Real.sqrt ellipticity) +
        coefficientBound * Real.sqrt coefficientBound) ^ 2 * liftGradientMass by positivity),
      mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ 8 * (2 * coefficientBound ^ 2 + coefficientBound) ^ 2 * mass by positivity)]
  choose hsourceDerivatives hsourceDerivativeNorm using hsourceDerivativeBounds
  obtain ⟨hvalue, hgradientMem⟩ := reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    base hbase sourceRadius hsourceRadius function (hfunctionDomain.of_le (by norm_num))
  have hgradientWeak := hasWeakGradOn_evenExtension_halfBall 0 sourceRadius base hbase
    (hfunctionDomain.of_le (by norm_num))
  let valueClass := hvalue.toLp (evenExtension 0 function)
  let gradientClass := fun index => (hgradientMem index).toLp
    (gradientExtension 0 (fun direction => partialD direction function) index)
  let sourceClass := hsourceFull.toLp (evenExtension 0 source)
  let sourceGradientClass := fun index => (hsourceDerivatives index).toLp
    (gradientExtension 0 (fun direction => partialD direction source) index)
  have hsourceBallOuter : sourceBall ⊆ outer := ball_subset_ball hfourth.le
  have hweakSourceBall : LocalWeakSol sourceBall operator.a operator.b operator.c
      (evenExtension 0 source) (evenExtension 0 function)
      (gradientExtension 0 (fun direction => partialD direction function)) := by
    have hsourceEqualUpper : EqOn sourceOuter source upper := by
      intro point hpoint
      have hsourceNhds : domain ∈ 𝓝 point :=
        Filter.mem_of_superset (hupperOpen.mem_nhds hpoint) hupperDomain
      have houterNhds : closedBall base outerRadius ∩ {point : SpatialPoint | 0 ≤ point 0} ∈ 𝓝 point :=
        Filter.mem_of_superset hsourceNhds hdomainOuter
      exact (shiftedWeightedCoordinateSourceWithin_germ houterNhds hsourceNhds
        coefficient weight regularizer forcing lift function scale).eq_of_nhds
    have hsourceEqual := evenExtension_congr_of_eqOn_upperHalfBall base hbase sourceRadius hsourceEqualUpper
    apply localWeakSol_congr_representatives operator EventuallyEq.rfl hsourceEqual
      (fun _ => EventuallyEq.rfl)
    intro test htest hsupport hsubset
    have h := hweak test htest hsupport (hsubset.trans hsourceBallOuter)
    have hpartial (index : SpatialIndex) := (tsupport_partialD_subset index test).trans hsubset
    have hsourceIntegral : (∫ point in sourceBall, evenExtension 0 sourceOuter point * test point) =
        ∫ point in outer, evenExtension 0 sourceOuter point * test point := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hsubset hmem)), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hsourceBallOuter (hsubset hmem))), mul_zero])]
    have hprincipalIntegral (row column : SpatialIndex) :
        (∫ point in sourceBall, operator.a point row column *
          gradientExtension 0 (fun direction => partialD direction function) row point * partialD column test point) =
          ∫ point in outer, operator.a point row column *
            gradientExtension 0 (fun direction => partialD direction function) row point * partialD column test point := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hpartial column hmem)), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hsourceBallOuter (hpartial column hmem))), mul_zero])]
    simp only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at h ⊢
    calc
      _ = ∑ row : SpatialIndex, ∑ column : SpatialIndex, ∫ point in outer,
          operator.a point row column *
            gradientExtension 0 (fun direction => partialD direction function) row point *
            partialD column test point := by
        apply Finset.sum_congr rfl
        intro row _
        apply Finset.sum_congr rfl
        intro column _
        exact hprincipalIntegral row column
      _ = ∫ point in outer, evenExtension 0 sourceOuter point * test point := h
      _ = _ := hsourceIntegral.symm
  have hclassWeak : LocalWeakSol sourceBall operator.a operator.b operator.c sourceClass valueClass
      (fun index => gradientClass index) :=
    localWeakSol_congr_representatives operator hvalue.coeFn_toLp.symm hsourceFull.coeFn_toLp.symm
      (fun index => (hgradientMem index).coeFn_toLp.symm) hweakSourceBall
  have hvalueNorm : ‖valueClass‖ ≤ valueConstant * (1 + bound) := by
    let hone := oneMem
    have hle : ‖valueClass‖ ≤ bound * ‖hone.toLp (fun _ : SpatialPoint => (1 : ℝ))‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hvalue.coeFn_toLp, hone.coeFn_toLp, ae_restrict_mem isOpen_ball.measurableSet]
        with point hvaluePoint honePoint hpoint
      rw [hvaluePoint, honePoint]
      simp only [Real.norm_eq_abs, abs_one, mul_one]
      by_cases hnonnegative : 0 ≤ point 0
      · rw [evenExtension, signedExtension_of_nonneg 0 1 function hnonnegative]
        exact hfunctionBound point (hsourceBallOuter hpoint) hnonnegative
      · have hreflected : reflection (0 : SpatialIndex) point ∈ sourceBall := by
          change dist (reflection (0 : SpatialIndex) point) base < sourceRadius
          rw [reflection_dist_center 0 base hbase]
          exact hpoint
        rw [evenExtension, signedExtension_of_neg 0 1 function (lt_of_not_ge hnonnegative), one_mul]
        apply hfunctionBound _ (hsourceBallOuter hreflected)
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr (le_of_not_ge hnonnegative)
    change ‖valueClass‖ ≤ valueConstant * (1 + bound)
    have heq : ‖hone.toLp (fun _ : SpatialPoint => (1 : ℝ))‖ = valueConstant := rfl
    rw [heq] at hle
    have hconstant : 0 ≤ valueConstant := norm_nonneg _
    nlinarith
  have hgradientNorm (index : SpatialIndex) : ‖gradientClass index‖ ≤ 2 * Real.sqrt energyConstant * (1 + bound) := by
    have hupperMem : MemLp (partialD index function) 2 (volume.restrict upper) := by
      have h := MemLp.mono_measure (Measure.restrict_mono_set volume
        (show upper ⊆ sourceBall from inter_subset_left)) (hgradientMem index)
      apply h.ae_eq
      exact ae_restrict_of_forall_mem hupperOpen.measurableSet fun point hpoint => by
        have hpositive : 0 < point 0 := hpoint.2
        exact signedExtension_of_nonneg 0 (reflectionSign 0 index) (partialD index function) hpositive.le
    have hupperSquare : ‖hupperMem.toLp (partialD index function)‖ ^ 2 ≤ energyConstant * (1 + bound ^ 2) := by
      rw [lp_norm_sq_eq_integral_sq]
      have hle := integral_mono_ae hupperMem.integrable_sq
        (integrable_coordinate_gradient_and_hessian_on_upperHalfBall base sourceRadius hbase hsourceRadius hfunctionDomain).1
        (Eventually.of_forall fun point => by
          have h := PiLp.norm_apply_le (gradient function point) index
          rw [gradient_coordinate_apply] at h
          have hpartial : ‖partialD index function point‖ ≤ ‖gradient function point‖ := by
            simpa only [partialD, partialDerivative, spatialDirection] using h
          simpa only [Real.norm_eq_abs, sq_abs] using
            (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpartial)
      exact hle.trans henergy
    obtain ⟨hfull, hnorm⟩ := memLp_gradientExtension_norm_sq_on_ball 0 index sourceRadius base hbase
      (fun direction => partialD direction function) hupperMem
    have hclassEqual : (hgradientMem index).toLp
        (gradientExtension 0 (fun direction => partialD direction function) index) =
        hfull.toLp (gradientExtension 0 (fun direction => partialD direction function) index) := by
      apply Lp.ext
      exact (hgradientMem index).coeFn_toLp.trans hfull.coeFn_toLp.symm
    have hfullSquare : ‖gradientClass index‖ ^ 2 ≤ 2 * energyConstant * (1 + bound ^ 2) := by
      change ‖(hgradientMem index).toLp
        (gradientExtension 0 (fun direction => partialD direction function) index)‖ ^ 2 ≤ _
      rw [hclassEqual, hnorm]
      exact (mul_le_mul_of_nonneg_left hupperSquare (by norm_num)).trans_eq (by ring)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt henergyConstant]
    nlinarith [hfullSquare, mul_nonneg henergyConstant (sq_nonneg bound)]
  have hlowConstant : 0 ≤ lowConstant := by dsimp only [lowConstant]; positivity
  have hcommon (a : ℝ) (ha : a ≤ lowConstant) : a * (1 + bound) ≤ lowConstant * (1 + bound) :=
    mul_le_mul_of_nonneg_right ha (by linarith)
  have hvalueSource : ‖sourceClass‖ + ‖valueClass‖ ≤ lowConstant * (1 + bound) := by
    refine (add_le_add hsourceNorm' hvalueNorm).trans ?_
    dsimp only [lowConstant]
    nlinarith [Real.sqrt_nonneg energyConstant, Real.sqrt_nonneg sourceDerivativeConstant]
  have hfirstBound (index : SpatialIndex) : ‖gradientClass index‖ ≤ lowConstant * (1 + bound) := by
    apply (hgradientNorm index).trans (hcommon _ ?_)
    dsimp only [lowConstant]
    have hvalueConstant : 0 ≤ valueConstant := norm_nonneg _
    nlinarith [Real.sqrt_nonneg sourceValueConstant, Real.sqrt_nonneg sourceDerivativeConstant]
  have hforcingBound (index : SpatialIndex) : ‖sourceGradientClass index‖ ≤ lowConstant * (1 + bound) := by
    apply (hsourceDerivativeNorm index).trans (hcommon _ ?_)
    dsimp only [lowConstant]
    have hvalueConstant : 0 ≤ valueConstant := norm_nonneg _
    nlinarith [Real.sqrt_nonneg sourceValueConstant, Real.sqrt_nonneg energyConstant]
  have hvalueUpperEq : (valueClass : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 base h3Radius)] function := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans (ball_subset_ball ((hsecond.trans hthird).le))) hvalue.coeFn_toLp,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 base h3Radius).measurableSet] with point hpoint hupperPoint
    rw [hpoint]
    have hpositive : 0 < point 0 := hupperPoint.2
    exact signedExtension_of_nonneg 0 1 function hpositive.le
  have hgradientUpperEq (index : SpatialIndex) :
      (gradientClass index : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 base h3Radius)]
        fun point => fderivWithin ℝ function (closedBall base h3Radius ∩ range (𝓡∂ 3)) point (spatialDirection index) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans (ball_subset_ball ((hsecond.trans hthird).le))) (hgradientMem index).coeFn_toLp,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 base h3Radius).measurableSet] with point hpoint hupperPoint
    have hpositive : 0 < point 0 := hupperPoint.2
    rw [hpoint, gradientExtension, signedExtension_of_nonneg 0 _ _ hpositive.le]
    have hneighborhood : closedBall base h3Radius ∩ range (𝓡∂ 3) ∈ 𝓝 point :=
      Filter.mem_of_superset ((isOpen_openUpperHalfBall 0 base h3Radius).mem_nhds hupperPoint)
        (fun other hother => ⟨ball_subset_closedBall hother.1, by
          rw [range_modelWithCornersEuclideanHalfSpace]
          change 0 ≤ other 0
          have hotherPositive : 0 < other 0 := hother.2
          exact hotherPositive.le⟩)
    rw [fderivWithin_of_mem_nhds hneighborhood]
    rfl
  have hfunctionH3 : ContDiffOn ℝ 1 function (closedBall base h3Radius ∩ range (𝓡∂ 3)) := by
    apply (hfunctionDomain.of_le (by norm_num)).mono
    intro point hpoint
    exact ⟨closedBall_subset_closedBall (hsecond.trans hthird).le hpoint.1,
      by simpa only [range_modelWithCornersEuclideanHalfSpace] using hpoint.2⟩
  have hfinal := hfirstJet function hfunctionH3 valueClass sourceClass gradientClass sourceGradientClass
    (hasWeakDerivOn_of_hasWeakGradOn_toLp hvalue hgradientMem hgradientWeak)
    (hasWeakDerivOn_of_hasWeakGradOn_toLp hsourceFull hsourceDerivatives hsourceWeak)
    hclassWeak hvalueUpperEq hgradientUpperEq (lowConstant * (1 + bound)) (by positivity)
    hvalueSource hfirstBound hforcingBound
  constructor
  · intro point hpoint
    simpa only [mul_assoc] using hfinal.1 point hpoint
  · intro first hfirstPoint last hlastPoint
    simpa only [mul_assoc] using hfinal.2 first hfirstPoint last hlastPoint

end

end JSPPenrose
