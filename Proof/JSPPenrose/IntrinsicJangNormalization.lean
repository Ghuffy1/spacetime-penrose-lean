module

public import JSPPenrose.IntrinsicJangGradientGraph
public import JSPPenrose.NormalizedCoefficientBounds

/-!
The positive viscosity makes the actual differentiated Jang coefficient
coercive. The same completed solution supplies its weak derivative graphs,
forcing, and one affine normalization with quantitative Holder bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise NNReal ENNReal
open EllipticPdes.Sobolev NonlinearEvans WeakRegularizedSource

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangNormalizationMeasurableSpace : MeasurableSpace M := borel M
local instance jangNormalizationBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem principal_symmetric
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (hsymmetric : coefficient.IsSymmetric) (vector : SpatialPoint) :
    (Jang.coefficientPrincipal coefficient vector).IsSymmetric := by
  intro first second
  change inner ℝ ((Jang.coefficientPrincipal coefficient vector) first) second =
    inner ℝ first ((Jang.coefficientPrincipal coefficient vector) second)
  have hsym : inner ℝ (coefficient first) second = inner ℝ first (coefficient second) :=
    hsymmetric first second
  simp only [Jang.coefficientPrincipal, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hsym, real_inner_comm first (coefficient vector)]
  ring

theorem jangCoordinatePrincipal_isSymmetric
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (point vector : SpatialPoint)
    (hpoint : point ∈ chart.chart.target) :
    (chart.jangCoordinatePrincipal data viscosity point vector).IsSymmetric := by
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data) point
  have hsymmetric : coefficient.IsSymmetric :=
    coordinatePrincipal_symmetric (chart.metricInCoordinates_posDef data hpoint)
  change (chart.volumeDensity data point •
    (Jang.coefficientPrincipal coefficient vector + viscosity • coefficient) :
      SpatialPoint →L[ℝ] SpatialPoint).IsSymmetric
  exact LinearMap.IsSymmetric.smul (by simp)
    ((principal_symmetric coefficient hsymmetric vector).add
      (LinearMap.IsSymmetric.smul (by simp) hsymmetric))

theorem exists_jangCoordinatePrincipal_coercivity
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (hviscosity : 0 < viscosity) (point vector : SpatialPoint)
    (hpoint : point ∈ chart.chart.target) :
    ∃ ellipticity > (0 : ℝ), ∀ direction : SpatialPoint,
      ellipticity * ‖direction‖ ^ 2 ≤
        inner ℝ (chart.jangCoordinatePrincipal data viscosity point vector direction) direction := by
  obtain ⟨constant, hconstant, helliptic⟩ :=
    chart.principal_uniformlyElliptic_on_compact data {point} isCompact_singleton
      (singleton_nonempty point) (by simpa only [singleton_subset_iff] using hpoint)
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data) point
  have hcoercive (direction : SpatialPoint) :
      constant * ‖direction‖ ^ 2 ≤ inner ℝ (coefficient direction) direction :=
    helliptic.coercive point (by simp) direction
  have hsymmetric : coefficient.IsSymmetric := helliptic.symm point (by simp)
  have hdensity := chart.volumeDensity_pos data hpoint
  refine ⟨chart.volumeDensity data point * viscosity * constant,
    mul_pos (mul_pos hdensity hviscosity) hconstant, ?_⟩
  intro direction
  have hprincipal := Jang.coefficientPrincipal_nonnegative coefficient hsymmetric
    constant hconstant hcoercive vector direction
  change (chart.volumeDensity data point * viscosity * constant) * ‖direction‖ ^ 2 ≤
    inner ℝ ((chart.volumeDensity data point •
      (Jang.coefficientPrincipal coefficient vector + viscosity • coefficient) :
        SpatialPoint →L[ℝ] SpatialPoint) direction) direction
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    inner_add_left, real_inner_smul_left]
  calc
    _ = chart.volumeDensity data point * (viscosity * (constant * ‖direction‖ ^ 2)) := by ring
    _ ≤ chart.volumeDensity data point *
        (viscosity * inner ℝ (coefficient direction) direction) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcoercive direction) hviscosity.le) hdensity.le
    _ ≤ chart.volumeDensity data point *
        (inner ℝ (Jang.coefficientPrincipal coefficient vector direction) direction +
          viscosity * inner ℝ (coefficient direction) direction) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hprincipal) hdensity.le

private theorem holderOnWith_of_norm_bound
    {F : Type*} [NormedAddCommGroup F] (field : SpatialPoint → F)
    (region : Set SpatialPoint) (bound exponent : ℝ≥0)
    (hbound : ∀ first ∈ region, ∀ second ∈ region,
      ‖field first - field second‖ ≤ (bound : ℝ) * dist first second ^ (exponent : ℝ)) :
    HolderOnWith bound exponent field region := by
  intro first hfirst second hsecond
  calc
    edist (field first) (field second) = ENNReal.ofReal ‖field first - field second‖ := by
      rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal ((bound : ℝ) * dist first second ^ (exponent : ℝ)) :=
      ENNReal.ofReal_le_ofReal (hbound first hfirst second hsecond)
    _ = (bound : ℝ≥0∞) * edist first second ^ (exponent : ℝ) := by
      rw [ENNReal.ofReal_mul bound.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg exponent.coe_nonneg]

theorem exists_completed_jang_gradient_normalization
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' ball center radius ⊆ domain)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm (ball center radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (ball center radius)) ≤ measureBound • data.volume)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ] H1amb (ball center radius))
    (hgraph : ∀ function, localGraph function ∈ W12 (ball center radius))
    (hvalue : ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)]
        (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity)
    (hequation : ∀ test : ManifoldMixedGraph.IntrinsicH1 data domain hcompact,
      ManifoldMixedGraph.IntrinsicH1.jangFluxFunctional data hcompact function test +
          viscosity * ManifoldMixedGraph.IntrinsicH1.dirichletForm data hcompact function test +
          parameter * inner ℝ (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function)
            (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test) =
        -inner ℝ (ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function)
          (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact test))
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (hscalarAE : scalar =ᵐ[volume.restrict (ball center radius)] localGraph function 0)
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius))
    (hgradientAE : gradientField =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function)) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧ ∃ bound : ℝ≥0,
      ∃ derivativeGraph : SpatialIndex → H1amb (ball center innerRadius),
      (∀ direction, derivativeGraph direction ∈ W12 (ball center innerRadius) ∧
        (derivativeGraph direction 0 : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball center innerRadius)] localGraph function direction.succ) ∧
      ∃ forcing flux : SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center innerRadius)),
        (∀ direction,
          (forcing direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center innerRadius)]
            (fun point => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
              direction point (gradientField point)) ∧
          (flux direction : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center innerRadius)]
            (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)
              (vectorOfClasses (fun index => derivativeGraph direction index.succ) point) - forcing direction point) ∧
          ∀ test : H01 (ball center innerRadius),
            inner ℝ (flux direction) (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
        ∃ (linear : SpatialPoint ≃L[ℝ] SpatialPoint) (normalizedRadius : ℝ),
          0 < normalizedRadius ∧ (linear : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
          (linear : SpatialPoint →L[ℝ] SpatialPoint).comp (linear : SpatialPoint →L[ℝ] SpatialPoint) =
            chart.jangCoordinatePrincipal data viscosity center (gradientField center) ∧
          (∀ point ∈ ball (0 : SpatialPoint) normalizedRadius,
            linear point + center ∈ ball center innerRadius ∧
            (linearAffineCoefficient linear center
              (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point).IsSymmetric ∧
            ‖linearAffineCoefficient linear center
              (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point -
                ContinuousLinearMap.id ℝ SpatialPoint‖ ≤ (1 / 6 : ℝ) ∧
            (∀ vector : SpatialPoint, (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
              inner ℝ (linearAffineCoefficient linear center
                (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point vector) vector) ∧
            ‖linearAffineCoefficient linear center
              (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point‖ ≤ 2 ∧
            (∀ row column, |(Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).symm
              (linearAffineCoefficient linear center
                (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point) row column| ≤ 2) ∧
            (∀ row column, |((Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).symm
              (linearAffineCoefficient linear center
                (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)) point) -
                  (1 : Matrix SpatialIndex SpatialIndex ℝ)) row column| ≤ (1 / 6 : ℝ))) ∧
          HolderOnWith (‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ 2 * bound *
            ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ (exponent : ℝ)) exponent
            (linearAffineCoefficient linear center
              (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)))
            (ball (0 : SpatialPoint) normalizedRadius) ∧
          ∀ direction, HolderOnWith (‖(linear.symm : SpatialPoint →L[ℝ] SpatialPoint)‖₊ * bound *
            ‖(linear : SpatialPoint →L[ℝ] SpatialPoint)‖₊ ^ (exponent : ℝ)) exponent
            (linearAffineVectorSource linear center (fun point =>
              chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction point (gradientField point)))
            (ball (0 : SpatialPoint) normalizedRadius) := by
  classical
  obtain ⟨innerRadius, hinnerRadius, hinnerOuter, bound, hbound,
      derivativeGraph, hderivative, forcing, flux, hequations, hholder⟩ :=
    chart.exists_completed_jang_gradient_graphs data hcompact hinterior center hradius htarget
      hinside inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph
      hgraph hvalue function viscosity parameter hviscosity hequation scalar hscalar hscalarAE
      gradientField constant exponent hexponent hexponentOne hgradient hgradientAE
  let principal := fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point)
  let forcingField := fun direction point =>
    chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction point (gradientField point)
  have hcenter : center ∈ chart.chart.target := htarget (mem_closedBall_self hradius.le)
  have hcontinuousGradient : ContinuousAt gradientField center :=
    (hgradient.continuousOn hexponent).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hradius))
  have hcontinuous : ContinuousAt principal center := by
    exact
      (chart.jangCoordinatePrincipal_contDiffAt data viscosity center (gradientField center)
        hcenter).continuousAt.comp (f := fun y => (y, gradientField y)) (continuousAt_id.prodMk hcontinuousGradient)
  have hinnerTarget : ball center innerRadius ⊆ chart.chart.target :=
    (ball_subset_ball hinnerOuter.le).trans (ball_subset_closedBall.trans htarget)
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.exists_jangCoordinatePrincipal_coercivity data viscosity hviscosity center
      (gradientField center) hcenter
  obtain ⟨linear, normalizedRadius, hnormalizedRadius, hlinear, hsquare, hnormalized⟩ :=
    exists_normalized_coefficient_bounds principal center (ball center innerRadius) isOpen_ball
      (mem_ball_self hinnerRadius) hcontinuous
      (fun point hpoint => chart.jangCoordinatePrincipal_isSymmetric data viscosity point
        (gradientField point) (hinnerTarget hpoint)) ellipticity hellipticity hcoercive
  let holderBound : ℝ≥0 := NNReal.mk bound hbound
  have hprincipalHolder : HolderOnWith holderBound exponent principal (ball center innerRadius) :=
    holderOnWith_of_norm_bound principal _ holderBound exponent
      (fun first hfirst second hsecond => (hholder first hfirst second hsecond).1)
  have hforcingHolder (direction : SpatialIndex) :
      HolderOnWith holderBound exponent (forcingField direction) (ball center innerRadius) :=
    holderOnWith_of_norm_bound (forcingField direction) _ holderBound exponent
      (fun first hfirst second hsecond => (hholder first hfirst second hsecond).2 direction)
  have himage : (fun point => linear point + center) '' ball (0 : SpatialPoint) normalizedRadius ⊆
      ball center innerRadius := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hnormalized point hpoint).1
  have hnormalizedHolder (direction : SpatialIndex) :=
    linearAffine_holder_bounds linear center (ball (0 : SpatialPoint) normalizedRadius)
      principal (forcingField direction) holderBound holderBound exponent
      (hprincipalHolder.mono himage) ((hforcingHolder direction).mono himage)
  refine ⟨innerRadius, hinnerRadius, hinnerOuter, holderBound, derivativeGraph, hderivative,
    forcing, flux, ?_, linear, normalizedRadius, hnormalizedRadius, hlinear, hsquare,
    hnormalized, (hnormalizedHolder 0).1, fun direction => (hnormalizedHolder direction).2⟩
  intro direction
  exact ⟨(hequations direction).1, (hequations direction).2.2⟩

end

end JSPPenrose.SmoothCoordinateChart
