module

public import JSPPenrose.IntrinsicJangSourceIdentity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Holder

/-!
The actual coordinate tensor source is smooth in its base point and
gradient argument. A Hölder gradient therefore gives a local Hölder
representative of the same completed intrinsic tensor source.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise NNReal ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance jangSourceHolderMeasurableSpace : MeasurableSpace M := borel M
local instance jangSourceHolderBorelSpace : BorelSpace M := ⟨rfl⟩

private theorem tensorEntry_contDiffAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (first second : SpatialIndex)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun other => chart.tensorInCoordinates data other first second) point := by
  have hsource := chart.chart.map_target hpoint
  have hentry := SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    (chart.coordinateVector_smoothAt first hsource) (chart.coordinateVector_smoothAt second hsource)
  have hinverse := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds hpoint)
  have hcomposition := hentry.comp point hinverse
  apply ContMDiffAt.contDiffAt
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
  simp only [Function.comp_apply,tensorInCoordinates, chart.coordinateVector_in_chart first hother,
    chart.coordinateVector_in_chart second hother]

theorem jangCoordinateTensorSource_contDiffAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (point vector : SpatialPoint)
    (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      chart.jangCoordinateTensorSource data pair.1 pair.2) (point, vector) := by
  have hmetric := chart.metricInCoordinates_contDiffAt data hpoint
  have hinverse := contDiffAt_tensor_inverse hmetric
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  have htensor : ContDiffAt ℝ ∞ (chart.tensorInCoordinates data) point := by
    apply contDiffAt_pi.mpr
    intro first
    apply contDiffAt_pi.mpr
    intro second
    exact tensorEntry_contDiffAt chart data first second hpoint
  have hcoefficient : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        coordinatePrincipal (chart.metricInCoordinates data) pair.1) (point, vector) :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hinverse).fst'
  have hlinear : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        coordinatePrincipal (chart.metricInCoordinates data) pair.1 pair.2) (point, vector) :=
    hcoefficient.clm_apply contDiffAt_snd
  have htensorOperator : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        Elliptic.matrixCLM (chart.tensorInCoordinates data pair.1)) (point, vector) :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point htensor).fst'
  have htrace : ContDiffAt ℝ ∞
      (tensorTrace (chart.metricInCoordinates data) (chart.tensorInCoordinates data)) point := by
    unfold tensorTrace
    apply ContDiffAt.sum
    intro first _
    apply ContDiffAt.sum
    intro second _
    exact ((tensorEntryMap first second).contDiff.contDiffAt.comp point hinverse).mul
      (tensorEntry_contDiffAt chart data first second hpoint)
  have hdenominator : 1 + inner ℝ
      (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector ≠ 0 := by
    by_cases hzero : vector = 0
    · simpa only [hzero, map_zero, inner_zero_left, add_zero] using (one_ne_zero : (1 : ℝ) ≠ 0)
    · have hpositive := coordinatePrincipal_positive (chart.metricInCoordinates_posDef data hpoint)
        vector hzero
      linarith
  exact htrace.fst'.sub (((htensorOperator.clm_apply hlinear).inner ℝ hlinear).div
    (contDiffAt_const.add (hlinear.inner ℝ contDiffAt_snd)) hdenominator)

theorem exists_local_holder_jangCoordinateTensorSource
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (hcenter : center ∈ chart.chart.target)
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius)) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧ ∃ sourceConstant ≥ (0 : ℝ),
      ∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
        |chart.jangCoordinateTensorSource data first (gradientField first) -
          chart.jangCoordinateTensorSource data second (gradientField second)| ≤
            sourceConstant * dist first second ^ (exponent : ℝ) := by
  have hsmooth := (chart.jangCoordinateTensorSource_contDiffAt data center
    (gradientField center) hcenter).of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  obtain ⟨lipschitz, neighborhood, hneighborhood, hsourceLipschitz⟩ := hsmooth.exists_lipschitzOnWith
  have hgradientAt : ContinuousAt gradientField center :=
    (hgradient.continuousOn hexponent).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hradius))
  have hpairAt : ContinuousAt (fun point => (point, gradientField point)) center :=
    continuousAt_id.prodMk hgradientAt
  have hnear := hpairAt.preimage_mem_nhds hneighborhood
  obtain ⟨innerRadius, hinnerRadius, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hnear (inter_mem (isOpen_ball.mem_nhds (mem_ball_self hradius))
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))))
  have houter : ball center innerRadius ⊆ ball center radius := fun point hpoint =>
    (hball hpoint).2.1
  refine ⟨min innerRadius radius, lt_min hinnerRadius hradius, min_le_right _ _,
    (lipschitz : ℝ) * (1 + (constant : ℝ)), by positivity, ?_⟩
  intro first hfirst second hsecond
  have hfirstInner := ball_subset_ball (min_le_left innerRadius radius) hfirst
  have hsecondInner := ball_subset_ball (min_le_left innerRadius radius) hsecond
  have hfirstNear := (hball hfirstInner).1
  have hsecondNear := (hball hsecondInner).1
  have hfirstSmall : dist first center < (1 / 2 : ℝ) := (hball hfirstInner).2.2
  have hsecondSmall : dist second center < (1 / 2 : ℝ) := (hball hsecondInner).2.2
  have hdistance : dist first second ≤ 1 := by
    have htriangle := dist_triangle first center second
    rw [dist_comm center second] at htriangle
    linarith
  have hpower : dist first second ≤ dist first second ^ (exponent : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdistance (by exact_mod_cast hexponentOne)
  have hgradientBound := hgradient.dist_le (houter hfirstInner) (houter hsecondInner)
  have hpairBound : dist (first, gradientField first) (second, gradientField second) ≤
      (1 + (constant : ℝ)) * dist first second ^ (exponent : ℝ) := by
    rw [Prod.dist_eq]
    apply max_le
    · nlinarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ),
        mul_nonneg constant.coe_nonneg
          (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ))]
    · nlinarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ)]
  have hsourceBound := hsourceLipschitz.dist_le_mul
    (first, gradientField first) hfirstNear (second, gradientField second) hsecondNear
  calc
    _ = dist (chart.jangCoordinateTensorSource data first (gradientField first))
        (chart.jangCoordinateTensorSource data second (gradientField second)) := (Real.dist_eq _ _).symm
    _ ≤ (lipschitz : ℝ) * dist (first, gradientField first) (second, gradientField second) := hsourceBound
    _ ≤ (lipschitz : ℝ) * ((1 + (constant : ℝ)) * dist first second ^ (exponent : ℝ)) :=
      mul_le_mul_of_nonneg_left hpairBound lipschitz.coe_nonneg
    _ = _ := by ring

theorem exists_local_holder_completed_jangTensorSource
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : ball center radius ⊆ chart.chart.target)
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
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius))
    (hgradientAE : gradientField =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function)) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      ∃ representative : SpatialPoint → ℝ,
        (representative =ᵐ[volume.restrict (ball center innerRadius)]
          fun point => ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function
            (chart.chart.symm point)) ∧
        ∃ sourceConstant ≥ (0 : ℝ),
          ∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
            |representative first - representative second| ≤
              sourceConstant * dist first second ^ (exponent : ℝ) := by
  obtain ⟨innerRadius, hinnerRadius, hradii, sourceConstant, hsourceConstant, hholder⟩ :=
    chart.exists_local_holder_jangCoordinateTensorSource data center hradius (htarget (mem_ball_self hradius))
      gradientField constant exponent hexponent hexponentOne hgradient
  let representative := fun point => chart.jangCoordinateTensorSource data point (gradientField point)
  have hsource := chart.jangTensorSource_coordinate_ae data hcompact center radius htarget hinside
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue function
  have hequal : representative =ᵐ[volume.restrict (ball center radius)]
      fun point => ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function
        (chart.chart.symm point) := by
    filter_upwards [hsource, hgradientAE] with point hsourcePoint hgradientPoint
    change chart.jangCoordinateTensorSource data point (gradientField point) = _
    rw [hgradientPoint]
    exact hsourcePoint.symm
  exact ⟨innerRadius, hinnerRadius, hradii, representative,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii) hequal,
    sourceConstant, hsourceConstant, hholder⟩

end

end JSPPenrose.SmoothCoordinateChart
