module

public import JSPPenrose.IntrinsicJangSourceHolder
public import JSPPenrose.WeakViscousGradientEquation
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
The actual principal matrix and divergence forcing in the differentiated
viscous Jang equation are locally Hölder along the original C1 scalar and
its Hölder gradient. The forcing retains the completed tensor source.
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

local instance jangLinearizedHolderMeasurableSpace : MeasurableSpace M := borel M
local instance jangLinearizedHolderBorelSpace : BorelSpace M := ⟨rfl⟩

def jangCoordinatePrincipal (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (point vector : SpatialPoint) : SpatialPoint →L[ℝ] SpatialPoint :=
  Jang.coordinateViscousPrincipal (chart.volumeDensity data point)
    ((chart.metricInCoordinates data point)⁻¹) vector viscosity

def jangCoordinateSpatialFlux (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (direction : SpatialIndex) (point vector : SpatialPoint) : SpatialPoint :=
  Jang.coordinateSpatialFluxVector (chart.volumeDensity data point)
    ((chart.metricInCoordinates data point)⁻¹) vector (fderiv ℝ (chart.volumeDensity data) point)
    (fun row column => fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ row column) point)
    viscosity direction

def jangCoordinateLinearizedForcing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity parameter : ℝ) (scalar : SpatialPoint → ℝ) (direction : SpatialIndex)
    (point vector : SpatialPoint) : SpatialPoint :=
  -(chart.jangCoordinateSpatialFlux data viscosity direction point vector +
    (chart.volumeDensity data point *
      (-chart.jangCoordinateTensorSource data point vector - parameter * scalar point)) •
        EuclideanSpace.single direction 1)

private theorem chartWeight_pos (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point vector : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
    0 < Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) point) vector := by
  apply Jang.coefficientWeight_pos
  intro other
  by_cases hzero : other = 0
  · simp only [hzero, map_zero, inner_zero_left, le_refl]
  · exact (coordinatePrincipal_positive (chart.metricInCoordinates_posDef data hpoint) other hzero).le

private theorem chartWeight_contDiffAt (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (point vector : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) pair.1) pair.2)
        (point, vector) := by
  have hinverse := contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  have hcoefficient : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        coordinatePrincipal (chart.metricInCoordinates data) pair.1) (point, vector) :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hinverse).fst'
  have hquadratic := (hcoefficient.clm_apply contDiffAt_snd).inner ℝ contDiffAt_snd
  have hpositive : 0 < 1 + inner ℝ
      (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector := by
    exact Real.sqrt_pos.mp (chartWeight_pos chart data point vector hpoint)
  exact (contDiffAt_const.add hquadratic).sqrt hpositive.ne'

theorem jangCoordinatePrincipal_contDiffAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity : ℝ) (point vector : SpatialPoint)
    (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      chart.jangCoordinatePrincipal data viscosity pair.1 pair.2) (point, vector) := by
  have hinverse := contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  have hcoefficient : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        coordinatePrincipal (chart.metricInCoordinates data) pair.1) (point, vector) :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hinverse).fst'
  have hdensity : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint => chart.volumeDensity data pair.1) (point, vector) :=
    (chart.volumeDensity_contDiffAt data hpoint).fst'
  have hlinear := hcoefficient.clm_apply (contDiffAt_snd :
    ContDiffAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint) (point, vector))
  have hdual : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint => innerSL ℝ
        (coordinatePrincipal (chart.metricInCoordinates data) pair.1 pair.2)) (point, vector) :=
    (innerSL ℝ : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ).contDiff.contDiffAt.comp
      (point, vector) hlinear
  have hweight := chartWeight_contDiffAt chart data point vector hpoint
  have hpositive := chartWeight_pos chart data point vector hpoint
  have hprincipal := ((hweight.inv hpositive.ne').smul hcoefficient).sub
    (((hweight.pow 3).inv (pow_ne_zero 3 hpositive.ne')).smul (hdual.smulRight hlinear))
  exact hdensity.smul (hprincipal.add (hcoefficient.const_smul viscosity))

theorem jangCoordinateSpatialFlux_contDiffAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity : ℝ) (direction : SpatialIndex)
    (point vector : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
    ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      chart.jangCoordinateSpatialFlux data viscosity direction pair.1 pair.2) (point, vector) := by
  have hinverse := contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data hpoint)
    (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
  have hcoefficient : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        coordinatePrincipal (chart.metricInCoordinates data) pair.1) (point, vector) :=
    (RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hinverse).fst'
  have hlinear := hcoefficient.clm_apply (contDiffAt_snd :
    ContDiffAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint) (point, vector))
  have hdensity := chart.volumeDensity_contDiffAt data hpoint
  have hdensityDerivative : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        fderiv ℝ (chart.volumeDensity data) pair.1 (EuclideanSpace.single direction 1)) (point, vector) :=
    ((hdensity.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fst'
  have hentryDerivative (row column : SpatialIndex) : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint =>
        fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ row column)
          pair.1 (EuclideanSpace.single direction 1)) (point, vector) :=
    ((((tensorEntryMap row column).contDiff.contDiffAt.comp point hinverse).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).fst'
  have hvectorEntry (column : SpatialIndex) : ContDiffAt ℝ ∞
      (fun pair : SpatialPoint × SpatialPoint => pair.2 column) (point, vector) :=
    (contDiffAt_piLp 2).mp (contDiffAt_snd :
      ContDiffAt ℝ ∞ (Prod.snd : SpatialPoint × SpatialPoint → SpatialPoint) (point, vector)) column
  have hweight := chartWeight_contDiffAt chart data point vector hpoint
  have hpositive := chartWeight_pos chart data point vector hpoint
  have hinverseWeight := hweight.inv hpositive.ne'
  have hinverseCube := (hweight.pow 3).inv (pow_ne_zero 3 hpositive.ne')
  apply (contDiffAt_piLp 2).mpr
  intro row
  have hlinearEntry := (contDiffAt_piLp 2).mp hlinear row
  have hfirstSum : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      ∑ column : SpatialIndex,
        fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ row column)
          pair.1 (EuclideanSpace.single direction 1) * pair.2 column) (point, vector) :=
    ContDiffAt.sum (fun column _ => (hentryDerivative row column).mul (hvectorEntry column))
  have hsecondSum : ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ first second)
          pair.1 (EuclideanSpace.single direction 1) * pair.2 first * pair.2 second) (point, vector) :=
    ContDiffAt.sum (fun first _ => ContDiffAt.sum (fun second _ =>
      ((hentryDerivative first second).mul (hvectorEntry first)).mul (hvectorEntry second)))
  change ContDiffAt ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
    ((Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) pair.1) pair.2)⁻¹ + viscosity) *
        (coordinatePrincipal (chart.metricInCoordinates data) pair.1 pair.2) row *
          fderiv ℝ (chart.volumeDensity data) pair.1 (EuclideanSpace.single direction 1) +
      chart.volumeDensity data pair.1 *
        ((Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) pair.1) pair.2)⁻¹ + viscosity) *
          (∑ column : SpatialIndex,
            fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ row column)
              pair.1 (EuclideanSpace.single direction 1) * pair.2 column) -
      chart.volumeDensity data pair.1 *
        ((Jang.coefficientWeight (coordinatePrincipal (chart.metricInCoordinates data) pair.1) pair.2) ^ 3)⁻¹ *
        (coordinatePrincipal (chart.metricInCoordinates data) pair.1 pair.2) row / 2 *
          (∑ first : SpatialIndex, ∑ second : SpatialIndex,
            fderiv ℝ (fun other => (chart.metricInCoordinates data other)⁻¹ first second)
              pair.1 (EuclideanSpace.single direction 1) * pair.2 first * pair.2 second)) (point, vector)
  exact ((((hinverseWeight.add contDiffAt_const).mul hlinearEntry).mul hdensityDerivative).add
      ((hdensity.fst'.mul (hinverseWeight.add contDiffAt_const)).mul hfirstSum)).sub
        ((((hdensity.fst'.mul hinverseCube).mul hlinearEntry).div_const 2).mul hsecondSum)

private theorem linearizedFields_contDiffAt (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity parameter : ℝ) (scalar : SpatialPoint → ℝ)
    (point vector : SpatialPoint) (hpoint : point ∈ chart.chart.target)
    (hscalar : ContDiffAt ℝ 1 scalar point) :
    ContDiffAt ℝ 1 (fun pair : SpatialPoint × SpatialPoint =>
      (chart.jangCoordinatePrincipal data viscosity pair.1 pair.2,
        fun direction => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
          direction pair.1 pair.2)) (point, vector) := by
  have hdensity := (chart.volumeDensity_contDiffAt data hpoint).of_le
    (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have htensor := (chart.jangCoordinateTensorSource_contDiffAt data point vector hpoint).of_le
    (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have hsource := hdensity.fst'.mul (htensor.neg.sub ((contDiffAt_const (c:=parameter)).mul hscalar.fst'))
  have hforcing (direction : SpatialIndex) : ContDiffAt ℝ 1
      (fun pair : SpatialPoint × SpatialPoint => chart.jangCoordinateLinearizedForcing data
        viscosity parameter scalar direction pair.1 pair.2) (point, vector) :=
    (((chart.jangCoordinateSpatialFlux_contDiffAt data viscosity direction point vector hpoint).of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).add
        (hsource.smul_const (EuclideanSpace.single direction 1))).neg
  exact ((chart.jangCoordinatePrincipal_contDiffAt data viscosity point vector hpoint).of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).prodMk (contDiffAt_pi.mpr hforcing)

theorem exists_local_holder_jang_linearized_fields
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity parameter : ℝ) (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (hcenter : center ∈ chart.chart.target) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius)) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧ ∃ bound ≥ (0 : ℝ),
      ∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
        ‖chart.jangCoordinatePrincipal data viscosity first (gradientField first) -
          chart.jangCoordinatePrincipal data viscosity second (gradientField second)‖ ≤
            bound * dist first second ^ (exponent : ℝ) ∧
        ∀ direction, ‖chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
            direction first (gradientField first) -
          chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
            direction second (gradientField second)‖ ≤
              bound * dist first second ^ (exponent : ℝ) := by
  let fields := fun pair : SpatialPoint × SpatialPoint =>
    (chart.jangCoordinatePrincipal data viscosity pair.1 pair.2,
      fun direction => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
        direction pair.1 pair.2)
  have hsmooth := linearizedFields_contDiffAt chart data viscosity parameter scalar center
    (gradientField center) hcenter
    (hscalar.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hradius)))
  obtain ⟨lipschitz, neighborhood, hneighborhood, hfieldsLipschitz⟩ := hsmooth.exists_lipschitzOnWith
  have hgradientAt : ContinuousAt gradientField center :=
    (hgradient.continuousOn hexponent).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hradius))
  have hnear := (continuousAt_id.prodMk hgradientAt).preimage_mem_nhds hneighborhood
  obtain ⟨localRadius, hlocalRadius, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hnear (inter_mem (isOpen_ball.mem_nhds (mem_ball_self hradius))
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨min localRadius radius, lt_min hlocalRadius hradius, min_le_right _ _,
    (lipschitz : ℝ) * (1 + (constant : ℝ)), by positivity, ?_⟩
  intro first hfirst second hsecond
  have hfirstLocal := ball_subset_ball (min_le_left localRadius radius) hfirst
  have hsecondLocal := ball_subset_ball (min_le_left localRadius radius) hsecond
  have hfirstNear := (hball hfirstLocal).1
  have hsecondNear := (hball hsecondLocal).1
  have hfirstSmall : dist first center < (1 / 2 : ℝ) := (hball hfirstLocal).2.2
  have hsecondSmall : dist second center < (1 / 2 : ℝ) := (hball hsecondLocal).2.2
  have hdistance : dist first second ≤ 1 := by
    have htriangle := dist_triangle first center second
    rw [dist_comm center second] at htriangle
    linarith
  have hpower : dist first second ≤ dist first second ^ (exponent : ℝ) :=
    Real.self_le_rpow_of_le_one dist_nonneg hdistance (by exact_mod_cast hexponentOne)
  have hgradientBound := hgradient.dist_le (hball hfirstLocal).2.1 (hball hsecondLocal).2.1
  have hpairBound : dist (first, gradientField first) (second, gradientField second) ≤
      (1 + (constant : ℝ)) * dist first second ^ (exponent : ℝ) := by
    rw [Prod.dist_eq]
    apply max_le
    · nlinarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ),
        mul_nonneg constant.coe_nonneg
          (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ))]
    · nlinarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent : ℝ)]
  have hfieldsBound : dist (fields (first, gradientField first)) (fields (second, gradientField second)) ≤
      ((lipschitz : ℝ) * (1 + (constant : ℝ))) * dist first second ^ (exponent : ℝ) := by
    exact (hfieldsLipschitz.dist_le_mul (first, gradientField first) hfirstNear
      (second, gradientField second) hsecondNear).trans
        ((mul_le_mul_of_nonneg_left hpairBound lipschitz.coe_nonneg).trans_eq (by ring))
  rw [Prod.dist_eq] at hfieldsBound
  have hprincipal : dist (fields (first, gradientField first)).1 (fields (second, gradientField second)).1 ≤
      ((lipschitz : ℝ) * (1 + (constant : ℝ))) * dist first second ^ (exponent : ℝ) :=
    (le_max_left _ _).trans hfieldsBound
  have hforcing : dist (fields (first, gradientField first)).2 (fields (second, gradientField second)).2 ≤
      ((lipschitz : ℝ) * (1 + (constant : ℝ))) * dist first second ^ (exponent : ℝ) :=
    (le_max_right _ _).trans hfieldsBound
  refine ⟨?_, fun direction => ?_⟩
  · simpa only [fields, dist_eq_norm] using hprincipal
  · simpa only [fields, dist_eq_norm] using
      (dist_le_pi_dist (fields (first, gradientField first)).2
        (fields (second, gradientField second)).2 direction).trans hforcing

theorem exists_completed_jang_linearized_holder_fields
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
    (viscosity parameter : ℝ) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar (ball center radius))
    (hscalarAE : scalar =ᵐ[volume.restrict (ball center radius)] localGraph function 0)
    (gradientField : SpatialPoint → SpatialPoint) (constant exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith constant exponent gradientField (ball center radius))
    (hgradientAE : gradientField =ᵐ[volume.restrict (ball center radius)]
      ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function)) :
    ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧ ∃ bound ≥ (0 : ℝ),
      ((fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point))
        =ᵐ[volume.restrict (ball center innerRadius)] fun point => chart.jangCoordinatePrincipal data viscosity point
          (ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function) point)) ∧
      (∀ direction, (fun point => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
          direction point (gradientField point)) =ᵐ[volume.restrict (ball center innerRadius)] fun point =>
        -(chart.jangCoordinateSpatialFlux data viscosity direction point
            (ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function) point) +
          (chart.volumeDensity data point *
            (-ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point) -
              parameter * ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function (chart.chart.symm point))) •
                EuclideanSpace.single direction 1)) ∧
      ∀ first ∈ ball center innerRadius, ∀ second ∈ ball center innerRadius,
        ‖chart.jangCoordinatePrincipal data viscosity first (gradientField first) -
          chart.jangCoordinatePrincipal data viscosity second (gradientField second)‖ ≤
            bound * dist first second ^ (exponent : ℝ) ∧
        ∀ direction, ‖chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
            direction first (gradientField first) -
          chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
            direction second (gradientField second)‖ ≤
              bound * dist first second ^ (exponent : ℝ) := by
  obtain ⟨innerRadius, hinnerRadius, hradii, bound, hbound, hholder⟩ :=
    chart.exists_local_holder_jang_linearized_fields data viscosity parameter center hradius
      (htarget (mem_ball_self hradius)) scalar hscalar gradientField constant exponent
      hexponent hexponentOne hgradient
  have hsource := chart.jangTensorSource_coordinate_ae data hcompact center radius htarget hinside
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination localGraph hgraph hvalue function
  have hvalueAE := Filter.EventuallyEq.trans hscalarAE (hvalue function)
  have hprincipalAE : (fun point => chart.jangCoordinatePrincipal data viscosity point (gradientField point))
      =ᵐ[volume.restrict (ball center radius)] fun point => chart.jangCoordinatePrincipal data viscosity point
        (ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function) point) :=
    hgradientAE.mono (fun point hpoint => congrArg (chart.jangCoordinatePrincipal data viscosity point) hpoint)
  have hforcingAE (direction : SpatialIndex) :
      (fun point => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar
        direction point (gradientField point)) =ᵐ[volume.restrict (ball center radius)] fun point =>
        -(chart.jangCoordinateSpatialFlux data viscosity direction point
            (ManifoldMixedGraph.coordinateGradientMap (ball center radius) (localGraph function) point) +
          (chart.volumeDensity data point *
            (-ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point) -
              parameter * ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function (chart.chart.symm point))) •
                EuclideanSpace.single direction 1) := by
    filter_upwards [hsource, hvalueAE, hgradientAE] with point hsourcePoint hvaluePoint hgradientPoint
    simp only [jangCoordinateLinearizedForcing, hgradientPoint, Function.comp_apply] at hvaluePoint ⊢
    rw [← hsourcePoint, hvaluePoint]
  exact ⟨innerRadius, hinnerRadius, hradii, bound, hbound,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii) hprincipalAE,
    fun direction => ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii) (hforcingAE direction),
    hholder⟩

end

end JSPPenrose.SmoothCoordinateChart
