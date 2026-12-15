module

public import JSPPenrose.GradientDecay

/-!
The regularized gradient source in the strict conformal direction has
integrable decay on the asymptotic end. This estimate uses the scalar
direction and the coefficient decay required by the elliptic construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def regularizedLaplacianSource (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (point : M) : ℝ :=
  drift point * data.regularizedGradientNorm function regularizer point + forcing point

theorem regularizedLaplacianSource_continuous (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing) :
    Continuous (data.regularizedLaplacianSource function drift regularizer forcing) :=
  (hdrift.mul (data.regularizedGradientNorm_continuous function regularizer hsmooth hregularizer)).add hforcing

end SmoothInitialData

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_radius_regularizedSource_integrable (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (beta delta : ℝ) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hdriftDecay : DerivativeDecay 0 (1 + beta) (drift ∘ endChart.chart.symm))
    (hregularizerDecay : DerivativeDecay 0 2 (regularizer ∘ endChart.chart.symm))
    (hforcingDecay : DerivativeDecay 0 (3 + delta) (forcing ∘ endChart.chart.symm)) :
    ∃ radius ≥ (1 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (data.regularizedLaplacianSource function drift regularizer forcing ∘ endChart.chart.symm)
        {point : SpatialPoint | radius < ‖point‖} (volume : Measure SpatialPoint) := by
  obtain ⟨gradientConstant, hgradientConstant, gradientRadius, _, hgradientEnd, hgradient⟩ :=
    endChart.exists_radius_gradientNorm_bound data function hsmooth hdecay hfunction
  obtain ⟨driftConstant, hdriftConstant, driftRadius, _, hdriftBound⟩ := hdriftDecay
  obtain ⟨regularizerConstant, hregularizerConstant, regularizerRadius, _, hregularizerBound⟩ := hregularizerDecay
  obtain ⟨forcingConstant, hforcingConstant, forcingRadius, _, hforcingBound⟩ := hforcingDecay
  let radius := max 1 (max gradientRadius (max driftRadius (max regularizerRadius forcingRadius)))
  have hrone : 1 ≤ radius := le_max_left _ _
  have hrgradient : gradientRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrdrift : driftRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrregularizer : regularizerRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hrforcing : forcingRadius ≤ radius :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hrend : endChart.radius ≤ radius := hgradientEnd.trans hrgradient
  have htarget : {point : SpatialPoint | radius < ‖point‖} ⊆ endChart.chart.target := by
    intro point hpoint
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hset : MeasurableSet {point : SpatialPoint | radius < ‖point‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hgradientContinuous := data.regularizedGradientNorm_continuous function regularizer hsmooth hregularizer
  have htermContinuous : ContinuousOn (fun point : SpatialPoint =>
      drift (endChart.chart.symm point) *
        data.regularizedGradientNorm function regularizer (endChart.chart.symm point))
      {point : SpatialPoint | radius < ‖point‖} :=
    ((hdrift.mul hgradientContinuous).comp_continuousOn endChart.chart.symm.continuousOn).mono htarget
  have hforcingContinuous : ContinuousOn (forcing ∘ endChart.chart.symm)
      {point : SpatialPoint | radius < ‖point‖} :=
    (hforcing.comp_continuousOn endChart.chart.symm.continuousOn).mono htarget
  have hterm : IntegrableOn (fun point : SpatialPoint => drift (endChart.chart.symm point) *
      data.regularizedGradientNorm function regularizer (endChart.chart.symm point))
      {point : SpatialPoint | radius < ‖point‖} (volume : Measure SpatialPoint) := by
    apply integrableOn_of_power_decay hrone (show 3 < 3 + beta by linarith)
      (show 0 ≤ driftConstant * (gradientConstant + regularizerConstant) by positivity)
      (htermContinuous.aestronglyMeasurable hset)
    intro point hpoint
    have hpositive : 0 < ‖point‖ := zero_lt_one.trans (hrone.trans_lt hpoint)
    have hd : ‖drift (endChart.chart.symm point)‖ ≤
        driftConstant * ‖point‖ ^ (-(1 + beta)) := by
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
        hdriftBound 0 (by rfl) point (hrdrift.trans_lt hpoint)
    have hz : ‖regularizer (endChart.chart.symm point)‖ ≤
        regularizerConstant * ‖point‖ ^ (-2 : ℝ) := by
      simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
        hregularizerBound 0 (by rfl) point (hrregularizer.trans_lt hpoint)
    have hnorm : data.regularizedGradientNorm function regularizer (endChart.chart.symm point) ≤
        (gradientConstant + regularizerConstant) * ‖point‖ ^ (-2 : ℝ) := by
      apply (data.regularizedGradientNorm_le function regularizer (endChart.chart.symm point)).trans
      calc
        _ ≤ gradientConstant * ‖point‖ ^ (-2 : ℝ) + regularizerConstant * ‖point‖ ^ (-2 : ℝ) :=
          add_le_add (hgradient point (hrgradient.trans_lt hpoint)) hz
        _ = _ := by ring
    have hnonnegative : 0 ≤ data.regularizedGradientNorm function regularizer (endChart.chart.symm point) :=
      Real.sqrt_nonneg _
    rw [norm_mul, Real.norm_of_nonneg hnonnegative]
    calc
      _ ≤ (driftConstant * ‖point‖ ^ (-(1 + beta))) *
          ((gradientConstant + regularizerConstant) * ‖point‖ ^ (-2 : ℝ)) :=
        mul_le_mul hd hnorm hnonnegative (by positivity)
      _ = (driftConstant * (gradientConstant + regularizerConstant)) * ‖point‖ ^ (-(3 + beta)) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hpositive]
        congr 2
        ring
  have hforce : IntegrableOn (forcing ∘ endChart.chart.symm)
      {point : SpatialPoint | radius < ‖point‖} (volume : Measure SpatialPoint) := by
    apply integrableOn_of_power_decay hrone (show 3 < 3 + delta by linarith)
      hforcingConstant.le (hforcingContinuous.aestronglyMeasurable hset)
    intro point hpoint
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hforcingBound 0 (by rfl) point (hrforcing.trans_lt hpoint)
  refine ⟨radius, hrone, hrend, ?_⟩
  apply (hterm.add hforce).congr
  exact Eventually.of_forall (fun point => rfl)

end AsymptoticEnd

end

end JSPPenrose
