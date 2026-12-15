module

public import JSPPenrose.HilbertFluxCoerciveExistence
public import JSPPenrose.WeightedDirichletEnergy
public import JSPPenrose.WeightedProfileFlux
public import JSPPenrose.CoupledMetricSource

/-!
The actual metric profile equation has a zero-boundary weak solution on
a bounded coordinate domain with positive viscosity and capillarity.
The metric-weighted energy and source are constructed from the given data.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory
open scoped NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 1800000 in
theorem exists_metric_profile_dirichlet_solution
    (domain : Set SpatialPoint) (hdomain : MeasurableSet domain) (hbounded : Bornology.IsBounded domain)
    (matrix : SpatialPoint → CovariantTensor) (hmatrix : Continuous matrix)
    (hpositive : ∀ point, (matrix point).PosSemidef)
    (density : SpatialPoint → ℝ) (hdensity : Continuous density) (hdensityPositive : ∀ point, 0 < density point)
    (matrixBound densityLower densityUpper matrixLower : ℝ)
    (hdensityLower : 0 < densityLower) (hmatrixLower : 0 < matrixLower)
    (hmatrixBound : ∀ᵐ point ∂volume.restrict domain, ‖matrix point‖ ≤ matrixBound)
    (hdensityBounds : ∀ᵐ point ∂volume.restrict domain,
      densityLower ≤ density point ∧ density point ≤ densityUpper)
    (hmatrixCoercive : ∀ᵐ point ∂volume.restrict domain, ∀ vector : SpatialPoint,
      matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (scale : ℝ) (hscale : 0 < scale)
    (prescribed : SpatialPoint → ℝ) (hprescribed : Continuous prescribed)
    (tensor : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) (htensor : Continuous tensor)
    (prescribedGradient : SpatialPoint → SpatialPoint) (hgradient : Continuous prescribedGradient)
    (frameBound weightBound tensorBound gradientBound : ℝ)
    (hframeBound : 0 ≤ frameBound) (hweightBound : 0 ≤ weightBound)
    (htensorBound : 0 ≤ tensorBound) (hgradientBound : 0 ≤ gradientBound)
    (hframeNorm : ∀ point, ‖positiveMatrixFrame (matrix point)‖ ≤ frameBound)
    (hweightNorm : ∀ point, |Real.sqrt (density point)| ≤ weightBound)
    (htensorNorm : ∀ point, ‖tensor point‖ ≤ tensorBound)
    (hgradientNorm : ∀ point, ‖prescribedGradient point‖ ≤ gradientBound)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ function : EllipticPdes.H1Graph.H01 volume domain,
      ∀ test : EllipticPdes.H1Graph.H01 volume domain,
        (∫ point, density point * inner ℝ
          (profileSpatialFlux scale hscale prescribed point
            (positiveMatrixFrame (matrix point)
              (EllipticPdes.H1Graph.gradL function.val point)))
          (positiveMatrixFrame (matrix point) (EllipticPdes.H1Graph.gradL test.val point))
          ∂volume.restrict domain) +
        viscosity * (∫ point, density point * inner ℝ
          (positiveMatrixFrame (matrix point) (EllipticPdes.H1Graph.gradL function.val point))
          (positiveMatrixFrame (matrix point) (EllipticPdes.H1Graph.gradL test.val point))
          ∂volume.restrict domain) +
        capillarity * (∫ point, density point *
          EllipticPdes.H1Graph.fnL function.val point * EllipticPdes.H1Graph.fnL test.val point
          ∂volume.restrict domain) =
        ∫ point, metricProfileSource scale hscale
          (fun point => positiveMatrixFrame (matrix point)) density prescribed tensor prescribedGradient
          point (EllipticPdes.H1Graph.gradL function.val point) *
          EllipticPdes.H1Graph.fnL test.val point ∂volume.restrict domain := by
  letI : IsFiniteMeasure (volume.restrict domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hbounded.isCompact_closure.measure_lt_top⟩
  letI : CompleteSpace (EllipticPdes.H1Graph.H01 volume domain) :=
    EllipticPdes.H1Graph.isClosed_H01.isComplete.completeSpace_coe
  let frame := fun point => positiveMatrixFrame (matrix point)
  let weight := fun point => Real.sqrt (density point)
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hpositive
  have hweight : Continuous weight := Real.continuous_sqrt.comp hdensity
  have hweightPositive (point : SpatialPoint) : 0 < weight point := Real.sqrt_pos.mpr (hdensityPositive point)
  obtain ⟨gradient, value, hcompact, hgradientAE, hvalueAE, henergyPositive, henergy⟩ :=
    exists_density_weighted_dirichlet_maps domain hdomain hbounded matrix density
      hframe.aestronglyMeasurable hdensity.aestronglyMeasurable
      matrixBound densityLower densityUpper matrixLower hdensityLower hmatrixLower
      (Eventually.of_forall hpositive) hmatrixBound hdensityBounds hmatrixCoercive
  let flux := weightedProfileFlux (V := SpatialPoint) scale hscale weight prescribed
  have hflux := weightedProfileFlux_continuous (V := SpatialPoint) scale hscale weight prescribed hweight hweightPositive hprescribed
  have hlipschitz := weightedProfileFlux_lipschitz (V := SpatialPoint) scale hscale weight prescribed hweightPositive
  have hzero := weightedProfileFlux_zero (V := SpatialPoint) scale hscale weight prescribed
  have hmonotone := weightedProfileFlux_monotone (V := SpatialPoint) scale hscale weight prescribed hweightPositive
  let source := metricProfileSource scale hscale frame weight prescribed tensor prescribedGradient
  have hsource := metricProfileSource_continuous scale hscale frame hframe weight prescribed
    hweight hprescribed tensor htensor prescribedGradient hgradient
  let sourceBound := weightBound *
    ((Module.finrank ℝ SpatialPoint + 1) * (tensorBound * frameBound ^ 2) + scale * (frameBound * gradientBound))
  have hsourceBound : ∀ point vector, |source point vector| ≤ sourceBound :=
    metricProfileSource_bound scale hscale frame weight prescribed tensor prescribedGradient
      frameBound weightBound tensorBound gradientBound hframeBound hweightBound htensorBound hgradientBound
      hframeNorm hweightNorm htensorNorm hgradientNorm
  let sourceArgument := EllipticPdes.H1Graph.gradL.comp (EllipticPdes.H1Graph.H01 volume domain).subtypeL
  obtain ⟨function, hfunction⟩ := HilbertFlux.exists_pointwise_source_solution_of_coercive_energy
    flux hflux ⟨Real.exp 1, (Real.exp_pos 1).le⟩ hlipschitz hzero hmonotone
    gradient value (densityLower * min matrixLower 1) henergyPositive henergy hcompact
    sourceArgument source hsource sourceBound (by dsimp only [sourceBound]; positivity)
    hsourceBound viscosity capillarity hviscosity hcapillarity
  refine ⟨function, fun test => ?_⟩
  have hfluxPair : inner ℝ
      (SpatialL2Flux.lift flux hflux ⟨Real.exp 1, (Real.exp_pos 1).le⟩ hlipschitz hzero (gradient function))
      (gradient test) =
      ∫ point, density point * inner ℝ
        (profileSpatialFlux scale hscale prescribed point (frame point (EllipticPdes.H1Graph.gradL function.val point)))
        (frame point (EllipticPdes.H1Graph.gradL test.val point)) ∂volume.restrict domain := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SpatialL2Flux.lift_ae flux hflux ⟨Real.exp 1, (Real.exp_pos 1).le⟩
      hlipschitz hzero (gradient function), hgradientAE function, hgradientAE test]
      with point hfluxPoint hfunctionPoint htestPoint
    rw [hfluxPoint, hfunctionPoint, htestPoint]
    change inner ℝ (weightedProfileFlux scale hscale weight prescribed point
      (weight point • frame point (EllipticPdes.H1Graph.gradL function.val point)))
      (weight point • frame point (EllipticPdes.H1Graph.gradL test.val point)) = _
    rw [weightedProfileFlux_frame_identity scale hscale weight prescribed hweightPositive frame,
      show weight point ^ 2 = density point from Real.sq_sqrt (hdensityPositive point).le]
  have hgradientPair : inner ℝ (gradient function) (gradient test) =
      ∫ point, density point * inner ℝ
        (frame point (EllipticPdes.H1Graph.gradL function.val point))
        (frame point (EllipticPdes.H1Graph.gradL test.val point)) ∂volume.restrict domain := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hgradientAE function, hgradientAE test] with point hfunctionPoint htestPoint
    rw [hfunctionPoint, htestPoint]
    change inner ℝ (weight point • frame point (EllipticPdes.H1Graph.gradL function.val point))
      (weight point • frame point (EllipticPdes.H1Graph.gradL test.val point)) = _
    rw [real_inner_smul_left, real_inner_smul_right]
    calc
      _ = weight point ^ 2 * inner ℝ
          (frame point (EllipticPdes.H1Graph.gradL function.val point))
          (frame point (EllipticPdes.H1Graph.gradL test.val point)) := by ring
      _ = _ := by rw [show weight point ^ 2 = density point from Real.sq_sqrt (hdensityPositive point).le]
  have hvaluePair : inner ℝ (value function) (value test) =
      ∫ point, density point * EllipticPdes.H1Graph.fnL function.val point *
        EllipticPdes.H1Graph.fnL test.val point ∂volume.restrict domain := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvalueAE function, hvalueAE test] with point hfunctionPoint htestPoint
    rw [hfunctionPoint, htestPoint, Real.inner_apply]
    change (weight point * EllipticPdes.H1Graph.fnL function.val point) *
      (weight point * EllipticPdes.H1Graph.fnL test.val point) = _
    calc
      _ = weight point ^ 2 * EllipticPdes.H1Graph.fnL function.val point *
          EllipticPdes.H1Graph.fnL test.val point := by ring
      _ = _ := by rw [show weight point ^ 2 = density point from Real.sq_sqrt (hdensityPositive point).le]
  have hsourcePair : inner ℝ
      (BoundedL2Superposition.lift source hsource sourceBound hsourceBound (sourceArgument function))
      (value test) =
      ∫ point, metricProfileSource scale hscale frame density prescribed tensor prescribedGradient point
        (EllipticPdes.H1Graph.gradL function.val point) * EllipticPdes.H1Graph.fnL test.val point
        ∂volume.restrict domain := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [BoundedL2Superposition.lift_ae source hsource sourceBound hsourceBound
      (sourceArgument function), hvalueAE test] with point hsourcePoint htestPoint
    rw [hsourcePoint, htestPoint, Real.inner_apply]
    change (weight point * profileTensorSource scale hscale prescribed
        (fun point => frameTensor (tensor point) (frame point))
        (fun point => frame point (prescribedGradient point)) point
        (frame point (EllipticPdes.H1Graph.gradL function.val point))) *
      (weight point * EllipticPdes.H1Graph.fnL test.val point) = _
    unfold metricProfileSource
    calc
      _ = weight point ^ 2 * profileTensorSource scale hscale prescribed
          (fun point => frameTensor (tensor point) (frame point))
          (fun point => frame point (prescribedGradient point)) point
          (frame point (EllipticPdes.H1Graph.gradL function.val point)) *
          EllipticPdes.H1Graph.fnL test.val point := by ring
      _ = _ := by rw [show weight point ^ 2 = density point from Real.sq_sqrt (hdensityPositive point).le]
  have hequation := hfunction test
  rw [hfluxPair, hgradientPair, hvaluePair, hsourcePair] at hequation
  exact hequation

end

end JSPPenrose.CoupledWarp
