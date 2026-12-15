module

public import JSPPenrose.CompactDivergence

/-!
Compactly supported integration by parts for the actual scalar-curvature
connection flux on the asymptotic end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalarCurvatureFluxVector_contDiffAt (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    ContDiffAt ℝ ∞ (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y) x := by
  apply contDiffAt_pi.mpr
  intro i
  exact contDiffAt_scalarCurvatureFluxVector (endChart.metricInCoordinates_contDiffAt data hx)
    (endChart.metricInCoordinates_posDef data hx).det_pos.ne' i

theorem spatialDivergence_scalarCurvatureFluxVector (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    spatialDivergence (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y) x =
      scalarCurvatureDivergence (endChart.metricInCoordinates data) x := by
  have hfield := (endChart.scalarCurvatureFluxVector_contDiffAt data hx).differentiableAt (by simp)
  unfold spatialDivergence scalarCurvatureDivergence
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivative
  rw [fderiv_apply hfield i]
  rfl

theorem integral_curvatureFlux_integrationByParts (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {test : SpatialPoint → ℝ} (htest : ContDiff ℝ 1 test)
    (hcompact : HasCompactSupport test) (hsupport : tsupport test ⊆ endChart.chart.target) :
    (∫ x, (∑ i, partialDerivative i test x *
        scalarCurvatureFluxVector (endChart.metricInCoordinates data) x i) +
      test x * scalarCurvatureDivergence (endChart.metricInCoordinates data) x) = 0 := by
  have hlocal (x : SpatialPoint) (hx : x ∈ tsupport test) :
      ContDiffAt ℝ 1 (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y) x :=
    (endChart.scalarCurvatureFluxVector_contDiffAt data (hsupport hx)).of_le (by simp)
  have hIBP := integral_spatial_integrationByParts_of_support htest hlocal hcompact
  calc
    _ = ∫ x, (∑ i, partialDerivative i test x *
        scalarCurvatureFluxVector (endChart.metricInCoordinates data) x i) +
        test x * spatialDivergence
          (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y) x := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      by_cases hx : x ∈ tsupport test
      · rw [endChart.spatialDivergence_scalarCurvatureFluxVector data (hsupport hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    _ = 0 := hIBP

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radius_spatialDivergence_curvatureFlux_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn
        (spatialDivergence (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨radius, hradius, hrend, hintegrable⟩ :=
    endChart.exists_radius_scalarCurvatureDivergence_integrable data hdecay hconstraints
  refine ⟨radius, hradius, hrend, hintegrable.congr ?_⟩
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro x hx
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hrend.trans_lt hx
  exact (endChart.spatialDivergence_scalarCurvatureFluxVector data htarget).symm

end

end JSPPenrose.AsymptoticEnd
