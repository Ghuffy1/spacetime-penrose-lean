module

public import JSPPenrose.CurvatureIntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Compact radial test functions supported away from the coordinate origin.
Their coordinate derivatives give the radial contraction in the flux integral.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

def radialTest (profile : ℝ → ℝ) (x : SpatialPoint) : ℝ := profile ‖x‖

theorem tsupport_radialTest_subset (profile : ℝ → ℝ) :
    tsupport (radialTest profile) ⊆ (fun x : SpatialPoint => ‖x‖) ⁻¹' tsupport profile :=
  tsupport_comp_subset_preimage profile continuous_norm

theorem radialTest_hasCompactSupport {profile : ℝ → ℝ}
    (hsupport : HasCompactSupport profile) : HasCompactSupport (radialTest profile) := by
  obtain ⟨radius, _, hbound⟩ := hsupport.isBounded.exists_pos_norm_lt
  apply (isCompact_closedBall (0 : SpatialPoint) radius).of_isClosed_subset
    (isClosed_tsupport (radialTest profile))
  intro x hx
  have h := hbound ‖x‖ (tsupport_radialTest_subset profile hx)
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_norm] using h.le

theorem radialTest_contDiff {profile : ℝ → ℝ} (hprofile : ContDiff ℝ 1 profile)
    (hzero : (0 : ℝ) ∉ tsupport profile) : ContDiff ℝ 1 (radialTest profile) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · have hout : x ∉ tsupport (radialTest profile) := by
      intro hs
      apply hzero
      have h := tsupport_radialTest_subset profile hs
      change ‖x‖ ∈ tsupport profile at h
      simpa only [hx, norm_zero] using h
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hout)
  · exact hprofile.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem partialDerivative_norm {x : SpatialPoint} (hx : x ≠ 0) (i : SpatialIndex) :
    partialDerivative i (fun y : SpatialPoint => ‖y‖) x = x i / ‖x‖ := by
  have hnorm : DifferentiableAt ℝ (fun y : SpatialPoint => ‖y‖) x :=
    (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
  have hsquare := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
    derivative (spatialDirection i)) (hnorm.hasFDerivAt.pow 2).fderiv
  rw [fderiv_norm_sq_apply] at hsquare
  simp only [smul_apply, innerSL_apply_apply, spatialDirection,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real,
    Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul] at hsquare
  norm_num at hsquare
  unfold partialDerivative spatialDirection
  apply (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr
  nlinarith [hsquare]

theorem partialDerivative_radialTest {profile : ℝ → ℝ}
    (hprofile : Differentiable ℝ profile) {x : SpatialPoint} (hx : x ≠ 0)
    (i : SpatialIndex) :
    partialDerivative i (radialTest profile) x = deriv profile ‖x‖ * (x i / ‖x‖) := by
  have hnorm : DifferentiableAt ℝ (fun y : SpatialPoint => ‖y‖) x :=
    (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 _ x).differentiableAt one_ne_zero
  have hchain := ((hprofile ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm.hasFDerivAt).fderiv
  change (fderiv ℝ (profile ∘ (norm : SpatialPoint → ℝ)) x) (spatialDirection i) = _
  rw [hchain]
  simp only [smul_apply, smul_eq_mul]
  rw [← partialDerivative, partialDerivative_norm hx]

theorem radialTest_tsupport_subset_exterior {profile : ℝ → ℝ} {radius : ℝ}
    (hsupport : tsupport profile ⊆ Ioi radius) :
    tsupport (radialTest profile) ⊆ {x : SpatialPoint | radius < ‖x‖} := by
  intro x hx
  exact hsupport (tsupport_radialTest_subset profile hx)

def radialContraction (field : SpatialPoint → CartesianPoint) (x : SpatialPoint) : ℝ :=
  ∑ i, field x i * (x i / ‖x‖)

theorem radialTest_gradient_contraction {profile : ℝ → ℝ}
    (hprofile : Differentiable ℝ profile) (hzero : (0 : ℝ) ∉ tsupport profile)
    (field : SpatialPoint → CartesianPoint) (x : SpatialPoint) :
    (∑ i, partialDerivative i (radialTest profile) x * field x i) =
      deriv profile ‖x‖ * radialContraction field x := by
  by_cases hx : x = 0
  · subst x
    have hout : (0 : SpatialPoint) ∉ tsupport (radialTest profile) := by
      intro hs
      apply hzero
      have h := tsupport_radialTest_subset profile hs
      simpa using h
    simp [partialDerivative, fderiv_of_notMem_tsupport ℝ hout, radialContraction]
  · simp only [partialDerivative_radialTest hprofile hx, radialContraction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem integral_radial_integrationByParts {profile : ℝ → ℝ} {radius : ℝ}
    (hradius : 0 < radius) (hprofile : ContDiff ℝ 1 profile)
    (hcompact : HasCompactSupport profile) (hsupport : tsupport profile ⊆ Ioi radius)
    {field : SpatialPoint → CartesianPoint}
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ 1 field x) :
    (∫ x, deriv profile ‖x‖ * radialContraction field x +
      profile ‖x‖ * spatialDivergence field x) = 0 := by
  have hzero : (0 : ℝ) ∉ tsupport profile := by
    intro h
    exact (not_lt_of_ge hradius.le) (hsupport h)
  have hradial := radialTest_contDiff hprofile hzero
  have hlocal (x : SpatialPoint) (hx : x ∈ tsupport (radialTest profile)) :
      ContDiffAt ℝ 1 field x :=
    hfield x (radialTest_tsupport_subset_exterior hsupport hx)
  have hIBP := integral_spatial_integrationByParts_of_support hradial hlocal
    (radialTest_hasCompactSupport hcompact)
  calc
    _ = ∫ x, (∑ i, partialDerivative i (radialTest profile) x * field x i) +
        radialTest profile x * spatialDivergence field x := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [radialTest_gradient_contraction (hprofile.differentiable one_ne_zero) hzero]
      rfl
    _ = 0 := hIBP

namespace AsymptoticEnd

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem integral_radial_curvatureFlux_integrationByParts (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ 1 profile)
    (hcompact : HasCompactSupport profile) (hsupport : tsupport profile ⊆ Ioi endChart.radius) :
    (∫ x, deriv profile ‖x‖ *
        scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data) x +
      profile ‖x‖ * scalarCurvatureDivergence (endChart.metricInCoordinates data) x) = 0 := by
  have hzero : (0 : ℝ) ∉ tsupport profile := by
    intro h
    exact (not_lt_of_ge endChart.radius_pos.le) (hsupport h)
  have hsupportEnd : tsupport (radialTest profile) ⊆ endChart.chart.target := by
    rw [endChart.chart_target]
    exact radialTest_tsupport_subset_exterior hsupport
  have hIBP := endChart.integral_curvatureFlux_integrationByParts data
    (radialTest_contDiff hprofile hzero) (radialTest_hasCompactSupport hcompact) hsupportEnd
  calc
    _ = ∫ x, (∑ i, partialDerivative i (radialTest profile) x *
          scalarCurvatureFluxVector (endChart.metricInCoordinates data) x i) +
        radialTest profile x * scalarCurvatureDivergence (endChart.metricInCoordinates data) x := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [radialTest_gradient_contraction (hprofile.differentiable one_ne_zero) hzero]
      rfl
    _ = 0 := hIBP

end AsymptoticEnd

end

end JSPPenrose
