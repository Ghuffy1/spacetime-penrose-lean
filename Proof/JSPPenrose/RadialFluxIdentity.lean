module

public import JSPPenrose.PolarIntegration

/-!
Radial integration by parts expressed in the same sphere integrals as the
ADM flux. This is the weak radial derivative identity for the flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

theorem norm_coordinateSpherePoint {radius : ℝ} (hradius : 0 ≤ radius)
    (direction : SpatialUnitSphere) : ‖radius • (direction : SpatialPoint)‖ = radius := by
  have hunit : ‖(direction : SpatialPoint)‖ = 1 := by simp
  rw [norm_smul, Real.norm_of_nonneg hradius, hunit, mul_one]

theorem continuousAt_spatialDivergence {field : SpatialPoint → CartesianPoint}
    {x : SpatialPoint} (hfield : ContDiffAt ℝ ∞ field x) :
    ContinuousAt (spatialDivergence field) x := by
  apply tendsto_finsetSum
  intro i _
  exact (continuous_apply i).continuousAt.comp
    (((hfield.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const)

theorem integrable_radial_integrationByParts {profile : ℝ → ℝ} {radius : ℝ}
    (hradius : 0 < radius) (hprofile : ContDiff ℝ 1 profile)
    (hcompact : HasCompactSupport profile) (hsupport : tsupport profile ⊆ Ioi radius)
    {field : SpatialPoint → CartesianPoint}
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ 1 field x) :
    Integrable (fun x => deriv profile ‖x‖ * radialContraction field x +
      profile ‖x‖ * spatialDivergence field x) (volume : Measure SpatialPoint) := by
  have hzero : (0 : ℝ) ∉ tsupport profile := by
    intro h
    exact (not_lt_of_ge hradius.le) (hsupport h)
  have hlocal (x : SpatialPoint) (hx : x ∈ tsupport (radialTest profile)) :
      ContDiffAt ℝ 1 field x :=
    hfield x (radialTest_tsupport_subset_exterior hsupport hx)
  apply (integrable_spatial_integrationByParts_of_support
    (radialTest_contDiff hprofile hzero) hlocal (radialTest_hasCompactSupport hcompact)).congr
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [radialTest_gradient_contraction (hprofile.differentiable one_ne_zero) hzero]
  rfl

theorem coordinateSphereIntegral_radial_linearCombination
    {radius : ℝ} (hradius : 0 ≤ radius) (first second : ℝ → ℝ)
    {f g : SpatialPoint → ℝ}
    (hf : Integrable (fun direction : SpatialUnitSphere =>
      f (radius • (direction : SpatialPoint))) unitSphereArea)
    (hg : Integrable (fun direction : SpatialUnitSphere =>
      g (radius • (direction : SpatialPoint))) unitSphereArea) :
    coordinateSphereIntegral radius (fun x => first ‖x‖ * f x + second ‖x‖ * g x) =
      first radius * coordinateSphereIntegral radius f +
        second radius * coordinateSphereIntegral radius g := by
  unfold coordinateSphereIntegral
  simp_rw [norm_coordinateSpherePoint hradius]
  rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul]
  ring

theorem coordinateSphereIntegral_radial_flux_identity
    {profile : ℝ → ℝ} {innerRadius radius : ℝ} (hradius : 0 < radius)
    (hinnerRadius : 0 ≤ innerRadius) (hsupport : tsupport profile ⊆ Ioi innerRadius)
    {field : SpatialPoint → CartesianPoint}
    (hfield : ∀ x : SpatialPoint, innerRadius < ‖x‖ → ContDiffAt ℝ ∞ field x) :
    coordinateSphereIntegral radius (fun x => deriv profile ‖x‖ * radialContraction field x +
        profile ‖x‖ * spatialDivergence field x) =
      deriv profile radius * coordinateSphereIntegral radius (radialContraction field) +
        profile radius * coordinateSphereIntegral radius (spatialDivergence field) := by
  by_cases hinner : innerRadius < radius
  · have hflux : ContinuousOn (radialContraction field)
        {x : SpatialPoint | innerRadius < ‖x‖} := by
      intro x hx
      have hnorm : x ≠ 0 := norm_pos_iff.mp (hinnerRadius.trans_lt hx)
      exact (continuousAt_radialContraction
        (fun i => (continuous_apply i).continuousAt.comp (hfield x hx).continuousAt)
        hnorm).continuousWithinAt
    have hdiv : ContinuousOn (spatialDivergence field)
        {x : SpatialPoint | innerRadius < ‖x‖} := fun x hx =>
      (continuousAt_spatialDivergence (hfield x hx)).continuousWithinAt
    exact coordinateSphereIntegral_radial_linearCombination hradius.le (deriv profile) profile
      (integrable_on_coordinateSphere hflux hradius hinner)
      (integrable_on_coordinateSphere hdiv hradius hinner)
  · have hout : radius ∉ tsupport profile := fun h => hinner (hsupport h)
    have hpzero := image_eq_zero_of_notMem_tsupport hout
    have hdout : radius ∉ tsupport (deriv profile) :=
      fun h => hout (tsupport_deriv_subset h)
    have hdzero := image_eq_zero_of_notMem_tsupport hdout
    unfold coordinateSphereIntegral
    simp_rw [norm_coordinateSpherePoint hradius.le, hpzero, hdzero]
    simp

theorem integral_radial_flux_identity {profile : ℝ → ℝ} {radius : ℝ}
    (hradius : 0 < radius) (hprofile : ContDiff ℝ 1 profile)
    (hcompact : HasCompactSupport profile) (hsupport : tsupport profile ⊆ Ioi radius)
    {field : SpatialPoint → CartesianPoint}
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x) :
    (∫ r in Ioi (0 : ℝ),
      deriv profile r * coordinateSphereIntegral r (radialContraction field) +
        profile r * coordinateSphereIntegral r (spatialDivergence field)) = 0 := by
  have hfieldOne (x : SpatialPoint) (hx : radius < ‖x‖) : ContDiffAt ℝ 1 field x :=
    (hfield x hx).of_le (by simp)
  have hintegrable := integrable_radial_integrationByParts
    hradius hprofile hcompact hsupport hfieldOne
  have hpolar := integral_eq_integral_coordinateSphereIntegral hintegrable
  calc
    _ = ∫ r in Ioi (0 : ℝ), coordinateSphereIntegral r
        (fun x => deriv profile ‖x‖ * radialContraction field x +
          profile ‖x‖ * spatialDivergence field x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact (coordinateSphereIntegral_radial_flux_identity hr hradius.le hsupport hfield).symm
    _ = ∫ x, deriv profile ‖x‖ * radialContraction field x +
        profile ‖x‖ * spatialDivergence field x := hpolar.symm
    _ = 0 := integral_radial_integrationByParts hradius hprofile hcompact hsupport hfieldOne

namespace AsymptoticEnd

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem integral_radial_curvature_flux_identity (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ 1 profile)
    (hcompact : HasCompactSupport profile) (hsupport : tsupport profile ⊆ Ioi endChart.radius) :
    (∫ radius in Ioi (0 : ℝ),
      deriv profile radius * coordinateSphereIntegral radius
        (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) +
      profile radius * coordinateSphereIntegral radius
        (scalarCurvatureDivergence (endChart.metricInCoordinates data))) = 0 := by
  let field : SpatialPoint → CartesianPoint :=
    fun x => scalarCurvatureFluxVector (endChart.metricInCoordinates data) x
  have hfield (x : SpatialPoint) (hx : endChart.radius < ‖x‖) : ContDiffAt ℝ ∞ field x := by
    apply endChart.scalarCurvatureFluxVector_contDiffAt data
    rwa [endChart.chart_target]
  have hgeneric := integral_radial_flux_identity endChart.radius_pos hprofile hcompact hsupport hfield
  calc
    _ = ∫ radius in Ioi (0 : ℝ),
        deriv profile radius * coordinateSphereIntegral radius (radialContraction field) +
        profile radius * coordinateSphereIntegral radius (spatialDivergence field) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro radius hradius
      change deriv profile radius * coordinateSphereIntegral radius
          (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) +
          profile radius * coordinateSphereIntegral radius
            (scalarCurvatureDivergence (endChart.metricInCoordinates data)) =
        deriv profile radius * coordinateSphereIntegral radius
          (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) +
          profile radius * coordinateSphereIntegral radius (spatialDivergence field)
      by_cases hend : endChart.radius < radius
      · have hdiv : coordinateSphereIntegral radius (spatialDivergence field) =
            coordinateSphereIntegral radius
              (scalarCurvatureDivergence (endChart.metricInCoordinates data)) := by
          unfold coordinateSphereIntegral
          congr 1
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro direction
          apply endChart.spatialDivergence_scalarCurvatureFluxVector data
          rw [endChart.chart_target]
          change endChart.radius < ‖radius • (direction : SpatialPoint)‖
          rw [norm_coordinateSpherePoint hradius.le]
          exact hend
        rw [hdiv]
      · have hout : radius ∉ tsupport profile := fun h => hend (hsupport h)
        rw [image_eq_zero_of_notMem_tsupport hout]
        simp
    _ = 0 := hgeneric

end AsymptoticEnd

end

end JSPPenrose
