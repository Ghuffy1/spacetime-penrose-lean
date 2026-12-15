import JSPPenrose.BrayHalfShellPotential
import JSPPenrose.BrayHalfJetMetric

/-! Divergence identity for the curvature current on the transition annulus. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


/-- Polar integration, specialized from the coordinate-sphere flux argument. -/
theorem integral_band_spheres
    (source : SpatialPoint → ℝ) {lower upper : ℝ}
    (hlower : 0 ≤ lower) (horder : lower ≤ upper)
    (hintegrable : IntegrableOn source
      {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ ≤ upper} volume) :
    (∫ point in {point : SpatialPoint | lower < ‖point‖ ∧ ‖point‖ ≤ upper}, source point) =
      ∫ radius in lower..upper, coordinateSphereIntegral radius source := by
  let annulus : Set SpatialPoint := {point | lower < ‖point‖ ∧ ‖point‖ ≤ upper}
  have hannulus : MeasurableSet annulus :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hextension : Integrable (annulus.indicator source) (volume : Measure SpatialPoint) :=
    (integrable_indicator_iff hannulus).mpr hintegrable
  have hsphere (radius : ℝ) (hradius : 0 < radius) :
      coordinateSphereIntegral radius (annulus.indicator source) =
        (Ioc lower upper).indicator
          (fun value => coordinateSphereIntegral value source) radius := by
    by_cases hmember : radius ∈ Ioc lower upper
    · rw [indicator_of_mem hmember]
      unfold coordinateSphereIntegral
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun direction => by
        apply indicator_of_mem
        change lower < ‖radius • (direction : SpatialPoint)‖ ∧
          ‖radius • (direction : SpatialPoint)‖ ≤ upper
        simpa only [norm_coordinateSpherePoint hradius.le, mem_Ioc] using hmember
    · rw [indicator_of_notMem hmember]
      unfold coordinateSphereIntegral
      have hzero (direction : SpatialUnitSphere) :
          annulus.indicator source (radius • (direction : SpatialPoint)) = 0 := by
        apply indicator_of_notMem
        change ¬(lower < ‖radius • (direction : SpatialPoint)‖ ∧
          ‖radius • (direction : SpatialPoint)‖ ≤ upper)
        simpa only [norm_coordinateSpherePoint hradius.le, mem_Ioc] using hmember
      simp only [hzero, integral_zero, mul_zero]
  calc
    _ = ∫ point, annulus.indicator source point := (integral_indicator hannulus).symm
    _ = ∫ radius in Ioi (0 : ℝ),
        coordinateSphereIntegral radius (annulus.indicator source) :=
      integral_eq_integral_coordinateSphereIntegral hextension
    _ = ∫ radius in Ioi (0 : ℝ), (Ioc lower upper).indicator
        (fun value => coordinateSphereIntegral value source) radius :=
      setIntegral_congr_fun measurableSet_Ioi hsphere
    _ = ∫ radius in Ioc lower upper, coordinateSphereIntegral radius source := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (show Ioc lower upper ⊆ Ioi 0 from fun _ hpoint => hlower.trans_lt hpoint.1)]
    _ = _ := (intervalIntegral.integral_of_le horder).symm


theorem closure_transition (hx : x ∈ closure (transition R)) :
    R/2 ≤ ‖x‖ ∧ ‖x‖ ≤ R :=
  closure_minimal (show transition R ⊆ {z : SpatialPoint | R/2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} from fun _ hy => ⟨hy.1.le,hy.2⟩) (isCompact_norm_band (R/2) R).isClosed hx

structure FieldShell (G : TensorField) (R : ℝ) : Prop where
  positive : 0 < R
  smooth : ∀ x : SpatialPoint, R/3 < ‖x‖ → ContDiffAt ℝ ∞ G x
  nonsingular : ∀ x : SpatialPoint, R/3 < ‖x‖ → (G x).det ≠ 0
  symmetric : ∀ x i j, G x i j = G x j i

namespace FieldShell
variable (h : FieldShell G R)
include h

theorem margin (hx : x ∈ closure (transition R)) :
    R/3 < ‖x‖ := by linarith only [h.positive,(closure_transition hx).1]

theorem smooth_flux (hx : R/3 < ‖x‖) :
    ContDiffAt ℝ ∞ (scalarCurvatureFluxVector G) x :=
  contDiffAt_pi.mpr (contDiffAt_scalarCurvatureFluxVector (h.smooth _ hx) (h.nonsingular _ hx))

theorem div_eq (hx : R/3 < ‖x‖) :
    spatialDivergence (scalarCurvatureFluxVector G) x = scalarCurvatureDivergence G x := by
  have hfield := (h.smooth_flux hx).differentiableAt (by simp)
  unfold spatialDivergence scalarCurvatureDivergence
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivative
  rw [fderiv_apply hfield i]
  rfl

theorem continuous_div :
    ContinuousOn (scalarCurvatureDivergence G) (closure (transition R)) :=
  (show ContinuousOn (spatialDivergence (scalarCurvatureFluxVector G))
    (closure (transition R)) from fun _ hx =>
      (continuousAt_spatialDivergence (h.smooth_flux (h.margin hx))).continuousWithinAt).congr
        fun _ hx => (h.div_eq (h.margin hx)).symm

theorem continuous_curvature : ContinuousOn (curvature G) (closure (transition R)) := by
  have hd : ContinuousOn (fun x => Real.sqrt (G x).det) (closure (transition R)) :=
    fun x hx => ((contDiffAt_tensor_det (smooth_entry (h.smooth _ (h.margin hx)))).continuousAt.sqrt).continuousWithinAt
  have hr : ContinuousOn (scalarCurvatureQuadraticRemainder G) (closure (transition R)) :=
    fun x hx => (contDiffAt_scalarCurvatureQuadraticRemainder (h.smooth _ (h.margin hx))
      (h.nonsingular _ (h.margin hx))).continuousAt.continuousWithinAt
  exact hd.mul ((h.continuous_div.add hr).congr fun _ hx =>
    scalarCurvature_eq_divergence_add_remainder (h.smooth _ (h.margin hx))
      (h.nonsingular _ (h.margin hx)))

theorem integral_div :
    (∫ x in transition R, scalarCurvatureDivergence G x) =
      coordinateSphereIntegral R (scalarCurvatureFluxIntegrand G) -
        coordinateSphereIntegral (R/2) (scalarCurvatureFluxIntegrand G) := by
  have hR := h.positive
  let V := scalarCurvatureFluxVector G
  have hi : IntegrableOn (spatialDivergence V) (transition R) :=
    (show ContinuousOn (spatialDivergence V) (closure (transition R)) from fun _ hx =>
      (continuousAt_spatialDivergence (h.smooth_flux (h.margin hx))).continuousWithinAt
    ).integrableOn_compact ((band_bdd _ _).isCompact_closure) |>.mono_set subset_closure
  have he := coordinateFlux_sub_eq_intervalIntegral_divergence
    (by positivity : 0 < R/3) (field:=V) (fun _ hx => h.smooth_flux hx)
    (by linarith : R/3 < R/2) (by linarith : R/2 ≤ R)
  refine (setIntegral_congr_fun (band_meas (R/2) R)
    (g:=spatialDivergence V) (fun _ hx => (h.div_eq (h.margin (subset_closure hx))).symm)).trans ?_
  exact (integral_band_spheres _ (by positivity : 0 ≤ R/2) (by linarith) hi).trans he.symm

end FieldShell

end JSPPenrose.BrayHalf.Shell
