import JSPPenrose.BrayHalfRise

/-! Smooth radial shells approximate coordinate sphere integrals from above. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff
namespace Diffuse

local instance sphereFinite : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

variable {G : SpatialPoint → ℝ} {r t s S : ℝ}

theorem sphere_continuous (hG : Continuous G) (hb : ∀ z, G z ∈ Icc (0:ℝ) 1) :
    Continuous (fun r => coordinateSphereIntegral r G) := by
  unfold coordinateSphereIntegral
  apply Continuous.mul (continuous_id.pow 2)
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun r => (show Continuous (fun v : SpatialUnitSphere =>
      G (r • (v:SpatialPoint))) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    exact (Real.norm_of_nonneg (hb _).1).trans_le (hb _).2
  · exact integrable_const _
  exact Eventually.of_forall fun v =>
    (hG.comp (continuous_id.smul (continuous_const (y:=(v:SpatialPoint))))).continuousAt

theorem rise_deriv_nonneg (r : ℝ) (ht : 0 < t) (s : ℝ) : 0 ≤ deriv (rise r t) s := by
  apply Monotone.deriv_nonneg
  exact fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) ht.le)

theorem rise_deriv_zero (ht : 0 < t) (h : s ∉ Icc r (r+t)) : deriv (rise r t) s = 0 := by
  rcases lt_or_ge s r with hr|hr
  · exact ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hr).mono fun _ hs => rise_low ht (le_of_lt hs))).deriv
  have hu : r+t < s := lt_of_not_ge fun hs => h ⟨hr,hs⟩
  exact ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
    ((lt_mem_nhds hu).mono fun _ hs => rise_high ht (le_of_lt hs))).deriv

theorem rise_integral (r : ℝ) (ht : 0 < t) :
    (∫ s in Icc r (r+t), deriv (rise r t) s) = 1 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right ht.le),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (rise_smooth _ _).differentiable (by simp) x)
      (((rise_smooth r t).continuous_deriv (by simp)).intervalIntegrable _ _),
    rise_high ht le_rfl,rise_low ht le_rfl,sub_zero]

def radialWeight (r t : ℝ) (G : SpatialPoint → ℝ) (z : SpatialPoint) :=
  deriv (rise r t) ‖z‖ * G z

theorem radialWeight_integrable (hG : Continuous G) (r : ℝ) (ht : 0 < t) :
    Integrable (radialWeight r t G) := by
  have hc : Continuous (radialWeight r t G) :=
    (((rise_smooth r t).continuous_deriv (by simp)).comp continuous_norm).mul hG
  apply hc.integrable_of_hasCompactSupport
  apply (isCompact_closedBall (0:SpatialPoint) (r+t)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hz (by
    rw [radialWeight,rise_deriv_zero ht (fun he => h.not_ge he.2),zero_mul]))

theorem radialWeight_sphere (G : SpatialPoint → ℝ) (r t : ℝ) (hs : 0 < s) :
    coordinateSphereIntegral s (radialWeight r t G) =
      deriv (rise r t) s * coordinateSphereIntegral s G := by
  unfold coordinateSphereIntegral radialWeight
  have hv (v : SpatialUnitSphere) := mem_sphere_zero_iff_norm.mp v.property
  simp only [norm_smul,Real.norm_of_nonneg hs.le,hv,mul_one]
  rw [integral_const_mul]
  ring

theorem radialWeight_bound (hG : Continuous G) (hb : ∀ z, G z ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (ht : 0 < t)
    (hS : ∀ s ∈ Icc r (r+t), coordinateSphereIntegral s G ≤ S) :
    (∫ z, radialWeight r t G z) ≤ S := by
  let H := fun s => deriv (rise r t) s * coordinateSphereIntegral s G
  have hz (s : ℝ) (hs : s ∉ Icc r (r+t)) : H s = 0 := by
    unfold H
    rw [rise_deriv_zero ht hs,zero_mul]
  have hc := (rise_smooth r t).continuous_deriv (by simp)
  calc
    _ = ∫ s in Ioi (0:ℝ), H s := by
      rw [integral_eq_integral_coordinateSphereIntegral (radialWeight_integrable hG r ht)]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => radialWeight_sphere G r t hs
    _ = ∫ s in Icc r (r+t), H s := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (s:=Ioi (0:ℝ)) (fun s hs => hz s (fun h => hs (hr.trans_le h.1))),
        setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    _ ≤ ∫ s in Icc r (r+t), deriv (rise r t) s * S := by
      apply setIntegral_mono_on
        ((hc.mul (sphere_continuous hG hb)).continuousOn.integrableOn_compact isCompact_Icc)
        ((hc.mul (continuous_const (y:=S))).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
      exact fun _ hs => mul_le_mul_of_nonneg_left (hS _ hs) (rise_deriv_nonneg _ ht _)
    _ = S := by rw [integral_mul_const,rise_integral r ht,one_mul]
end Diffuse

end JSPPenrose.BrayHalf

