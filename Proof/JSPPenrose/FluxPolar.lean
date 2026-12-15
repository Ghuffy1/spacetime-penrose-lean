import JSPPenrose.FluxCutoff

/-! Polar integration of a continuous exterior charge against the taper derivative. The radial formula uses the same sphere measure as the ADM energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FluxCutoff
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

variable {R d a : ℝ} {f : SpatialPoint → ℝ}

theorem sphere_continuous (ha : 0 ≤ a) (hf : ∀ x, a < ‖x‖ → ContinuousAt f x) :
    ContinuousOn (fun t => coordinateSphereIntegral t f) (Ioi a) := by
  have h : ContinuousOn (fun t => ∫ v : SpatialUnitSphere,
      f (t • (v : SpatialPoint)) ∂unitSphereArea) (Ioi a) := by
    apply continuousOn_integral_of_compact_support (k:=univ)
      (f:=fun t (v : SpatialUnitSphere) => f (t • (v : SpatialPoint))) isCompact_univ
    · intro p hp
      have hr : a < p.1 := hp.1
      have out : a < ‖p.1 • (p.2 : SpatialPoint)‖ := by
        rw [norm_coordinateSpherePoint (ha.trans hr.le)]
        exact hr
      have sm : Continuous (fun p : ℝ × SpatialUnitSphere => p.1 • (p.2 : SpatialPoint)) := by
        fun_prop
      have hpt : ContinuousAt (fun t : ℝ × SpatialUnitSphere => f (t.1 • (t.2 : SpatialPoint))) p :=
        (hf _ out).tendsto.comp (sm.tendsto p)
      exact hpt.continuousWithinAt
    · simp
  exact (continuous_id.pow 2).continuousOn.mul h

theorem kernel_spatial (hR : a < R) (hd : 0 < d)
    (hf : ∀ x, a < ‖x‖ → ContinuousAt f x) :
    Integrable (fun x => kernel R d ‖x‖ * f x) := by
  let k := fun x : SpatialPoint => kernel R d ‖x‖ * f x
  have van (x : SpatialPoint) (hx : ‖x‖ ∉ Icc R (R+d)) : k x = 0 := by
    simp [k,kernel_out hd hx]
  have cont : Continuous k := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : a < ‖x‖
    · exact (((kernel_continuous R d).comp continuous_norm).continuousAt).mul (hf x h)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_norm.tendsto x).eventually_lt_const ((le_of_not_gt h).trans_lt hR)]
      with y hy using van y (fun h => hy.not_ge h.1)
  apply cont.integrable_of_hasCompactSupport
  refine (isCompact_closedBall (0:SpatialPoint) (R+d)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  by_contra h
  exact hx (van x (fun H => h H.2))

theorem taper_polar (ha : 0 ≤ a) (hR : a < R) (hd : 0 < d)
    (hf : ∀ x, a < ‖x‖ → ContinuousAt f x) :
    (∫ x, kernel R d ‖x‖ * f x) =
      ∫ t in Icc R (R+d), kernel R d t * coordinateSphereIntegral t f := by
  rw [integral_eq_integral_coordinateSphereIntegral (kernel_spatial hR hd hf)]
  have eq : (∫ t in Ioi (0:ℝ), coordinateSphereIntegral t (fun x => kernel R d ‖x‖ * f x)) =
      ∫ t in Ioi (0:ℝ), kernel R d t * coordinateSphereIntegral t f := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    unfold coordinateSphereIntegral
    simp only [norm_coordinateSpherePoint ht.le,integral_const_mul]
    ring
  rw [eq]
  have van : ∀ t ∉ Icc R (R+d), kernel R d t * coordinateSphereIntegral t f = 0 :=
    fun t ht => by rw [kernel_out hd ht,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc R (R+d)) van]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    van t (fun h => ht ((ha.trans_lt hR).trans_le h.1))

end JSPPenrose.FluxCutoff
