import JSPPenrose.TwistCurl

/-! Exterior derivative of the normalized shift one-form in any positive chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open scoped Develop.Instances
open Develop

variable (c : SmoothCoordinateChart X) {y : SpatialPoint}

def shiftForm (R : Potentials d) (y : SpatialPoint) : Develop.Dual SpatialPoint :=
  (R.N (c.chart.symm y))⁻¹ • SmoothFlow.dual c d R.Y y

def alt (D : Develop.Form SpatialPoint) : Develop.Form SpatialPoint := D - D.flip

lemma shift_derivative (hy : y ∈ c.chart.target) (hn : 0 < R.N (c.chart.symm y))
    (v w : SpatialPoint) :
    R.N (c.chart.symm y) * fderiv ℝ (shiftForm c R) y v w +
      mvfderiv (I := 𝓡∂ 3) R.N (c.chart.symm y) (c.inverseDifferential y v) *
        shiftForm c R y w = fderiv ℝ (SmoothFlow.dual c d R.Y) y v w := by
  have hs : ContDiffAt ℝ ∞ (R.N ∘ c.chart.symm) y := contMDiffAt_iff_contDiffAt.mp
    ((R.regular _).comp y (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)))
  have he : (R.N ∘ c.chart.symm) * (fun x => shiftForm c R x w) =ᶠ[𝓝 y]
      (fun x => SmoothFlow.dual c d R.Y x w) := by
    filter_upwards [hs.continuousAt.eventually_ne hn.ne'] with z hz
    change R.N (c.chart.symm z) ≠ 0 at hz
    simp [shiftForm,hz]
  have hd : DifferentiableAt ℝ (shiftForm c R) y :=
    ((hs.inv hn.ne').smul (dual_smooth c d R.shift hy)).differentiableAt (by simp)
  have hh := ((hs.differentiableAt (by simp)).hasFDerivAt.mul
    (hd.clm_apply (differentiableAt_const w)).hasFDerivAt).fderiv
  have hi := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L v) hh
  rw [he.fderiv_eq,fderiv_clm_apply ((dual_smooth c d R.shift hy).differentiableAt (by simp))
    (differentiableAt_const w),fderiv_clm_apply hd (differentiableAt_const w)] at hi
  have hp := partial_scalar c hy ((R.regular _).mdifferentiableAt (by simp)) v
  simp [hp] at hi
  linarith only [hi]

lemma chart_curl (hy : y ∈ c.chart.target) (hn : 0 < R.N (c.chart.symm y))
    (v w : SpatialPoint) :
    curlNumerator R (c.inverseDifferential y v) (c.inverseDifferential y w) =
      R.N (c.chart.symm y) ^ 2 * alt (fderiv ℝ (shiftForm c R) y) v w := by
  have h1 := shift_derivative c hy hn v w
  have h2 := shift_derivative c hy hn w v
  rw [dual_derivative c d R.shift hy v w,frame_symm c d hy w v] at h1
  rw [dual_derivative c d R.shift hy w v] at h2
  have hsub := congrArg (fun a : ℝ => R.N (c.chart.symm y) * a) (congrArg₂ (· - ·) h1 h2)
  have h (u : SpatialPoint) : shiftForm c R y u = (R.N (c.chart.symm y))⁻¹ *
      d.metric.inner (c.chart.symm y) (R.Y (c.chart.symm y)) (c.inverseDifferential y u) := by
    rw [shiftForm,smul_apply,smul_eq_mul,dual_at c d R.Y hy]
  rw [h v,h w] at hsub
  field_simp at hsub
  rw [curlNumerator,alt,sub_apply,sub_apply,flip_apply]
  linarith only [hsub]

lemma curl_push (hx : x ∈ c.chart.source) (hn : 0 < R.N x) (v w : SpatialTangent x) :
    curlNumerator R v w =
      R.N x ^ 2 * alt (fderiv ℝ (shiftForm c R) (c.chart x)) (push c x v) (push c x w) := by
  obtain ⟨z,hz,rfl⟩ : ∃ z ∈ c.chart.target, c.chart.symm z = x :=
    ⟨c.chart x,c.chart.map_source hx,c.chart.left_inv hx⟩
  rw [c.chart.right_inv hz]
  have he (u : SpatialTangent (c.chart.symm z)) : c.inverseDifferential z (push c _ u) = u := by
    have hh := c.chart_differentiable.symm_comp_deriv hx
    rw [c.chart.right_inv hz] at hh
    exact DFunLike.congr_fun hh u
  rw [← chart_curl c hz hn,he,he]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
