import JSPPenrose.KillingSlice
import JSPPenrose.SchwarzschildClosedShift

/-! The intrinsic twist condition implies symmetry of the differentiated shift in isotropic coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}

namespace Slice
variable (S : Slice P) (c : SmoothCoordinateChart M) {y : SpatialPoint}

lemma derivative_identity (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    P.s (c.chart.symm y) * fderiv ℝ (S.normalized c) y v w +
      mvfderiv (I := 𝓡∂ 3) P.s (c.chart.symm y) (c.inverseDifferential y v) *
        (S.normalized c y w) = fderiv ℝ (dual c S.g S.X) y v w := by
  have hs : ContDiffAt ℝ ∞ (P.s ∘ c.chart.symm) y := contMDiffAt_iff_contDiffAt.mp
    ((P.s_smooth _).comp y (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)))
  have he : (fun x => P.s (c.chart.symm x) * S.normalized c x w) =
      (fun x => dual c S.g S.X x w) := by
    funext x
    simp [normalized, (P.bounds (c.chart.symm x)).1.ne']
  have hd := (S.normalized_smooth c hy).differentiableAt (by simp)
  have hh := ((hs.differentiableAt (by simp)).hasFDerivAt.mul
    (hd.clm_apply (differentiableAt_const w)).hasFDerivAt).fderiv
  have hi := congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L v) hh
  rw [show (P.s ∘ c.chart.symm) * (fun x => S.normalized c x w) =
      (fun x => dual c S.g S.X x w) from he] at hi
  rw [fderiv_clm_apply ((dual_smooth c S.g S.regular hy).differentiableAt (by simp))
    (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const w)] at hi
  have hp := partial_scalar c hy ((P.s_smooth _).mdifferentiableAt (by simp)) v
  simp [hp] at hi
  linarith only [hi]

lemma twist_in_chart (ht : S.twistFree) (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    fderiv ℝ (S.normalized c) y v w = fderiv ℝ (S.normalized c) y w v := by
  have h1 := S.derivative_identity c hy v w
  have h2 := S.derivative_identity c hy w v
  rw [dual_derivative c S.g S.regular hy v w,frame_symm c S.g hy w v] at h1
  rw [dual_derivative c S.g S.regular hy w v] at h2
  have h0 := (P.bounds (c.chart.symm y)).1.ne'
  have hw := ht (c.chart.symm y) (c.inverseDifferential y v) (c.inverseDifferential y w)
  have hsub := congrArg (fun a : ℝ => P.s (c.chart.symm y) * a) (congrArg₂ (· - ·) h1 h2)
  have hn (u : SpatialPoint) : S.normalized c y u = (P.s (c.chart.symm y))⁻¹ *
      S.g.metric.inner (c.chart.symm y) (S.X (c.chart.symm y)) (c.inverseDifferential y u) := by
    rw [normalized,smul_apply,smul_eq_mul,dual_at c S.g S.X hy]
  rw [hn v,hn w] at hsub
  field_simp at hsub
  apply mul_left_cancel₀ (pow_ne_zero 2 h0)
  linarith only [hw,hsub]

end Slice
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
