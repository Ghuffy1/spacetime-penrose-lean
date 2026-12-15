import JSPPenrose.TwistRadial

/-! The outer derivative is confined to a compact annulus where the gauge has constant coordinate differential. -/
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
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

variable {ℓ : Develop.Dual SpatialPoint}

namespace Plateau
variable (A : Plateau e R L)
include A

lemma test_one (hx : x ∈ insideRadius e L) : testAt e L =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [A.inner_zero hx] with y hy
  rw [testAt,hy,Pi.zero_apply,sub_zero]

lemma off_band (hx : x ∉ band e L) :
    mvfderiv (I := 𝓡∂ 3) (testAt e L) x = 0 := by
  by_cases hi : x ∈ insideRadius e L
  · rw [mvfderiv_eq_of_eventuallyEq (A.test_one hi),mvfderiv_const]
  obtain ⟨hs,hL⟩ := not_imp.mp hi
  have ht : 2*L < ‖e.chart x‖ :=
    lt_of_not_ge fun h => hx ⟨e.chart x,⟨le_of_not_gt hL,h⟩,e.chart.left_inv hs⟩
  have he : testAt e L =ᶠ[𝓝 x] 0 := by
    filter_upwards [A.outside_one hs ht] with y hy
    rw [testAt,hy,sub_self,Pi.zero_apply]
  rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_zero]

lemma test_zero (hn : R.N x ≤ 1/2) :
    mvfderiv (I := 𝓡∂ 3) (testAt e L) x = 0 := by
  rw [mvfderiv_eq_of_eventuallyEq (A.test_one (A.low x hn)),mvfderiv_const]

lemma linear (ℓ : Develop.Dual SpatialPoint) (hs : x ∈ e.chart.source)
    (ht : 2*L < ‖e.chart x‖) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (gaugeAt e L ℓ) x v =
      ℓ (push e.toSmoothCoordinateChart x v) := by
  have he : gaugeAt e L ℓ =ᶠ[𝓝 x] ℓ ∘ e.chart := by
    filter_upwards [A.outside_one hs ht] with y hy
    rw [gaugeAt,hy,one_mul,Function.comp_apply]
  rw [mvfderiv_eq_of_eventuallyEq he,mvfderiv_comp_apply x (ℓ.differentiable (e.chart x)).mdifferentiableAt
    ((e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hs)).mdifferentiableAt (by simp)),
    mvfderiv_eq_fderiv,ℓ.hasFDerivAt.fderiv]
  rfl

lemma compact [T2Space X] [ConnectedSpace X] (hd : e.HasRequiredDecay d)
    (hc : e.compactSet.Nonempty) : HasCompactSupport (testAt e L) := by
  have hL : e.radius < 2*L := by linarith [A.far,A.positive]
  have hk := e.isCompact_compl_outerTail d hd hc hL.le
  refine hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)
  rintro x hx ⟨z,hz,rfl⟩
  have ht : z ∈ e.chart.target := by rw [e.chart_target]; exact hL.trans hz
  have hr : 2 * L < ‖e.chart (e.chart.symm z)‖ := by rw [e.chart.right_inv ht]; exact hz
  exact hx (by rw [testAt,(A.outside_one (e.chart.map_target ht) hr).self_of_nhds,sub_self])

end Plateau
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
