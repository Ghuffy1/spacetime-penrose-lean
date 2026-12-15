import JSPPenrose.HorizonTested

/-! A cancellation for the static gradient at the possible interior null set. -/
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


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}


namespace Slice
open ContinuousLinearMap
variable (S : Slice P)

def force (x : M) (v : SpatialTangent x) :=
  mvfderiv (I := 𝓡∂ 3) S.u x v + S.g.secondFundamentalForm x (S.X x) v

lemma norm_diff (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.s x v =
      2 * S.u x * mvfderiv (I := 𝓡∂ 3) S.u x v -
        2 * S.g.metric.inner x (S.g.connection S.X x v) (S.X x) := by
  have hx := (S.regular x).mdifferentiableAt (by simp)
  have hg := tensorEvaluation_mdifferentiableAt
    (S.g.metric.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hx hx
  have hu := (S.smooth x).mdifferentiableAt (by simp)
  have ht := S.g.connection_metricDerivative_zero v hx hx
  unfold tensorDerivativeOnFields at ht
  rw [S.g.metric.symm _ (S.X x)] at ht
  have he : P.s = (S.u * S.u) - fun y => S.g.metric.inner y (S.X y) (S.X y) := by
    ext y
    simp [S.lapse,sq]
  rw [he,mvfderiv_sub (hu.mul hu) hg,mvfderiv_mul hu hu]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
  linarith only [ht]

theorem norm_twist (ht : S.twistFree) (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.s x v * S.u x ^ 2 -
      mvfderiv (I := 𝓡∂ 3) P.s x (S.X x) * S.g.metric.inner x (S.X x) v =
    2 * P.s x * S.u x * S.force x v := by
  have hs := S.stationary x v (S.X x)
  rw [S.g.metric.symm x v,S.g.tensor_symmetric x v] at hs
  unfold force
  linear_combination P.s x * S.norm_diff x v - (ht x v (S.X x)) -
    P.s x * hs - mvfderiv (I := 𝓡∂ 3) P.s x v * S.lapse x

lemma horizontal_force (ht : S.twistFree) (x : M) (v : SpatialTangent x) :
    S.g.metric.inner x ((2 * P.L x) • P.V x) v =
      2 * P.s x / S.u x * S.force x v := by
  rw [S.along_norm x v]
  have hu := S.positive x
  field_simp
  linarith only [S.norm_twist ht x v]

theorem energy (ht : S.twistFree) (x : M) :
    P.W x = S.force x (S.g.gradient P.s x) / (2 * S.u x) := by
  have he := S.horizontal_force ht x (S.g.gradient P.s x)
  rw [S.g.metric.symm,S.g.gradient_pairing,P.ds,map_smul,P.L_deriv,smul_eq_mul,
    Static.s] at he
  have hu := S.positive x
  have hl := P.positive x
  rw [P.W_eq,eq_div_iff (by positivity : 2 * S.u x ≠ 0)]
  field_simp at he
  linear_combination he

end Slice
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
