import JSPPenrose.StationaryPotentials

/-! The momentum of causal data saturating the dominant energy pairing. -/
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

def Saturated (R : Potentials d) (x : X) : Prop :=
  d.intrinsicDominantEnergyAt x ∧ 0 ≤ R.N x ∧
    R.u x * d.intrinsicEnergyDensity x + d.momentumCovector x (R.Y x) = 0

namespace Saturated

lemma pairing (H : Saturated R x) (v : SpatialTangent x) :
    R.u x * d.momentumCovector x v + d.intrinsicEnergyDensity x *
      d.metric.inner x (R.Y x) v = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let J := (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm (d.momentumCovector x)
  let a := R.u x
  let b := d.intrinsicEnergyDensity x
  let Y := R.Y x
  have hj (w : SpatialTangent x) : d.metric.inner x J w = d.momentumCovector x w := by
    change inner ℝ J w = _
    unfold J
    exact InnerProductSpace.toDual_symm_apply
  have hn : d.metric.inner x J J ≤ b^2 := by
    change inner ℝ J J ≤ b^2
    rw [real_inner_self_eq_norm_sq,show ‖J‖ = ‖d.momentumCovector x‖ from
      (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm.norm_map _]
    change d.intrinsicMomentumNormSq x ≤ b^2
    exact (Real.sqrt_le_iff.mp H.1).2
  have hy : d.metric.inner x Y Y ≤ a^2 := sub_nonneg.mp H.2.1
  have ht : d.metric.inner x J Y = -(a * b) := by
    rw [hj]
    exact eq_neg_of_add_eq_zero_right H.2.2
  have he : a • J + b • Y = 0 := by
    by_contra hh
    have hp := d.metric.pos x _ hh
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,d.metric.symm x Y J,ht] at hp
    have h1 := mul_le_mul_of_nonneg_left hn (sq_nonneg a)
    have h2 := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
    linarith
  have hz := congrArg (fun w => d.metric.inner x w v) he
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,map_zero,zero_apply,hj] at hz
  exact hz

lemma null (H : Saturated R x) : d.intrinsicEnergyDensity x * R.N x = 0 := by
  unfold Potentials.N
  linear_combination R.u x * H.2.2 - H.pairing (R.Y x)

lemma ricci (H : Saturated R x) (v : SpatialTangent x) :
    (d.metric.inner x (R.Y x) (R.Y x) - 2 * R.u x ^ 2) * d.momentumCovector x v +
      d.momentumCovector x (R.Y x) * d.metric.inner x (R.Y x) v = 0 := by
  have hn : R.N x * d.momentumCovector x v = 0 := by
    rcases mul_eq_zero.mp H.null with h | h
    · have hz : d.momentumCovector x = 0 := by
        let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
        have ht := H.1
        rw [intrinsicDominantEnergyAt,h] at ht
        change Real.sqrt (‖d.momentumCovector x‖^2) ≤ 0 at ht
        rw [Real.sqrt_sq (norm_nonneg (d.momentumCovector x))] at ht
        ext z
        rw [zero_apply]
        exact norm_le_zero_iff.mp (((d.momentumCovector x).le_opNorm z).trans
          (mul_nonpos_of_nonpos_of_nonneg ht (norm_nonneg z)))
      rw [hz,zero_apply,mul_zero]
    rw [h,zero_mul]
  unfold Potentials.N at hn
  linear_combination -hn - R.u x * H.pairing v +
    d.metric.inner x (R.Y x) v * H.2.2

end Saturated
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
