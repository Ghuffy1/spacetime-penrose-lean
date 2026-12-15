import JSPPenrose.TwistDivergence

/-! The flux norm is an exact sum of squares. A closed change of gauge adds no divergence. -/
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

def square (R : Potentials d) (x : X) :=
  R.u x * d.vectorDivergence (flux R R.Y) x -
    2 * d.metric.inner x (q R x (R.Y x)) (electric R x)

lemma contract_skew {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)) (A : SpatialTangent x → SpatialTangent x)
      (v w : SpatialTangent x), Skew d A →
      (∑ i, d.metric.inner x v (e i) * d.metric.inner x (A (e i)) w) =
        -d.metric.inner x (A w) v := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e A v w ha
  rw [d.metric.symm x (A w),← sum_pair d x e,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha (e i),d.metric.symm x (e i),mul_neg]

namespace Equations
variable (H : Equations R)
include H

lemma gauge (x : X) (h : Regular V) (hs : ∀ v w,
    d.metric.inner x (d.connection V x v) w = d.metric.inner x (d.connection V x w) v) :
    d.vectorDivergence (flux R V) x = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [H.divergence h x e,cancel_skew d x e _ _ (H.flux_skew x) hs,neg_zero]

lemma angular_sum {ι : Type*} [Fintype ι] (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)),
      (∑ i, d.metric.inner x (q R x (e i)) (rotation R x (e i))) =
        -d.vectorDivergence (flux R R.Y) x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e
  have he := cancel_skew d x e _ (shape d x) (H.flux_skew x)
    (fun v w => by rw [shape_pair,shape_pair,d.tensor_symmetric])
  simp only [rotation,add_apply,smul_apply,map_add,map_smul,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,he,mul_zero,add_zero]
  rw [H.divergence R.shift x e,neg_neg]

theorem square_sum {ι : Type*} [Fintype ι] (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)),
      square R x = ∑ i, d.metric.inner x (q R x (e i)) (q R x (e i)) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e
  have he (v : SpatialTangent x) :
      d.metric.inner x (q R x v) (q R x v) =
        d.metric.inner x (electric R x) v * d.metric.inner x (q R x v) (R.Y x) -
        d.metric.inner x (R.Y x) v * d.metric.inner x (q R x v) (electric R x) -
        R.u x * d.metric.inner x (q R x v) (rotation R x v) := by
    conv_lhs => rhs; rw [q]
    rw [map_sub,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    contract_skew d x e _ _ _ (H.flux_skew x),contract_skew d x e _ _ _ (H.flux_skew x),
    H.angular_sum x e,H.flux_skew x (electric R x),square]
  ring

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
