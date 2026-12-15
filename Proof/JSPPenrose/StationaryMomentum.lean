import JSPPenrose.TwistBalance

/-! Taking the trace of the free momentum coefficient, then contracting the skew remainder. -/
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

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


def Momentum (R : Potentials d) (x : X) (v w : SpatialTangent x) : ℝ :=
  2 * R.u x * (tau d x * d.metric.inner x v w - d.secondFundamentalForm x v w) -
    d.metric.inner x (d.connection R.Y x v) w - d.metric.inner x v (d.connection R.Y x w) +
    2 * d.vectorDivergence R.Y x * d.metric.inner x v w

structure MomentumTest (R : Potentials d) : Prop where
  vanishes : ∀ x v w, Momentum R x v w = 0

namespace MomentumTest
variable (H : MomentumTest R)
include H

lemma div_shift (x : X) : d.vectorDivergence R.Y x = -(R.u x * tau d x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  have hdim : finrank ℝ (SpatialTangent x) = 3 := by
    change finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hpt (i) :
      d.metric.inner x (d.connection R.Y x (e i)) (e i) =
      R.u x * tau d x + d.vectorDivergence R.Y x - R.u x * d.secondFundamentalForm x (e i) (e i) := by
    have he : d.metric.inner x (e i) (e i) = 1 := by
      change inner ℝ (e i) (e i) = 1
      rw [real_inner_self_eq_norm_sq,e.orthonormal.1 i,one_pow]
    have h := H.vanishes x (e i) (e i)
    unfold Momentum at h
    rw [d.metric.symm x (e i) (d.connection R.Y x (e i)), he] at h
    linarith only [h]
  have h := Finset.sum_congr (show (Finset.univ : Finset (Fin (finrank ℝ (SpatialTangent x)))) = _ from rfl) (fun i _ => hpt i)
  rw [← divergence_sum d x e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,← Finset.mul_sum,← d.intrinsicTrace_eq_sum _ x e,hdim,nsmul_eq_mul] at h
  norm_num at h
  unfold tau at *
  linarith only [h]

lemma first (x : X) (v w : SpatialTangent x) :
    d.metric.inner x (d.connection R.Y x v) w +
    d.metric.inner x v (d.connection R.Y x w) + 2 * R.u x * d.secondFundamentalForm x v w = 0 := by
  have h := H.vanishes x v w
  unfold Momentum at h
  rw [H.div_shift] at h
  linarith only [h]

lemma skew (x : X) : Skew d (rotation R x) := by
  intro v w
  have h := H.first x v w
  rw [d.metric.symm x v] at h
  rw [rotation_pair,rotation_pair,d.tensor_symmetric x w]
  linarith only [h]

lemma shape_trace (x : X) :
    tr ((shape d x).comp (d.connection R.Y x)) =
      -(R.u x * d.intrinsicTensorNormSq d.secondFundamentalForm x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  have hz := cancel_skew d x e _ (shape d x) (H.skew x)
    (fun v w => by rw [shape_pair,shape_pair,d.tensor_symmetric])
  rw [trace_sum d x e,← shape_square d x e,Finset.mul_sum,eq_neg_iff_add_eq_zero,
    ← Finset.sum_add_distrib,← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,shape_pair,d.tensor_symmetric,← shape_pair,d.metric.symm x (shape d x (e i))]
  rw [rotation,add_apply,smul_apply,map_add (d.metric.inner x),add_apply,
    map_smul (d.metric.inner x),smul_apply,smul_eq_mul]

end MomentumTest
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
