import JSPPenrose.TwistFields

/-! Finite contractions used in the stationary and twist equations. -/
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

def Skew (d : SmoothInitialData X) {x : X} (A : SpatialTangent x → SpatialTangent x) :=
  ∀ v w, d.metric.inner x (A v) w = -d.metric.inner x (A w) v

lemma sum_pair {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)) (v w : SpatialTangent x),
      (∑ i, d.metric.inner x v (e i) * d.metric.inner x (e i) w) =
        d.metric.inner x v w := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e v w
  exact e.sum_inner_mul_inner v w

lemma sum_vector {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)) (v w : SpatialTangent x)
      (T : SpatialTangent x →L[ℝ] SpatialTangent x),
      (∑ i, d.metric.inner x v (e i) * d.metric.inner x w (T (e i))) =
        d.metric.inner x w (T v) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e v w T
  have hh := congrArg (fun z => d.metric.inner x w (T z)) (e.sum_repr' v)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  apply Eq.trans _ hh
  apply Finset.sum_congr rfl
  intro i _
  rw [d.metric.symm x v]
  rfl

lemma cancel_skew {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)) (A B : SpatialTangent x → SpatialTangent x),
      Skew d A → (∀ v w, d.metric.inner x (B v) w = d.metric.inner x (B w) v) →
      (∑ i, d.metric.inner x (A (e i)) (B (e i))) = 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e A B ha hb
  let f (i j : ι) := d.metric.inner x (A (e i)) (e j) * d.metric.inner x (e j) (B (e i))
  have hs (i j) : f i j = -f j i := by
    unfold f
    rw [d.metric.symm x (e j),hb,d.metric.symm x (B (e j)),ha,neg_mul]
  have hh : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hs _ _
  simp only [f,sum_pair d x e] at hh
  linarith only [hh]

lemma shape_square {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)),
      (∑ i, d.metric.inner x (shape d x (e i)) (shape d x (e i))) =
        d.intrinsicTensorNormSq d.secondFundamentalForm x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e
  rw [d.intrinsicTensorNormSq_eq_sum _ x e]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_pair d x e]
  apply Finset.sum_congr rfl
  intro j _
  rw [d.metric.symm x (e j),shape_pair,sq]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
