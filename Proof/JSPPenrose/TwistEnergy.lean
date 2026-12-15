import JSPPenrose.TwistNorm

/-! Nonnegativity and the exact zero criterion for the numerator of the twist energy. -/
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

def current (R : Potentials d) := flux R R.Y
def numerator (R : Potentials d) (x : X) :=
  R.N x * d.vectorDivergence (current R) x - mvfderiv (I := 𝓡∂ 3) R.N x (current R x)
def Vanishes (R : Potentials d) (x : X) := ∀ v, q R x v = 0

lemma inner_nonneg (d : SmoothInitialData X) (x : X) (v : SpatialTangent x) :
    0 ≤ d.metric.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (d.metric.pos _ _ hv).le

lemma inner_zero (d : SmoothInitialData X) (x : X) (v : SpatialTangent x)
    (h : d.metric.inner x v v ≤ 0) : v = 0 := by
  by_contra hn
  exact (d.metric.pos _ _ hn).not_ge h

lemma current_reg (R : Potentials d) : Regular (current R) := flux_reg R R.shift

namespace Equations
variable (H : Equations R)
include H

lemma square_nonneg (x : X) : 0 ≤ square R x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [H.square_sum x e]
  exact Finset.sum_nonneg fun i _ => inner_nonneg d x _

lemma vanish (hz : square R x = 0) : Vanishes R x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [H.square_sum x e] at hz
  have he (i) : q R x (e i) = 0 :=
    inner_zero d x _ ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      inner_nonneg d x (q R x (e j)))).mp hz i (Finset.mem_univ _)).le
  intro v
  apply inner_zero d x
  rw [← sum_pair d x e]
  apply Finset.sum_nonpos
  intro i _
  rw [H.flux_skew x v (e i),he,map_zero,zero_apply,neg_zero,zero_mul]

lemma orthogonal (x : X) : d.metric.inner x (current R x) (R.Y x) = 0 := by
  rw [current,flux_value]
  linarith only [H.flux_skew x (R.Y x) (R.Y x)]

lemma moment (v : SpatialTangent x) :
    R.u x * mvfderiv (I := 𝓡∂ 3) R.N x v =
      2 * R.N x * d.metric.inner x (electric R x) v +
      2 * d.metric.inner x (electric R x) (R.Y x) * d.metric.inner x (R.Y x) v -
      2 * d.metric.inner x (current R x) v := by
  rw [H.derivative,current,flux_value,Potentials.N]
  simp only [q,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  ring

theorem energy (x : X) :
    R.u x * numerator R x = R.N x * square R x +
      2 * d.metric.inner x (current R x) (current R x) := by
  rw [numerator,mul_sub,H.moment,d.metric.symm x (R.Y x) (current R x),H.orthogonal,
    d.metric.symm x (electric R x) (current R x),square,current,flux_value]
  ring

lemma nonnegative (hu : 0 < R.u x) : 0 ≤ numerator R x := by
  apply nonneg_of_mul_nonneg_right _ hu
  rw [H.energy]
  exact add_nonneg (mul_nonneg (H.active x).2.1 (H.square_nonneg x))
    (mul_nonneg (by norm_num) (inner_nonneg d x _))

lemma of_numerator (hn : 0 < R.N x) (hz : numerator R x = 0) : Vanishes R x := by
  have hh := H.energy x
  rw [hz,mul_zero] at hh
  have ht : R.N x * square R x ≤ 0 := by
    linarith only [hh,inner_nonneg d x (current R x)]
  exact H.vanish (le_antisymm (nonpos_of_mul_nonpos_right ht hn) (H.square_nonneg x))

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
