import JSPPenrose.FeasiblePotential

/-! The regularized scalar equation yields a strict, uniform linearized constraint inequality on the entire unit ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

namespace Potential
variable (A : Potential e d)


def cost (A : Potential e d) (x : X) :=
  A.drift x * d.regularizedGradientNorm A.φ A.regularizer x

def slope (A : Potential e d) (x : X) (v : SpatialTangent x) :=
  -d.laplacian A.φ x + d.secondFundamentalForm x (d.gradient A.φ x) v

omit [T2Space X] in
lemma cost_cont : Continuous A.cost :=
  A.drift_smooth.continuous.mul
    (d.regularizedGradientNorm_continuous _ _ A.reg A.regularizer_smooth.continuous)

omit [T2Space X] in
lemma cost_nonnegative (x : X) : 0 ≤ A.cost x :=
  mul_nonneg ((Real.sqrt_nonneg _).trans (A.drift_dominates x))
    ((d.tangentNorm_nonneg x _).trans (d.gradientNorm_le_regularized _ _ x))

omit [T2Space X] in
lemma cross_bound (x : X) (v : SpatialTangent x) (hv : d.metric.inner x v v ≤ 1) :
    |d.secondFundamentalForm x (d.gradient A.φ x) v| ≤ A.cost x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hv₁ : ‖v‖ ≤ 1 := by
    change inner ℝ v v ≤ 1 at hv
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith
  let L := d.secondFundamentalForm x (d.gradient A.φ x)
  have h : |L v| ≤ d.covectorNorm x L :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv₁)
  exact h.trans ((d.covectorNorm_tensor_gradient_le d.secondFundamentalForm A.φ x).trans
    (mul_le_mul (A.drift_dominates x) (d.gradientNorm_le_regularized _ _ x)
      (d.tangentNorm_nonneg _ _) ((Real.sqrt_nonneg _).trans (A.drift_dominates x))))

omit [T2Space X] in
theorem margin (x : X) (v : SpatialTangent x) (hv : d.metric.inner x v v ≤ 1) :
    A.forcing x ≤ A.slope x v ∧ A.slope x v ≤ A.forcing x + 2 * A.cost x := by
  have hs : d.laplacian A.φ x + (A.cost x + A.forcing x) = 0 := A.equation x
  obtain ⟨hl,hh⟩ := abs_le.mp (A.cross_bound x v hv)
  unfold slope
  constructor <;> linarith only [hl,hh,hs]

end Potential
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
