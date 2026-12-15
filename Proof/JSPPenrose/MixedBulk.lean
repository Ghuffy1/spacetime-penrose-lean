import JSPPenrose.MixedPolar

/-! Polynomial variations with prescribed boundary trace and asymptotic stress. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

variable {φ ψ φ' ψ' : Slots d → ℝ}

structure Bulk (e : AsymptoticEnd X) (d : SmoothInitialData X) (w : X → ℝ) where
  metric : Operator X
  tensor : Operator X
  field : SpatialVectorField X
  height : X → ℝ
  impulse : E
  slot : Slots d → ℝ
  good : Good d metric tensor field
  smooth : C∞ height
  relates : Relates d w metric tensor field slot
  limit : slot none = 0
  fixed : ∀ z : BoundaryPoint X, ∀ᶠ y in 𝓝 z.val, metric y = 0
  face : ∀ z : BoundaryPoint X, tensor z.val = (-height z.val) • ContinuousLinearMap.id ℝ _
  vanishes : ∀ᶠ y in cocompact X, metric y = 0
  polar : Polar e d tensor impulse

namespace Bulk

def empty (e : AsymptoticEnd X) (d : SmoothInitialData X) (w : X → ℝ) : Bulk e d w where
  metric := 0
  tensor := 0
  field := 0
  height := 0
  impulse := 0
  slot := 0
  good := Directions.zero d
  smooth := contMDiff_const
  relates := Directions.empty d w
  limit := rfl
  fixed _ := Eventually.of_forall fun _ => rfl
  face z := by simp
  vanishes := Eventually.of_forall fun _ => rfl
  polar := Polar.zero e d

variable (B G : Bulk e d w)

def add : Bulk e d w where
  metric := B.metric + G.metric
  tensor := B.tensor + G.tensor
  field := B.field + G.field
  height := B.height + G.height
  impulse := B.impulse + G.impulse
  slot := B.slot + G.slot
  good := B.good.add G.good
  smooth := B.smooth.add G.smooth
  relates := Relates.add B.good G.good B.relates G.relates
  limit := by rw [Pi.add_apply,B.limit,G.limit,zero_add]
  fixed z := by
    filter_upwards [B.fixed z,G.fixed z] with y hy hy'
    rw [Pi.add_apply,hy,hy',zero_add]
  face z := by rw [Pi.add_apply,B.face,G.face,Pi.add_apply,neg_add,add_smul]
  vanishes := by
    filter_upwards [B.vanishes,G.vanishes] with y hy hy'
    rw [Pi.add_apply,hy,hy',zero_add]
  polar := B.polar.add G.polar

def scale (k : ℝ) : Bulk e d w where
  metric := k • B.metric
  tensor := k • B.tensor
  field := k • B.field
  height := k • B.height
  impulse := k • B.impulse
  slot := k • B.slot
  good := B.good.scale k
  smooth := contMDiff_const.mul B.smooth
  relates := Relates.scale B.good B.relates k
  limit := by rw [Pi.smul_apply,B.limit,smul_zero]
  fixed z := by
    filter_upwards [B.fixed z] with y hy
    rw [Pi.smul_apply,hy,smul_zero]
  face z := by rw [Pi.smul_apply,B.face,Pi.smul_apply,smul_eq_mul,smul_smul,mul_neg]
  vanishes := by
    filter_upwards [B.vanishes] with y hy
    rw [Pi.smul_apply,hy,smul_zero]
  polar := B.polar.scale k

end Bulk

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
