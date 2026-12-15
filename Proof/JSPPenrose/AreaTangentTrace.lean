import JSPPenrose.AreaPolynomial

/-! Continuity of the tangent trace by extracting the linear coefficient of the determinant. -/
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

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {A : Operator X} {L : Operator X} {r : ℝ}
local notation "𝕏" => Y.map p
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑉" => vec Y d p

lemma plane_pos :
    0 < (planeMetric Y d p D).det := by
  have hx : p ∈ (𝓣 p).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have ht := (Y.coordinateMetric_posDef D p p hx).det_pos
  rw [determinant Y d] at ht
  exact pos_of_mul_pos_left ht (Y.coordinateMetric_posDef d p p hx).det_pos.le

lemma det_cont : Continuous (fun z => (planeMetric Y d z D).det) := by
  have he : (fun z => (planeMetric Y d z D).det) = (fun z => ratio Y d z D ^ 2) := by
    funext z
    rw [ratio,Real.sq_sqrt (plane_pos Y d D z).le]
  rw [he]
  exact (continuous_ratio Y d D).pow 2

lemma coefficient (x : Coeff) :
    (8 * (gram 1 x - gram (-1) x) - (gram 2 x - gram (-2) x)) / 24 = x 0 + x 1 := by
  unfold gram entry
  ring

lemma tangent_cont (ha : SmoothOp A) (hs : Dust.Symmetric d A) :
    Continuous (fun z => tangent Y d z A) := by
  let h : Polynomial.Fields d A 0 := ⟨ha,hs,Dust.reg_zero,Dust.sym_zero d⟩
  let g (s : ℝ) (z : S) := gram s (coeff Y d z A 0)
  have hg (s : ℝ) : Continuous (g s) := by
    have he : g s = fun z => (planeMetric Y d z (Polynomial.data h s)).det :=
      funext fun z => (polynomial_det Y d z (f:=0) h s).symm
    rw [he]
    exact det_cont Y d _
  have he : (fun z => tangent Y d z A) =
      fun z => (8 * (g 1 z - g (-1) z) - (g 2 z - g (-2) z)) / 24 :=
    funext fun z => (coefficient (coeff Y d z A 0)).symm
  rw [he]
  exact ((continuous_const.mul ((hg 1).sub (hg (-1)))).sub
    ((hg 2).sub (hg (-2)))).div_const _

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
