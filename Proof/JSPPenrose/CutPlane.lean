import JSPPenrose.AreaUniformCuts
import JSPPenrose.ConformalContractions
import JSPPenrose.DustSpatial

/-! The tested tangent-plane variation is the ambient tensor trace minus its unit normal component. -/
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

variable (ν : Y.UnitNormalField d)

def triad : Fin 3 → SpatialTangent (Y.map p) :=
  ![𝑉 0,𝑉 1,ν.value p]

lemma triad_inner (i j : Fin 3) :
    𝑔 (triad Y d p ν i) (triad Y d p ν j) = if i = j then 1 else 0 := by
  have h (a : Fin 2) : 𝑔 (ν.value p) (𝑉 a) = 0 :=
    (ν.isUnitNormal p).2 (basis Y d p a)
  have k (a : Fin 2) : 𝑔 (𝑉 a) (ν.value p) = 0 := (d.metric.symm _ _ _).trans (h a)
  fin_cases i <;> fin_cases j <;>
    simp [triad,unit,h,k,(ν.isUnitNormal p).1]

lemma sum_trace :
    d.intrinsicTrace d.secondFundamentalForm 𝕏 =
      ∑ i, d.secondFundamentalForm 𝕏 (triad Y d p ν i) (triad Y d p ν i) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have ho : Orthonormal ℝ (triad Y d p ν) :=
    orthonormal_iff_ite.mpr (triad_inner Y d p ν)
  have hr : Fintype.card (Fin 3) = Module.finrank ℝ (SpatialTangent 𝕏) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ SpatialPoint
    simp [SpatialPoint]
  let B := basisOfLinearIndependentOfCardEqFinrank ho.linearIndependent hr
  have he : (B : Fin 3 → _) = triad Y d p ν :=
    coe_basisOfLinearIndependentOfCardEqFinrank ho.linearIndependent hr
  have hi : d.metricInBasis 𝕏 B = 1 := by
    ext i j
    rw [metricInBasis,he,Matrix.one_apply]
    exact triad_inner Y d p ν i j
  rw [d.intrinsicTrace_eq_basis d.secondFundamentalForm 𝕏 B,hi]
  simp [Matrix.one_apply,he]

lemma tangent_half (f : X → ℝ) :
    tangent Y d p (Dust.halfMetric d f) =
      f 𝕏 * (d.intrinsicTrace d.secondFundamentalForm 𝕏 -
        d.secondFundamentalForm 𝕏 (ν.value p) (ν.value p)) := by
  rw [sum_trace Y d p ν,Fin.sum_univ_three]
  rw [show triad Y d p ν 2 = ν.value p from rfl,add_sub_cancel_right]
  simp only [tangent,Dust.halfMetric,smul_apply,map_smul,smul_eq_mul,shape_pair,
    triad,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
