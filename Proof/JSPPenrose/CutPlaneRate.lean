import JSPPenrose.CutAmbient
import JSPPenrose.CutJointMeasure

/-! The general first-area response in terms of a smooth operator and the outer unit normal. -/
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

def rateAt (d : SmoothInitialData X) (A : Operator X) (x : X) (v : SpatialTangent x) :=
  Dust.trace A x - d.metric.inner x (A x v) v

lemma tangent_rate (A : Operator X) :
    tangent Y d p A = rateAt d A 𝕏 (ν.value p) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have ho : Orthonormal ℝ (triad Y d p ν) :=
    orthonormal_iff_ite.mpr (triad_inner Y d p ν)
  have hr : Fintype.card (Fin 3) = Module.finrank ℝ (SpatialTangent 𝕏) := by
    change Fintype.card (Fin 3) = Module.finrank ℝ SpatialPoint
    simp [SpatialPoint]
  let B := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank hr).ge
  have he : (B : Fin 3 → _) = triad Y d p ν := OrthonormalBasis.coe_mk ho _
  rw [rateAt,Dust.trace,trace_sum d 𝕏 B,he,Fin.sum_univ_three,
    show triad Y d p ν 2 = ν.value p from rfl,add_sub_cancel_right]
  rfl

lemma rate_half (f : X → ℝ) (x : X) (v : SpatialTangent x) :
    rateAt d (Dust.halfMetric d f) x v =
      f x * (d.intrinsicTrace d.secondFundamentalForm x - d.secondFundamentalForm x v v) := by
  rw [rateAt,Dust.trace_half,Dust.halfMetric,Pi.mul_apply,smul_apply,map_smul,smul_apply,smul_eq_mul,
    shape_pair,mul_sub]
  rfl

variable (C : ClosedSurface X) (N : C.embedded.UnitNormalField d)

def field (A : Operator X) (x : X) :=
  rateAt d A x (d.surfaceNormalExtension C N x)

lemma field_value (A : Operator X) (z : C.carrier) :
    field d C N A z.val = tangent C.embedded d z A := by
  rw [tangent_rate C.embedded d z N,field,surfaceNormalExtension,dite_eq_left z.property]
  rfl

lemma field_int (ha : SmoothOp A) (hs : Dust.Symmetric d A) :
    IntegrableOn (field d C N A) C.carrier d.surfaceAreaMeasure := by
  let : MeasurableSpace C.carrier := borel _
  let : BorelSpace C.carrier := ⟨rfl⟩
  have he := C.embedded.smoothEmbedding.isEmbedding.measurableEmbedding
    C.embedded.compact_range.isClosed.measurableSet
  have hm := map_area C.embedded d
  rw [C.range_embedded] at hm
  rw [IntegrableOn,← hm,he.integrable_map_iff]
  exact (integrable C.embedded d ha hs).congr
    (Eventually.of_forall fun z => (field_value d C N A z).symm)

lemma field_cut (A : Operator X) :
    cutFirst d A C = ∫ x in C.carrier, field d C N A x ∂d.surfaceAreaMeasure := by
  rw [closed_integral d C]
  exact integral_congr_ae (Eventually.of_forall fun z => (field_value d C N A z).symm)

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
