import JSPPenrose.VariationAdjoint
import JSPPenrose.EmbeddedSurfaceArea
import JSPPenrose.StationaryFreeBoundary

/-! The intrinsic area measure of the boundary and its inward flux are those used in the global Green formula. -/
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

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open EmbeddedSurface SchwarzschildGraph
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
    [T2Space T] [CompactSpace T]
    {Y : EmbeddedSurface X T} {ν : Y.UnitNormalField d}
    {σ : T → Bool} {m : ℝ} {p₀ : T}
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞


structure Faces (ν : Y.UnitNormalField d) : Prop where
  cover : Set.range Y.map = (𝓡∂ 3).boundary X
  normal : ∀ V : SpatialVectorField X, ∀ p, d.boundaryNormalPairing V (Y.map p) = normalValue ν V p

omit [T2Space X] in
theorem Faces.canonical (d : SmoothInitialData X) : Faces d.boundaryUnitNormal := by
  constructor
  · exact Subtype.range_val
  intro V p
  change d.boundaryNormalPairing V p.val = _
  rw [boundaryNormalPairing,dite_eq_left (show p.val ∈ (𝓡∂ 3).boundary X from p.property)]
  rfl

namespace Faces
variable (B : Faces ν)
include B

theorem measure :
    Measure.map Y.map (Y.inducedAreaMeasure d) = d.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary X) := by
  let : SecondCountableTopology T := ChartedSpace.secondCountable_of_sigmaCompact SurfacePoint T
  have hm := Y.compact_range.isClosed.measurableSet
  have he := Y.smoothEmbedding.isEmbedding.measurableEmbedding hm
  ext U hU
  rw [Measure.map_apply he.measurable hU,Measure.restrict_apply hU,
    ← Y.surfaceAreaMeasure_image_eq_induced d hm (he.measurable hU)
      (HereditarilyLindelofSpace.isLindelof _),image_preimage_eq_inter_range,B.cover]

theorem flux (V : SpatialVectorField X) :
    (∫ x in (𝓡∂ 3).boundary X, d.boundaryNormalPairing V x ∂d.surfaceAreaMeasure) =
      ∫ p, normalValue ν V p ∂Y.inducedAreaMeasure d := by
  have he := Y.smoothEmbedding.isEmbedding.measurableEmbedding Y.compact_range.isClosed.measurableSet
  rw [← B.measure,he.integral_map]
  exact integral_congr_ae (ae_of_all _ (B.normal V))

end Faces
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
