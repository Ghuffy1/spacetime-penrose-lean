import JSPPenrose.TraceSlackTranslation
import JSPPenrose.SearchBandedInsertion

/-! Restoring a constant trace term recovers the original signed expansion level and preserves the one-sided comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

open CoupledWarp ProfileHomotopy SmoothCoordinateChart
open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
open CompactFlatHessian IntrinsicFixedProfileSecondMap
open EmbeddedSurface RestCorrection
variable {X : Y.UnitNormalField data} {D η ζ α : ℝ}
  {e₀ : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}
set_option maxHeartbeats 500000

variable {F : SmoothInitialData M} {V U L E : Set M} {δ Δ β : ℝ}

theorem translateData.same (σ : HorizonSign) (β : ℝ) (h : SameNear F data p) :
    SameNear (translateData F σ β) (translateData data σ β) p := by
  refine ⟨h.metric,?_⟩
  filter_upwards [h.metric,h.tensor] with z hg hk
  ext v w
  rw [translateData.apply,translateData.apply,hg,hk]

theorem translateData.leaves (h : SignedLeaves F σ.factor k Δ U V) (hβ : 0 ≤ β) :
    SignedLeaves (translateData F σ β) σ.factor (k-β) Δ U V := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,?_⟩
  intro p hp
  obtain ⟨f,hf,hv,he,ht⟩ := h p hp
  refine ⟨f,hf,hv,?_,ht⟩
  change lev (translateData F σ β) σ f p ∈ _
  rw [translateData.level F σ β hv]
  change lev F σ f p ∈ Icc (k-Δ/4) (Δ/4) at he
  constructor <;> linarith only [hβ,he.1,he.2]

theorem SearchBand.translate (h : SearchBand data F σ.factor k Δ δ H U V L E) (hβ : 0 ≤ β) :
    SearchBand (translateData data σ β) (translateData F σ β) σ.factor (k-β) Δ δ H U V L E := by
  have hreg := translateData.region data σ k β H
  have he : k-β+δ = k+δ-β := by ring
  refine ⟨by linarith only [h.negative,hβ],⟨h.enlarged.1,by linarith only [h.enlarged.2,hβ]⟩,
    h.core,h.open_sheet,?_,h.closed_band,h.closed_retained,?_,h.closed_rim,h.subset,?_,
    translateData.leaves h.leaves hβ,h.rim,?_,fun p hp => translateData.same σ β (h.unchanged p hp)⟩
  · rw [hreg]
    exact h.attachment
  · rw [hreg]
    exact h.exterior
  · rw [he,translateData.bound]
    exact h.expansion
  · rw [he,translateData.region]
    exact h.beyond

theorem translated_band (h : SearchBand (translateData data σ r) F σ.factor (k-r) Δ δ H U V L E)
    (hr : r ≤ 0) : SearchBand data (translateData F σ (-r)) σ.factor k Δ δ H U V L E := by
  have ht := h.translate (neg_nonneg.mpr hr)
  rwa [translateData.undo,show k-r- -r = k by ring] at ht

end JSPPenrose.FixedProfileJet.ExhaustionData
