import JSPPenrose.SearchShiftedRegion
import JSPPenrose.SearchComponentProfile

/-! The unit normal and drift are unchanged by a constant trace translation. The seam coefficient varies affinely. -/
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

def translatedNormal (X : Y.UnitNormalField data) (σ : HorizonSign) (r : ℝ) :
    Y.UnitNormalField (translateData data σ r) :=
  ⟨X.value,X.isUnitNormal,X.exists_extension⟩

def translatedShift (N : Y.UnitNormalField (data.traceShift σ k)) (r : ℝ) :
    Y.UnitNormalField ((translateData data σ r).traceShift σ (k-r)) :=
  ⟨N.value,N.isUnitNormal,N.exists_extension⟩

theorem translatedNormal.initial (X : Y.UnitNormalField data) (σ : HorizonSign) (r : ℝ) :
    (translatedNormal X σ r).seamInitialCoefficient σ =
      fun z => X.seamInitialCoefficient σ z + r/2 := by
  funext z
  change -(σ.factor * Y.tangentialTrace (data.traceShift .future (σ.factor*r)) z (X.value z))/2 =
    -(σ.factor * Y.tangentialTrace data z (X.value z))/2 + r/2
  rw [Y.tangentialTrace_traceShift _ _ _ z (X.isUnitNormal z)]
  cases σ <;> simp only [HorizonSign.factor] <;> ring

theorem translatedNormal.drift (X : Y.UnitNormalField data) (σ : HorizonSign) (r : ℝ) :
    (translatedNormal X σ r).signedStabilityDrift σ = X.signedStabilityDrift σ := by
  have h : (translatedNormal X σ r).mixedTensorVector = X.mixedTensorVector := by
    funext z
    apply surface_pair_ext (Y:=Y) (data:=data) (y:=z)
    intro v
    change Y.inducedMetric (translateData data σ r) z ((translatedNormal X σ r).mixedTensorVector z) v = _
    rw [(translatedNormal X σ r).mixedTensorVector_pairing,translateData.apply,X.mixedTensorVector_pairing]
    change data.secondFundamentalForm (Y.map z) (X.value z) (Y.differential z v) -
      σ.factor*r/2 * data.metric.inner (Y.map z) (X.value z) (Y.differential z v) = _
    rw [(X.isUnitNormal z).2 v,mul_zero,sub_zero]
  unfold UnitNormalField.signedStabilityDrift
  rw [h]

theorem SearchFace.translate (h : SearchFace N H) (r : ℝ) :
    SearchFace (translatedShift N r) H := by
  constructor
  · rw [translateData.region]
    exact h.frontier
  · intro z
    obtain ⟨f,hf,hv,hz,hh,hn⟩ := h.defining z
    refine ⟨f,hf,hv,hz,?_,hn⟩
    rw [translateData.region]
    exact hh

theorem InterpolatingLapse.translate (h : InterpolatingLapse X σ μ) (r : ℝ) :
    InterpolatingLapse (translatedNormal X σ r) σ μ := by
  unfold InterpolatingLapse
  rw [translatedNormal.drift]
  exact h

end JSPPenrose.FixedProfileJet.ExhaustionData
