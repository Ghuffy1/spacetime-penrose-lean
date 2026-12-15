import JSPPenrose.SearchStrip
import JSPPenrose.CommonPatchMargin

/-! Changing a signed threshold by a constant pure trace term preserves the metric. Record the exact quadratic energy and linear trace changes. -/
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

def translateData (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ) :=
  data.traceShift .future (σ.factor*r)

theorem data_ext_fields {F G : SmoothInitialData M} (hg : F.metric = G.metric)
    (hk : ∀ p, ∀ v w : SpatialTangent p,
      F.secondFundamentalForm p v w = G.secondFundamentalForm p v w) : F = G := by
  have h : F.secondFundamentalForm = G.secondFundamentalForm := by
    funext p
    ext v w
    exact hk p v w
  cases F
  cases G
  congr

theorem translateData.apply (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ)
    (p : M) (v w : SpatialTangent p) :
    (translateData data σ r).secondFundamentalForm p v w =
      data.secondFundamentalForm p v w - σ.factor * r/2 * data.metric.inner p v w := by
  rw [translateData,data.traceShift_apply]
  simp only [HorizonSign.factor,one_mul]

theorem translateData.shift (data : SmoothInitialData M) (σ : HorizonSign) (k r : ℝ) :
    (translateData data σ r).traceShift σ (k-r) = data.traceShift σ k := by
  refine data_ext_fields ?_ ?_
  · rfl
  intro p v w
  rw [SmoothInitialData.traceShift_apply,translateData.apply,data.traceShift_apply]
  change σ.factor * _ - (k-r)/2 * data.metric.inner p v w = _
  cases σ <;> simp only [HorizonSign.factor] <;> ring

theorem translateData.undo (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ) :
    translateData (translateData data σ r) σ (-r) = data := by
  refine data_ext_fields ?_ ?_
  · rfl
  intro p v w
  rw [translateData.apply,translateData.apply]
  change _ - σ.factor * -r/2 * data.metric.inner p v w = _
  ring

theorem translateData.trace (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ) (p : M) :
    traceValue (translateData data σ r) p = traceValue data p - 3*(σ.factor*r)/2 := by
  unfold traceValue translateData
  rw [data.traceShift_trace]
  simp only [HorizonSign.factor,one_mul]

theorem translateData.margin (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ) (p : M) :
    constraintMargin (translateData data σ r) p =
      constraintMargin data p - r*(σ.factor*traceValue data p) + 3*r^2/4 := by
  unfold constraintMargin translateData traceValue
  rw [data.traceShift_energy,data.traceShift_momentumNormSq]
  cases σ <;> simp only [HorizonSign.factor] <;> ring

theorem translateData.level (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    lev (translateData data σ r) σ f p = lev data σ f p - r := by
  unfold lev SmoothInitialData.levelTensorTrace
  have hg : (translateData data σ r).unitGradient f p = data.unitGradient f p := rfl
  have hh : (translateData data σ r).levelMeanCurvature f p = data.levelMeanCurvature f p := rfl
  rw [hg,hh,translateData.apply,data.unitGradient_unit hv]
  change _ + _ * (traceValue (translateData data σ r) p - _) = _
  rw [translateData.trace]
  unfold traceValue
  cases σ <;> simp only [HorizonSign.factor] <;> ring

end JSPPenrose.FixedProfileJet.ExhaustionData
