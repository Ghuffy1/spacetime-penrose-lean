import JSPPenrose.SearchTraceTranslation
import JSPPenrose.PatchTimeLevels
import JSPPenrose.SupportChart

/-! Signed expansion and closed support regions commute with a simultaneous translation of the data and the threshold. -/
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

theorem chart_expansion_local (data : SmoothInitialData M) (σ : HorizonSign)
    (hy : y ∈ e₀.chart.target) (hφ : ContDiffAt ℝ 2 φ y) :
    chartExpansion data e₀ σ.factor φ y = lev data σ (φ ∘ e₀.chart) (e₀.chart.symm y) := by
  have hf : ((φ ∘ e₀.chart) ∘ e₀.chart.symm) =ᶠ[𝓝 y] φ := by
    filter_upwards [e₀.chart.open_target.mem_nhds hy] with z hz
    exact congrArg φ (e₀.chart.right_inv hz)
  have hc := e₀.scalar_contMDiffAt_of_coordinate_contDiffAt (φ ∘ e₀.chart) hy
    (hφ.congr_of_eventuallyEq hf)
  rw [lev,← chartExpansion_intrinsic data σ.factor hy hc]
  exact (test_germ (g:=e₀.metricInCoordinates data) (K:=e₀.tensorInCoordinates data)
    EventuallyEq.rfl rfl hf σ.factor).symm

theorem translateData.chart (data : SmoothInitialData M) (σ : HorizonSign) (r : ℝ)
    (hy : y ∈ e₀.chart.target) (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0) :
    chartExpansion (translateData data σ r) e₀ σ.factor φ y =
      chartExpansion data e₀ σ.factor φ y - r := by
  have hf : ((φ ∘ e₀.chart) ∘ e₀.chart.symm) =ᶠ[𝓝 y] φ := by
    filter_upwards [e₀.chart.open_target.mem_nhds hy] with z hz
    exact congrArg φ (e₀.chart.right_inv hz)
  have hc := e₀.scalar_contMDiffAt_of_coordinate_contDiffAt (φ ∘ e₀.chart) hy
    (hφ.congr_of_eventuallyEq hf)
  have hreg := regular_of_time_covector hy (hc.mdifferentiableAt (by norm_num))
    ((show grad _ y = grad φ y from funext fun i => grad_congr hf i).trans_ne hv)
  rw [chart_expansion_local _ σ hy hφ,chart_expansion_local data σ hy hφ,
    translateData.level data σ r hreg]

theorem translateData.bound (data : SmoothInitialData M) (σ : HorizonSign) (k r : ℝ)
    (A : Set M) :
    ExpansionBound (translateData data σ r) σ.factor (k-r) A ↔
      ExpansionBound data σ.factor k A := by
  constructor <;> intro h c y hy hA φ hφ hv hz ht
  · have he := h c y hy hA φ hφ hv hz ht
    rwa [translateData.chart data σ r hy hφ hv,sub_le_sub_iff_right] at he
  · rw [translateData.chart data σ r hy hφ hv,sub_le_sub_iff_right]
    exact h c y hy hA φ hφ hv hz ht

theorem translateData.region (data : SmoothInitialData M) (σ : HorizonSign) (k r : ℝ)
    (H : Set M) :
    supportRegion (translateData data σ r) σ.factor (k-r) H =
      supportRegion data σ.factor k H := by
  simp only [supportRegion,translateData.bound]

theorem SignedSearch.translate (hs : SignedSearch data B σ k μ H) (hr : k < r) :
    SignedSearch (translateData data σ r) B σ (k-r) μ H := by
  refine ⟨hs.compact,sub_neg.mpr hr,hs.margin,?_,?_,?_,?_⟩
  · rw [translateData.shift]
    exact hs.shifted
  · rw [translateData.region]
    exact hs.contains
  · rw [translateData.region]
    exact hs.avoids
  · rw [translateData.region]
    exact hs.free

end JSPPenrose.FixedProfileJet.ExhaustionData
