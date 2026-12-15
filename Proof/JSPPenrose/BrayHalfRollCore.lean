import JSPPenrose.BrayHalfRollUniform
import JSPPenrose.AMOuterFoldIntegral

/-! Passing from local inequalities to the scalar energy of every compact core. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRollCoreMeas : MeasurableSpace M := borel M
local instance BrayHalfRollCoreBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

variable {s₀ τ : ℝ} {H : FoldBox D₁ g r J}

theorem local_cost (hu : Uniform D H φ δ s₀) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hs : 0 < s₀) (hr : 2*s₀ < r)
    (hD : ∀ p, 0 < D.scalarCurvature p) (hδ : 0 < δ)
    (h : Retimed H D₂ s₀)
    (he : ∀ p ∉ J.target, ∀ᶠ y in 𝓝 p, D₂.metric.inner y = D₁.metric.inner y)
    (hp : p ∈ closure (outside g)) :
    ∃ c : SmoothCoordinateChart M, p ∈ c.chart.source ∧
      ∀ᶠ q in 𝓝 p, q ∈ outside g → LocalCost D D₁ D₂ φ δ c q := by
  by_cases hx : p ∈ J.target
  · have hl : 0 ≤ g p := outside_closure hg hp
    rcases le_or_gt (g p) (2*s₀) with ht|ht
    · exact hu.inside hg hs hr h hx hl ht
    have hy := H.chart_cover hx
    refine ⟨H.localChart (J.symm p).2,hy,?_⟩
    filter_upwards [(H.localChart (J.symm p).2).chart.open_source.mem_nhds hy,
      hg.continuous.continuousAt.eventually (lt_mem_nhds ht)] with y hy₁ hy₂
    exact fun _ => h.late hD hδ φ hs hy₁ hy₂
  have hc := mem_interiorSmoothCoordinateChart_source (hi p)
  exact ⟨_,hc,(outside_same hD hδ φ hc (he p hx)).mono fun _ hy _ => hy⟩

theorem core_cost (hu : Uniform D H φ δ s₀) (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ)
    (hs : 0 < s₀) (hr : 2*s₀ < r)
    (hD : ∀ p, 0 < D.scalarCurvature p) (hδ : 0 < δ)
    (h : Retimed H D₂ s₀)
    (he : ∀ p ∉ J.target, ∀ᶠ y in 𝓝 p, D₂.metric.inner y = D₁.metric.inner y)
    (ht : Tail (outside g) c a) (R : ℝ)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    coreEnergy D₁ (outside g) c R f ≤
      coreEnergy D₂ (outside g) c R f + δ * coreEnergy D (outside g) c R (φ*f) := by
  have hm := (outside_open hg).measurableSet.diff (tail_open c R).measurableSet
  have hsub : outside g \ chartOuterTail c R ⊆ closure (outside g) \ chartOuterTail c R :=
    sdiff_subset_sdiff subset_closure Subset.rfl
  unfold coreEnergy setEnergy
  rw [← integral_const_mul]
  apply integral_band_three D₁ D₂ D hi (ht.compact R) hm hsub
    (density_continuous D₁ hf) (density_continuous D₂ hf)
    (continuous_const.mul (density_continuous D (hφ.mul hf)))
  intro p hp
  obtain ⟨b,hb,h₁⟩ := local_cost hu hi hg hs hr hD hδ h he (p:=p) hp.1
  exact ⟨b,hb,h₁.mono fun q hq hh => hq hh.1 f hf⟩

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
