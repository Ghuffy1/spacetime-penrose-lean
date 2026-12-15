import JSPPenrose.BrayHalfTiltBound
import JSPPenrose.BrayHalfRegularNull

/-! Selection of a regular exterior carrying a strictly negative inner mean curvature. -/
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

local instance BrayHalfTiltChoiceMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltChoiceBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Tilt
open SmoothPositivePartApproximation
variable {φ ψ η v w : M → ℝ} {Ω H : Set M} {δ k₀ : ℝ}
variable [T2Space M] {χ : M → ℝ}

variable {B : ℝ}

theorem zero_nonempty (h : PositiveExterior D Ω H c q E) (hg : OuterCut D Ω H k₀ g)
    (he : Tail (outside g) c a) : {x | g x = 0}.Nonempty := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨y,hy⟩ := he.nonempty
  have hx' : g x < 0 := by
    by_contra! hh
    exact (hg.inside (show x ∈ {z | 0 ≤ g z} from hh)).2 (h.seam hx)
  have hy' : 0 < g y := hy
  have hyΩ : y ∈ Ω := (hg.inside (show y ∈ {z | 0 ≤ g z} from hy'.le)).1
  obtain ⟨z,_,hz⟩ := h.connected.isPreconnected.closure.intermediate_value
    hx.1 (subset_closure hyΩ) hg.smooth.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (g x) (g y) from ⟨hx'.le,hy'.le⟩)
  exact ⟨z,hz⟩

structure StrictCut (D : SmoothInitialData M) (g φ : M → ℝ) (c : SmoothCoordinateChart M)
    (a B δ : ℝ) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g
  regular : ∀ x, g x = 0 → mvfderiv (I:=I₃) g x ≠ 0
  compact : IsCompact {x | g x = 0}
  nonempty : {x | g x = 0}.Nonempty
  frontier : frontier (outside g) = {x | g x = 0}
  lower : LowerCost D (outside g) B
  tail : Tail (outside g) c a
  tilt : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ
  positive : ∀ x, 0 < φ x
  one : ∀ p ∈ chartOuterTail c a, φ p = 1
  negative : ∀ p, g p = 0 → (D.conformal φ tilt positive).levelMeanCurvature g p < 0
  estimate : ∀ R ≥ a, ∀ f, ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f →
    (1-δ)*coreEnergy D (outside g) c R (φ*f) ≤
      coreEnergy (D.conformal φ tilt positive) (outside g) c R f

theorem strict_exists [SigmaCompactSpace M] (h : PositiveExterior D Ω H c q E)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w)
    (hδ : 0 < δ) : ∃ g φ a, StrictCut D g φ c a B δ := by
  obtain ⟨O,K,C,ho,hO,hs,hK,hC,ht⟩ := h.trace
  obtain ⟨k,hk,g,hg,hf⟩ := ht _ (div_pos hδ hC)
  obtain ⟨r,hr⟩ := outer_tail h hg
  obtain ⟨a,ha,hd⟩ := ((eventually_ge_atTop r).and (hr.avoids hK)).exists
  obtain ⟨η,χ,hw⟩ := weights hg h.window.1 ho hO hs hK
  refine ⟨g,factor D k g η,a,hg.smooth,hg.regular,
    h.window.1.of_isClosed_subset (isClosed_eq hg.smooth.continuous continuous_const) hg.wall,
    zero_nonempty h hg hr,cut_frontier h.interior hg,outer_lower h hg hb,hr.mono ha,
    factor_smooth D k hg.smooth hw,factor_positive _ _ _ _,?_,
    fun _ hz => negative hg hw hk.1 hz,?_⟩
  · exact fun p hp => factor_one D k g (fun hx => disjoint_left.mp hd (hs (hw.supported hx)) hp)
  intro R hR f h₁
  exact core_bound hg hf h.interior h.positive hk.1 hC ((lt_div_iff₀ hC).mp hk.2).le
    hw hs hK hr (hd.mono_right (tail_mono c hR)) h₁

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
