import JSPPenrose.BrayHalfRearEnds
import JSPPenrose.BrayHalfRearEnergy

/-! Descend the nonpositive test to the two different conformal metrics
on a single exterior, preserving the trace on the reflecting seam. -/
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

local instance BrayHalfRearPairMeas : MeasurableSpace M := borel M
local instance BrayHalfRearPairBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRearPairDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRearPairDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}


variable [T2Space M] {A}

def setEnergy (data : SmoothInitialData M) (W : Set M) (f : M → ℝ) :=
  ∫ x in W, Capacity.density data f x ∂data.volume

structure PairTest (data G : SmoothInitialData M) (U V W : Set M) (f g : M → ℝ) : Prop where
  first : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f
  second : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g
  seam : ∀ p ∈ frontier U, f p = g p
  live : (∃ p ∈ U ∩ V, f p ≠ 0) ∨ ∃ p ∈ U ∩ W, g p ≠ 0
  plus : IntegrableOn (Capacity.density data f) (U ∩ V) data.volume
  minus : IntegrableOn (Capacity.density G g) (U ∩ W) G.volume
  bound : setEnergy data (U ∩ V) f + setEnergy G (U ∩ W) g ≤ 0

variable [SigmaCompactSpace M]

theorem Rear.pair_target (h : A.Rear θ)
    (hi : ∀ x : M, (I₃).IsInteriorPoint x) (hn : data.volume (frontier U) = 0)
    (he : Tail U c r) (hg : Axis.Flat data c r)
    (hr : ∀ x : SpatialPoint, r < ‖x‖ → θ (c.chart.symm x)^4 = a / ‖x‖^2)
    (ht : 6*r < T) (hs : 6*r < S) :
    ∃ f g, PairTest (h.target false) (h.target true) U
      (cube c T) (ballSide c S) f g := by
  obtain ⟨u,hu,⟨z,hz,hz'⟩,hu',hle⟩ := h.crop_test he hg hr ht hs
  obtain ⟨f,hf⟩ := A.restrict_smooth false hu
  obtain ⟨g,hg'⟩ := A.restrict_smooth true hu
  have ht' : r < T := by linarith only [ht,he.positive]
  have hs' : r < S := by linarith only [hs,he.positive]
  obtain ⟨hf₁,hf₂⟩ := h.energy hi (he.cube_open ht') hu hf
  obtain ⟨hg₁,hg₂⟩ := h.energy hi (he.ball_open hs') hu hg'
  refine ⟨f,g,hf.1,hg'.1,fun _ hp => A.restriction_match hf hg' hp,?_,
    hf₁.mp (hu'.mono_set (A.slice_front he ht' hs')),
    hg₁.mp (hu'.mono_set (A.slice_back he ht' hs')),?_⟩
  · obtain ⟨s,x,hx,hx'⟩ := A.crop_nonzero he ht' hs' hu.continuous hz hz'
    cases s
    · refine Or.inl ⟨A.folded x,⟨A.half_fold hx.1,hx.2⟩,?_⟩
      rwa [A.restriction_eq hf (subset_closure hx.1)]
    refine Or.inr ⟨A.folded x,⟨A.half_fold hx.1,hx.2⟩,?_⟩
    rwa [A.restriction_eq hg' (subset_closure hx.1)]
  rw [h.split hi hn he ht' hs' hu',hf₂,hg₂] at hle
  exact hle

omit [SigmaCompactSpace M] in
theorem PairTest.reverse {G : SmoothInitialData M}
    (h : PairTest data G.timeReverse U V W f g) : PairTest data G U V W f g :=
  ⟨h.first,h.second,h.seam,h.live,h.plus,h.minus,h.bound⟩

theorem Rear.pair (h : A.Rear θ)
    (hi : ∀ x : M, (I₃).IsInteriorPoint x) (hn : data.volume (frontier U) = 0)
    (he : Tail U c r) (hg : Axis.Flat data c r)
    (hr : ∀ x : SpatialPoint, r < ‖x‖ → θ (c.chart.symm x)^4 = a / ‖x‖^2)
    (ht : 6*r < T) (hs : 6*r < S) :
    ∃ f g, PairTest data (data.conformal θ h.smooth h.positive) U
      (cube c T) (ballSide c S) f g := by
  have hh := h.pair_target hi hn he hg hr ht hs
  change ∃ f g, PairTest data (data.timeReverse.conformal θ h.smooth h.positive)
    U (cube c T) (ballSide c S) f g at hh
  rw [← data.conformal_timeReverse] at hh
  obtain ⟨f,g,hfg⟩ := hh
  exact ⟨f,g,hfg.reverse⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
