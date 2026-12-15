import JSPPenrose.BrayHalfTrap

/-! A compact weakly trapped set controls all almost minimal transitions.
Outside it the missing volume is bounded linearly by the excess area. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfConfinementMeas : MeasurableSpace M := borel M
local instance BrayHalfConfinementBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


theorem enclosed_subset (D : SmoothInitialData M) (Ω : Set M) :
    enclosed D Ω ⊆ closure Ω := union_subset frontier_subset_closure inter_subset_right

theorem controlled_off_enclosed (hw : Continuous w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ Ω \ enclosed D Ω) :
    Controlled D Ω (fun _ => 1) w :=
  controlled_of_away hw hk fun _ hx hr => (hs hx).2 (Or.inr ⟨hr,subset_closure (hs hx).1⟩)

theorem confinement {S : ClosedSurface M} {E : ℝ}
    (h : MinimalHalf D Ω S c b E) (s : ℝ) :
    halfArea D Ω ≤ area D Ω (fun _ => 1) ∧
    ∃ K : Set M, IsCompact K ∧ K ⊆ closure Ω ∧ S.carrier ⊆ K ∧
      ExpansionBound D s 0 K ∧
      ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ K →
        ∃ C : ℝ, ∀ f, Transition Ω f →
          (∫ x, (1-f x) * w x ∂D.volume) ≤
            C * (cost D (fun _ => 1) f - area D Ω (fun _ => 1)) := by
  obtain ⟨_,_,_,_,hg⟩ := h.geometry
  let : SigmaCompactSpace M := sigma hg
  obtain ⟨J,_,hs⟩ := h.symmetry
  exact ⟨initial_bound h,enclosed D Ω,
    enclosed_compact (of_minimal h) hs.isOpen hg.interior h.zero hg.positive_rate hg.first_decay,
    enclosed_subset D Ω,hs.boundary.ge.trans subset_union_left,
    enclosed_expansion hg.interior hs h.zero s,
    fun _ hw hk hsub => (controlled_off_enclosed hw hk hsub).bound⟩

end Diffuse

end JSPPenrose.BrayHalf

