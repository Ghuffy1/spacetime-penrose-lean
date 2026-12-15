import JSPPenrose.BrayHalfSeparate
import JSPPenrose.BrayHalfBoundAt
import JSPPenrose.ReflectiveHalf

/-! The seam itself obeys the two-sided weak mean curvature test.
This supplies a compact initial barrier even for a double with two ends. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior
variable {S : ClosedSurface M} {J : SheetReflection D} {c a : SmoothCoordinateChart M}
  {φ : SpatialPoint → ℝ} {y : SpatialPoint} {p : M}

omit [T2Space M] in
theorem opposite_closure (h : SmoothHalf J Ω S c) (hp : p ∈ Ω) :
    J.map p ∉ closure Ω := by
  intro ht
  have hn := h.opposite p hp
  have hf : J.map p ∈ frontier Ω := ⟨ht,fun hi => hn (interior_subset hi)⟩
  have he := h.fixed _ hf
  rw [J.twice] at he
  exact hn (he ▸ hp)

omit [T2Space M] in
theorem symmetric_coordinates (hz : ∀ x, D.secondFundamentalForm x = 0)
    (a : SmoothCoordinateChart M) (z : SpatialPoint) : a.tensorInCoordinates D z = 0 := by
  ext i j
  rw [SmoothCoordinateChart.tensorInCoordinates,hz]
  rfl

omit [T2Space M] in
theorem seam_smooth (h : SmoothHalf J Ω S c) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (s : ℝ) (hy : y ∈ a.chart.target) (hp : a.chart.symm y ∈ frontier Ω)
    (hφ : ContDiff ℝ ∞ φ) (hv : grad φ y ≠ 0) (h0 : φ y = 0)
    (hs : ∀ᶠ z in 𝓝 y, a.chart.symm z ∈ frontier Ω → φ z ≤ 0) :
    chartExpansion D a s φ y ≤ 0 := by
  have hx := h.expansion h.cover s
  have hh : ContDiffAt ℝ 2 φ y := hφ.contDiffAt.of_le (by simp)
  rcases Jet.side hy hφ hv h.isOpen hs with hi|hi
  · have hy' : y ∈ (J.atlas a).chart.target := by rwa [J.atlas_target]
    have hp' : (J.atlas a).chart.symm y ∈ closure Ω := by
      rw [J.atlas_inverse,h.fixed _ hp]
      exact hp.1
    have he : chartExpansion D (J.atlas a) s φ y = chartExpansion D a s φ y :=
      test_germ ((a.chart.open_target.eventually_mem hy).mono fun _ h => J.atlas_metric a h)
        ((symmetric_coordinates hz _ _).trans (symmetric_coordinates hz _ _).symm)
        EventuallyEq.rfl s
    rw [← he]
    apply hx _ _ hy' hp' φ hh hv h0
    filter_upwards [hi] with z hz' he'
    rw [J.atlas_inverse] at he'
    exact le_of_not_gt fun ha => opposite_closure h (hz' ha) he'
  apply hx _ _ hy hp.1 φ hh hv h0
  exact hi.mono fun _ hl hmem => le_of_not_gt fun ha => hl ha hmem

omit [T2Space M] in
theorem seam_expansion (h : SmoothHalf J Ω S c)
    (hz : ∀ x, D.secondFundamentalForm x = 0) (s : ℝ) : ExpansionBound D s 0 (frontier Ω) := by
  intro a y hy hp φ hφ hv h0 hs
  apply le_of_tendsto (Jet.lower_limit hφ (a.metricInCoordinates_posDef D hy)
    (a.tensorInCoordinates D) s hv)
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply seam_smooth h hz s hy hp (Jet.lower_smooth _ _ t)
    ((Jet.lower_grad hφ t).trans_ne hv) ((Jet.lower_self _ _ t).trans h0)
  filter_upwards [hs,Jet.lower_lt hφ (show 0 < t from ht)] with z hh hl hm
  by_cases he : z = y
  · rw [he,Jet.lower_self,h0]
  exact (hl he).le.trans (hh hm)

def enclosed (D : SmoothInitialData M) (Ω : Set M) : Set M :=
  frontier Ω ∪ (residual D Ω (fun _ => 1) ∩ closure Ω)

theorem enclosed_closed (D : SmoothInitialData M) (Ω : Set M) : IsClosed (enclosed D Ω) :=
  isClosed_frontier.union ((residual_closed _ _ _).inter isClosed_closure)

theorem enclosed_expansion [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (h : SmoothHalf J Ω S c)
    (hz : ∀ x, D.secondFundamentalForm x = 0) (s : ℝ) : ExpansionBound D s 0 (enclosed D Ω) := by
  apply expansion_of_frontier
  intro x hx _
  by_cases hfr : x ∈ frontier Ω
  · exact ((seam_expansion h hz s).point hfr).enlarge (Eventually.of_forall fun _ ha => Or.inl ha)
  obtain ⟨hs,hc⟩ := hx.resolve_left hfr
  have hΩ : Ω ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (by by_contra hn; exact hfr ⟨hc,hn⟩)
  exact (residual_bound hi hz s hΩ hs).enlarge
    ((eventually_mem_set.mpr hΩ).mono fun _ hy h' => Or.inr ⟨h',subset_closure hy⟩)

end Diffuse

end JSPPenrose.BrayHalf

