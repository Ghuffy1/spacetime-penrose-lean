module

public import JSPPenrose.CollarRegionSide

/-!
The true collar time classifies membership in the original regular
region. This follows from the derived two-sided orientation of the
canonical outward normal collar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem collar_mem_region_iff (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) (hradius : 0 < radius)
    (hsource : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S))
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (speed : S → ℝ) (hpositive : ∀ point, 0 < speed point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (speed point • (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)))
    {pair : ℝ × S} (hpair : pair ∈ collar.source) :
    collar pair ∈ region ↔ pair.1 ≤ 0 := by
  have hrange : -radius < pair.1 ∧ pair.1 < radius := by
    rw [hsource] at hpair
    exact hpair.1
  rcases lt_trichotomy pair.1 0 with hnegative | hzeroTime | hpositiveTime
  · have hin := surface.collar_negative_side data region hregular hfrontier hinterior collar radius hradius
      hsource hzero speed hpositive hvelocity pair.2 pair.1 hrange.1 hnegative
    exact iff_of_true (interior_subset hin) hnegative.le
  · have hregionClosed : IsClosed region := hregular ▸ (isClosed_closure : IsClosed (closure (interior region)))
    have hfrontierMem : surface.map pair.2 ∈ frontier region := by
      rw [hfrontier]
      exact mem_range_self pair.2
    have hpairValue : collar pair = surface.map pair.2 := by
      change collar (pair.1, pair.2) = surface.map pair.2
      rw [hzeroTime, hzero]
    have hin : collar pair ∈ region := by
      rw [hpairValue]
      have hclosure := frontier_subset_closure hfrontierMem
      rwa [hregionClosed.closure_eq] at hclosure
    exact iff_of_true hin hzeroTime.le
  · have hout := surface.collar_positive_side data region hregular hfrontier hinterior collar radius hradius
      hsource hzero speed hpositive hvelocity pair.2 pair.1 hpositiveTime hrange.2
    exact iff_of_false hout (not_le.mpr hpositiveTime)

end

end JSPPenrose.EmbeddedSurface
