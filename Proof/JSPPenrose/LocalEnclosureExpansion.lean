module

public import JSPPenrose.CollarEnclosureNormal

/-!
The canonical expansion at a single surface point follows from one
local outward defining function. The same function identifies nearby
canonical normals through the neighborhood filter, so its local ambient
extension computes the actual mean curvature at that point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem canonical_enclosure_expansion_at_of_local_defining
    (closed : ClosedSurface M) (data : SmoothInitialData M) (boundary : Set M)
    (enclosure : CompactEnclosure closed boundary)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = closed.carrier)
    (hinterior : ∀ point : closed.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (function : M → ℝ) (point : closed.carrier)
    (hlocal : ∀ᶠ ambient in 𝓝 point.val,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ambient ∧
      mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0 ∧
      (ambient ∈ enclosure.region ↔ function ambient ≤ 0) ∧
      (ambient ∈ closed.carrier ↔ function ambient = 0))
    (sign : HorizonSign) :
    (enclosure.outwardNormal data hregular hfrontier hinterior).nullExpansion sign point =
      data.levelMeanCurvature function point.val + sign.factor * data.levelTensorTrace function point.val := by
  let normal := enclosure.outwardNormal data hregular hfrontier hinterior
  have hpoint := hlocal.self_of_nhds
  have hnormal : ∀ᶠ other : closed.carrier in 𝓝 point,
      normal.value other = data.unitGradient function other.val := by
    have hnear := continuous_subtype_val.continuousAt.eventually hlocal.eventually_nhds
    filter_upwards [hnear] with other hother
    exact closed.embedded.outwardUnitNormal_value_eq data enclosure.region hregular
      (by simpa only [closed.range_embedded] using hfrontier) hinterior other (by
        have hmap : closed.embedded.map other = other.val := rfl
        simpa only [closed.range_embedded, hmap] using hother)
  change normal.nullExpansion sign point = _
  rw [normal.nullExpansion_eq_of_extension sign point (data.unitGradient function)
    ((data.unitGradient_smooth hpoint.1 hpoint.2.1).mdifferentiableAt (by simp))
    (by
      filter_upwards [hnormal] with other hother
      change data.unitGradient function other.val = normal.value other
      exact hother.symm), closed.embedded.nullExpansion_eq]
  change closed.embedded.meanCurvature data (data.unitGradient function) point + _ = _
  have hmap : closed.embedded.map point = point.val := rfl
  have hmean := closed.embedded.meanCurvature_unitGradient data point hpoint.1 hpoint.2.1
  change closed.embedded.meanCurvature data (data.unitGradient function) point =
    data.levelMeanCurvature function (closed.embedded.map point) at hmean
  rw [hmean]
  change data.levelMeanCurvature function (closed.embedded.map point) +
    sign.factor * data.levelTensorTrace function (closed.embedded.map point) = _
  rw [hmap]

end

end JSPPenrose
