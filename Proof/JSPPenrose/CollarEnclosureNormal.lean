module

public import JSPPenrose.CollarSliceNormal
public import JSPPenrose.EndEnclosure

/-!
The canonical outward normal and expansion of the actual image enclosure
are given by the global defining function on the same collar slice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem canonical_enclosure_expansion_of_local_defining
    (closed : ClosedSurface M) (data : SmoothInitialData M) (boundary : Set M)
    (enclosure : CompactEnclosure closed boundary)
    (hregular : closure (interior enclosure.region) = enclosure.region)
    (hfrontier : frontier enclosure.region = closed.carrier)
    (hinterior : ∀ point : closed.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlocal : ∀ point : closed.carrier,
      ∀ᶠ ambient in 𝓝 point.val,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ambient ∧
        mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0 ∧
        (ambient ∈ enclosure.region ↔ function ambient ≤ 0) ∧
        (ambient ∈ closed.carrier ↔ function ambient = 0))
    (sign : HorizonSign) (point : closed.carrier) :
    (enclosure.outwardNormal data hregular hfrontier hinterior).nullExpansion sign point =
      data.levelMeanCurvature function point.val + sign.factor * data.levelTensorTrace function point.val := by
  let normal := enclosure.outwardNormal data hregular hfrontier hinterior
  have hnormal (other : closed.carrier) : normal.value other = data.unitGradient function other.val := by
    exact closed.embedded.outwardUnitNormal_value_eq data enclosure.region hregular
      (by simpa only [closed.range_embedded] using hfrontier) hinterior other (by
        have hmap : closed.embedded.map other = other.val := rfl
        simpa only [closed.range_embedded, hmap] using hlocal other)
  change normal.nullExpansion sign point = _
  rw [normal.nullExpansion_eq_of_extension sign point (data.unitGradient function)
    ((data.unitGradient_smooth (hfunction point.val) ((hlocal point).self_of_nhds.2.1)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun other => (hnormal other).symm), closed.embedded.nullExpansion_eq]
  change closed.embedded.meanCurvature data (data.unitGradient function) point + _ = _
  have hmap : closed.embedded.map point = point.val := rfl
  have hmean := closed.embedded.meanCurvature_unitGradient data point
    (hfunction point.val) ((hlocal point).self_of_nhds.2.1)
  change closed.embedded.meanCurvature data (data.unitGradient function) point =
    data.levelMeanCurvature function (closed.embedded.map point) at hmean
  rw [hmean]
  change data.levelMeanCurvature function (closed.embedded.map point) +
    sign.factor * data.levelTensorTrace function (closed.embedded.map point) = _
  rw [hmap]

end

end JSPPenrose
