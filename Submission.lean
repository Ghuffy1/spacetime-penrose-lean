import Penrose
import Horizon
import Sharpness

/-!
# MathDB 405787 · Spacetime Penrose inequality

Run `lake build` and then `lake env lean Submission.lean` in the repository root.
The hypotheses and conclusions below use the definitions in the pinned project.
See STATEMENT.md for the geometric conventions and Verify.lean for all six
original results, including the nonempty-boundary theorem and both examples.
-/

noncomputable section
namespace JSPPenrose
open Manifold FixedProfileJet.ExhaustionData
open scoped ContDiff Manifold

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Mixed marginal signs on the original boundary, with either of the two
outermostness conventions on interior enclosures. The equality conclusion
realizes both original tensors, including at the boundary. -/
theorem mathdb_405787 (d : SmoothInitialData M) (e : AsymptoticEnd M)
    (oneEnd : HasOneEnd M)
    (complete : d.IsComplete) (decay : e.HasRequiredDecay d)
    (integrable : d.HasIntegrableConstraints) (dominant : d.SatisfiesDominantEnergyCondition)
    (marginal : d.HasMarginalBoundary)
    (outermost : d.HasOutermostBoundary ∨ d.HasUniformOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧
      Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ≤ q.mass ∧
      (q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) →
        SchwarzschildRealization d q.mass) := by
  rcases outermost with componentwise | uniform
  · exact spacetime_penrose d e oneEnd complete decay integrable dominant marginal componentwise
  · exact spacetime_penrose_global_sign d e oneEnd complete decay integrable dominant marginal uniform

end JSPPenrose

#check @JSPPenrose.mathdb_405787
#print axioms JSPPenrose.mathdb_405787
