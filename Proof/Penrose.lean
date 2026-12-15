import JSPPenrose.PenroseOneEnd

/-!
# The spacetime Penrose inequality

The main result is `JSPPenrose.spacetime_penrose`. It covers the connected
one-ended initial data, allows an empty boundary, and chooses the sign of
the marginality equation separately on each boundary component.

The end determines the coordinates used to compute the ADM charges.
The conclusion asserts existence of these limits, causality, the inequality
for the infimum over enclosing surfaces, and the implication from equality
to a spacelike realization on the original manifold. At positive mass the
ambient spacetime is given in Kruskal coordinates. At zero mass it is flat.

The two further statements cover a uniform sign on each whole comparison
surface and a nonempty boundary without a separate end-count hypothesis.
-/

noncomputable section
namespace JSPPenrose
open Manifold FixedProfileJet.ExhaustionData
open scoped ContDiff Manifold

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The inequality and the equality implication for the componentwise outermost test. -/
theorem spacetime_penrose (d : SmoothInitialData M) (e : AsymptoticEnd M)
    (oneEnd : HasOneEnd M)
    (complete : d.IsComplete) (decay : e.HasRequiredDecay d)
    (integrable : d.HasIntegrableConstraints) (dominant : d.SatisfiesDominantEnergyCondition)
    (marginal : d.HasMarginalBoundary) (outermost : d.HasOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧
      Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ≤ q.mass ∧
      (q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) →
        SchwarzschildRealization d q.mass) := by
  exact spacetime_penrose_core d e (e.compactSet_nonempty_of_hasOneEnd oneEnd)
    complete decay integrable dominant marginal outermost

/-- The inequality and rigidity also hold if the forbidden enclosure must
use a single sign across all its components. -/
theorem spacetime_penrose_global_sign (d : SmoothInitialData M) (e : AsymptoticEnd M)
    (oneEnd : HasOneEnd M)
    (complete : d.IsComplete) (decay : e.HasRequiredDecay d)
    (integrable : d.HasIntegrableConstraints) (dominant : d.SatisfiesDominantEnergyCondition)
    (marginal : d.HasMarginalBoundary) (outermost : d.HasUniformOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧
      Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ≤ q.mass ∧
      (q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) →
        SchwarzschildRealization d q.mass) := by
  exact spacetime_penrose_uniform d e oneEnd complete decay integrable dominant marginal outermost

/-- With a nonempty horizon, even the uniform-sign test implies strict
timelikeness and a positive-mass realization in case of equality. -/
theorem spacetime_penrose_with_horizon (d : SmoothInitialData M) (e : AsymptoticEnd M)
    (horizon : ((𝓡∂ 3).boundary M).Nonempty)
    (complete : d.IsComplete) (decay : e.HasRequiredDecay d)
    (integrable : d.HasIntegrableConstraints) (dominant : d.SatisfiesDominantEnergyCondition)
    (marginal : d.HasMarginalBoundary) (outermost : d.HasUniformOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ < q.energy ∧
      Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) ≤ q.mass ∧
      (q.mass = Real.sqrt (d.minimumSmoothEnclosingArea / (16 * Real.pi)) →
        ∃ A, Robinson.Patch.Realizes d q.mass A) := by
  exact spacetime_penrose_nonempty_of_no_double d e complete decay integrable dominant horizon
    marginal (outermost.connected e).no_double

end JSPPenrose
