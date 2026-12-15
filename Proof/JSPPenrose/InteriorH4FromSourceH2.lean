module

public import EllipticPdes.Regularity.Local.HigherInterior

/-!
The order-two specialization of the upstream higher interior theorem.
Its conclusion retains the complete list-indexed L2 derivative family
through order four for use by the C2 representative theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory

namespace JSPPenrose

open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem exists_uniform_interior_H4_from_source_H2
    (operator : FullEllipticOp 3)
    {region compact : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) (hcompact : IsCompact compact) (hsubset : compact ⊆ region)
    (hfirstCoefficient : IsC1Coeff operator.toEllipticCoeff)
    (hprincipal : IsWkInftyCoeff operator.toEllipticCoeff 3)
    (hlower : IsWkInftyLower operator 2) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : H1amb region) (source : L2D region)
      (bound : ℝ) (sourceDerivatives : HasIteratedWeakDerivOn region 2 source),
      IteratedL2Bound sourceDerivatives bound →
      IsLocalWeakSolution operator region function source →
      ∃ derivatives : HasIteratedWeakDerivOn compact 4
        (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet (function 0))),
        IteratedL2Bound derivatives (constant * (bound + ‖function 0‖)) := by
  exact higher_interior_regularity_W12 (n := 2) operator hregion.measurableSet hregion
    hfirstCoefficient 2 hprincipal hlower hcompact hsubset

end JSPPenrose
