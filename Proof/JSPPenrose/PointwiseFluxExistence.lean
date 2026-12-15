module

public import JSPPenrose.HilbertFluxExistence
public import JSPPenrose.BoundedL2Superposition

/-!
A continuous monotone spatial flux and a bounded continuous pointwise
source give a weak solution on a compactly embedded closed energy space.
-/

@[expose] public section

namespace JSPPenrose.HilbertFlux

noncomputable section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {measure : Measure E} {domain : Set E} [IsFiniteMeasure (measure.restrict domain)]

theorem exists_pointwise_source_solution
    (space : Submodule ℝ (EllipticPdes.H1Graph measure domain))
    (hclosed : IsClosed (space : Set (EllipticPdes.H1Graph measure domain)))
    (hcompact : IsCompactOperator (EllipticPdes.H1Graph.fnL.comp space.subtypeL))
    (flux : E → E → E) (hcontinuous : Continuous (fun pair : E × E => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (source : E → E → ℝ) (hsource : Continuous (fun pair : E × E => source pair.1 pair.2))
    (bound : ℝ) (hbound : 0 ≤ bound) (hsourceBound : ∀ point vector, |source point vector| ≤ bound)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ function : space, ∀ test : space,
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero
          (EllipticPdes.H1Graph.gradL function.val)) (EllipticPdes.H1Graph.gradL test.val) +
        viscosity * inner ℝ (EllipticPdes.H1Graph.gradL function.val) (EllipticPdes.H1Graph.gradL test.val) +
        capillarity * inner ℝ (EllipticPdes.H1Graph.fnL function.val) (EllipticPdes.H1Graph.fnL test.val) =
      inner ℝ (BoundedL2Superposition.lift source hsource bound hsourceBound
        (EllipticPdes.H1Graph.gradL function.val)) (EllipticPdes.H1Graph.fnL test.val) := by
  let sourceMap : space → Lp ℝ 2 (measure.restrict domain) := fun function =>
    BoundedL2Superposition.lift source hsource bound hsourceBound
      (EllipticPdes.H1Graph.gradL function.val)
  have hsourceMap : Continuous sourceMap :=
    (BoundedL2Superposition.lift_continuous source hsource bound hbound hsourceBound).comp
      (EllipticPdes.H1Graph.gradL.comp space.subtypeL).continuous
  obtain ⟨normBound, hnormBound, hnorm⟩ :=
    BoundedL2Superposition.exists_lift_norm_bound (measure := measure.restrict domain)
      source hsource bound hbound hsourceBound
  exact exists_closed_graph_solution space hclosed hcompact flux hcontinuous constant hlipschitz
    hzero hmonotone viscosity capillarity hviscosity hcapillarity sourceMap hsourceMap
      normBound hnormBound (fun function => hnorm (EllipticPdes.H1Graph.gradL function.val))

end

end JSPPenrose.HilbertFlux
