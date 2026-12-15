module

public import JSPPenrose.HilbertFluxPrincipal
public import JSPPenrose.CompactMonotoneExistence
public import EllipticPdes.Sobolev.Graph

/-!
The actual spatial flux, positive viscosity and capillarity have a
weak solution with a continuous bounded source on a compactly embedded
closed Sobolev graph subspace.
-/

@[expose] public section

namespace JSPPenrose.HilbertFlux

noncomputable section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

section Abstract

variable {X V H : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {measure : Measure X}

theorem exists_weak_solution (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (henergy : ∀ function : H, ‖function‖ ^ 2 = ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (hcompact : IsCompactOperator value)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity)
    (source : H → Lp ℝ 2 measure) (hsource : Continuous source)
    (bound : ℝ) (hbound : 0 ≤ bound) (hsourceBound : ∀ function, ‖source function‖ ≤ bound) :
    ∃ function : H, ∀ test : H,
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient function)) (gradient test) +
        viscosity * inner ℝ (gradient function) (gradient test) +
        capillarity * inner ℝ (value function) (value test) = inner ℝ (source function) (value test) := by
  obtain ⟨function, hfunction⟩ := exists_monotone_principal_with_compact_source
    (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)
    (min viscosity capillarity)
    ((constant + |viscosity|) * ‖gradient.adjoint‖ * ‖gradient‖ +
      |capillarity| * ‖value.adjoint‖ * ‖value‖)
    (lt_min hviscosity hcapillarity) (by positivity)
    (principal_strongly_monotone flux hcontinuous constant hlipschitz hzero hmonotone
      gradient value henergy viscosity capillarity)
    (principal_lipschitz_bound flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)
    value hcompact source hsource bound hbound hsourceBound
  refine ⟨function, fun test => ?_⟩
  simpa only [principal_pairing] using hfunction test

end Abstract

section ClosedGraph

open EllipticPdes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {measure : Measure E} {domain : Set E}

theorem exists_closed_graph_solution
    (space : Submodule ℝ (H1Graph measure domain)) (hclosed : IsClosed (space : Set (H1Graph measure domain)))
    (hcompact : IsCompactOperator (H1Graph.fnL.comp space.subtypeL))
    (flux : E → E → E) (hcontinuous : Continuous (fun pair : E × E => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity)
    (source : space → Lp ℝ 2 (measure.restrict domain)) (hsource : Continuous source)
    (bound : ℝ) (hbound : 0 ≤ bound) (hsourceBound : ∀ function, ‖source function‖ ≤ bound) :
    ∃ function : space, ∀ test : space,
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (H1Graph.gradL function.val))
          (H1Graph.gradL test.val) +
        viscosity * inner ℝ (H1Graph.gradL function.val) (H1Graph.gradL test.val) +
        capillarity * inner ℝ (H1Graph.fnL function.val) (H1Graph.fnL test.val) =
          inner ℝ (source function) (H1Graph.fnL test.val) := by
  letI : CompleteSpace space := hclosed.isComplete.completeSpace_coe
  apply exists_weak_solution flux hcontinuous constant hlipschitz hzero hmonotone
    (H1Graph.gradL.comp space.subtypeL) (H1Graph.fnL.comp space.subtypeL) ?_
    hcompact viscosity capillarity hviscosity hcapillarity source hsource bound hbound hsourceBound
  intro function
  change ‖function.val‖ ^ 2 = ‖H1Graph.gradL function.val‖ ^ 2 + ‖H1Graph.fnL function.val‖ ^ 2
  exact (H1Graph.norm_sq_eq function.val).trans (add_comm _ _)

end ClosedGraph

end

end JSPPenrose.HilbertFlux
