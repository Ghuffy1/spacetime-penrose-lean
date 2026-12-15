import JSPPenrose.IntrinsicProfilePrincipal
import JSPPenrose.IntrinsicProfileSource
import JSPPenrose.IntrinsicProfileBounds
import CompactCutRellich
import JSPPenrose.CompactMonotoneExistence

/-! The first equation with positive viscosity and capillarity on either a
one-ended or two-ended compact cut. Only relative compactness of its domain
is needed for the compact source map. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicProfileExistenceMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicProfileExistenceBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))
  [SigmaCompactSpace M] (scale : ℝ) (hscale : 0 < scale)
  (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ prescribed)

theorem first_viscous_solution_on_cut
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ function : IntrinsicH1 data domain hcompact,
      ∀ test : IntrinsicH1 data domain hcompact,
        profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
          viscosity * dirichletForm data hcompact function test +
          capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
            inner ℝ (profileSource data hcompact scale hscale prescribed hprescribed function)
              (valueMap data hcompact test) := by
  obtain ⟨sourceBound, hsourceNonnegative, hsourceBound⟩ :=
    exists_profileSource_bound data hcompact scale hscale prescribed hprescribed
  obtain ⟨function, hequation⟩ := exists_monotone_principal_with_compact_source
    (viscousProfilePrincipal data hcompact scale hscale prescribed hprescribed.continuous
      viscosity capillarity)
    (min viscosity capillarity)
    (Real.exp 1 + (|viscosity| + |capillarity - viscosity|))
    (lt_min hviscosity hcapillarity) (by positivity)
    (viscousProfilePrincipal_strongly_monotone data hcompact scale hscale prescribed
      hprescribed.continuous viscosity capillarity hviscosity hcapillarity)
    (viscousProfilePrincipal_lipschitz data hcompact scale hscale prescribed
      hprescribed.continuous viscosity capillarity)
    (valueMap data hcompact) (compact_cut_value_map data domain hcompact)
    (profileSource data hcompact scale hscale prescribed hprescribed)
    (profileSource_continuous data hcompact scale hscale prescribed hprescribed)
    sourceBound hsourceNonnegative hsourceBound
  refine ⟨function, fun test => ?_⟩
  simpa only [viscousProfilePrincipal_pairing] using hequation test

theorem first_bounded_viscous_solution_on_cut :
    ∃ bound ≥ (0 : ℝ),
      ∀ viscosity capillarity : ℝ, 0 < viscosity → 0 < capillarity →
        ∃ function : IntrinsicH1 data domain hcompact,
          (∀ test : IntrinsicH1 data domain hcompact,
            profileFluxFunctional data hcompact scale hscale prescribed hprescribed.continuous function test +
              viscosity * dirichletForm data hcompact function test +
              capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
                inner ℝ (profileSource data hcompact scale hscale prescribed hprescribed function)
                  (valueMap data hcompact test)) ∧
          ∀ᵐ point ∂data.volume,
            |valueMap data hcompact function point| ≤ bound / capillarity := by
  obtain ⟨bound, hnonnegative, hbound⟩ :=
    exists_profileSource_ae_bound data hcompact scale hscale prescribed hprescribed
  refine ⟨bound, hnonnegative, fun viscosity capillarity hviscosity hcapillarity => ?_⟩
  obtain ⟨function, hequation⟩ := first_viscous_solution_on_cut
    data hcompact scale hscale prescribed hprescribed viscosity capillarity
    hviscosity hcapillarity
  refine ⟨function, hequation, ?_⟩
  exact profile_weak_abs_value_le data hcompact scale hscale prescribed hprescribed.continuous
    viscosity capillarity bound hviscosity.le hcapillarity hnonnegative function
    (profileSource data hcompact scale hscale prescribed hprescribed function) (hbound function) hequation

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.first_viscous_solution_on_cut
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.first_bounded_viscous_solution_on_cut
