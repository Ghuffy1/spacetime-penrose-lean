module

public import JSPPenrose.IntrinsicViscousJangC1
public import JSPPenrose.ViscousJangBounds
public import JSPPenrose.ContinuousRepresentativeGluing

/-!
An actual positive-viscosity, positive-capillarity weak Jang solution
has one C1 representative on the entire manifold interior of its
domain. The uniform value bound passes to this representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousC1ExistenceMeasurableSpace : MeasurableSpace M := borel M
local instance viscousC1ExistenceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_viscous_jang_C1_solution
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (hopen : IsOpen domain) (hcompact : IsCompact (closure domain)) :
    ∃ bound ≥ (0 : ℝ), ∀ viscosity parameter : ℝ, 0 < viscosity → 0 < parameter →
      ∃ function : IntrinsicH1 data domain hcompact,
        (∀ test : IntrinsicH1 data domain hcompact,
          jangFluxFunctional data hcompact function test +
            viscosity * dirichletForm data hcompact function test +
            parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
              -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test)) ∧
        (∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ bound / parameter) ∧
        ∃ representative : M → ℝ,
          ContinuousOn representative (domain ∩ (𝓡∂ 3).interior M) ∧
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative (domain ∩ (𝓡∂ 3).interior M) ∧
          representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function ∧
          ∀ point ∈ domain ∩ (𝓡∂ 3).interior M,
            |representative point| ≤ bound / parameter := by
  obtain ⟨bound, hbound, hsolutions⟩ :=
    exists_viscous_jang_weak_solution_uniform_value_bound data hcompact endChart
  refine ⟨bound, hbound, ?_⟩
  intro viscosity parameter hviscosity hparameter
  obtain ⟨function, hequation, hvalue⟩ := hsolutions viscosity parameter hviscosity hparameter
  let interiorDomain := domain ∩ (𝓡∂ 3).interior M
  have hinteriorOpen : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hdomainOpen : IsOpen interiorDomain := hopen.inter hinteriorOpen
  have hlocal : ∀ point ∈ interiorDomain, ∃ neighborhood : Set M, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ interiorDomain ∧
      ∃ representative : M → ℝ, ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] valueMap data hcompact function ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative point := by
    intro point hpoint
    obtain ⟨neighborhood, hneighborhood, hmember, hsubset, representative,
        hC1, hcontinuous, hequal⟩ :=
      exists_interior_viscous_jang_C1_representative data hopen hcompact point hpoint.1 hpoint.2
        viscosity parameter hviscosity function (bound / parameter)
        (div_nonneg hbound hparameter.le) hvalue hequation
    refine ⟨neighborhood ∩ (𝓡∂ 3).interior M, hneighborhood.inter hinteriorOpen,
      ⟨hmember, hpoint.2⟩, (fun other hother => ⟨hsubset hother.1, hother.2⟩), representative,
      hcontinuous.mono inter_subset_left,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hequal, ?_⟩
    exact (hC1 point hmember).contMDiffAt (hneighborhood.mem_nhds hmember)
  obtain ⟨representative, hcontinuous, hequal, hC1⟩ :=
    ManifoldMixedGraph.exists_intrinsic_representative_of_local_representatives data endChart
      interiorDomain (valueMap data hcompact function) 1 hlocal
  have hmeasure : data.volume.restrict interiorDomain = data.volume.restrict domain := by
    dsimp only [interiorDomain]
    rw [← Measure.restrict_restrict hopen.measurableSet, data.volume_restrict_interior endChart]
  have hfullEqual : representative =ᵐ[data.volume.restrict domain] valueMap data hcompact function :=
    hmeasure ▸ hequal
  have hrepresentativeBound : ∀ point ∈ interiorDomain, |representative point| ≤ bound / parameter := by
    letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
    have hmaxAE : (fun point => max |representative point| (bound / parameter))
        =ᵐ[data.volume.restrict interiorDomain] (fun _ => bound / parameter) := by
      filter_upwards [hequal, ae_restrict_of_ae hvalue] with point hequal hvalue
      rw [hequal, max_eq_right hvalue]
    have hmax := Measure.eqOn_open_of_ae_eq hmaxAE hdomainOpen
      (hcontinuous.abs.sup continuousOn_const) continuousOn_const
    intro point hpoint
    exact max_eq_right_iff.mp (hmax hpoint)
  exact ⟨function, hequation, hvalue, representative, hcontinuous,
    (fun point hpoint => (hC1 point hpoint).contMDiffWithinAt), hfullEqual, hrepresentativeBound⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
