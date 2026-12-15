module

public import JSPPenrose.IntrinsicH1Compactness
public import JSPPenrose.IntrinsicPoincare
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
Inclusion of generator domains gives an isometric inclusion of the
existing intrinsic completions. Values and gradient energies agree,
so compactness and Poincare bounds restrict to interior cut domains.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance domainInclusionMeasurableSpace : MeasurableSpace M := borel M
local instance domainInclusionBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

def domainInclusion (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) :
    EnergyGenerator data smaller hsmaller →ₗᵢ[ℝ] EnergyGenerator data larger hlarger where
  toFun function := ⟨toSmooth data hsmaller function,
    (toSmooth data hsmaller function).property.1,
    (toSmooth data hsmaller function).property.2.trans hsubset⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' function := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sq]
    rfl

theorem domainInclusion_toSmooth (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (function : EnergyGenerator data smaller hsmaller) :
    (toSmooth data hlarger (domainInclusion data hsmaller hlarger hsubset function) : M → ℝ) =
      toSmooth data hsmaller function := rfl

theorem valueLp_domainInclusion (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (function : EnergyGenerator data smaller hsmaller) :
    valueLp data hlarger (domainInclusion data hsmaller hlarger hsubset function) =
      valueLp data hsmaller function := by
  apply Lp.ext
  filter_upwards [valueLp_ae data hlarger (domainInclusion data hsmaller hlarger hsubset function),
    valueLp_ae data hsmaller function] with point hlarge hsmall
  exact hlarge.trans ((congrFun
    (domainInclusion_toSmooth data hsmaller hlarger hsubset function) point).trans hsmall.symm)

end EnergyGenerator

namespace IntrinsicH1

def domainInclusion (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) :
    IntrinsicH1 data smaller hsmaller →ₗᵢ[ℝ] IntrinsicH1 data larger hlarger :=
  (EnergyGenerator.domainInclusion data hsmaller hlarger hsubset).completion

theorem domainInclusion_coe (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (function : EnergyGenerator data smaller hsmaller) :
    domainInclusion data hsmaller hlarger hsubset function =
      (EnergyGenerator.domainInclusion data hsmaller hlarger hsubset function :
        IntrinsicH1 data larger hlarger) := by
  exact LinearIsometry.completion_apply_coe _ _

theorem valueMap_domainInclusion (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (function : IntrinsicH1 data smaller hsmaller) :
    valueMap data hlarger (domainInclusion data hsmaller hlarger hsubset function) =
      valueMap data hsmaller function := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [domainInclusion_coe, valueMap_coe, valueMap_coe,
      EnergyGenerator.valueLp_domainInclusion]

theorem dirichletForm_domainInclusion (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (function : IntrinsicH1 data smaller hsmaller) :
    dirichletForm data hlarger (domainInclusion data hsmaller hlarger hsubset function)
      (domainInclusion data hsmaller hlarger hsubset function) =
        dirichletForm data hsmaller function function := by
  rw [dirichletForm_self, dirichletForm_self, LinearIsometry.norm_map, valueMap_domainInclusion]

theorem poincare_on_subdomain (data : SmoothInitialData M) {smaller larger : Set M}
    (hsmaller : IsCompact (closure smaller)) (hlarger : IsCompact (closure larger))
    (hsubset : smaller ⊆ larger) (constant : ℝ)
    (hpoincare : ∀ function : IntrinsicH1 data larger hlarger,
      ‖valueMap data hlarger function‖ ^ 2 ≤ constant * dirichletForm data hlarger function function)
    (function : IntrinsicH1 data smaller hsmaller) :
    ‖valueMap data hsmaller function‖ ^ 2 ≤ constant * dirichletForm data hsmaller function function := by
  have h := hpoincare (domainInclusion data hsmaller hlarger hsubset function)
  simpa only [valueMap_domainInclusion, dirichletForm_domainInclusion] using h

theorem exists_poincare_on_subdomain_of_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hlarger : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (smaller : Set M) (hsmaller : IsCompact (closure smaller))
    (hsubset : smaller ⊆ interior (endChart.outerTail radius)ᶜ) :
    ∃ constant > (0 : ℝ), ∀ function : IntrinsicH1 data smaller hsmaller,
      ‖valueMap data hsmaller function‖ ^ 2 ≤ constant * dirichletForm data hsmaller function function := by
  obtain ⟨constant, hpositive, hpoincare⟩ := exists_poincare_of_compact_value_on_actual_truncation
    data endChart hdecay hcore radius hradius hlarger (isCompactOperator_valueMap endChart data hlarger)
  exact ⟨constant, hpositive, poincare_on_subdomain data hsmaller hlarger hsubset constant hpoincare⟩

theorem exists_poincare_on_compact_domain [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (domain : Set M) (hcompact : IsCompact (closure domain)) :
    ∃ constant > (0 : ℝ), ∀ function : IntrinsicH1 data domain hcompact,
      ‖valueMap data hcompact function‖ ^ 2 ≤ constant * dirichletForm data hcompact function function := by
  have hradius : Tendsto (fun index : ℕ => endChart.radius + index) atTop atTop :=
    tendsto_atTop_add_const_left _ endChart.radius tendsto_natCast_atTop_atTop
  obtain ⟨index, hindex⟩ := (endChart.eventually_compact_subset_interior_compl_outerTail
    data hdecay (fun index : ℕ => endChart.radius + index) hradius hcompact).exists
  let radius := endChart.radius + index
  have hlarge : endChart.radius ≤ radius := by
    dsimp only [radius]
    exact le_add_of_nonneg_right (Nat.cast_nonneg index)
  have houter := endChart.isCompact_compl_outerTail data hdecay hcore hlarge
  have hclosed : IsClosed (endChart.outerTail radius)ᶜ := (endChart.outerTail_isOpen hlarge).isClosed_compl
  have htruncation : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)) :=
    houter.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hclosed)
  apply exists_poincare_on_subdomain_of_actual_truncation data endChart hdecay hcore radius hlarge
    htruncation domain hcompact
  exact subset_closure.trans hindex

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
