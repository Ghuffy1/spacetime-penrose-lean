module

public import JSPPenrose.IntrinsicHomogeneousUniqueness
public import JSPPenrose.IntrinsicTruncationResolvent
public import JSPPenrose.IntrinsicSourceNormalization
public import JSPPenrose.CompactResolventHomotopyBound
public import JSPPenrose.HilbertSchaefer

/-!
Existence of an intrinsic variational solution on each actual compact
truncation. The compact resolvent, the asymptotically homogeneous source
estimate, and the proved homogeneous uniqueness give the a priori bound
required by Schaefer's theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance nonlinearExistenceMeasurableSpace : MeasurableSpace M := borel M
local instance nonlinearExistenceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_regularized_variational_solution_on_actual_truncation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift) :
    ∃ hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)),
      ∃ function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        ∀ test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
          dirichletForm data hcompact function test =
            inner ℝ (regularizedSource data hcompact drift regularizer forcing lift
              hdrift hregularizer hforcing hlift function) (valueMap data hcompact test) := by
  obtain ⟨hcompact, _poincare, _hpoincare, resolvent, hcompactResolvent,
    hresolvent, _huniqueResolvent, _hresolventNorm⟩ :=
      exists_actual_truncation_resolvent data endChart hdecay hcore radius hradius
  let source := regularizedSource data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift
  let homogeneous := homogeneousSource data hcompact drift hdrift
  let error := ‖sourceErrorLp data hcompact drift regularizer forcing lift
    hdrift hregularizer hforcing hlift‖
  obtain ⟨lipschitz, hhomogeneous⟩ := homogeneousSource_lipschitzWith data hcompact drift hdrift
  have hhomogeneousZero : homogeneous 0 = 0 := homogeneousSource_zero data hcompact drift hdrift
  have hhomogeneousScaling : ∀ scalar : ℝ, 0 ≤ scalar →
      ∀ function, homogeneous (scalar • function) = scalar • homogeneous function :=
    fun scalar hscalar function => homogeneousSource_nonnegative_smul data hcompact
      drift hdrift scalar hscalar function
  have hsourceError : ∀ function, ‖source function - homogeneous function‖ ≤ error :=
    regularizedSource_norm_homogeneous_error data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift
  have hhomogeneousUnique : ∀ function, ∀ scale ∈ Icc (0 : ℝ) 1,
      function = scale • resolvent (homogeneous function) → function = 0 := by
    intro function scale hscale hfixed
    exact homogeneous_resolvent_homotopy_zero data endChart hdecay hcore radius hradius
      hcompact drift hdrift resolvent hresolvent function scale hscale.1 hfixed
  obtain ⟨bound, _hbound, hapriori⟩ := exists_homotopy_bound_of_compact_resolvent
    resolvent hcompactResolvent source homogeneous hhomogeneous hhomogeneousZero
    hhomogeneousScaling error (norm_nonneg _) hsourceError hhomogeneousUnique
  let fixedPointMap := fun function => resolvent (source function)
  have hcontinuous : Continuous fixedPointMap := resolvent.continuous.comp
    (regularizedSource_continuous data hcompact drift regularizer forcing lift
      hdrift hregularizer hforcing hlift)
  have hcompactMap : ∀ bounded : Set (IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact),
      Bornology.IsBounded bounded → IsCompact (closure (fixedPointMap '' bounded)) := by
    intro bounded hbounded
    obtain ⟨growth, hgrowth⟩ := exists_regularizedSource_linear_growth data hcompact
      drift regularizer forcing lift hdrift hregularizer hforcing hlift
    obtain ⟨inputBound, hinputBound⟩ := hbounded.exists_norm_le
    have hsourceBounded : Bornology.IsBounded (source '' bounded) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨(growth : ℝ) * inputBound + error, ?_⟩
      rintro _ ⟨function, hfunction, rfl⟩
      exact (hgrowth function).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hinputBound function hfunction) growth.property) le_rfl)
    have hcompactImage : IsCompact (closure
        ((resolvent : Lp ℝ 2 data.volume →
          IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact) '' (source '' bounded))) :=
      hcompactResolvent.isCompact_closure_image_of_bounded hsourceBounded
    have hcomposition : fixedPointMap =
        (resolvent : Lp ℝ 2 data.volume →
          IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact) ∘ source := by
      funext function
      rfl
    rw [hcomposition, image_comp]
    exact hcompactImage
  obtain ⟨function, hfixed⟩ := HilbertFixedPoint.schaefer fixedPointMap hcontinuous hcompactMap bound hapriori
  refine ⟨hcompact, function, ?_⟩
  intro test
  calc
    dirichletForm data hcompact function test =
        dirichletForm data hcompact (resolvent (source function)) test := by
          exact congrArg (fun value => dirichletForm data hcompact value test) hfixed.symm
    _ = inner ℝ (source function) (valueMap data hcompact test) := hresolvent _ _

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
