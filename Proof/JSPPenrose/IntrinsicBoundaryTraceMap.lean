module

public import JSPPenrose.IntrinsicBoundaryTrace

/-! The generator restriction extends to an L2 trace on the mixed H1 completion. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance traceMapMeasurableSpace : MeasurableSpace M := borel M
local instance traceMapBorelSpace : BorelSpace M := ⟨rfl⟩

namespace EnergyGenerator

variable (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
  {domain : Set M} (hcompact : IsCompact (closure domain))

include endChart in
theorem boundaryValue_memLp (function : EnergyGenerator data domain hcompact) :
    MemLp (EnergyGenerator.toSmooth data hcompact function : M → ℝ) 2
      (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) := by
  letI := surfaceAreaMeasure_boundary_finite data endChart
  have hcontinuous := (EnergyGenerator.toSmooth data hcompact function).property.1.continuous
  obtain ⟨bound, hbound⟩ := data.compact_boundary.exists_bound_of_continuousOn hcontinuous.continuousOn
  apply MemLp.of_bound hcontinuous.aestronglyMeasurable bound
  filter_upwards [ae_restrict_mem ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).measurableSet]
    with point hpoint
  exact hbound point hpoint

def boundaryValueLp (function : EnergyGenerator data domain hcompact) :
    Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) :=
  (boundaryValue_memLp data endChart hcompact function).toLp
    (EnergyGenerator.toSmooth data hcompact function)

theorem boundaryValueLp_ae (function : EnergyGenerator data domain hcompact) :
    (boundaryValueLp data endChart hcompact function : M → ℝ) =ᵐ[
      data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)]
        (EnergyGenerator.toSmooth data hcompact function : M → ℝ) :=
  (boundaryValue_memLp data endChart hcompact function).coeFn_toLp

theorem boundaryValueLp_norm_sq (function : EnergyGenerator data domain hcompact) :
    ‖boundaryValueLp data endChart hcompact function‖ ^ 2 =
      ∫ point in (𝓡∂ 3).boundary M,
        (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point ^ 2 ∂data.surfaceAreaMeasure :=
  lp_norm_sq_eq_integral_sq (boundaryValue_memLp data endChart hcompact function)

def boundaryRestrictionLinear : EnergyGenerator data domain hcompact →ₗ[ℝ]
    Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) where
  toFun := boundaryValueLp data endChart hcompact
  map_add' first second := by
    apply Lp.ext
    filter_upwards [boundaryValueLp_ae data endChart hcompact (first + second),
      boundaryValueLp_ae data endChart hcompact first,
      boundaryValueLp_ae data endChart hcompact second,
      Lp.coeFn_add (boundaryValueLp data endChart hcompact first)
        (boundaryValueLp data endChart hcompact second)] with point hsum hfirst hsecond hadd
    rw [hsum, hadd, Pi.add_apply, hfirst, hsecond]
    rfl
  map_smul' scalar function := by
    apply Lp.ext
    filter_upwards [boundaryValueLp_ae data endChart hcompact (scalar • function),
      boundaryValueLp_ae data endChart hcompact function,
      Lp.coeFn_smul scalar (boundaryValueLp data endChart hcompact function)] with point hscaled hvalue hsmul
    rw [RingHom.id_apply, hscaled, hsmul, Pi.smul_apply, hvalue]
    rfl

theorem exists_boundaryRestriction_bound :
    ∃ bound ≥ (0 : ℝ), ∀ function : EnergyGenerator data domain hcompact,
      ‖boundaryRestrictionLinear data endChart hcompact function‖ ≤ bound * ‖function‖ := by
  obtain ⟨constant, hconstant, hbound⟩ := exists_boundary_trace_square_bound data endChart hcompact
  refine ⟨Real.sqrt constant, Real.sqrt_nonneg _, fun function => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  change ‖boundaryValueLp data endChart hcompact function‖ ^ 2 ≤ _
  rw [boundaryValueLp_norm_sq, mul_pow, Real.sq_sqrt hconstant.le]
  exact hbound function

def boundaryRestriction : EnergyGenerator data domain hcompact →L[ℝ]
    Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) :=
  (boundaryRestrictionLinear data endChart hcompact).mkContinuousOfExistsBound
    ((exists_boundaryRestriction_bound data endChart hcompact).imp fun _ h => h.2)

end EnergyGenerator

namespace IntrinsicH1

variable (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
  {domain : Set M} (hcompact : IsCompact (closure domain))

def boundaryTrace : IntrinsicH1 data domain hcompact →L[ℝ]
    Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)) :=
  (EnergyGenerator.boundaryRestriction data endChart hcompact).fromCompletion

theorem boundaryTrace_coe (function : EnergyGenerator data domain hcompact) :
    boundaryTrace data endChart hcompact (function : IntrinsicH1 data domain hcompact) =
      EnergyGenerator.boundaryValueLp data endChart hcompact function := by
  rw [boundaryTrace, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl


def boundaryFunctional
    (source : Lp ℝ 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M))) :
    IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  (innerSL ℝ source).comp (boundaryTrace data endChart hcompact)

theorem boundaryFunctional_coe
    (source : M → ℝ)
    (hsource : MemLp source 2 (data.surfaceAreaMeasure.restrict ((𝓡∂ 3).boundary M)))
    (function : EnergyGenerator data domain hcompact) :
    boundaryFunctional data endChart hcompact (hsource.toLp source)
      (function : IntrinsicH1 data domain hcompact) =
      ∫ point in (𝓡∂ 3).boundary M,
        source point * (EnergyGenerator.toSmooth data hcompact function : M → ℝ) point ∂data.surfaceAreaMeasure := by
  change inner ℝ (hsource.toLp source) (boundaryTrace data endChart hcompact function) = _
  rw [boundaryTrace_coe]
  simpa only [EnergyGenerator.boundaryValueLp, Real.inner_apply] using
    EllipticPdes.H1Graph.inner_toLp_toLp hsource (EnergyGenerator.boundaryValue_memLp data endChart hcompact function)

end IntrinsicH1

end

end JSPPenrose.ManifoldMixedGraph
