module

public import JSPPenrose.CompactSupportRellich
public import EllipticPdes.Sobolev.GraphEuclidean
public import EllipticPdes.Regularity.Interior.EnergyBound
public import EllipticPdes.Regularity.RestrictedDiffQuotient

/-!
The value embedding of the actual zero-boundary graph space is compact
on a bounded measurable Euclidean domain. Extension by zero has the
recorded weak gradient and fixed bounded support.
-/

@[expose] public section

namespace JSPPenrose.DirichletGraph

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {domain : Set (EuclideanSpace ℝ (Fin dimension))}

def coordinateValue : H01 domain →L[ℝ] L2D domain :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D domain) 0).comp
    (H01 domain).subtypeL

theorem coordinateValue_compact (hmeasurable : MeasurableSet domain)
    (hbounded : Bornology.IsBounded domain) : IsCompactOperator (coordinateValue (domain := domain)) := by
  let value := (extendL2 hmeasurable).toContinuousLinearMap.comp (coordinateValue (domain := domain))
  let derivative := fun index : Fin dimension =>
    (extendL2 hmeasurable).toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (dimension + 1) => L2D domain) index.succ).comp
        (H01 domain).subtypeL)
  obtain ⟨radius, hsupportDomain⟩ := hbounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin dimension))
  have hsupport (function : H01 domain) : ∀ᵐ point ∂volume,
      point ∉ closedBall (0 : EuclideanSpace ℝ (Fin dimension)) radius → value function point = 0 := by
    filter_upwards [extendL2_ae_eq_zero hmeasurable ((function : H1amb domain) 0)]
      with point hzero hpoint
    exact hzero (fun hdomain => hpoint (hsupportDomain hdomain))
  have hweak (function : H01 domain) :
      HasWeakGradOn univ (value function) (fun index => derivative index function) := by
    intro test hsmooth hcompact _ index
    simpa only [value, derivative, coordinateValue, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, PiLp.proj_apply, LinearIsometry.coe_toContinuousLinearMap, Measure.restrict_univ] using
      hasWeakDeriv_extendL2_of_mem_H01 hmeasurable index function.property test hsmooth hcompact
  have hcompact := CompactSupportRellich.isCompactOperator_of_fixed_support_weak_H1
    value derivative radius hsupport hweak
  have hequal : coordinateValue (domain := domain) = (restrictL2 (Ω := domain)).comp value := by
    apply ContinuousLinearMap.ext
    intro function
    exact (restrictL2_extendL2 hmeasurable ((function : H1amb domain) 0)).symm
  rw [hequal]
  exact hcompact.clm_comp (restrictL2 (Ω := domain))

theorem value_compact (hmeasurable : MeasurableSet domain)
    (hbounded : Bornology.IsBounded domain) :
    IsCompactOperator (EllipticPdes.H1Graph.embL2 volume domain) := by
  let equivalence := (EllipticPdes.H1Graph.h01Equiv domain).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcompact := (coordinateValue_compact hmeasurable hbounded).comp_clm equivalence
  have hequal : (coordinateValue (domain := domain)).comp equivalence =
      EllipticPdes.H1Graph.embL2 volume domain := by
    apply ContinuousLinearMap.ext
    intro function
    have h := EllipticPdes.H1Graph.fnL_h01Equiv domain
      ((EllipticPdes.H1Graph.h01Equiv domain).symm function)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm
  rw [← ContinuousLinearMap.coe_comp] at hcompact
  rwa [hequal] at hcompact

end

end JSPPenrose.DirichletGraph
