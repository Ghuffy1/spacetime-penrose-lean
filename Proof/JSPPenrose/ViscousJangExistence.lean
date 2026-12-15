module

public import JSPPenrose.ViscousJangPrincipal
public import JSPPenrose.ViscousJangSource
public import JSPPenrose.IntrinsicH1Compactness
public import JSPPenrose.CompactVariationalResolvent
public import JSPPenrose.HilbertSchaefer

/-!
A genuine nonlinear weak solution of the positive-viscosity,
positive-capillarity Jang equation on the existing intrinsic completion.
Compactness comes from the actual value adjoint following the bounded
tensor source. The nonlinear flux is kept in the principal inverse.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousExistenceMeasurableSpace : MeasurableSpace M := borel M
local instance viscousExistenceBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_viscous_jang_weak_solution (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain)) (endChart : AsymptoticEnd M)
    (viscosity parameter : ℝ) (hviscosity : 0 < viscosity) (hparameter : 0 < parameter) :
    ∃ function : IntrinsicH1 data domain hcompact,
      ∀ test : IntrinsicH1 data domain hcompact,
        jangFluxFunctional data hcompact function test +
          viscosity * dirichletForm data hcompact function test +
          parameter * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) =
            -inner ℝ (jangTensorSource data hcompact function) (valueMap data hcompact test) := by
  obtain ⟨inverse, hinverseRight, hinverseLeft, hinverseLipschitz⟩ :=
    exists_viscousJangPrincipal_inverse data hcompact viscosity parameter hviscosity hparameter
  have hinverseZero : inverse 0 = 0 := by
    have h := hinverseLeft 0
    rw [viscousJangPrincipal_zero] at h
    exact h
  obtain ⟨sourceBound, hsourceBoundNonnegative, hsourceBound⟩ := exists_jangTensorSource_bound data hcompact
  let forcing : IntrinsicH1 data domain hcompact → IntrinsicH1 data domain hcompact :=
    fun function => -(valueMap data hcompact).adjoint (jangTensorSource data hcompact function)
  let fixedPointMap : IntrinsicH1 data domain hcompact → IntrinsicH1 data domain hcompact :=
    inverse ∘ forcing
  have hforcingContinuous : Continuous forcing :=
    ((valueMap data hcompact).adjoint.continuous.comp (jangTensorSource_continuous data hcompact)).neg
  have hforcingBound (function : IntrinsicH1 data domain hcompact) :
      ‖forcing function‖ ≤ ‖(valueMap data hcompact).adjoint‖ * sourceBound := by
    change ‖-(valueMap data hcompact).adjoint (jangTensorSource data hcompact function)‖ ≤ _
    rw [norm_neg]
    exact ((valueMap data hcompact).adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hsourceBound function) (norm_nonneg _))
  have hinverseBound (function : IntrinsicH1 data domain hcompact) :
      ‖fixedPointMap function‖ ≤
        (min viscosity parameter)⁻¹ * (‖(valueMap data hcompact).adjoint‖ * sourceBound) := by
    have h := hinverseLipschitz.norm_sub_le (forcing function) 0
    rw [hinverseZero, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hforcingBound function)
      (inv_pos.mpr (lt_min hviscosity hparameter)).le)
  have hcompactMap : ∀ bounded : Set (IntrinsicH1 data domain hcompact), Bornology.IsBounded bounded →
      IsCompact (closure (fixedPointMap '' bounded)) := by
    intro bounded _hbounded
    have hsourceBounded : Bornology.IsBounded (jangTensorSource data hcompact '' bounded) := by
      apply isBounded_iff_forall_norm_le.mpr
      exact ⟨sourceBound, fun _ ⟨function, _, hfunction⟩ => hfunction ▸ hsourceBound function⟩
    have hadjoint := ClosedGraphVariational.compact_adjoint_of_compact (valueMap data hcompact)
      (isCompactOperator_valueMap endChart data hcompact)
    have hcompactForcing : IsCompact (closure (forcing '' bounded)) := by
      have ha : IsCompactOperator ⇑(-(valueMap data hcompact).adjoint) := hadjoint.neg
      have h := ha.isCompact_closure_image_of_bounded hsourceBounded
      have hequal : ⇑(-(valueMap data hcompact).adjoint) ''
          (jangTensorSource data hcompact '' bounded) = forcing '' bounded := by
        rw [image_image]
        rfl
      rw [← hequal]
      exact h
    apply (hcompactForcing.image hinverseLipschitz.continuous).closure_of_subset
    rintro _ ⟨function, hfunction, rfl⟩
    exact ⟨forcing function, subset_closure ⟨function, hfunction, rfl⟩, rfl⟩
  obtain ⟨function, hfixed⟩ := HilbertFixedPoint.schaefer fixedPointMap
    (hinverseLipschitz.continuous.comp hforcingContinuous) hcompactMap
    ((min viscosity parameter)⁻¹ * (‖(valueMap data hcompact).adjoint‖ * sourceBound)) (by
      intro function scale hscale hscaled
      rw [hscaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale.1]
      exact (mul_le_mul_of_nonneg_left (hinverseBound function) hscale.1).trans
        (mul_le_of_le_one_left (by positivity) hscale.2))
  refine ⟨function, ?_⟩
  have hprincipal := hinverseRight (forcing function)
  change viscousJangPrincipal data hcompact viscosity parameter (fixedPointMap function) = forcing function at hprincipal
  rw [hfixed] at hprincipal
  intro test
  have h := congrArg (fun value : IntrinsicH1 data domain hcompact => inner ℝ value test) hprincipal
  rw [viscousJangPrincipal_pairing] at h
  change _ = inner ℝ (-(valueMap data hcompact).adjoint (jangTensorSource data hcompact function)) test at h
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left] at h
  exact h

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
