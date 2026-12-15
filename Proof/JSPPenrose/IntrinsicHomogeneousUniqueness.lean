module

public import JSPPenrose.IntrinsicWeakMaximum

/-!
The intrinsic weak maximum principle gives uniqueness of the zero
solution for every source bounded by the gradient magnitude. The
homogeneous nonlinear source and its nonnegative homotopy scalings
satisfy that bound on each actual truncation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance homogeneousUniquenessMeasurableSpace : MeasurableSpace M := borel M
local instance homogeneousUniquenessBorelSpace : BorelSpace M := ⟨rfl⟩

theorem zero_of_source_bound_on_actual_truncation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact)
    (source : Lp ℝ 2 data.volume) (bound : ℝ) (hbound : 0 ≤ bound)
    (hsource : ∀ᵐ point ∂data.volume,
      |source point| ≤ bound * gradientMagnitude data hcompact function point)
    (hequation : ∀ test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
      dirichletForm data hcompact function test = inner ℝ source (valueMap data hcompact test)) :
    function = 0 := by
  have hupper := weak_maximum_on_actual_truncation data endChart hdecay hcore radius hradius
    hcompact function source bound hbound hsource (fun test _ => (hequation test).le)
  have hnegativeBound : ∀ᵐ point ∂data.volume,
      |(-source) point| ≤ bound * gradientMagnitude data hcompact (-function) point := by
    rw [gradientMagnitude_neg]
    filter_upwards [hsource, Lp.coeFn_neg source] with point hpoint hnegative
    rw [hnegative, Pi.neg_apply, abs_neg]
    exact hpoint
  have hnegativeEquation (test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact) :
      dirichletForm data hcompact (-function) test = inner ℝ (-source) (valueMap data hcompact test) := by
    rw [map_neg, neg_apply, inner_neg_left, hequation]
  have hlower := weak_maximum_on_actual_truncation data endChart hdecay hcore radius hradius
    hcompact (-function) (-source) bound hbound hnegativeBound
      (fun test _ => (hnegativeEquation test).le)
  have hvalueZero : valueMap data hcompact function = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hmapNegative := Lp.coeFn_neg (valueMap data hcompact function)
    rw [map_neg] at hlower
    filter_upwards [hupper, hlower, hmapNegative] with point hupperAt hlowerAt hnegative
    rw [hnegative, Pi.neg_apply] at hlowerAt
    change valueMap data hcompact function point = 0
    linarith
  have henergyZero : dirichletForm data hcompact function function = 0 := by
    rw [hequation function, hvalueZero, inner_zero_right]
  have hnormZero : ‖function‖ ^ 2 = 0 := by
    rw [dirichletForm_self, hvalueZero, norm_zero, zero_pow two_ne_zero, sub_zero] at henergyZero
    exact henergyZero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormZero)

theorem zero_of_homogeneous_scaled_equation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (drift : M → ℝ) (hdrift : Continuous drift)
    (scale : ℝ) (hscale : 0 ≤ scale)
    (function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact)
    (hequation : ∀ test : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
      dirichletForm data hcompact function test =
        inner ℝ (scale • homogeneousSource data hcompact drift hdrift function)
          (valueMap data hcompact test)) : function = 0 := by
  obtain ⟨bound, hbound, hgradientBound⟩ := exists_homogeneousSource_gradient_bound data hcompact drift hdrift
  apply zero_of_source_bound_on_actual_truncation data endChart hdecay hcore radius hradius
    hcompact function (scale • homogeneousSource data hcompact drift hdrift function)
    (scale * bound) (mul_nonneg hscale hbound) ?_ hequation
  filter_upwards [hgradientBound function,
    Lp.coeFn_smul scale (homogeneousSource data hcompact drift hdrift function)] with point hpoint hscaled
  rw [hscaled, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hscale]
  exact (mul_le_mul_of_nonneg_left hpoint hscale).trans_eq (mul_assoc _ _ _).symm

theorem homogeneous_resolvent_homotopy_zero
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (drift : M → ℝ) (hdrift : Continuous drift)
    (resolvent : Lp ℝ 2 data.volume →L[ℝ]
      IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact)
    (hresolvent : ∀ source test, dirichletForm data hcompact (resolvent source) test =
      inner ℝ source (valueMap data hcompact test))
    (function : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact)
    (scale : ℝ) (hscale : 0 ≤ scale)
    (hfixed : function = scale • resolvent (homogeneousSource data hcompact drift hdrift function)) :
    function = 0 := by
  apply zero_of_homogeneous_scaled_equation data endChart hdecay hcore radius hradius
    hcompact drift hdrift scale hscale function
  intro test
  nth_rw 1 [hfixed]
  rw [map_smul, smul_apply, smul_eq_mul, hresolvent, real_inner_smul_left]

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
