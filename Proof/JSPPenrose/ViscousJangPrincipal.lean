module

public import JSPPenrose.IntrinsicNonlinearFlux
public import JSPPenrose.StronglyMonotoneInverse
public import JSPPenrose.CutViscousLinearForm

/-! Positive viscosity and capillarity give an inverse for the actual intrinsic Jang principal. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance viscousPrincipalMeasurableSpace : MeasurableSpace M := borel M
local instance viscousPrincipalBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

def viscousJangFunctional (viscosity capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact) : IntrinsicH1 data domain hcompact →L[ℝ] ℝ :=
  jangFluxFunctional data hcompact function +
    cutViscousLinearForm data hcompact viscosity capillarity function

def viscousJangPrincipal (viscosity capillarity : ℝ)
    (function : IntrinsicH1 data domain hcompact) : IntrinsicH1 data domain hcompact :=
  (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
    (viscousJangFunctional data hcompact viscosity capillarity function)

theorem viscousJangPrincipal_pairing (viscosity capillarity : ℝ)
    (function test : IntrinsicH1 data domain hcompact) :
    inner ℝ (viscousJangPrincipal data hcompact
      viscosity capillarity function) test =
      jangFluxFunctional data hcompact function test +
        viscosity * dirichletForm data hcompact function test +
        capillarity * inner ℝ (valueMap data hcompact function) (valueMap data hcompact test) := by
  unfold viscousJangPrincipal
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [viscousJangFunctional, cutViscousLinearForm, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul]
  ring

theorem viscousJangPrincipal_zero (viscosity capillarity : ℝ) :
    viscousJangPrincipal data hcompact viscosity capillarity 0 = 0 := by
  unfold viscousJangPrincipal viscousJangFunctional
  rw [jangFluxFunctional_zero, map_zero, add_zero, map_zero]

theorem viscousJangPrincipal_strongly_monotone
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity)
    (first second : IntrinsicH1 data domain hcompact) :
    min viscosity capillarity * ‖first - second‖ ^ 2 ≤
      inner ℝ (viscousJangPrincipal data hcompact
        viscosity capillarity first - viscousJangPrincipal data hcompact viscosity capillarity second) (first - second) := by
  have hflux := jangFluxFunctional_monotone data hcompact first second
  have hgradient := dirichletForm_nonneg data hcompact (first - second)
  have hvalue := sq_nonneg ‖valueMap data hcompact (first - second)‖
  have hgradientTerm := mul_le_mul_of_nonneg_right (min_le_left viscosity capillarity) hgradient
  have hvalueTerm := mul_le_mul_of_nonneg_right (min_le_right viscosity capillarity) hvalue
  have hlinear : cutViscousLinearForm data hcompact viscosity capillarity (first - second) (first - second) =
      viscosity * dirichletForm data hcompact (first - second) (first - second) +
        capillarity * ‖valueMap data hcompact (first - second)‖ ^ 2 := by
    simp only [cutViscousLinearForm, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq]
  unfold viscousJangPrincipal
  rw [inner_sub_left, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  simp only [viscousJangFunctional, _root_.add_apply]
  rw [_root_.sub_apply] at hflux
  rw [map_sub (cutViscousLinearForm data hcompact viscosity capillarity), sub_apply] at hlinear
  rw [dirichletForm_self] at hgradient hgradientTerm hlinear
  linarith

theorem viscousJangPrincipal_lipschitz (viscosity capillarity : ℝ)
    (first second : IntrinsicH1 data domain hcompact) :
    ‖viscousJangPrincipal data hcompact viscosity capillarity first -
      viscousJangPrincipal data hcompact viscosity capillarity second‖ ≤
      (2 + (|viscosity| + |capillarity - viscosity|)) * ‖first - second‖ := by
  have hflux := (jangFluxFunctional_lipschitz data hcompact).norm_sub_le
    first second
  have hlinear := cutViscousLinearForm_bound data hcompact viscosity capillarity (first - second)
  rw [map_sub] at hlinear
  change ‖(InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
      (viscousJangFunctional data hcompact viscosity capillarity first) -
    (InnerProductSpace.toDual ℝ (IntrinsicH1 data domain hcompact)).symm
      (viscousJangFunctional data hcompact viscosity capillarity second)‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hsplit : viscousJangFunctional data hcompact viscosity capillarity first -
      viscousJangFunctional data hcompact viscosity capillarity second =
      (jangFluxFunctional data hcompact first -
        jangFluxFunctional data hcompact second) +
          (cutViscousLinearForm data hcompact viscosity capillarity first -
            cutViscousLinearForm data hcompact viscosity capillarity second) := by
    unfold viscousJangFunctional
    abel
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [add_mul]
  exact add_le_add hflux hlinear

theorem exists_viscousJangPrincipal_inverse
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ inverse : IntrinsicH1 data domain hcompact → IntrinsicH1 data domain hcompact,
      (∀ source, viscousJangPrincipal data hcompact
        viscosity capillarity (inverse source) = source) ∧
      (∀ function, inverse (viscousJangPrincipal data hcompact
        viscosity capillarity function) = function) ∧
      LipschitzWith ⟨(min viscosity capillarity)⁻¹,
        (inv_pos.mpr (lt_min hviscosity hcapillarity)).le⟩ inverse := by
  exact exists_lipschitz_inverse_of_stronglyMonotone
    (viscousJangPrincipal data hcompact viscosity capillarity)
    (min viscosity capillarity)
    (2 + (|viscosity| + |capillarity - viscosity|))
    (lt_min hviscosity hcapillarity) (by positivity)
    (viscousJangPrincipal_strongly_monotone data hcompact
      viscosity capillarity hviscosity hcapillarity)
    (viscousJangPrincipal_lipschitz data hcompact viscosity capillarity)

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
