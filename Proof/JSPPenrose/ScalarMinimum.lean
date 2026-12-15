module

public import JSPPenrose.RegularizedNormDifference
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.Compact

/-!
Minimum-attainment and first-order conditions for the scalar elliptic
argument. Negative values of a function tending to zero force a global
minimum, and a negative inward boundary derivative excludes its boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem exists_negative_global_minimum {X : Type*} [TopologicalSpace X]
    (function : X → ℝ) (hcontinuous : Continuous function)
    (hlimit : Tendsto function (cocompact X) (𝓝 0))
    (point : X) (hnegative : function point < 0) :
    ∃ minimum : X, IsMinOn function univ minimum ∧ function minimum < 0 := by
  have htail : ∀ᶠ other in cocompact X, function point / 2 < function other :=
    hlimit.eventually (Ioi_mem_nhds (show function point / 2 < 0 by linarith))
  obtain ⟨compact, hcompact, houtside⟩ := mem_cocompact.mp htail
  have hpoint : point ∈ compact := by
    by_contra hnot
    have h := houtside hnot
    change function point / 2 < function point at h
    linarith
  obtain ⟨minimum, hminimum, hminimal⟩ := hcompact.exists_isMinOn ⟨point, hpoint⟩ hcontinuous.continuousOn
  have hvalue : function minimum ≤ function point := hminimal hpoint
  refine ⟨minimum, ?_, hvalue.trans_lt hnegative⟩
  intro other _
  change function minimum ≤ function other
  by_cases hother : other ∈ compact
  · exact hminimal hother
  · have h := houtside hother
    change function point / 2 < function other at h
    linarith

theorem deriv_deriv_nonneg_of_local_minimum {function : ℝ → ℝ} {point : ℝ}
    (hminimum : IsLocalMin function point) (hcontinuous : ContinuousAt function point) :
    0 ≤ deriv (deriv function) point := by
  by_contra hnonnegative
  have hnegative : deriv (deriv function) point < 0 := lt_of_not_ge hnonnegative
  have hmaximum := isLocalMax_of_deriv_deriv_neg hnegative hminimum.deriv_eq_zero hcontinuous
  have hconstant : function =ᶠ[𝓝 point] fun _ => function point := by
    filter_upwards [hminimum, hmaximum] with other hmin hmax
    exact le_antisymm hmax hmin
  have hsecond := hconstant.deriv.deriv_eq
  have hzero : deriv (deriv function) point = 0 := by simpa only [deriv_const', deriv_const] using hsecond
  linarith

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem mvfderiv_eq_zero_at_interior_minimum (function : M → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hminimum : IsLocalMin function point) :
    mvfderiv (I := 𝓡∂ 3) function point = 0 := by
  ext vector
  have hminimum' : IsLocalMin function (chartRay point vector 0) := by
    simpa only [chartRay_zero] using hminimum
  have hline := hminimum'.comp_continuous (chartRay_continuousAt_zero point vector hinterior)
  exact hline.hasDerivAt_eq_zero (chartRay_comp_hasDerivAt point vector hinterior hfunction)

theorem gradient_eq_zero_at_interior_minimum (data : SmoothInitialData M)
    (function : M → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hminimum : IsLocalMin function point) :
    data.gradient function point = 0 :=
  (data.gradient_eq_zero_iff function point).mpr
    (mvfderiv_eq_zero_at_interior_minimum function hfunction hinterior hminimum)

theorem inwardDerivative_nonneg_at_global_minimum (data : SmoothInitialData M)
    (function : M → ℝ) (point : BoundaryPoint M)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hminimum : IsMinOn function univ point.val) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  let ray := chartRay point.val (data.boundaryUnitNormal.value point)
  have hline : IsLocalMinOn (function ∘ ray) (Ici (0 : ℝ)) 0 := by
    apply Eventually.of_forall
    intro parameter
    have hvalue := hminimum (mem_univ (ray parameter))
    change function point.val ≤ function (ray parameter) at hvalue
    simpa only [Function.comp_def, ray, chartRay_zero] using hvalue
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply one_mem_posTangentConeAt_iff_frequently.mpr
    have hpositive : ∀ᶠ parameter : ℝ in 𝓝[>] 0, 0 < parameter := self_mem_nhdsWithin
    exact (hpositive.mono (fun _ hparameter => hparameter.le)).frequently
  have hderivative := data.boundaryUnitNormal_ray_derivative point hfunction
  simpa using hline.hasFDerivWithinAt_nonneg hderivative.hasFDerivWithinAt hcone

theorem global_minimum_isInterior_of_inwardDerivative_neg (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hboundary : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0)
    {point : M} (hminimum : IsMinOn function univ point) : (𝓡∂ 3).IsInteriorPoint point := by
  by_contra hinterior
  have hboundaryPoint : (𝓡∂ 3).IsBoundaryPoint point := by
    simpa only [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint, not_not] using hinterior
  let boundaryPoint : BoundaryPoint M := ⟨point, hboundaryPoint⟩
  have hnonnegative := data.inwardDerivative_nonneg_at_global_minimum function boundaryPoint
    (hfunction.mdifferentiableAt (by simp)) hminimum
  exact (not_lt_of_ge hnonnegative) (hboundary boundaryPoint)

end SmoothInitialData

end

end JSPPenrose
