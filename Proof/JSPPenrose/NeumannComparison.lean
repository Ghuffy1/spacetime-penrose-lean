module

public import JSPPenrose.BoundaryQuadraticBarrier

/-!
One-sided boundary minimum conditions and comparison on compact regions
with a strict Neumann inequality on the original boundary and ordered
values on the remaining boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem boundary_chartRay_tendsto (point : BoundaryPoint M) (vector : SpatialTangent point.val)
    (hinward : 0 ≤ mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height point) point.val vector) :
    Tendsto (chartRay point.val vector) (𝓝[Ici (0 : ℝ)] 0) (𝓝 point.val) := by
  let chart := extChartAt (𝓡∂ 3) point.val
  let coordinate := chart point.val
  let direction := mvfderiv (I := 𝓡∂ 3) chart point.val vector
  let line := fun parameter : ℝ => coordinate + parameter • direction
  have hline : Tendsto line (𝓝[Ici (0 : ℝ)] 0) (𝓝 coordinate) := by
    have hcontinuous : ContinuousAt line 0 := by fun_prop
    simpa only [line, zero_smul, add_zero] using hcontinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hwithin : Tendsto line (𝓝[Ici (0 : ℝ)] 0) (𝓝[range (𝓡∂ 3)] coordinate) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hline, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with parameter hparameter
    exact boundary_chart_line_mem_range point vector hinward hparameter
  have hinverse := (contMDiffWithinAt_extChartAt_symm_range_self
    (I := 𝓡∂ 3) (n := ∞) point.val).continuousWithinAt
  have h := hinverse.tendsto.comp hwithin
  have hinversePoint : chart.symm coordinate = point.val :=
    chart.left_inv (mem_extChartAt_source point.val)
  have hequal : chart.symm ∘ line = chartRay point.val vector := rfl
  rw [hequal, hinversePoint] at h
  exact h

namespace SmoothInitialData

theorem inwardDerivative_nonneg_at_local_minimum (data : SmoothInitialData M)
    (function : M → ℝ) (point : BoundaryPoint M)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hminimum : IsLocalMin function point.val) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  have hlimit := boundary_chartRay_tendsto point (data.boundaryUnitNormal.value point)
    (data.boundaryUnitNormal_height_pos point point
      (mem_chart_source (EuclideanHalfSpace 3) point.val)).le
  have hline : IsLocalMinOn (function ∘ chartRay point.val (data.boundaryUnitNormal.value point))
      (Ici (0 : ℝ)) 0 := by
    change ∀ᶠ parameter in 𝓝[Ici (0 : ℝ)] 0,
      function (chartRay point.val (data.boundaryUnitNormal.value point) 0) ≤
        function (chartRay point.val (data.boundaryUnitNormal.value point) parameter)
    rw [chartRay_zero]
    exact hlimit.eventually hminimum
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply one_mem_posTangentConeAt_iff_frequently.mpr
    have hpositive : ∀ᶠ parameter : ℝ in 𝓝[>] 0, 0 < parameter := self_mem_nhdsWithin
    exact (hpositive.mono (fun _ hparameter => hparameter.le)).frequently
  simpa using hline.hasFDerivWithinAt_nonneg
    (data.boundaryUnitNormal_ray_derivative point hfunction).hasFDerivWithinAt hcone

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem comparison_on_compact_with_neumann (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (region : Set M) (hcompact : IsCompact region)
    (houter : ∀ point ∈ region, point ∉ interior region → subsolution point ≤ supersolution point)
    (hneumann : ∀ point : BoundaryPoint M, point.val ∈ interior region →
      mvfderiv (I := 𝓡∂ 3) supersolution point.val (data.boundaryUnitNormal.value point) <
        mvfderiv (I := 𝓡∂ 3) subsolution point.val (data.boundaryUnitNormal.value point))
    (hsuboperator : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point →
      0 ≤ data.laplacian subsolution point + data.regularizedLaplacianSource subsolution
        coefficients.drift coefficients.regularizer coefficients.forcing point)
    (hsuperoperator : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point →
      data.laplacian supersolution point + data.regularizedLaplacianSource supersolution
        coefficients.drift coefficients.regularizer coefficients.forcing point < 0) :
    ∀ point ∈ region, subsolution point ≤ supersolution point := by
  intro point hpoint
  by_contra horder
  have hnegative : supersolution point - subsolution point < 0 := by linarith
  obtain ⟨minimum, hminimumRegion, hminimum⟩ := hcompact.exists_isMinOn ⟨point, hpoint⟩
    (hsupersolution.continuous.sub hsubsolution.continuous).continuousOn
  have hvalue : supersolution minimum - subsolution minimum < 0 :=
    (hminimum hpoint).trans_lt hnegative
  have hminimumRegionInterior : minimum ∈ interior region := by
    by_contra hout
    have := houter minimum hminimumRegion hout
    linarith
  have hlocal := hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumRegionInterior)
  have hinterior : (𝓡∂ 3).IsInteriorPoint minimum := by
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint minimum).mpr
    intro hboundary
    let boundaryPoint : BoundaryPoint M := ⟨minimum, hboundary⟩
    have hnonnegative := data.inwardDerivative_nonneg_at_local_minimum
      (fun x => supersolution x - subsolution x) boundaryPoint
      ((hsupersolution.sub hsubsolution).mdifferentiableAt (by simp)) hlocal
    rw [mvfderiv_fun_sub (hsupersolution.mdifferentiableAt (by simp))
      (hsubsolution.mdifferentiableAt (by simp)), sub_apply] at hnonnegative
    have hstrict := hneumann boundaryPoint hminimumRegionInterior
    linarith
  have hcomparison := coefficients.operator_le_at_difference_minimum subsolution supersolution
    hsubsolution hsupersolution minimum hinterior hlocal
  have hsub := hsuboperator minimum hminimumRegionInterior hinterior
  have hsuper := hsuperoperator minimum hminimumRegionInterior hinterior
  linarith

theorem comparison_with_scaled_neumann_supersolution (coefficients : ScalarEquationCoefficients endChart data)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (region : Set M) (hcompact : IsCompact region) (scalar : ℝ) (hscalar : 1 < scalar)
    (houter : ∀ point ∈ region, point ∉ interior region → subsolution point ≤ scalar * supersolution point)
    (hsubNeumann : ∀ point : BoundaryPoint M, point.val ∈ interior region →
      mvfderiv (I := 𝓡∂ 3) subsolution point.val (data.boundaryUnitNormal.value point) = -1)
    (hsuperNeumann : ∀ point : BoundaryPoint M, point.val ∈ interior region →
      mvfderiv (I := 𝓡∂ 3) supersolution point.val (data.boundaryUnitNormal.value point) = -1)
    (hsuboperator : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point →
      0 ≤ data.laplacian subsolution point + data.regularizedLaplacianSource subsolution
        coefficients.drift coefficients.regularizer coefficients.forcing point)
    (hsuperoperator : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point →
      data.laplacian supersolution point + data.regularizedLaplacianSource supersolution
        coefficients.drift coefficients.regularizer coefficients.forcing point < 0) :
    ∀ point ∈ region, subsolution point ≤ scalar * supersolution point := by
  apply coefficients.comparison_on_compact_with_neumann subsolution (fun point => scalar * supersolution point)
    hsubsolution (contMDiff_const.mul hsupersolution) region hcompact houter
  · intro point hpoint
    have h := congrArg
      (fun derivative : SpatialTangent point.val →L[ℝ] ℝ => derivative (data.boundaryUnitNormal.value point))
      (affine_mvfderiv (hsupersolution.mdifferentiableAt (by simp)) 0 scalar)
    simp only [zero_add, smul_apply, smul_eq_mul, hsuperNeumann point hpoint] at h
    rw [h, hsubNeumann point hpoint]
    linarith
  · exact hsuboperator
  · intro point hpoint hinterior
    have hbound := coefficients.operator_affine_le supersolution hsupersolution 0 scalar hscalar.le point
    simp only [zero_add] at hbound
    exact hbound.trans_lt (mul_neg_of_pos_of_neg (zero_lt_one.trans hscalar)
      (hsuperoperator point hpoint hinterior))

end ScalarEquationCoefficients

end

end JSPPenrose
