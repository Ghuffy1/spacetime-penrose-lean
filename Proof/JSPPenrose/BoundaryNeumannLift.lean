module

public import JSPPenrose.BoundaryDefiningFunction

/-!
Normalization of the compactly supported boundary defining function.
Its inward derivative is exactly one, and its negative gives a smooth
compactly supported lift of the prescribed Neumann datum minus one.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

namespace AsymptoticEnd

theorem exists_positive_smooth_agree_near_compact (endChart : AsymptoticEnd M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (compact : Set M) (hcompact : IsCompact compact)
    (hpositive : ∀ point ∈ compact, 0 < function point) :
    ∃ extension : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ extension ∧
      (∀ point, 0 < extension point) ∧
      ∀ᶠ point in 𝓝ˢ compact, extension point = function point := by
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, hsubset⟩ := exists_compact_between hcompact
    (isOpen_lt continuous_const hsmooth.continuous) hpositive
  obtain ⟨cutoff, hone, hzero, hcutoff⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hcompact.isClosed hinside (n := (⊤ : ℕ∞))
  let extension : M → ℝ := fun point => cutoff point * function point + (1 - cutoff point)
  refine ⟨extension, (cutoff.contMDiff.mul hsmooth).add (contMDiff_const.sub cutoff.contMDiff), ?_, ?_⟩
  · intro point
    by_cases hcutoffZero : cutoff point = 0
    · simp only [extension, hcutoffZero, zero_mul, sub_zero, zero_add, zero_lt_one]
    · have hpoint : point ∈ container := by
        by_contra hout
        exact hcutoffZero (hzero point hout)
      have hcutoffPositive : 0 < cutoff point :=
        lt_of_le_of_ne (hcutoff point).1 (Ne.symm hcutoffZero)
      exact add_pos_of_pos_of_nonneg (mul_pos hcutoffPositive (hsubset hpoint))
        (sub_nonneg.mpr (hcutoff point).2)
  · filter_upwards [hone] with point hpoint
    simp only [extension, hpoint, one_mul, sub_self, add_zero]

theorem compactSupport_derivativeDecay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (function : M → ℝ) (hcompact : HasCompactSupport function) (order : ℕ) (rate : ℝ) :
    DerivativeDecay order rate (function ∘ endChart.chart.symm) := by
  obtain ⟨radius, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcompact
  apply (derivativeDecay_zero order rate).congr_tail radius
  intro point hpoint
  have hzero : function (endChart.chart.symm point) = 0 := by
    by_contra hnonzero
    exact havoids point hpoint (subset_closure hnonzero)
  exact hzero.symm

theorem derivativeDecay_sub_compact_iff (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (function lift : M → ℝ) (hcompact : HasCompactSupport lift) (order : ℕ) (rate : ℝ) :
    DerivativeDecay order rate ((fun point => function point - lift point) ∘ endChart.chart.symm) ↔
      DerivativeDecay order rate (function ∘ endChart.chart.symm) := by
  obtain ⟨radius, _, havoids⟩ := endChart.exists_radius_avoiding_compact data hdecay hcompact
  have hequal (point : SpatialPoint) (hpoint : radius < ‖point‖) :
      ((fun x => function x - lift x) ∘ endChart.chart.symm) point =
        (function ∘ endChart.chart.symm) point := by
    have hzero : lift (endChart.chart.symm point) = 0 := by
      by_contra hnonzero
      exact havoids point hpoint (subset_closure hnonzero)
    simp only [Function.comp_def, hzero, sub_zero]
  exact ⟨fun h => h.congr_tail radius hequal,
    fun h => h.congr_tail radius (fun point hpoint => (hequal point hpoint).symm)⟩

end AsymptoticEnd

namespace SmoothInitialData

theorem exists_compact_normalized_boundary_function (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      HasCompactSupport function ∧ (∀ point, 0 ≤ function point) ∧
      (∀ point : BoundaryPoint M, function point.val = 0) ∧
      ∀ point : BoundaryPoint M, mvfderiv (I := 𝓡∂ 3) function point.val
        (data.boundaryUnitNormal.value point) = 1 := by
  obtain ⟨height, hheightSmooth, hheightCompact, hheightNonnegative, hheightBoundary, hheightDerivative⟩ :=
    data.exists_compact_boundary_defining_function
  obtain ⟨normal, hnormalSmooth, hnormalBoundary⟩ := data.exists_global_boundaryNormal_extension endChart
  let derivative : M → ℝ := fun point => mvfderiv (I := 𝓡∂ 3) height point (normal point)
  have hderivativeSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ derivative :=
    hheightSmooth.mvfderiv hnormalSmooth (by simp)
  have hderivativePositive (point : BoundaryPoint M) : 0 < derivative point.val := by
    dsimp only [derivative]
    rw [hnormalBoundary point]
    exact hheightDerivative point
  obtain ⟨positive, hpositiveSmooth, hpositive, hagree⟩ :=
    endChart.exists_positive_smooth_agree_near_compact derivative hderivativeSmooth
      ((𝓡∂ 3).boundary M) data.compact_boundary (fun point hpoint => hderivativePositive ⟨point, hpoint⟩)
  let function : M → ℝ := fun point => height point * (positive point)⁻¹
  have hinverseSmooth := hpositiveSmooth.inv₀ (fun point => (hpositive point).ne')
  have hfunctionSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function := hheightSmooth.mul hinverseSmooth
  refine ⟨function, hfunctionSmooth, ?_, ?_, ?_, ?_⟩
  · have hcompact := hheightCompact.mul_right (f' := fun point => (positive point)⁻¹)
    exact hcompact
  · intro point
    exact mul_nonneg (hheightNonnegative point) (inv_nonneg.mpr (hpositive point).le)
  · intro point
    simp only [function, hheightBoundary point, zero_mul]
  · intro point
    change mvfderiv (I := 𝓡∂ 3) (fun x => height x * (positive x)⁻¹) point.val
      (data.boundaryUnitNormal.value point) = 1
    rw [mvfderiv_fun_mul (hheightSmooth.mdifferentiableAt (by simp))
      (hinverseSmooth.mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, smul_eq_mul, hheightBoundary point, zero_mul, zero_add]
    have hagreePoint := hagree.self_of_nhdsSet point.val point.property
    rw [hagreePoint]
    have hderivativeValue : derivative point.val =
        mvfderiv (I := 𝓡∂ 3) height point.val (data.boundaryUnitNormal.value point) := by
      dsimp only [derivative]
      rw [hnormalBoundary point]
    rw [← hderivativeValue]
    exact inv_mul_cancel₀ (hderivativePositive point).ne'

theorem exists_compact_neumann_lift (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧
      HasCompactSupport function ∧ (∀ point, function point ≤ 0) ∧
      (∀ point : BoundaryPoint M, function point.val = 0) ∧
      ∀ point : BoundaryPoint M, mvfderiv (I := 𝓡∂ 3) function point.val
        (data.boundaryUnitNormal.value point) = -1 := by
  obtain ⟨height, hsmooth, hcompact, hnonnegative, hboundary, hderivative⟩ :=
    data.exists_compact_normalized_boundary_function endChart
  refine ⟨fun point => -height point, hsmooth.neg, hcompact.neg, ?_, ?_, ?_⟩
  · intro point
    exact neg_nonpos.mpr (hnonnegative point)
  · intro point
    simp only [hboundary point, neg_zero]
  · intro point
    have h := congrArg
      (fun differential : SpatialTangent point.val →L[ℝ] ℝ => differential (data.boundaryUnitNormal.value point))
      (affine_mvfderiv (hsmooth.mdifferentiableAt (by simp)) 0 (-1))
    simpa only [zero_add, neg_one_mul, smul_apply, smul_eq_mul, hderivative point] using h

omit [T2Space M] in
theorem homogeneousNeumann_iff_subtract_lift (data : SmoothInitialData M)
    (function lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hboundary : ∀ point : BoundaryPoint M, mvfderiv (I := 𝓡∂ 3) lift point.val
      (data.boundaryUnitNormal.value point) = -1) :
    (∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) (fun x => function x - lift x) point.val
        (data.boundaryUnitNormal.value point) = 0) ↔
      ∀ point : BoundaryPoint M, mvfderiv (I := 𝓡∂ 3) function point.val
        (data.boundaryUnitNormal.value point) = -1 := by
  have hderivative (point : BoundaryPoint M) :
      mvfderiv (I := 𝓡∂ 3) (fun x => function x - lift x) point.val
          (data.boundaryUnitNormal.value point) =
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) + 1 := by
    rw [mvfderiv_fun_sub (hfunction.mdifferentiableAt (by simp)) (hlift.mdifferentiableAt (by simp))]
    simp only [sub_apply, hboundary point, sub_neg_eq_add]
  constructor
  · intro h point
    have hzero := h point
    rw [hderivative point] at hzero
    linarith
  · intro h point
    rw [hderivative point, h point]
    norm_num

end SmoothInitialData

end

end JSPPenrose
