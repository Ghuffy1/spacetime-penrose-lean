/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The smooth-cutoff construction and constant-plus-compact-support derivative
argument adapt Analysis/SmoothCutoff.lean and Regularity/Localise/CutoffProduct.lean
from EllipticPDE commit c47acceaf985f59e1cf3257ffea077a73ea99dae.
The ellipticity proof and chart specialization use the JSP coefficient APIs.
-/

module

public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.LaplacianDivergence
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
The density-weighted inverse metric on a compact interior chart region extends
to a globally smooth uniformly elliptic coefficient. The extension equals the
identity off a compact set and has globally bounded derivatives of every order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace Elliptic

theorem exists_smooth_cutoff_one_on_compact
    {region domain : Set SpatialPoint} (hcompact : IsCompact region)
    (hopen : IsOpen domain) (hregion : region ⊆ domain) :
    ∃ cutoff : SpatialPoint → ℝ,
      ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff ∧ tsupport cutoff ⊆ domain ∧
      (∀ point ∈ region, cutoff point = 1) ∧
      ∀ point, cutoff point ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨larger, hlarger, hregionLarger, hlargerDomain⟩ :=
    exists_compact_between hcompact hopen hregion
  obtain ⟨cutoff, hsmooth, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := larger)) hcompact.isClosed hregionLarger
  have hsupportLarger : tsupport cutoff ⊆ larger := by
    rw [tsupport, hsupport]
    exact closure_minimal interior_subset hlarger.isClosed
  exact ⟨cutoff, hsmooth,
    hlarger.of_isClosed_subset (isClosed_tsupport cutoff) hsupportLarger,
    hsupportLarger.trans hlargerDomain, fun point hpoint => (hone point).1 hpoint,
    fun point => hrange ⟨point, rfl⟩⟩

/-- A smooth compactly supported perturbation of a constant has bounded
derivatives of every order, including a bound on its values. -/
theorem exists_all_order_bounds_const_add
    (constant : CovariantTensor) (perturbation : TensorField)
    (hsmooth : ContDiff ℝ ∞ perturbation) (hsupport : HasCompactSupport perturbation) :
    ∃ bound : ℕ → ℝ, (∀ order, 0 ≤ bound order) ∧
      ∀ order point,
        ‖iteratedFDeriv ℝ order (fun other => constant + perturbation other) point‖ ≤
          bound order := by
  have hbounds : ∀ order : ℕ, ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ point, ‖iteratedFDeriv ℝ order perturbation point‖ ≤ bound := by
    intro order
    obtain ⟨bound, hnonnegative, hbound⟩ :=
      hsupport.exists_bound_iteratedFDeriv hsmooth order
    exact ⟨bound, hnonnegative, fun point => hbound order le_rfl point⟩
  choose bound hnonnegative hbound using hbounds
  refine ⟨fun order => ‖constant‖ + bound order,
    fun order => add_nonneg (norm_nonneg constant) (hnonnegative order), ?_⟩
  intro order point
  by_cases hzero : order = 0
  · subst order
    simp only [norm_iteratedFDeriv_zero]
    have hboundZero : ‖perturbation point‖ ≤ bound 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 point
    exact (norm_add_le constant (perturbation point)).trans
      (add_le_add le_rfl hboundZero)
  · have hsmoothOrder : ContDiff ℝ (order : ℕ∞ω) perturbation :=
      hsmooth.of_le (by simp)
    have hadd :
        iteratedFDeriv ℝ order (fun other => constant + perturbation other) point =
          iteratedFDeriv ℝ order (fun _ : SpatialPoint => constant) point +
            iteratedFDeriv ℝ order perturbation point :=
      iteratedFDeriv_add_apply contDiffAt_const hsmoothOrder.contDiffAt
    rw [hadd, iteratedFDeriv_const_of_ne hzero, Pi.zero_apply, zero_add]
    exact (hbound order point).trans (le_add_of_nonneg_left (norm_nonneg constant))

def matrixBlend (coefficient : TensorField) (cutoff : SpatialPoint → ℝ) : TensorField :=
  fun point => (1 : CovariantTensor) + cutoff point • (coefficient point - 1)

theorem matrixCLM_matrixBlend (coefficient : TensorField) (cutoff : SpatialPoint → ℝ)
    (point : SpatialPoint) :
    matrixCLM (matrixBlend coefficient cutoff point) =
      1 + cutoff point • (matrixCLM (coefficient point) - 1) := by
  simp only [matrixBlend, matrixCLM, map_add, map_smul, map_sub, map_one]

theorem matrixBlend_uniformlyElliptic
    (coefficient : TensorField) (cutoff : SpatialPoint → ℝ) (ellipticity : ℝ)
    (helliptic : IsUniformlyElliptic (fun point => matrixCLM (coefficient point))
      (tsupport cutoff) ellipticity)
    (hcutoff : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1) :
    IsUniformlyElliptic (fun point => matrixCLM (matrixBlend coefficient cutoff point))
      univ (min ellipticity 1) := by
  refine ⟨lt_min helliptic.pos (by norm_num), ?_, ?_⟩
  · intro point _
    by_cases hpoint : point ∈ tsupport cutoff
    · rw [matrixCLM_matrixBlend]
      change (1 + cutoff point •
        ((matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint) - 1)).IsSymmetric
      exact LinearMap.IsSymmetric.one.add
        (LinearMap.IsSymmetric.smul (by simp)
          ((helliptic.symm point hpoint).sub LinearMap.IsSymmetric.one))
    · have hzero : cutoff point = 0 := image_eq_zero_of_notMem_tsupport hpoint
      rw [matrixCLM_matrixBlend, hzero]
      simp
  · intro point _ vector
    rw [matrixCLM_matrixBlend]
    by_cases hpoint : point ∈ tsupport cutoff
    · have hnonnegative := (hcutoff point).1
      have hcomplement : 0 ≤ 1 - cutoff point := sub_nonneg.mpr (hcutoff point).2
      have hfirst : cutoff point * (min ellipticity 1 * ‖vector‖ ^ 2) ≤
          cutoff point * ⟪matrixCLM (coefficient point) vector, vector⟫ :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (min_le_left ellipticity 1) (sq_nonneg ‖vector‖)).trans
            (helliptic.coercive point hpoint vector)) hnonnegative
      have hsecond : (1 - cutoff point) * (min ellipticity 1 * ‖vector‖ ^ 2) ≤
          (1 - cutoff point) * (1 * ‖vector‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right ellipticity 1) (sq_nonneg ‖vector‖))
          hcomplement
      calc
        min ellipticity 1 * ‖vector‖ ^ 2 =
            cutoff point * (min ellipticity 1 * ‖vector‖ ^ 2) +
              (1 - cutoff point) * (min ellipticity 1 * ‖vector‖ ^ 2) := by ring
        _ ≤ cutoff point * ⟪matrixCLM (coefficient point) vector, vector⟫ +
              (1 - cutoff point) * (1 * ‖vector‖ ^ 2) := add_le_add hfirst hsecond
        _ = ⟪(1 + cutoff point • (matrixCLM (coefficient point) - 1)) vector, vector⟫ := by
          simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self,
            inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
    · have hzero : cutoff point = 0 := image_eq_zero_of_notMem_tsupport hpoint
      rw [hzero]
      have hzeroMap : (0 : ℝ) • (matrixCLM (coefficient point) - 1) = 0 := by
        ext vector index
        simp only [smul_apply, zero_smul, zero_apply, PiLp.zero_apply]
      rw [hzeroMap, add_zero]
      change min ellipticity 1 * ‖vector‖ ^ 2 ≤ ⟪vector, vector⟫
      rw [real_inner_self_eq_norm_sq]
      exact (mul_le_mul_of_nonneg_right (min_le_right ellipticity 1)
        (sq_nonneg ‖vector‖)).trans_eq (one_mul _)

/-- Local smooth symmetric positive coefficients have a globally smooth bounded
elliptic extension agreeing on a neighborhood of any nonempty compact subset. -/
theorem exists_smooth_uniformlyElliptic_matrix_extension
    (coefficient : TensorField) (region domain : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hopen : IsOpen domain) (hregion : region ⊆ domain)
    (hsmooth : ∀ point ∈ domain, ContDiffAt ℝ ∞ coefficient point)
    (hsymmetric : ∀ point ∈ domain,
      (matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ domain, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪matrixCLM (coefficient point) vector, vector⟫) :
    ∃ (extension : TensorField) (neighborhood : Set SpatialPoint)
      (ellipticity : ℝ) (bound : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport (fun point => extension point - 1) ∧
      IsOpen neighborhood ∧ region ⊆ neighborhood ∧ IsCompact (closure neighborhood) ∧
      closure neighborhood ⊆ domain ∧ EqOn extension coefficient neighborhood ∧
      0 < ellipticity ∧
      IsUniformlyElliptic (fun point => matrixCLM (extension point)) univ ellipticity ∧
      (∀ order, 0 ≤ bound order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound order := by
  obtain ⟨larger, hlarger, hregionLarger, hlargerDomain⟩ :=
    exists_compact_between hcompact hopen hregion
  obtain ⟨cutoff, hcutoffSmooth, hcutoffCompact, hcutoffDomain, hcutoffOne, hcutoffRange⟩ :=
    exists_smooth_cutoff_one_on_compact hlarger hopen hlargerDomain
  have hsupportNonempty : (tsupport cutoff).Nonempty := by
    obtain ⟨point, hpoint⟩ := hnonempty
    refine ⟨point, subset_tsupport cutoff ?_⟩
    change cutoff point ≠ 0
    rw [hcutoffOne point (interior_subset (hregionLarger hpoint))]
    exact one_ne_zero
  have hlinear : Continuous (matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨ellipticity, hellipticity, helliptic⟩ :=
    exists_uniformlyElliptic_on_compact
      (fun point => matrixCLM (coefficient point)) (tsupport cutoff)
      hcutoffCompact hsupportNonempty
      (hlinear.comp_continuousOn (fun point hpoint =>
        (hsmooth point (hcutoffDomain hpoint)).continuousAt.continuousWithinAt))
      (fun point hpoint => hsymmetric point (hcutoffDomain hpoint))
      (fun point hpoint => hpositive point (hcutoffDomain hpoint))
  let perturbation : TensorField := fun point => cutoff point • (coefficient point - 1)
  have hperturbation : ContDiff ℝ ∞ perturbation := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact hcutoffSmooth.contDiffAt.smul
        ((hsmooth point (hcutoffDomain hpoint)).sub contDiffAt_const)
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := (notMem_tsupport_iff_eventuallyEq).1 hpoint
      have hequal : perturbation =ᶠ[𝓝 point] fun _ => (0 : CovariantTensor) := by
        filter_upwards [hzero] with other hother
        simp only [perturbation, hother, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hequal
  have hperturbationCompact : HasCompactSupport perturbation := hcutoffCompact.smul_right
  obtain ⟨bound, hboundNonnegative, hbound⟩ :=
    exists_all_order_bounds_const_add (1 : CovariantTensor) perturbation
      hperturbation hperturbationCompact
  have hclosure : closure (interior larger) ⊆ larger :=
    closure_minimal interior_subset hlarger.isClosed
  refine ⟨matrixBlend coefficient cutoff, interior larger, min ellipticity 1, bound,
    contDiff_const.add hperturbation, ?_, isOpen_interior, hregionLarger,
    hlarger.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hlargerDomain,
    ?_, lt_min hellipticity (by norm_num),
    matrixBlend_uniformlyElliptic coefficient cutoff ellipticity helliptic hcutoffRange,
    hboundNonnegative, hbound⟩
  · simpa [matrixBlend, perturbation] using hperturbationCompact
  · intro point hpoint
    rw [matrixBlend, hcutoffOne point (interior_subset hpoint), one_smul]
    abel

end Elliptic

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_smooth_elliptic_density_extension
    (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ coordinateChart.chart.target) :
    ∃ (extension : TensorField) (neighborhood : Set SpatialPoint)
      (ellipticity : ℝ) (bound : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport (fun point => extension point - 1) ∧
      IsOpen neighborhood ∧ region ⊆ neighborhood ∧ IsCompact (closure neighborhood) ∧
      closure neighborhood ⊆ coordinateChart.chart.target ∧
      EqOn extension (weightedInverseMetric (coordinateChart.metricInCoordinates data)) neighborhood ∧
      0 < ellipticity ∧
      Elliptic.IsUniformlyElliptic (fun point => Elliptic.matrixCLM (extension point))
        univ ellipticity ∧
      (∀ order, 0 ≤ bound order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound order := by
  let metric := coordinateChart.metricInCoordinates data
  have hoperator (point : SpatialPoint) :
      Elliptic.matrixCLM (weightedInverseMetric metric point) =
        Real.sqrt (metric point).det • coordinatePrincipal metric point := by
    simp only [weightedInverseMetric, coordinatePrincipal, Elliptic.matrixCLM, map_smul]
  apply Elliptic.exists_smooth_uniformlyElliptic_matrix_extension
    (weightedInverseMetric metric) region coordinateChart.chart.target
    hcompact hnonempty coordinateChart.chart.open_target hregion
  · intro point hpoint
    exact weightedInverseMetric_contDiffAt
      (coordinateChart.metricInCoordinates_contDiffAt data hpoint)
      (coordinateChart.metricInCoordinates_posDef data hpoint).det_pos
  · intro point hpoint
    rw [hoperator]
    change (Real.sqrt (metric point).det •
      (coordinatePrincipal metric point : SpatialPoint →ₗ[ℝ] SpatialPoint)).IsSymmetric
    exact LinearMap.IsSymmetric.smul (by simp)
      (coordinatePrincipal_symmetric (coordinateChart.metricInCoordinates_posDef data hpoint))
  · intro point hpoint vector hvector
    rw [hoperator]
    simp only [smul_apply, real_inner_smul_left]
    exact mul_pos
      (Real.sqrt_pos.mpr (coordinateChart.metricInCoordinates_posDef data hpoint).det_pos)
      (coordinatePrincipal_positive (coordinateChart.metricInCoordinates_posDef data hpoint)
        vector hvector)

end SmoothCoordinateChart

end

end JSPPenrose
