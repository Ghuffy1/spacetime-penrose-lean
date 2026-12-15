module

public import JSPPenrose.RegularizedJang
public import JSPPenrose.JangTensorContraction
public import JSPPenrose.LocalScalarComparison

/-!
The regularized Jang equation obeys comparison on compact domains.
At a contact minimum, the two gradients agree and the graph inverse
metric preserves the Hessian order. Positive capillarity gives the
strict scalar term required for uniqueness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem jangMeanCurvature_eq_graphTrace (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    data.jangMeanCurvature function point =
      Jang.graphTrace (data.hessianTensor function point) (data.gradient function point) /
        data.jangWeight function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hweight : Jang.graphWeight (data.gradient function point) = data.jangWeight function point := by
    simp only [Jang.graphWeight, jangWeight, data.tangentNorm_eq_bundle_norm]
  rw [Jang.graphTrace, hweight]
  change data.laplacian function point / data.jangWeight function point -
      data.hessianTensor function point (data.gradient function point) (data.gradient function point) /
        data.jangWeight function point ^ 3 =
    (data.laplacian function point -
      data.hessianTensor function point (data.gradient function point) (data.gradient function point) /
        data.jangWeight function point ^ 2) / data.jangWeight function point
  field_simp [(data.jangWeight_pos function point).ne']

theorem jangMeanCurvature_le_at_difference_minimum (data : SmoothInitialData M)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (point : M) (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : IsLocalMin (fun other => second other - first other) point) :
    data.jangMeanCurvature first point ≤ data.jangMeanCurvature second point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgradient := data.gradient_eq_zero_at_interior_minimum
    (fun other => second other - first other)
    ((hsecond.sub hfirst).mdifferentiableAt (by simp)) hinterior hminimum
  rw [data.gradient_sub_at second first point (hsecond.mdifferentiableAt (by simp))
    (hfirst.mdifferentiableAt (by simp)), sub_eq_zero] at hgradient
  have hhessian (vector : SpatialTangent point) :
      data.hessianTensor first point vector vector ≤ data.hessianTensor second point vector vector := by
    have hnonnegative := data.hessian_nonneg_at_interior_minimum
      (fun other => second other - first other) (hsecond.sub hfirst) hinterior hminimum vector
    rw [data.hessianTensor_sub_at second first point ((hsecond point).of_le (by simp))
      ((hfirst point).of_le (by simp))] at hnonnegative
    exact sub_nonneg.mp hnonnegative
  have htrace := Jang.graphTrace_mono (data.hessianTensor first point)
    (data.hessianTensor second point) (data.gradient first point) hhessian
  have hweight : data.jangWeight second point = data.jangWeight first point := by
    rw [jangWeight, jangWeight, hgradient]
  rw [data.jangMeanCurvature_eq_graphTrace first point,
    data.jangMeanCurvature_eq_graphTrace second point, hgradient, hweight]
  exact div_le_div_of_nonneg_right htrace (data.jangWeight_pos first point).le

theorem regularizedJang_comparison_on_compact (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter : ℝ) (hparameter : 0 < parameter)
    (subsolution supersolution : M → ℝ)
    (hsubsolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ subsolution)
    (hsupersolution : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ supersolution)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (hboundary : ∀ point ∈ region, point ∉ interior region → subsolution point ≤ supersolution point)
    (hsub : ∀ point ∈ interior region, 0 ≤ data.regularizedJang tensor parameter subsolution point)
    (hsuper : ∀ point ∈ interior region, data.regularizedJang tensor parameter supersolution point ≤ 0) :
    ∀ point ∈ region, subsolution point ≤ supersolution point := by
  intro point hpoint
  by_contra horder
  have hnegative : supersolution point - subsolution point < 0 := by linarith
  obtain ⟨minimum, hminimumRegion, hminimum⟩ := hcompact.exists_isMinOn ⟨point, hpoint⟩
    (hsupersolution.continuous.sub hsubsolution.continuous).continuousOn
  have hvalue : supersolution minimum - subsolution minimum < 0 :=
    (hminimum hpoint).trans_lt hnegative
  have hminimumInterior : minimum ∈ interior region := by
    by_contra hout
    have hbound := hboundary minimum hminimumRegion hout
    linarith
  have hlocal := hminimum.isLocalMin (mem_interior_iff_mem_nhds.mp hminimumInterior)
  have hmean := data.jangMeanCurvature_le_at_difference_minimum subsolution supersolution
    hsubsolution hsupersolution minimum (hinterior minimum hminimumInterior) hlocal
  have hgradient := data.gradient_eq_zero_at_interior_minimum
    (fun other => supersolution other - subsolution other)
    ((hsupersolution.sub hsubsolution).mdifferentiableAt (by simp))
    (hinterior minimum hminimumInterior) hlocal
  rw [data.gradient_sub_at supersolution subsolution minimum
    (hsupersolution.mdifferentiableAt (by simp)) (hsubsolution.mdifferentiableAt (by simp)),
    sub_eq_zero] at hgradient
  have htensor : data.jangTensorTrace tensor supersolution minimum =
      data.jangTensorTrace tensor subsolution minimum := by
    simp only [jangTensorTrace, jangWeight, hgradient]
  have hsubValue := hsub minimum hminimumInterior
  have hsuperValue := hsuper minimum hminimumInterior
  unfold regularizedJang at hsubValue hsuperValue
  rw [htensor] at hsuperValue
  nlinarith

theorem regularizedJang_unique_on_compact (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (parameter : ℝ) (hparameter : 0 < parameter)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (hboundary : ∀ point ∈ region, point ∉ interior region → first point = second point)
    (hequationFirst : ∀ point ∈ interior region, data.regularizedJang tensor parameter first point = 0)
    (hequationSecond : ∀ point ∈ interior region, data.regularizedJang tensor parameter second point = 0) :
    Set.EqOn first second region := by
  have hle := data.regularizedJang_comparison_on_compact tensor parameter hparameter first second
    hfirst hsecond region hcompact hinterior (fun point hpoint hout => (hboundary point hpoint hout).le)
    (fun point hpoint => (hequationFirst point hpoint).ge)
    (fun point hpoint => (hequationSecond point hpoint).le)
  have hge := data.regularizedJang_comparison_on_compact tensor parameter hparameter second first
    hsecond hfirst region hcompact hinterior (fun point hpoint hout => (hboundary point hpoint hout).ge)
    (fun point hpoint => (hequationSecond point hpoint).ge)
    (fun point hpoint => (hequationFirst point hpoint).le)
  intro point hpoint
  exact le_antisymm (hle point hpoint) (hge point hpoint)

end

end JSPPenrose.SmoothInitialData
