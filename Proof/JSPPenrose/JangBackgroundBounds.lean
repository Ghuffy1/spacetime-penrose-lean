module

public import JSPPenrose.CompactTensorBounds
public import JSPPenrose.CompactTrilinearBounds
public import JSPPenrose.JangCompactGradient

/-!
The constants in the fixed-capillarity Jang gradient estimate are
constructed from smooth background data on the actual compact region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_compact_covector_bound (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (region : Set M) (hcompact : IsCompact region) :
    ∃ bound > (0 : ℝ), ∀ point ∈ region, ∀ vector : SpatialTangent point,
      |mvfderiv (I := 𝓡∂ 3) function point vector| ≤ bound * data.tangentNorm point vector := by
  have hcontinuous : Continuous (fun point => data.tangentNorm point (data.gradient function point)) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    have hgradient : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun point => TotalSpace.mk' SpatialPoint point (data.gradient function point)) :=
      fun point => data.gradient_smooth (hfunction point)
    simpa only [tangentNorm] using! (hgradient.inner_bundle hgradient).continuous.sqrt
  obtain ⟨rawBound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous.continuousOn
  refine ⟨max rawBound 0 + 1, by positivity, ?_⟩
  intro point hpoint vector
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnorm : ‖data.gradient function point‖ ≤ max rawBound 0 + 1 := by
    have h := hbound point hpoint
    rw [Real.norm_eq_abs, abs_of_nonneg (data.tangentNorm_nonneg _ _)] at h
    rw [← data.tangentNorm_eq_bundle_norm]
    linarith [le_max_left rawBound 0]
  rw [← data.gradient_pairing]
  change |inner ℝ (data.gradient function point) vector| ≤ _
  calc
    _ ≤ ‖data.gradient function point‖ * ‖vector‖ := abs_real_inner_le_norm _ _
    _ ≤ (max rawBound 0 + 1) * ‖vector‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = _ := by rw [data.tangentNorm_eq_bundle_norm]

theorem exists_compact_jang_background_bounds (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region) :
    ∃ ricciBound > (0 : ℝ), ∃ derivativeBound > (0 : ℝ),
      (∀ point ∈ region, ∀ vector : SpatialTangent point,
        -ricciBound * data.tangentNorm point vector ^ 2 ≤ data.ricciValue point vector vector) ∧
      (∀ point ∈ region, ∀ vector : SpatialTangent point,
        |mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) point vector| ≤
          derivativeBound * data.tangentNorm point vector) ∧
      ∀ point ∈ region, ∀ vector : SpatialTangent point,
        |data.secondFundamentalDerivative point vector vector vector| ≤
          derivativeBound * data.tangentNorm point vector ^ 3 := by
  have hricciEntries (base : M) :
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      ∀ first second : SpatialIndex, ContinuousAt (fun other => data.ricciTensor other
        (trivialization.localFrame basis first other) (trivialization.localFrame basis second other)) base := by
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    dsimp only
    intro first second
    exact (data.ricciFrameEntry_smoothAt
      (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis)
      trivialization.open_baseSet (mem_baseSet_trivializationAt SpatialPoint _ base) first second).continuousAt
  obtain ⟨ricciBound, hricciBound, hricci⟩ :=
    data.exists_compact_bilinear_bound data.ricciTensor region hcompact hricciEntries
  have htraceSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace data.secondFundamentalForm) :=
    fun point => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))
  obtain ⟨traceBound, htraceBound, htrace⟩ :=
    data.exists_compact_covector_bound _ htraceSmooth region hcompact
  have htensorEntries (base : M) :
      let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
      let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
      ∀ first second third : SpatialIndex, ContinuousAt (fun other =>
        data.secondFundamentalCovariantDerivative other
          (trivialization.localFrame basis first other) (trivialization.localFrame basis second other)
          (trivialization.localFrame basis third other)) base := by
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
    have hbase := mem_baseSet_trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    dsimp only
    intro first second third
    exact (data.secondFundamentalDerivative_smoothAt
      (hframe.contMDiffAt trivialization.open_baseSet hbase first)
      (hframe.contMDiffAt trivialization.open_baseSet hbase second)
      (hframe.contMDiffAt trivialization.open_baseSet hbase third)).continuousAt
  obtain ⟨tensorBound, htensorBound, htensor⟩ := data.exists_compact_trilinear_bound
    data.secondFundamentalCovariantDerivative region hcompact htensorEntries
  refine ⟨ricciBound, hricciBound, max traceBound tensorBound,
    lt_max_of_lt_left htraceBound, ?_, ?_, ?_⟩
  · intro point hpoint vector
    have h := (abs_le.mp (hricci point hpoint vector)).1
    simpa only [neg_mul, ricciTensor_apply] using h
  · intro point hpoint vector
    exact (htrace point hpoint vector).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (data.tangentNorm_nonneg _ _))
  · intro point hpoint vector
    exact (htensor point hpoint vector).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg (data.tangentNorm_nonneg _ _) _))

theorem exists_jang_gradient_bound_on_compact (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hinterior : ∀ point ∈ interior region, (𝓡∂ 3).IsInteriorPoint point)
    (parameter : ℝ) (hparameter : 0 < parameter) (boundaryBound : ℝ) (hboundaryBound : 0 ≤ boundaryBound) :
    ∃ bound ≥ boundaryBound, ∀ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
      (∀ point ∈ region, point ∉ interior region →
        data.tangentNorm point (data.gradient function point) ≤ boundaryBound) →
      (∀ point ∈ interior region,
        data.regularizedJang data.secondFundamentalForm parameter function point = 0) →
      ∀ point ∈ region, data.tangentNorm point (data.gradient function point) ≤ bound := by
  obtain ⟨ricciBound, hricciBound, derivativeBound, hderivativeBound, hricci, htrace, htensor⟩ :=
    data.exists_compact_jang_background_bounds region hcompact
  refine ⟨max boundaryBound ((ricciBound + 2 * derivativeBound) / parameter), le_max_left _ _, ?_⟩
  intro function hfunction hboundary hequation
  exact data.jang_gradient_bound_on_compact region hcompact hinterior function hfunction parameter hparameter
    hequation boundaryBound ricciBound derivativeBound hboundaryBound hricciBound.le hderivativeBound.le
    hboundary (fun point hpoint => hricci point (interior_subset hpoint))
    (fun point hpoint => htrace point (interior_subset hpoint))
    (fun point hpoint => htensor point (interior_subset hpoint))

end

end JSPPenrose.SmoothInitialData
