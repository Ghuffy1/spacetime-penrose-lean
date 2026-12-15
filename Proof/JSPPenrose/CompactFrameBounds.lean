module

public import JSPPenrose.IntrinsicRegularity
public import JSPPenrose.ConformalData
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
Local smooth frames have uniformly bounded coordinate functionals near
their base point. Compact induction turns locally uniform homogeneous
tensor estimates into a single bound on a compact set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_local_frame_coefficient_bound (data : SmoothInitialData M) (point : M) :
    let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    ∃ bound > (0 : ℝ), ∀ᶠ other in 𝓝 point,
      other ∈ trivialization.baseSet ∧ ∀ vector : SpatialTangent other, ∀ index : SpatialIndex,
        |trivialization.localFrameCoeff (𝓡∂ 3) basis index other vector| ≤
          bound * data.tangentNorm other vector := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  obtain ⟨bound, hbound, hnear⟩ :=
    eventually_norm_trivializationAt_lt SpatialPoint (SpatialTangent : M → Type _) point
  refine ⟨bound, hbound, ?_⟩
  filter_upwards [hnear, trivialization.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt SpatialPoint (SpatialTangent : M → Type _) point)] with other hother hbase
  refine ⟨hbase, ?_⟩
  intro vector index
  let field : SpatialVectorField M := extend SpatialPoint vector
  have hequal := trivialization.localFrameCoeff_eq_coeff (I := 𝓡∂ 3) (b := basis) (s := field) hbase (i := index)
  simp only [field, extend_apply_self, basis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] at hequal
  have hcoordinate : |trivialization.localFrameCoeff (𝓡∂ 3) basis index other vector| ≤
      ‖trivialization.continuousLinearMapAt ℝ other vector‖ := by
    rw [hequal, ← Real.norm_eq_abs]
    rw [trivialization.continuousLinearMapAt_apply_of_mem ℝ hbase]
    exact PiLp.norm_apply_le _ _
  calc
    _ ≤ ‖trivialization.continuousLinearMapAt ℝ other vector‖ := hcoordinate
    _ ≤ ‖trivialization.continuousLinearMapAt ℝ other‖ * ‖vector‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ bound * ‖vector‖ := mul_le_mul_of_nonneg_right hother.le (norm_nonneg _)
    _ = bound * data.tangentNorm other vector := by rw [data.tangentNorm_eq_bundle_norm]

theorem exists_uniform_homogeneous_bound_on_compact
    (data : SmoothInitialData M) (region : Set M) (hcompact : IsCompact region)
    (degree : ℕ) (quantity : (point : M) → SpatialTangent point → ℝ)
    (hlocal : ∀ point ∈ region, ∃ bound > (0 : ℝ), ∀ᶠ other in 𝓝 point,
      ∀ vector : SpatialTangent other,
        |quantity other vector| ≤ bound * data.tangentNorm other vector ^ degree) :
    ∃ bound > (0 : ℝ), ∀ point ∈ region, ∀ vector : SpatialTangent point,
      |quantity point vector| ≤ bound * data.tangentNorm point vector ^ degree := by
  apply hcompact.induction_on
    (p := fun set => ∃ bound > (0 : ℝ), ∀ point ∈ set, ∀ vector : SpatialTangent point,
      |quantity point vector| ≤ bound * data.tangentNorm point vector ^ degree)
  · exact ⟨1, zero_lt_one, fun _ hpoint => hpoint.elim⟩
  · intro smaller larger hsubset hbound
    obtain ⟨bound, hpositive, hbound⟩ := hbound
    exact ⟨bound, hpositive, fun point hpoint => hbound point (hsubset hpoint)⟩
  · intro first second hfirst hsecond
    obtain ⟨firstBound, hfirstPositive, hfirstBound⟩ := hfirst
    obtain ⟨secondBound, hsecondPositive, hsecondBound⟩ := hsecond
    refine ⟨max firstBound secondBound, lt_max_of_lt_left hfirstPositive, ?_⟩
    intro point hpoint vector
    rcases hpoint with hpoint | hpoint
    · exact (hfirstBound point hpoint vector).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (data.tangentNorm_nonneg _ _) _))
    · exact (hsecondBound point hpoint vector).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (data.tangentNorm_nonneg _ _) _))
  · intro point hpoint
    obtain ⟨bound, hpositive, hnear⟩ := hlocal point hpoint
    refine ⟨{other | ∀ vector : SpatialTangent other,
      |quantity other vector| ≤ bound * data.tangentNorm other vector ^ degree},
      mem_nhdsWithin_of_mem_nhds hnear, bound, hpositive, ?_⟩
    exact fun other hother => hother

end

end JSPPenrose.SmoothInitialData
