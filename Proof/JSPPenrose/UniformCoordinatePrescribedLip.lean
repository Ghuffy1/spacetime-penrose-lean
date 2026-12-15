module

public import JSPPenrose.BoundaryCoordinateGeometry
public import JSPPenrose.IntrinsicWithinGradient
public import JSPPenrose.InteriorMetricWeakModel
public import JSPPenrose.UniformNondivergenceEnergy
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Fixed coordinate geometry transfers a common intrinsic gradient bound to a common scalar modulus. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open NeumannReflection

theorem lipschitzOnWith_closed_halfBall_of_gradient_bound
    (normal : SpatialIndex) (base : SpatialPoint) (radius innerRadius bound : ℝ)
    (hradii : innerRadius < radius) (hbound : 0 ≤ bound) (scalar : SpatialPoint → ℝ)
    (hcontinuous : ContinuousOn scalar (closedBall base radius ∩ closedUpperHalfSpace normal))
    (hdifferentiable : ∀ point ∈ openUpperHalfBall normal base radius, DifferentiableAt ℝ scalar point)
    (hgradient : ∀ point ∈ openUpperHalfBall normal base radius, ‖gradient scalar point‖ ≤ bound) :
    LipschitzOnWith (NNReal.mk bound hbound) scalar
      (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
  let region := openUpperHalfBall normal base radius
  have hconvex : Convex ℝ region := (convex_ball base radius).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  have hderivative (point : SpatialPoint) (hp : point ∈ region) :
      ‖fderiv ℝ scalar point‖₊ ≤ NNReal.mk bound hbound := by
    change ‖fderiv ℝ scalar point‖ ≤ bound
    rw [CompactFlatHessian.norm_fderiv_eq_norm_gradient]
    exact hgradient point hp
  have hlocal : LipschitzOnWith (NNReal.mk bound hbound) scalar region :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdifferentiable hderivative hconvex
  have hclosure : closure region ⊆ closedBall base radius ∩ closedUpperHalfSpace normal := by
    apply closure_minimal
    · intro point hp
      exact ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩
    · exact isClosed_closedBall.inter
        (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hclosed : closedBall base innerRadius ∩ closedUpperHalfSpace normal ⊆ closure region := by
    intro point hp
    have hhalf : point ∈ closure (upperHalfSpace normal) := by
      simpa only [upperHalfSpace, closure_open_halfSpace, closedUpperHalfSpace, mem_ofPred_eq] using hp.2
    have hball := closedBall_subset_ball hradii hp.1
    simpa only [region, openUpperHalfBall, inter_comm] using isOpen_ball.closure_inter ⟨hhalf, hball⟩
  exact (LipschitzOnWith.closure (hcontinuous.mono hclosure) hlocal).mono hclosed

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem SmoothCoordinateChart.prescribed_coordinate_gradient_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set M) (prescribed : M → ℝ)
    (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (gradientBound lower : ℝ) (hgradientBound : 0 ≤ gradientBound) (hlower : 0 < lower)
    (hgradient : ∀ point ∈ region,
      data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound)
    (point : SpatialPoint) (htarget : point ∈ chart.chart.target)
    (hregion : chart.chart.symm point ∈ interior region)
    (hcoercive : ∀ vector : SpatialPoint, lower * ‖vector‖ ^ 2 ≤
      inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector) :
    ‖gradient (prescribed ∘ chart.chart.symm) point‖ ≤ gradientBound / Real.sqrt lower := by
  have hactual : data.tangentNorm (chart.chart.symm point)
      (data.gradient prescribed (chart.chart.symm point)) ≤ gradientBound := by
    have h := hgradient (chart.chart.symm point) (interior_subset hregion)
    rwa [data.gradientWithin_eq_gradient_of_mem_interior region prescribed hregion] at h
  have hidentity := chart.gradientNorm_sq_eq_coordinate_inner_at data prescribed htarget
    (hprescribed.contMDiffAt.mdifferentiableAt one_ne_zero)
  have hquadratic := hcoercive (gradient (prescribed ∘ chart.chart.symm) point)
  rw [← hidentity] at hquadratic
  have hsquare := pow_le_pow_left₀ (data.tangentNorm_nonneg _ _) hactual 2
  have hproduct : (Real.sqrt lower * ‖gradient (prescribed ∘ chart.chart.symm) point‖) ^ 2 ≤
      gradientBound ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlower.le]
    exact hquadratic.trans hsquare
  have hroot := (sq_le_sq₀
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hgradientBound).mp hproduct
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hlower)).mpr (by simpa only [mul_comm] using hroot)

omit [T2Space M] in
theorem SmoothCoordinateChart.prescribed_lipschitzOn_closed_halfBall
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set M) (normal : SpatialIndex) (base : SpatialPoint) (radius innerRadius : ℝ)
    (hradii : innerRadius < radius)
    (htarget : closedBall base radius ∩ closedUpperHalfSpace normal ⊆ chart.chart.target)
    (hinside : chart.chart.symm '' openUpperHalfBall normal base radius ⊆ interior region)
    (lower : ℝ) (hlower : 0 < lower)
    (hcoercive : ∀ point ∈ openUpperHalfBall normal base radius, ∀ vector : SpatialPoint,
      lower * ‖vector‖ ^ 2 ≤ inner ℝ
        (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (hgradient : ∀ point ∈ region,
      data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) :
    LipschitzOnWith (NNReal.mk (gradientBound / Real.sqrt lower)
      (div_nonneg hgradientBound (Real.sqrt_nonneg _))) (prescribed ∘ chart.chart.symm)
        (closedBall base innerRadius ∩ closedUpperHalfSpace normal) := by
  apply lipschitzOnWith_closed_halfBall_of_gradient_bound normal base radius innerRadius
    (gradientBound / Real.sqrt lower) hradii (div_nonneg hgradientBound (Real.sqrt_nonneg _))
  · exact (hprescribed.continuous.comp_continuousOn chart.chart.continuousOn_symm).mono htarget
  · intro point hp
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one prescribed
      (htarget ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩) hprescribed.contMDiffAt).differentiableAt (by simp)
  · intro point hp
    exact chart.prescribed_coordinate_gradient_bound data region prescribed hprescribed
      gradientBound lower hgradientBound hlower hgradient point
      (htarget ⟨ball_subset_closedBall hp.1, (show 0 < point normal from hp.2).le⟩) (hinside (mem_image_of_mem _ hp))
      (hcoercive point hp)

theorem BoundaryScalarPatch.prescribed_lipschitzOn_closed_halfBall
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (region : Set M) (radius innerRadius : ℝ) (hpatch : radius < patch.radius)
    (hradii : innerRadius < radius)
    (hinside : patch.coordinates.parametrization '' openUpperHalfBall (0 : SpatialIndex) patch.base radius ⊆
      interior region)
    (lower : ℝ) (hlower : 0 < lower)
    (hcoercive : ∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
      ∀ vector : SpatialPoint, lower * ‖vector‖ ^ 2 ≤
        inner ℝ (coordinatePrincipal patch.regularityMetric point vector) vector)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed)
    (hgradient : ∀ point ∈ region,
      data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) :
    LipschitzOnWith (NNReal.mk (gradientBound / Real.sqrt lower)
      (div_nonneg hgradientBound (Real.sqrt_nonneg _))) (prescribed ∘ patch.coordinates.parametrization)
        (closedBall patch.base innerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
  apply lipschitzOnWith_closed_halfBall_of_gradient_bound 0 patch.base radius innerRadius
    (gradientBound / Real.sqrt lower) hradii (div_nonneg hgradientBound (Real.sqrt_nonneg _))
  · intro point hp
    exact ((patch.scalar_contDiffWithinAt_of_contMDiff (by norm_num) prescribed hprescribed
      ⟨closedBall_subset_ball hpatch hp.1, hp.2⟩).continuousWithinAt).mono inter_subset_right
  · intro point hp
    have htarget := patch.mem_interiorCoordinateChart_target hpatch.le ⟨ball_subset_closedBall hp.1, hp.2⟩
    simpa only [patch.interiorCoordinateChart_inverse] using
      (patch.interiorCoordinateChart.scalar_contDiffAt_of_contMDiffAt_one prescribed htarget
        hprescribed.contMDiffAt).differentiableAt (by simp)
  · intro point hp
    have htarget := patch.mem_interiorCoordinateChart_target hpatch.le ⟨ball_subset_closedBall hp.1, hp.2⟩
    have hregion : patch.interiorCoordinateChart.chart.symm point ∈ interior region := by
      rw [patch.interiorCoordinateChart_inverse]
      exact hinside (mem_image_of_mem _ hp)
    have h := patch.interiorCoordinateChart.prescribed_coordinate_gradient_bound data region
      prescribed hprescribed gradientBound lower hgradientBound hlower hgradient point htarget hregion
      (by
        unfold coordinatePrincipal
        rw [patch.interiorCoordinateChart_metric htarget]
        exact hcoercive point hp)
    simpa only [patch.interiorCoordinateChart_inverse] using h

end

end JSPPenrose
