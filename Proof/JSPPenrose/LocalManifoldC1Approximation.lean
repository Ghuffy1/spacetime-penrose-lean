module

public import JSPPenrose.CoordinateHalfSpaceC1Extension
public import JSPPenrose.C1CompactSmoothApproximation
public import JSPPenrose.IntrinsicWithinGradient
public import JSPPenrose.LocalNormalizedScalarEquation
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! Local smooth approximations control the original metric gradient. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem gradient_comp_difference_bound
    (data : SmoothInitialData M) (center point : M)
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).source)
    (first second : SpatialPoint → ℝ)
    (hfirst : ContDiff ℝ 1 first) (hsecond : ContDiff ℝ 1 second)
    (error constant : ℝ) (herror : 0 ≤ error)
    (hderivative : ‖fderiv ℝ first (extChartAt (𝓡∂ 3) center point) -
      fderiv ℝ second (extChartAt (𝓡∂ 3) center point)‖ ≤ error)
    (hconstant :
      letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center point)) :=
        normedAddCommGroupTangentSpaceVectorSpace _
      ‖mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center) point‖ ≤ constant) :
    data.tangentNorm point (data.gradient (first ∘ extChartAt (𝓡∂ 3) center) point -
      data.gradient (second ∘ extChartAt (𝓡∂ 3) center) point) ≤ error * constant := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center point)) :=
    normedAddCommGroupTangentSpaceVectorSpace _
  let chart := extChartAt (𝓡∂ 3) center
  have hchart : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point :=
    (contMDiffAt_extChartAt' (n := ∞) (I := 𝓡∂ 3) (by simpa only [extChartAt_source] using hpoint)).mdifferentiableAt (by simp)
  have hcovector : mvfderiv (I := 𝓡∂ 3) (first ∘ chart) point -
      mvfderiv (I := 𝓡∂ 3) (second ∘ chart) point =
      (fderiv ℝ first (chart point) - fderiv ℝ second (chart point)).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point) := by
    ext vector
    have chain := congrArg₂ (fun (a b : ℝ) => a - b)
        (mvfderiv_comp_apply point hfirst.differentiable_one.differentiableAt.mdifferentiableAt hchart vector)
        (mvfderiv_comp_apply point hsecond.differentiable_one.differentiableAt.mdifferentiableAt hchart vector)
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      mvfderiv_eq_fderiv] at chain ⊢
    convert! chain using 1 <;> rfl
  rw [data.tangentNorm_eq_bundle_norm]
  unfold SmoothInitialData.gradient
  rw [← map_sub, (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm.norm_map, hcovector]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hderivative hconstant (norm_nonneg _) herror)

theorem exists_local_manifold_C1_approximation
    (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function) (center : M) :
    ∃ neighborhood : Set M, IsOpen neighborhood ∧ center ∈ neighborhood ∧
      ∀ error : ℝ, 0 < error → ∃ smooth : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ smooth neighborhood ∧
        ∀ point ∈ neighborhood,
          |smooth point - function point| +
            data.tangentNorm point (data.gradient smooth point - data.gradient function point) ≤ error := by
  let chart := extChartAt (𝓡∂ 3) center
  let scalar := function ∘ chart.symm
  have hscalar : ContDiffWithinAt ℝ 1 scalar (range (𝓡∂ 3)) (chart center) :=
    ((contMDiffAt_iff_source.mp (hfunction center))).contDiffWithinAt
  obtain ⟨region, hregion, hcenter, hlocal⟩ := hscalar.contDiffOn' le_rfl (by norm_num)
  have hcenterRange : chart center ∈ range (𝓡∂ 3) :=
    extChartAt_target_subset_range center (chart.map_source (mem_extChartAt_source center))
  have hlocalC1 : ContDiffOn ℝ 1 scalar (region ∩ range (𝓡∂ 3)) := by
    simpa only [insert_eq_of_mem hcenterRange, inter_comm] using hlocal
  obtain ⟨extension, hextension, hagree⟩ :=
    exists_coordinate_halfspace_C1_extension hregion hlocalC1 ⟨hcenter, hcenterRange⟩
  have hchartTendsto : Tendsto chart (𝓝 center) (𝓝[range (𝓡∂ 3)] chart center) := by
    change Filter.map chart (𝓝 center) ≤ 𝓝[range (𝓡∂ 3)] chart center
    exact (map_extChartAt_nhds center).le
  have hcomposition : extension ∘ chart =ᶠ[𝓝 center] function := by
    filter_upwards [hchartTendsto.eventually hagree, extChartAt_source_mem_nhds (I := 𝓡∂ 3) center]
      with point hequal hsource
    simpa only [Function.comp_apply, scalar, chart.left_inv hsource] using hequal
  let bump : ContDiffBump (chart center) := ⟨1, 2, by norm_num, by norm_num⟩
  let localized := fun coordinate => bump coordinate * extension coordinate
  have hlocalized : ContDiff ℝ 1 localized := bump.contDiff.mul hextension
  have hsupport : HasCompactSupport localized := bump.hasCompactSupport.mul_right
  have hlocalizedComposition : localized ∘ chart =ᶠ[𝓝 center] function := by
    have hbump : (fun point => bump (chart point)) =ᶠ[𝓝 center] 1 :=
      (continuousAt_extChartAt center).tendsto.eventually
        (bump.eventuallyEq_one_of_mem_ball (mem_ball_self (by norm_num)))
    filter_upwards [hbump, hcomposition] with point hvalue hequal
    simpa only [Function.comp_apply, localized, hvalue, Pi.one_apply, one_mul] using hequal
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨constant, hconstant, hchartBound⟩ := eventually_norm_mfderiv_extChartAt_lt (𝓡∂ 3) center
  obtain ⟨neighborhood, hsubset, hopen, hmember⟩ := mem_nhds_iff.mp
    (inter_mem hlocalizedComposition (inter_mem hchartBound (extChartAt_source_mem_nhds (I := 𝓡∂ 3) center)))
  refine ⟨neighborhood, hopen, hmember, ?_⟩
  intro error herror
  let tolerance := error / (2 * (constant + 1))
  have htolerance : 0 < tolerance := div_pos herror (by positivity)
  obtain ⟨smoothCoordinate, hsmooth, hvalue, hderivative⟩ :=
    exists_smooth_value_derivative_approximation hlocalized hsupport htolerance
  let smooth := smoothCoordinate ∘ chart
  have hsource (point : M) (hpoint : point ∈ neighborhood) : point ∈ chart.source :=
    (hsubset hpoint).2.2
  have hsmoothLocal : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ smooth neighborhood :=
    hsmooth.contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := 𝓡∂ 3) (n := ∞) (x := center)).mono
        (fun point hp => by simpa only [chart,extChartAt_source] using hsource point hp))
  refine ⟨smooth, hsmoothLocal, ?_⟩
  intro point hpoint
  have hvalueBound : |smooth point - function point| ≤ tolerance := by
    rw [← (hsubset hpoint).1]
    exact (hvalue (chart point)).le
  have hequal : localized ∘ chart =ᶠ[𝓝 point] function :=
    Filter.mem_of_superset (hopen.mem_nhds hpoint) (fun other hother => (hsubset hother).1)
  have hgradientBound := gradient_comp_difference_bound data center point (hsource point hpoint)
    smoothCoordinate localized (hsmooth.of_le (by simp)) hlocalized tolerance constant htolerance.le
    (hderivative (chart point)).le ((hsubset hpoint).2.1.le)
  rw [data.gradient_eq_of_eventuallyEq hequal] at hgradientBound
  exact (add_le_add hvalueBound hgradientBound).trans (by
    dsimp only [tolerance]
    calc
      error / (2 * (constant + 1)) + error / (2 * (constant + 1)) * constant = error / 2 := by
        field_simp [(by positivity : constant + 1 ≠ 0)]
        <;> ring
      _ ≤ error := (half_lt_self herror).le)

end

end JSPPenrose
