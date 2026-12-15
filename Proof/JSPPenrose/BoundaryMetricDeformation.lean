module

public import JSPPenrose.RiemannianOperatorControl
public import JSPPenrose.SmoothSurfaceAreaBounds

/-!
The inward family has differential norm arbitrarily close to one in the
original Riemannian metric, locally near every parameter-zero point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem eventually_push_differential_norm_le (data : SmoothInitialData M)
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M) (base : M)
    {factor : ℝ} (hfactor : 1 < factor) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ᶠ pair : ℝ × M in 𝓝[Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points) ×ˢ univ] (0, base),
      ‖mfderiv (𝓡∂ 3) (𝓡∂ 3) (BoundaryPushFamily.compose pushes points pair.1) pair.2‖ ≤
        factor ^ 3 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : NormedAddCommGroup (SpatialTangent base →L[ℝ] SpatialTangent base) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let chart := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let family := BoundaryPushFamily.compose pushes points
  let parameters := Ico (0 : ℝ) (BoundaryPushFamily.radius pushes points) ×ˢ (univ : Set M)
  let coordinates := fun pair : ℝ × M => ContinuousLinearMap.inCoordinates
    SpatialPoint (SpatialTangent : M → Type _) SpatialPoint (SpatialTangent : M → Type _)
    base pair.2 base (family pair.1 pair.2)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (family pair.1) pair.2)
  have hcoordinates : Tendsto coordinates (𝓝[parameters] (0, base))
      (𝓝 (ContinuousLinearMap.id ℝ SpatialPoint)) := by
    simpa +instances +unfoldPartialApp only [coordinates, family, parameters, inTangentCoordinates,
      BoundaryPushFamily.compose_zero, id_eq] using
      BoundaryPushFamily.compose_derivative_tendsto pushes points base
  have hsource : Tendsto (fun pair : ℝ × M => pair.2) (𝓝[parameters] (0, base)) (𝓝 base) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htarget : Tendsto (fun pair : ℝ × M => family pair.1 pair.2)
      (𝓝[parameters] (0, base)) (𝓝 base) :=
    BoundaryPushFamily.compose_tendsto pushes points base
  have hbase : base ∈ chart.baseSet := mem_baseSet_trivializationAt' base
  have hidentity : chart.symmL ℝ base ∘L chart.continuousLinearMapAt ℝ base =
      ContinuousLinearMap.id ℝ (SpatialTangent base) := by
    apply ContinuousLinearMap.ext
    exact chart.symmL_continuousLinearMapAt hbase
  have hnormContinuous : Continuous (fun operator : SpatialPoint →L[ℝ] SpatialPoint =>
      ‖chart.symmL ℝ base ∘L operator ∘L chart.continuousLinearMapAt ℝ base‖) := by
    fun_prop
  have hnorm : Tendsto (fun pair => ‖chart.symmL ℝ base ∘L coordinates pair ∘L
      chart.continuousLinearMapAt ℝ base‖) (𝓝[parameters] (0, base))
      (𝓝 ‖ContinuousLinearMap.id ℝ (SpatialTangent base)‖) := by
    simpa +instances only [Function.comp_def, ContinuousLinearMap.id_comp, hidentity] using
      hnormContinuous.continuousAt.tendsto.comp hcoordinates
  have hmiddleBound : ∀ᶠ pair in 𝓝[parameters] (0, base),
      ‖chart.symmL ℝ base ∘L coordinates pair ∘L chart.continuousLinearMapAt ℝ base‖ < factor := by
    exact (tendsto_order.mp hnorm).2 factor (ContinuousLinearMap.norm_id_le.trans_lt hfactor)
  have hleftBound := htarget.eventually
    (eventually_norm_symmL_trivializationAt_comp_self_lt SpatialPoint (SpatialTangent : M → Type _)
      base hfactor)
  have hrightBound := hsource.eventually
    (eventually_norm_symmL_trivializationAt_self_comp_lt SpatialPoint (SpatialTangent : M → Type _)
      base hfactor)
  have hsourceSet := hsource.eventually (chart.open_baseSet.mem_nhds hbase)
  have htargetSet := htarget.eventually (chart.open_baseSet.mem_nhds hbase)
  filter_upwards [hleftBound, hmiddleBound, hrightBound, hsourceSet, htargetSet]
    with pair hleft hmid hright hsrc htgt
  apply (RiemannianVolume.norm_le_trivialization_factors base pair.2 (family pair.1 pair.2)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) (family pair.1) pair.2) hsrc htgt).trans
  have hnonneg : 0 ≤ factor := (zero_le_one : (0 : ℝ) ≤ 1).trans hfactor.le
  have hproduct := mul_le_mul
    (mul_le_mul hleft.le hmid.le (norm_nonneg _) hnonneg) hright.le
      (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg hnonneg hnonneg)
  simpa only [pow_succ, pow_zero, pow_two, one_mul, mul_one, chart, coordinates] using hproduct

end

end JSPPenrose.SmoothInitialData
