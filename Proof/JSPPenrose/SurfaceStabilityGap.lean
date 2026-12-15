module

public import JSPPenrose.SurfaceExtrinsicRegularity
public import JSPPenrose.NullEnergyMargin

/-!
Strict dominant energy on a compact surface gives a uniform positive gap
between its Gauss curvature and the actual signed stability potential.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def signedStabilityDrift (normal : surface.UnitNormalField data) (sign : HorizonSign) :
    SurfaceVectorField S := sign.factor • normal.mixedTensorVector

theorem signedStabilityDrift_smooth (normal : surface.UnitNormalField data) (sign : HorizonSign) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (normal.signedStabilityDrift sign point)) := by
  intro point
  exact (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => sign.factor) point from
    contMDiffAt_const).smul_section (normal.mixedTensorVector_smooth.contMDiffAt (x := point))

theorem stabilityPotential_le_gauss_sub_of_null_energy_margin
    (normal : surface.UnitNormalField data) (sign : HorizonSign) (margin : ℝ) (point : S)
    (hmargin : margin ≤ data.intrinsicEnergyDensity (surface.map point) +
      sign.factor * data.momentumCovector (surface.map point) (normal.value point)) :
    normal.stabilityPotential sign point ≤ surface.gaussCurvature data point - margin := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hnorm := MetricContraction.normSq_nonneg (normal.nullSecondFundamentalForm sign point)
  unfold stabilityPotential
  linarith

theorem exists_uniform_stabilityPotential_gap [CompactSpace S]
    (normal : surface.UnitNormalField data)
    (hstrict : ∀ point : S,
      Real.sqrt (data.intrinsicMomentumNormSq (surface.map point)) <
        data.intrinsicEnergyDensity (surface.map point)) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ sign : HorizonSign, ∀ point,
      normal.stabilityPotential sign point ≤ surface.gaussCurvature data point - margin := by
  have hcontinuous : Continuous (fun point : S => data.intrinsicEnergyDensity (surface.map point) -
      Real.sqrt (data.intrinsicMomentumNormSq (surface.map point))) :=
    (data.intrinsicEnergyDensity_smooth.continuous.sub
      (Real.continuous_sqrt.comp data.intrinsicMomentumNormSq_smooth.continuous)).comp
        surface.smoothEmbedding.contMDiff.continuous
  obtain ⟨margin, hmargin, hbound⟩ := isCompact_univ.exists_forall_le' hcontinuous.continuousOn
    (fun point _ => sub_pos.mpr (hstrict point))
  refine ⟨margin, hmargin, fun sign point => ?_⟩
  apply normal.stabilityPotential_le_gauss_sub_of_null_energy_margin sign margin point
  have henergy : Real.sqrt (data.intrinsicMomentumNormSq (surface.map point)) + margin ≤
      data.intrinsicEnergyDensity (surface.map point) := by
    have h := hbound point (mem_univ point)
    linarith
  have hunit : data.tangentNorm (surface.map point) (normal.value point) = 1 := by
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hnorm := (normal.isUnitNormal point).1
    change inner ℝ (normal.value point) (normal.value point) = 1 at hnorm
    rw [real_inner_self_eq_norm_sq] at hnorm
    rw [data.tangentNorm_eq_bundle_norm]
    nlinarith [norm_nonneg (normal.value point)]
  have habsolute := data.abs_momentumCovector_apply_le (surface.map point) (normal.value point)
  rw [hunit, mul_one] at habsolute
  cases sign <;> simp only [HorizonSign.factor, one_mul, neg_one_mul] <;>
    have hleft := (abs_le.mp habsolute).1 <;>
    have hright := (abs_le.mp habsolute).2 <;> linarith

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
