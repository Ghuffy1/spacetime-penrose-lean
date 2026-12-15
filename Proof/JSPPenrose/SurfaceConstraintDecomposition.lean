module

public import JSPPenrose.SurfaceGaussContraction

/-!
Normal and tangential contractions of the initial-data tensor on an
embedded surface. Every norm uses the actual induced or ambient metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def normalTensorValue (normal : surface.UnitNormalField data) (point : S) : ℝ :=
  data.secondFundamentalForm (surface.map point) (normal.value point) (normal.value point)

def mixedTensorCovector (normal : surface.UnitNormalField data) (point : S) :
    SurfaceTangent point →L[ℝ] ℝ :=
  (data.secondFundamentalForm (surface.map point) (normal.value point)).comp
    (surface.differential point)

def mixedTensorNormSq (normal : surface.UnitNormalField data) (point : S) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  ‖normal.mixedTensorCovector point‖ ^ 2

def tangentialTensorTrace (normal : surface.UnitNormalField data) (point : S) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  MetricContraction.trace (surface.inducedTensor data point)

def nullSecondFundamentalForm (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    SurfaceTangent point →L[ℝ] SurfaceTangent point →L[ℝ] ℝ :=
  normal.secondFundamentalForm point + sign.factor • surface.inducedTensor data point

def mixedTensorVector (normal : surface.UnitNormalField data) (point : S) : SurfaceTangent point :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  (InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm (normal.mixedTensorCovector point)

def secondFundamentalContraction (normal : surface.UnitNormalField data) (point : S) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  LinearMap.trace ℝ (SurfaceTangent point)
    ((MetricContraction.raiseIndex (surface.inducedTensor data point)).comp
      (normal.shapeOperator point)).toLinearMap

def stabilityPotential (normal : surface.UnitNormalField data) (sign : HorizonSign) (point : S) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  surface.gaussCurvature data point -
    (data.intrinsicEnergyDensity (surface.map point) +
      sign.factor * data.momentumCovector (surface.map point) (normal.value point)) -
    MetricContraction.normSq (normal.nullSecondFundamentalForm sign point) / 2

theorem mixedTensorNormSq_eq_sum (normal : surface.UnitNormalField data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      normal.mixedTensorNormSq point = ∑ i, (normal.mixedTensorCovector point (basis i)) ^ 2 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  exact basis.norm_dual (normal.mixedTensorCovector point)

theorem mixedTensorVector_pairing (normal : surface.UnitNormalField data)
    (point : S) (tangent : SurfaceTangent point) :
    surface.inducedMetric data point (normal.mixedTensorVector point) tangent =
      data.secondFundamentalForm (surface.map point) (normal.value point)
        (surface.differential point tangent) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change inner ℝ ((InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm
    (normal.mixedTensorCovector point)) tangent = normal.mixedTensorCovector point tangent
  exact InnerProductSpace.toDual_symm_apply

theorem secondFundamentalContraction_eq_sum (normal : surface.UnitNormalField data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      normal.secondFundamentalContraction point =
        ∑ i, ∑ j, normal.secondFundamentalForm point (basis i) (basis j) *
          surface.inducedTensor data point (basis i) (basis j) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  rw [secondFundamentalContraction, LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (basis i)
    (MetricContraction.raiseIndex (surface.inducedTensor data point)
      (normal.shapeOperator point (basis i))) = _
  rw [real_inner_comm, MetricContraction.raiseIndex_inner,
    ← basis.sum_repr' (normal.shapeOperator point (basis i))]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (normal.shapeOperator point (basis i)) (basis j)]
  change surface.inducedMetric data point (normal.shapeOperator point (basis i)) (basis j) *
      surface.inducedTensor data point (basis j) (basis i) = _
  rw [normal.shapeOperator_pairing,
    surface.inducedTensor_symmetric data point (basis j) (basis i)]

theorem nullSecondFundamentalForm_normSq (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    MetricContraction.normSq (normal.nullSecondFundamentalForm sign point) =
      MetricContraction.normSq (normal.secondFundamentalForm point) +
      2 * sign.factor * normal.secondFundamentalContraction point +
      MetricContraction.normSq (surface.inducedTensor data point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  rw [MetricContraction.normSq_eq_sum _ basis,
    MetricContraction.normSq_eq_sum _ basis,
    normal.secondFundamentalContraction_eq_sum point basis,
    MetricContraction.normSq_eq_sum _ basis]
  simp only [nullSecondFundamentalForm, add_apply, smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  cases sign <;> simp only [HorizonSign.factor] <;> ring

theorem initialTensor_trace_decomposition (normal : surface.UnitNormalField data) (point : S) :
    data.intrinsicTrace data.secondFundamentalForm (surface.map point) =
      normal.tangentialTensorTrace point + normal.normalTensorValue point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  rw [data.intrinsicTrace_eq_sum data.secondFundamentalForm (surface.map point) ambientBasis,
    tangentialTensorTrace, MetricContraction.trace_eq_sum _ tangentBasis]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  rw [hnormal, hfirst, hsecond]
  change _ = surface.inducedTensor data point (tangentBasis 0) (tangentBasis 0) +
    surface.inducedTensor data point (tangentBasis 1) (tangentBasis 1) + _
  simp only [inducedTensor, normalTensorValue, ContinuousLinearMap.bilinearComp_apply]
  ring

theorem initialTensor_normSq_decomposition (normal : surface.UnitNormalField data) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    data.intrinsicTensorNormSq data.secondFundamentalForm (surface.map point) =
      MetricContraction.normSq (surface.inducedTensor data point) +
        2 * normal.mixedTensorNormSq point + (normal.normalTensorValue point) ^ 2 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  rw [data.intrinsicTensorNormSq_eq_sum data.secondFundamentalForm (surface.map point) ambientBasis,
    MetricContraction.normSq_eq_sum _ tangentBasis, normal.mixedTensorNormSq_eq_sum point tangentBasis]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  rw [hnormal, hfirst, hsecond,
    data.tensor_symmetric (surface.map point) (surface.differential point (tangentBasis 0))
      (normal.value point),
    data.tensor_symmetric (surface.map point) (surface.differential point (tangentBasis 1))
      (normal.value point)]
  dsimp only [inducedTensor, mixedTensorCovector, normalTensorValue, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.bilinearComp_apply]
  ring

theorem energy_gauss_identity (normal : surface.UnitNormalField data)
    (chart : SmoothCoordinateChart M) {point : S} (hpoint : surface.map point ∈ chart.chart.source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    data.intrinsicEnergyDensity (surface.map point) =
      surface.gaussCurvature data point +
        data.ricciTensor (surface.map point) (normal.value point) (normal.value point) -
        (normal.meanCurvature point) ^ 2 / 2 +
        MetricContraction.normSq (normal.secondFundamentalForm point) / 2 +
        ((normal.tangentialTensorTrace point) ^ 2 -
          MetricContraction.normSq (surface.inducedTensor data point)) / 2 +
        normal.tangentialTensorTrace point * normal.normalTensorValue point -
        normal.mixedTensorNormSq point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hgauss := normal.twice_gaussCurvature_eq_scalar_ricci_shape chart hpoint
  rw [SmoothInitialData.intrinsicEnergyDensity, normal.initialTensor_trace_decomposition,
    normal.initialTensor_normSq_decomposition]
  nlinarith [hgauss]

theorem nullExpansion_eq_mean_add_tangentialTrace (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    normal.nullExpansion sign point =
      normal.meanCurvature point + sign.factor * normal.tangentialTensorTrace point := by
  have htrace := normal.initialTensor_trace_decomposition point
  have hambient := surface.tangentialTrace_eq data point (normal.value point)
  change surface.tangentialTrace data point (normal.value point) =
    data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
      normal.normalTensorValue point at hambient
  unfold nullExpansion JSPPenrose.nullExpansion
  rw [hambient, htrace]
  ring

theorem stabilityPotential_eq_at_marginal (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (hmarginal : normal.nullExpansion sign point = 0) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    normal.stabilityPotential sign point =
      -data.ricciTensor (surface.map point) (normal.value point) (normal.value point) -
        MetricContraction.normSq (normal.secondFundamentalForm point) -
        sign.factor * normal.secondFundamentalContraction point -
        normal.tangentialTensorTrace point * normal.normalTensorValue point +
        normal.mixedTensorNormSq point -
        sign.factor * data.momentumCovector (surface.map point) (normal.value point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have henergy := normal.energy_gauss_identity chart hpoint
  have hnull := normal.nullSecondFundamentalForm_normSq sign point
  have hmean := normal.nullExpansion_eq_mean_add_tangentialTrace sign point
  rw [hmarginal] at hmean
  have hsquares : (normal.meanCurvature point) ^ 2 = (normal.tangentialTensorTrace point) ^ 2 := by
    cases sign
    · have hrelation : normal.meanCurvature point = -normal.tangentialTensorTrace point := by
        simp only [HorizonSign.factor, one_mul] at hmean
        linarith only [hmean]
      rw [hrelation, neg_sq]
    · have hrelation : normal.meanCurvature point = normal.tangentialTensorTrace point := by
        have hzero : normal.meanCurvature point - normal.tangentialTensorTrace point = 0 := by
          simpa only [HorizonSign.factor, neg_one_mul, sub_eq_add_neg] using hmean.symm
        exact sub_eq_zero.mp hzero
      rw [hrelation]
  unfold stabilityPotential
  rw [henergy, hnull]
  nlinarith [hsquares]

theorem energy_add_signedMomentum_nonneg (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S)
    (hdominant : data.intrinsicDominantEnergyAt (surface.map point)) :
    0 ≤ data.intrinsicEnergyDensity (surface.map point) +
      sign.factor * data.momentumCovector (surface.map point) (normal.value point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hnorm : ‖normal.value point‖ = 1 := by
    have hunit := (normal.isUnitNormal point).1
    change inner ℝ (normal.value point) (normal.value point) = 1 at hunit
    rw [real_inner_self_eq_norm_sq] at hunit
    nlinarith [norm_nonneg (normal.value point)]
  have hbound := (data.momentumCovector (surface.map point)).le_opNorm (normal.value point)
  rw [hnorm, mul_one] at hbound
  change |data.momentumCovector (surface.map point) (normal.value point)| ≤
    ‖data.momentumCovector (surface.map point)‖ at hbound
  have henergy : ‖data.momentumCovector (surface.map point)‖ ≤
      data.intrinsicEnergyDensity (surface.map point) := by
    change Real.sqrt (‖data.momentumCovector (surface.map point)‖ ^ 2) ≤ _ at hdominant
    rw [Real.sqrt_sq (norm_nonneg (data.momentumCovector (surface.map point)))] at hdominant
    exact hdominant
  have habsolute := hbound.trans henergy
  cases sign <;> simp only [HorizonSign.factor, one_mul, neg_one_mul] <;>
    have hleft := (abs_le.mp habsolute).1 <;>
    have hright := (abs_le.mp habsolute).2 <;> linarith

theorem stabilityPotential_le_gaussCurvature (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S)
    (hdominant : data.intrinsicDominantEnergyAt (surface.map point)) :
    normal.stabilityPotential sign point ≤ surface.gaussCurvature data point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have henergy := normal.energy_add_signedMomentum_nonneg sign point hdominant
  have hnorm := MetricContraction.normSq_nonneg (normal.nullSecondFundamentalForm sign point)
  unfold stabilityPotential
  linarith

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
