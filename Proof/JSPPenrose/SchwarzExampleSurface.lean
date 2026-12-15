import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleHarmonic
import JSPPenrose.SchwarzExampleMaximum
import JSPPenrose.TimeMomentumCost
import JSPPenrose.KIDSeamLaplacian

/-! Restriction to tangent planes at a critical point of the radial function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

set_option synthInstance.maxHeartbeats 130000

theorem tangential (hp : p ∈ B.C) (v : SpatialTangent p) (hv : δ B.f p v = 0) :
    B.d.hessianTensor B.f p v v =
      ((‖B.x p‖ - 1) / (‖B.x p‖ + 1)) * B.flat.metric.inner p v v := by
  have hu : B.flat.gradient B.u p = B.w p • B.flat.gradient B.f p := congrFun B.uGradient p
  rw [d,B.flat.conformal_hessianTensor _ _ _ (B.fReg p),B.fHess hp,
    hu, map_smul, smul_eq_mul,B.normGrad hp,hv]
  have := B.pos p
  unfold w u
  field_simp
  <;> ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {Y : EmbeddedSurface X S}

theorem expansion (N : Y.UnitNormalField B.d) (s : HorizonSign) (p : S) :
    N.nullExpansion s p = N.meanCurvature p := by
  rw [EmbeddedSurface.UnitNormalField.nullExpansion, JSPPenrose.nullExpansion,
    Y.tangentialTrace_eq,
    show B.d.intrinsicTrace B.d.secondFundamentalForm (Y.map p) = 0 from zero_tensor_trace B.K _, B.K]
  simp

theorem radiusCritical {p : S} (hm : IsLocalMax (B.f ∘ Y.map) p) (v : SurfaceTangent p) :
    δ B.f (Y.map p) (Y.differential p v) = 0 := by
  have hs := B.fReg.comp Y.smoothEmbedding.contMDiff
  have h := (maxJet hs hm v).1
  rw [mvfderiv_comp _ (B.fReg.mdifferentiable (by simp) _)
    (Y.smoothEmbedding.contMDiff.mdifferentiable (by simp) p)] at h
  exact h

theorem maxNormal (N : Y.UnitNormalField B.d) {p : S} (hp : Y.map p ∈ B.C)
    (hm : IsLocalMax (B.f ∘ Y.map) p) :
    δ B.f (Y.map p) (N.value p) ≠ 0 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.d.metric.toRiemannianMetric⟩
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric B.d).toRiemannianMetric⟩
  let b : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent p) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent p)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨a,h0,h1,h2⟩ := Y.exists_normal_adapted_basis B.d p (N.value p) (N.isUnitNormal p) b
  intro hz
  have hzero (v : SpatialTangent (Y.map p)) : δ B.f (Y.map p) v = 0 := by
    rw [← a.sum_repr v, map_sum,Fin.sum_univ_three,h0,h1,h2]
    simp only [map_smul,smul_eq_mul,hz,B.radiusCritical (Y:=Y) hm, mul_zero, add_zero]
  have h := B.normGrad hp
  rw [hzero] at h
  exact (sq_pos_of_pos (B.pos (Y.map p))).ne h

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
