import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleFlat
import JSPPenrose.QuadraticCoordinateGeometry
import JSPPenrose.CoordinateLaplacian

/-! The quadratic distance function has the Euclidean metric as its Hessian up to the boundary. -/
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

open FiberBundle
set_option synthInstance.maxHeartbeats 120000

def f (t : X) : ℝ := quadraticRadius (B.x t)

theorem fReg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ B.f :=
  quadraticRadius_contDiff.contMDiff.comp B.regular

theorem df (p : X) (v : SpatialTangent p) : δ B.f p v = ⟪B.x p, δ B.x p v⟫ := by
  change δ (quadraticRadius ∘ B.x) p v = _
  rw [mvfderiv_comp _ (quadraticRadius_contDiff.contMDiff.mdifferentiable (by simp) _)
    (B.regular.mdifferentiable (by simp) _),mvfderiv_eq_fderiv,
    (hasFDerivAt_quadraticRadius _).fderiv]
  rfl

theorem fBasis (hy : y ∈ B.e.chart.target) (i j : SpatialIndex) :
    B.flat.hessianTensor B.f (B.e.chart.symm y)
      (B.e.coordinateBasis hy i) (B.e.coordinateBasis hy j) =
    B.flat.metric.inner (B.e.chart.symm y)
      (B.e.coordinateBasis hy i) (B.e.coordinateBasis hy j) := by
  have hδ := congrArg (fun A : CovariantTensor => A i j) (B.flatCoords hy)
  have ff : B.f ∘ B.e.chart.symm =ᶠ[𝓝 y] quadraticRadius := by
    filter_upwards [B.e.chart.open_target.mem_nhds hy] with z hz
    simp only [Function.comp_apply, f, B.invX hz]
  rw [B.e.coordinateBasis_apply,B.e.coordinateBasis_apply]
  refine Eq.trans ?_ hδ.symm
  rw [← B.e.coordinateVector_in_chart i hy,← B.e.coordinateVector_in_chart j hy,
    B.e.hessianTensor_eq_coordinates B.flat B.f B.fReg _ _ hy,
    coordinateHessian_eq_of_eventuallyEq _ ff,coordinateHessian_quadraticRadius]
  simp [coordinateChristoffel_congr (B.flat_germ hy)]

theorem fHessInterior (hp : p ∈ B.e.chart.source) :
    B.flat.hessianTensor B.f p = B.flat.metric.inner p := by
  rw [← B.e.chart.left_inv hp]
  let b := B.e.coordinateBasis (B.e.chart.map_source hp)
  ext v w
  rw [← b.sum_repr v,← b.sum_repr w]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,b,B.fBasis]

theorem fHess (hp : p ∈ B.C) : B.flat.hessianTensor B.f p = B.flat.metric.inner p := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.flat.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨B.flat.metric.inner,B.flat.metric.contMDiff,fun _ _ _ => rfl⟩
  have : (𝓝[B.e.chart.source] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (B.toClosure hp)
  ext v w
  have ex (v : SpatialTangent p) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint z (extend SpatialPoint v z)) p :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint v
  have h₁ := (B.flat.hessianTensor_pairing_smooth (B.fReg p) (ex v) (ex w)).continuousAt
  have h₂ : ContinuousAt (fun t => B.flat.metric.inner t
      (extend SpatialPoint v t) (extend SpatialPoint w t)) p :=
    ((ex v).inner_bundle (ex w)).continuousAt
  have he := tendsto_nhds_unique_of_eventuallyEq
    (h₁.continuousWithinAt (s:=B.e.chart.source)) h₂.continuousWithinAt
    (by filter_upwards [self_mem_nhdsWithin] with t ht; rw [B.fHessInterior ht])
  simpa only [extend_apply_self] using he

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
