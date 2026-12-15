import JSPPenrose.AMExampleEnd

/-! Local pullbacks of the Euclidean metric. Smoothness only requires the chart germ at the point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Joined

open SmoothMetricPullback
section Local
variable {E F H G N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]

theorem tensor_smooth_at
    (field : (point : P) → TangentSpace J point →L[ℝ] TangentSpace J point →L[ℝ] ℝ)
    (hfield : ContMDiff J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) point (field point)))
    (map : N → P) (center : N) (hmap : ContMDiffAt I J ∞ map center) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) point (tensor (I := I) field map point)) center := by
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  let metricCoordinates := fun point =>
    ContinuousLinearMap.inCoordinates F (TangentSpace J : P → Type _)
      (F →L[ℝ] ℝ) (fun target : P => TangentSpace J target →L[ℝ] ℝ)
      (map center) (map point) (map center) (map point) (field (map point))
  let differentialCoordinates := inTangentCoordinates I J id map (mfderiv I J map) center
  have hmetric : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ metricCoordinates center := by
    have h := (contMDiffAt_hom_bundle _).mp (hfield (map center))
    exact h.2.comp center hmap
  have hdifferential : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ differentialCoordinates center :=
    hmap.mfderiv_const (m := ∞) (by simp)
  have hcoordinates : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun point => (metricCoordinates point).bilinearComp
        (differentialCoordinates point) (differentialCoordinates point)) center := by
    apply contMDiffAt_bilinear_of_evaluations
    intro first second
    exact (hmetric.clm_apply (hdifferential.clm_apply contMDiffAt_const)).clm_apply
      (hdifferential.clm_apply contMDiffAt_const)
  apply hcoordinates.congr_of_eventuallyEq
  have hsource : ∀ᶠ point in 𝓝 center,
      point ∈ (trivializationAt E (TangentSpace I : N → Type _) center).baseSet :=
    (trivializationAt E (TangentSpace I : N → Type _) center).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _)
  have htarget : ∀ᶠ point in 𝓝 center, map point ∈
      (trivializationAt F (TangentSpace J : P → Type _) (map center)).baseSet :=
    hmap.continuousAt
      ((trivializationAt F (TangentSpace J : P → Type _) (map center)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hsource, htarget] with point hpoint himage
  exact tensor_inCoordinates field map center point hpoint himage

end Local

section Metric
variable {X : Type*} [TopologicalSpace X] [ChartedSpace H₃ X] [IsManifold I₃ ∞ X]

def euclideanMetric (u : X → X → V)
    (hu : ∀ p, ContMDiffAt I₃ Iₑ ∞ (u p) p)
    (hi : ∀ p, Function.Injective (δ (u p) p))
    (he : ∀ p, ∀ᶠ q in 𝓝 p, δ (u q) q = δ (u p) q) :
    ContMDiffRiemannianMetric I₃ ∞ V (TangentSpace I₃ : X → Type) where
  inner p := form Solid.euclidean (u p) p
  symm _ _ _ := Solid.euclidean.symm _ _ _
  pos p v hv := Solid.euclidean.pos _ _ (by
    intro hzero
    exact hv (hi p (by rw [map_zero]; exact hzero)))
  isVonNBounded p := form_isVonNBounded Solid.euclidean (u p) p (hi p)
  contMDiff p := by
    apply (tensor_smooth_at Solid.euclidean.inner Solid.euclidean.contMDiff
      (u p) p (hu p)).congr_of_eventuallyEq
    filter_upwards [he p] with q hq
    congr 1
    ext a b
    change ⟪δ (u q) q a, δ (u q) q b⟫ = ⟪δ (u p) q a, δ (u p) q b⟫
    rw [hq]

theorem chart_coordinates (c : SmoothCoordinateChart X)
    (D : SmoothInitialData X) (h : ∀ p ∈ c.chart.source, ∀ v w : SpatialTangent p,
      D.metric.inner p v w = ⟪δ c.chart p v, δ c.chart p w⟫) :
    ∀ y ∈ c.chart.target, c.metricInCoordinates D y = 1 := by
  intro y hy
  have he (v : V) : δ c.chart (c.chart.symm y) (c.inverseDifferential y v) = v :=
    congrArg (fun f => f v) (c.chart_differentiable.comp_symm_deriv hy)
  ext i j
  rw [SmoothCoordinateChart.metricInCoordinates, h _ (c.chart.map_target hy),he,he]
  simp [spatialDirection, Matrix.one_apply, EuclideanSpace.inner_single_left,Pi.single_apply,eq_comm]

theorem chart_injective (c : SmoothCoordinateChart X)
    {p : X} (hp : p ∈ c.chart.source) : Function.Injective (δ c.chart p) := by
  have hleft : Function.LeftInverse (c.inverseDifferential (c.chart p)) (δ c.chart p) :=
    fun v => congrArg (fun f => f v) (c.chart_differentiable.symm_comp_deriv hp)
  exact hleft.injective

theorem chart_interior (c : SmoothCoordinateChart X)
    {p : X} (hp : p ∈ c.chart.source) : (I₃).IsInteriorPoint p := by
  have h : IsLocalDiffeomorphAt I₃ Iₑ ∞ c.chart p :=
    ⟨⟨c.chart.toPartialEquiv,c.chart.open_source,c.chart.open_target,
      c.chart_smooth,c.inverse_smooth⟩,hp,fun _ _ => rfl⟩
  exact (h.isInteriorPoint_iff (by simp)).mpr BoundarylessManifold.isInteriorPoint

end Metric

end Joined

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
