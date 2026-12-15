import JSPPenrose.KIDSeamBracket

/-! Boundary connection projection, adapted from SurfaceConnectionProjection with the chart-free bracket identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.KIDSeam
open SmoothFlow Twist Moments RestCorrection EmbeddedSurface SmoothInitialData FiberBundle
open scoped RealInnerProductSpace
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M} {x : M} {f : M → ℝ}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

theorem tangent_pairing (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {point : S}
    (first second test : SurfaceVectorField S)
    (ambientFirst ambientSecond ambientTest : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientTest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientTest x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (htestEqual : ∀ᶠ other in 𝓝 point,
      ambientTest (surface.map other) = surface.differential other (test other)) :
    data.metric.inner (surface.map point)
        (data.connection ambientSecond (surface.map point) (ambientFirst (surface.map point)))
        (ambientTest (surface.map point)) =
      surface.inducedMetric data point
        (surface.surfaceConnection data second point (first point)) (test point) := by
  rw [data.connection_pairing_eq_koszul
      (hambientFirst.mdifferentiableAt (by simp)) (hambientSecond.mdifferentiableAt (by simp))
      (hambientTest.mdifferentiableAt (by simp)),
    surface.surfaceConnection_pairing_eq_koszul data
      (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
      (htest.mdifferentiableAt (by simp))]
  unfold SmoothInitialData.koszulExpression surfaceKoszulExpression
  rw [surface.metricDerivative_of_tangent_extensions data first second test
      ambientFirst ambientSecond ambientTest hambientSecond hambientTest
      hfirstEqual.self_of_nhds hsecondEqual htestEqual,
    surface.metricDerivative_of_tangent_extensions data second test first
      ambientSecond ambientTest ambientFirst hambientTest hambientFirst
      hsecondEqual.self_of_nhds htestEqual hfirstEqual,
    surface.metricDerivative_of_tangent_extensions data test first second
      ambientTest ambientFirst ambientSecond hambientFirst hambientSecond
      htestEqual.self_of_nhds hfirstEqual hsecondEqual,
    tangent_bracket surface data first test ambientFirst ambientTest
      hfirst htest hambientFirst hambientTest hfirstEqual htestEqual,
    tangent_bracket surface data second first ambientSecond ambientFirst
      hsecond hfirst hambientSecond hambientFirst hsecondEqual hfirstEqual,
    tangent_bracket surface data test second ambientTest ambientSecond
      htest hsecond hambientTest hambientSecond htestEqual hsecondEqual,
    hfirstEqual.self_of_nhds, hsecondEqual.self_of_nhds, htestEqual.self_of_nhds]
  rfl

theorem tangent_projection (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {point : S}
    (first second : SurfaceVectorField S) (ambientFirst ambientSecond : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other)) :
    surface.surfaceConnection data second point (first point) =
      surface.tangentAdjoint data point
        (data.connection ambientSecond (surface.map point) (ambientFirst (surface.map point))) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro testVector
  let test := extend SurfacePoint testVector
  have htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point :=
    contMDiffAt_extend (𝓡 2) SurfacePoint testVector
  obtain ⟨ambientTest, hambientTest, htestEqual⟩ :=
    surface.exists_smooth_tangent_extension point test htest
  have hequal := tangent_pairing surface data
    first second test ambientFirst ambientSecond ambientTest
    hfirst hsecond (htest.of_le (by simp)) hambientFirst hambientSecond
    (hambientTest.of_le (by simp))
    hfirstEqual hsecondEqual htestEqual
  rw [htestEqual.self_of_nhds, show test point = testVector from extend_apply_self _ _] at hequal
  change surface.inducedMetric data point
    (surface.surfaceConnection data second point (first point)) testVector =
    surface.inducedMetric data point
      (surface.tangentAdjoint data point
        (data.connection ambientSecond (surface.map point) (ambientFirst (surface.map point)))) testVector
  rw [surface.tangentAdjoint_pairing]
  exact hequal.symm

theorem tangent_connection
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) {point : S}
    (first second : SurfaceVectorField S) (ambientFirst ambientSecond : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other)) :
    data.connection ambientSecond (surface.map point) (ambientFirst (surface.map point)) =
      surface.differential point (surface.surfaceConnection data second point (first point)) -
        normal.secondFundamentalForm point (first point) (second point) • normal.value point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hprojection := tangent_projection surface data
    first second ambientFirst ambientSecond hfirst hsecond hambientFirst hambientSecond
    hfirstEqual hsecondEqual
  have htangent : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (normal.value other) (ambientSecond (surface.map other)) = 0 := by
    filter_upwards [hsecondEqual] with other hother
    rw [hother]
    exact (normal.isUnitNormal other).2 (second other)
  have hnormal := normal.normalComponent_connection_of_tangent point ambientSecond
    (hambientSecond.mdifferentiableAt (by simp)) htangent (first point) (second point)
    hsecondEqual.self_of_nhds
  change inner ℝ (normal.value point)
      (data.connection ambientSecond (surface.map point)
        (surface.differential point (first point))) =
    -normal.secondFundamentalForm point (first point) (second point) at hnormal
  rw [hfirstEqual.self_of_nhds] at hprojection ⊢
  rw [hprojection]
  change _ = ((surface.differential point).comp (surface.tangentAdjoint data point))
    (data.connection ambientSecond (surface.map point) (surface.differential point (first point))) - _
  rw [surface.differential_tangentAdjoint data point (normal.isUnitNormal point),
    MetricContraction.normalProjection_apply, hnormal, neg_smul]
  abel


end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
