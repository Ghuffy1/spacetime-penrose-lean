module

public import JSPPenrose.SurfaceConnectionProjection
public import JSPPenrose.SurfaceCurvatureSymmetry
public import JSPPenrose.InteriorEllipticChart

/-!
The Gauss equation for the actual induced metric and ambient metric.
The proof differentiates the already established connection pairing and
uses the orthogonal tangential-normal decomposition twice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem connectionPairing_derivative_of_tangent_extensions (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (direction first second test : SurfaceVectorField S)
    (ambientDirection ambientFirst ambientSecond ambientTest : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientTest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientTest x)) (surface.map point))
    (hdirectionValue : ambientDirection (surface.map point) =
      surface.differential point (direction point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (htestEqual : ∀ᶠ other in 𝓝 point,
      ambientTest (surface.map other) = surface.differential other (test other)) :
    mvfderiv (I := 𝓡∂ 3)
      (fun x => data.metric.inner x (data.connection ambientSecond x (ambientFirst x)) (ambientTest x))
      (surface.map point) (ambientDirection (surface.map point)) =
    mvfderiv (I := 𝓡 2)
      (fun x => surface.inducedMetric data x (surface.surfaceConnection data second x (first x)) (test x))
      point (direction point) := by
  have hsmooth := data.connection_pairing_smooth hambientFirst hambientSecond hambientTest
  rw [surface.scalarDerivative_of_tangent_extension
    (hsmooth.mdifferentiableAt (by simp)) direction ambientDirection hdirectionValue]
  have hfirstNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hfirst.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hsecondNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hsecond.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have htestNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (htest.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hambientFirstNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hambientFirst.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hambientSecondNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hambientSecond.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hambientTestNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hambientTest.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  have hmap : ContinuousAt surface.map point :=
    surface.smoothEmbedding.contMDiff.continuous.continuousAt
  have hequal : ((fun x => data.metric.inner x
      (data.connection ambientSecond x (ambientFirst x)) (ambientTest x)) ∘ surface.map)
      =ᶠ[𝓝 point]
        (fun x => surface.inducedMetric data x
          (surface.surfaceConnection data second x (first x)) (test x)) := by
    filter_upwards [hfirstNear, hsecondNear, htestNear,
      hmap.eventually hambientFirstNear, hmap.eventually hambientSecondNear,
      hmap.eventually hambientTestNear,
      hmap.preimage_mem_nhds (chart.chart.open_source.mem_nhds hpoint),
      hfirstEqual.eventually_nhds, hsecondEqual.eventually_nhds, htestEqual.eventually_nhds]
      with other hfirstOther hsecondOther htestOther hA hB hC hchart hEqA hEqB hEqC
    exact surface.surfaceConnection_pairing_of_tangent_extensions data chart hchart
      first second test ambientFirst ambientSecond ambientTest
      hfirstOther hsecondOther htestOther hA hB hC hEqA hEqB hEqC
  exact congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative (direction point))
    hequal.mfderiv_eq

theorem UnitNormalField.connection_pairing_decomposition
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (first second third fourth : SurfaceVectorField S)
    (ambientFirst ambientSecond ambientThird ambientFourth : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hthird : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (third x)) point)
    (hfourth : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (fourth x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientThird : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientThird x)) (surface.map point))
    (hambientFourth : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFourth x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (hthirdEqual : ∀ᶠ other in 𝓝 point,
      ambientThird (surface.map other) = surface.differential other (third other))
    (hfourthEqual : ∀ᶠ other in 𝓝 point,
      ambientFourth (surface.map other) = surface.differential other (fourth other)) :
    data.metric.inner (surface.map point)
      (data.connection ambientSecond (surface.map point) (ambientFirst (surface.map point)))
      (data.connection ambientFourth (surface.map point) (ambientThird (surface.map point))) =
      surface.inducedMetric data point
        (surface.surfaceConnection data second point (first point))
        (surface.surfaceConnection data fourth point (third point)) +
      normal.secondFundamentalForm point (first point) (second point) *
        normal.secondFundamentalForm point (third point) (fourth point) := by
  rw [normal.ambientConnection_eq_tangent_sub_normal chart hpoint first second
      ambientFirst ambientSecond hfirst hsecond hambientFirst hambientSecond hfirstEqual hsecondEqual,
    normal.ambientConnection_eq_tangent_sub_normal chart hpoint third fourth
      ambientThird ambientFourth hthird hfourth hambientThird hambientFourth hthirdEqual hfourthEqual]
  simp only [map_sub, ContinuousLinearMap.sub_apply, map_smul, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  rw [(normal.isUnitNormal point).2 _,
    data.metric.symm (surface.map point)
      (surface.differential point (surface.surfaceConnection data second point (first point)))
      (normal.value point), (normal.isUnitNormal point).2 _, (normal.isUnitNormal point).1]
  change (surface.inducedMetric data point
      (surface.surfaceConnection data second point (first point))
      (surface.surfaceConnection data fourth point (third point)) -
      normal.secondFundamentalForm point (first point) (second point) * 0) -
      normal.secondFundamentalForm point (third point) (fourth point) *
        (0 - normal.secondFundamentalForm point (first point) (second point) * 1) = _
  ring

theorem connection_pairing_tangent_direction (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (direction : SurfaceTangent point) (second test : SurfaceVectorField S)
    (ambientSecond ambientTest : SpatialVectorField M)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent 1
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point)
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientTest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientTest x)) (surface.map point))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (htestEqual : ∀ᶠ other in 𝓝 point,
      ambientTest (surface.map other) = surface.differential other (test other)) :
    data.metric.inner (surface.map point)
      (data.connection ambientSecond (surface.map point) (surface.differential point direction))
      (ambientTest (surface.map point)) =
      surface.inducedMetric data point
        (surface.surfaceConnection data second point direction) (test point) := by
  let first := extend SurfacePoint direction
  have hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point :=
    contMDiffAt_extend (𝓡 2) SurfacePoint direction
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point first hfirst
  have h := surface.surfaceConnection_pairing_of_tangent_extensions data chart hpoint
    first second test ambientFirst ambientSecond ambientTest
    (hfirst.of_le (by simp)) hsecond htest (hambientFirst.of_le (by simp))
    hambientSecond hambientTest hfirstEqual hsecondEqual htestEqual
  rw [hfirstEqual.self_of_nhds, show first point = direction from extend_apply_self _ _] at h
  exact h

theorem UnitNormalField.secondConnection_pairing
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (first second third test : SurfaceVectorField S)
    (ambientFirst ambientSecond ambientThird ambientTest : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hthird : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (third x)) point)
    (htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientThird : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientThird x)) (surface.map point))
    (hambientTest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientTest x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (hthirdEqual : ∀ᶠ other in 𝓝 point,
      ambientThird (surface.map other) = surface.differential other (third other))
    (htestEqual : ∀ᶠ other in 𝓝 point,
      ambientTest (surface.map other) = surface.differential other (test other)) :
    data.metric.inner (surface.map point)
      (data.connection (data.covariantDerivative ambientSecond ambientThird)
        (surface.map point) (ambientFirst (surface.map point)))
      (ambientTest (surface.map point)) =
      surface.inducedMetric data point
        (surface.surfaceConnection data (surface.surfaceCovariantDerivative data second third)
          point (first point)) (test point) -
        normal.secondFundamentalForm point (second point) (third point) *
          normal.secondFundamentalForm point (first point) (test point) := by
  let ambientInner := data.covariantDerivative ambientSecond ambientThird
  let surfaceInner := surface.surfaceCovariantDerivative data second third
  have hinnerAmbient := data.connection_apply_smooth hambientSecond hambientThird
  have hinnerSurface := surface.surfaceConnection_apply_smoothAt data hsecond hthird
  have hmetricAmbient := data.connection_metricDerivative_zero
    (ambientFirst (surface.map point))
    (hinnerAmbient.mdifferentiableAt (by simp)) (hambientTest.mdifferentiableAt (by simp))
  have hmetricSurface := surface.surfaceConnection_metricDerivative data (first point)
    (hinnerSurface.mdifferentiableAt (by simp)) (htest.mdifferentiableAt (by simp))
  have hderivative := surface.connectionPairing_derivative_of_tangent_extensions data chart hpoint
    first second third test ambientFirst ambientSecond ambientThird ambientTest
    hsecond hthird htest hambientSecond hambientThird hambientTest
    hfirstEqual.self_of_nhds hsecondEqual hthirdEqual htestEqual
  have hcross := normal.connection_pairing_decomposition chart hpoint second third first test
    ambientSecond ambientThird ambientFirst ambientTest
    (hsecond.of_le (by simp)) (hthird.of_le (by simp))
    (hfirst.of_le (by simp)) (htest.of_le (by simp))
    (hambientSecond.of_le (by simp)) (hambientThird.of_le (by simp))
    (hambientFirst.of_le (by simp)) (hambientTest.of_le (by simp))
    hsecondEqual hthirdEqual hfirstEqual htestEqual
  unfold SmoothInitialData.tensorDerivativeOnFields at hmetricAmbient
  change mvfderiv (I := 𝓡∂ 3)
      (fun x => data.metric.inner x
        (data.connection ambientThird x (ambientSecond x)) (ambientTest x))
      (surface.map point) (ambientFirst (surface.map point)) -
    data.metric.inner (surface.map point)
      (data.connection (data.covariantDerivative ambientSecond ambientThird)
        (surface.map point) (ambientFirst (surface.map point)))
      (ambientTest (surface.map point)) -
    data.metric.inner (surface.map point)
      (data.connection ambientThird (surface.map point) (ambientSecond (surface.map point)))
      (data.connection ambientTest (surface.map point) (ambientFirst (surface.map point))) = 0
    at hmetricAmbient
  change mvfderiv (I := 𝓡 2)
      (fun x => surface.inducedMetric data x
        (surface.surfaceConnection data third x (second x)) (test x)) point (first point) =
    surface.inducedMetric data point
      (surface.surfaceConnection data (surface.surfaceCovariantDerivative data second third)
        point (first point)) (test point) +
    surface.inducedMetric data point
      (surface.surfaceConnection data third point (second point))
      (surface.surfaceConnection data test point (first point)) at hmetricSurface
  rw [hderivative, hcross, hmetricSurface] at hmetricAmbient
  linarith

theorem UnitNormalField.gauss_equation_on_fields
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (first second third test : SurfaceVectorField S)
    (ambientFirst ambientSecond ambientThird ambientTest : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point)
    (hthird : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (third x)) point)
    (htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point)
    (hambientFirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hambientSecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hambientThird : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientThird x)) (surface.map point))
    (hambientTest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientTest x)) (surface.map point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other))
    (hthirdEqual : ∀ᶠ other in 𝓝 point,
      ambientThird (surface.map other) = surface.differential other (third other))
    (htestEqual : ∀ᶠ other in 𝓝 point,
      ambientTest (surface.map other) = surface.differential other (test other)) :
    surface.inducedMetric data point
      (surface.surfaceRiemannTensor data point (first point) (second point) (third point))
      (test point) =
      data.metric.inner (surface.map point)
        (data.riemannTensor (surface.map point)
          (ambientFirst (surface.map point)) (ambientSecond (surface.map point))
          (ambientThird (surface.map point))) (ambientTest (surface.map point)) +
      normal.secondFundamentalForm point (second point) (third point) *
        normal.secondFundamentalForm point (first point) (test point) -
      normal.secondFundamentalForm point (first point) (third point) *
        normal.secondFundamentalForm point (second point) (test point) := by
  have hfirstSecond := normal.secondConnection_pairing chart hpoint first second third test
    ambientFirst ambientSecond ambientThird ambientTest hfirst hsecond hthird htest
    hambientFirst hambientSecond hambientThird hambientTest
    hfirstEqual hsecondEqual hthirdEqual htestEqual
  have hsecondFirst := normal.secondConnection_pairing chart hpoint second first third test
    ambientSecond ambientFirst ambientThird ambientTest hsecond hfirst hthird htest
    hambientSecond hambientFirst hambientThird hambientTest
    hsecondEqual hfirstEqual hthirdEqual htestEqual
  have hbracket := surface.bracket_of_tangent_extensions chart hpoint first second
    ambientFirst ambientSecond (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
    (hambientFirst.of_le (by simp)) (hambientSecond.of_le (by simp)) hfirstEqual hsecondEqual
  have hbracketPairing := surface.connection_pairing_tangent_direction data chart hpoint
    (VectorField.mlieBracket (𝓡 2) first second point) third test ambientThird ambientTest
    (hthird.of_le (by simp)) (htest.of_le (by simp))
    (hambientThird.of_le (by simp)) (hambientTest.of_le (by simp)) hthirdEqual htestEqual
  rw [surface.surfaceRiemannTensor_eq data hfirst hsecond hthird,
    data.riemannTensor_eq hambientFirst hambientSecond hambientThird]
  simp only [surfaceCurvatureOnFields, surfaceCovariantDerivative,
    SmoothInitialData.curvatureOnFields, SmoothInitialData.covariantDerivative,
    Pi.sub_apply, map_sub, ContinuousLinearMap.sub_apply]
  change surface.inducedMetric data point
      (surface.surfaceConnection data (surface.surfaceCovariantDerivative data second third)
        point (first point)) (test point) -
    surface.inducedMetric data point
      (surface.surfaceConnection data (surface.surfaceCovariantDerivative data first third)
        point (second point)) (test point) -
    surface.inducedMetric data point
      (surface.surfaceConnection data third point (VectorField.mlieBracket (𝓡 2) first second point))
      (test point) = _
  rw [hbracket, hbracketPairing, hfirstSecond, hsecondFirst]
  ring

theorem UnitNormalField.gauss_equation
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (first second third test : SurfaceTangent point) :
    surface.inducedMetric data point (surface.surfaceRiemannTensor data point first second third) test =
      data.metric.inner (surface.map point)
        (data.riemannTensor (surface.map point) (surface.differential point first)
          (surface.differential point second) (surface.differential point third))
        (surface.differential point test) +
      normal.secondFundamentalForm point second third * normal.secondFundamentalForm point first test -
      normal.secondFundamentalForm point first third * normal.secondFundamentalForm point second test := by
  let firstField := extend SurfacePoint first
  let secondField := extend SurfacePoint second
  let thirdField := extend SurfacePoint third
  let testField := extend SurfacePoint test
  have hfirst := contMDiffAt_extend (𝓡 2) SurfacePoint first (k := ∞)
  have hsecond := contMDiffAt_extend (𝓡 2) SurfacePoint second (k := ∞)
  have hthird := contMDiffAt_extend (𝓡 2) SurfacePoint third (k := ∞)
  have htest := contMDiffAt_extend (𝓡 2) SurfacePoint test (k := ∞)
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point firstField hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point secondField hsecond
  obtain ⟨ambientThird, hambientThird, hthirdEqual⟩ :=
    surface.exists_smooth_tangent_extension point thirdField hthird
  obtain ⟨ambientTest, hambientTest, htestEqual⟩ :=
    surface.exists_smooth_tangent_extension point testField htest
  have h := normal.gauss_equation_on_fields chart hpoint firstField secondField thirdField testField
    ambientFirst ambientSecond ambientThird ambientTest hfirst hsecond hthird htest
    hambientFirst hambientSecond hambientThird hambientTest
    hfirstEqual hsecondEqual hthirdEqual htestEqual
  rw [hfirstEqual.self_of_nhds, hsecondEqual.self_of_nhds,
    hthirdEqual.self_of_nhds, htestEqual.self_of_nhds] at h
  simpa only [firstField, secondField, thirdField, testField, extend_apply_self] using h

theorem UnitNormalField.gauss_equation_at_interior
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (point : S)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (first second third test : SurfaceTangent point) :
    surface.inducedMetric data point (surface.surfaceRiemannTensor data point first second third) test =
      data.metric.inner (surface.map point)
        (data.riemannTensor (surface.map point) (surface.differential point first)
          (surface.differential point second) (surface.differential point third))
        (surface.differential point test) +
      normal.secondFundamentalForm point second third * normal.secondFundamentalForm point first test -
      normal.secondFundamentalForm point first third * normal.secondFundamentalForm point second test :=
  normal.gauss_equation (interiorSmoothCoordinateChart (surface.map point))
    (mem_interiorSmoothCoordinateChart_source hinterior) first second third test

theorem UnitNormalField.gaussCurvature_eq_sectional_plus_secondFundamentalForm
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      surface.gaussCurvature data point =
        data.metric.inner (surface.map point) (surface.differential point (basis 0))
          (data.riemannTensor (surface.map point) (surface.differential point (basis 0))
            (surface.differential point (basis 1)) (surface.differential point (basis 1))) +
        normal.secondFundamentalForm point (basis 0) (basis 0) *
          normal.secondFundamentalForm point (basis 1) (basis 1) -
        (normal.secondFundamentalForm point (basis 0) (basis 1)) ^ 2 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  rw [surface.gaussCurvature_eq_sectional data point basis,
    surface.inducedMetric_symmetric data point (basis 0)
      (surface.surfaceRiemannTensor data point (basis 0) (basis 1) (basis 1)),
    normal.gauss_equation chart hpoint (basis 0) (basis 1) (basis 1) (basis 0),
    normal.secondFundamentalForm_symmetric chart hpoint (basis 1) (basis 0),
    data.metric.symm (surface.map point)
      (data.riemannTensor (surface.map point) (surface.differential point (basis 0))
        (surface.differential point (basis 1)) (surface.differential point (basis 1)))
      (surface.differential point (basis 0))]
  ring

end

end JSPPenrose.EmbeddedSurface
