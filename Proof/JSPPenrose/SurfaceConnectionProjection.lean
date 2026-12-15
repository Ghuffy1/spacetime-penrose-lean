module

public import JSPPenrose.SurfaceAmbientExtension
public import JSPPenrose.SurfaceSecondFundamentalForm
public import JSPPenrose.ManifoldLieDerivative
public import JSPPenrose.CoordinateFrame

/-!
The ambient Levi-Civita derivative of a tangent extension has tangential
part equal to the Levi-Civita connection of the actual induced metric.
The normal part is the negative second fundamental form.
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

theorem scalarDerivative_of_tangent_extension (surface : EmbeddedSurface M S)
    {point : S} {function : M → ℝ}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (surface.map point))
    (field : SurfaceVectorField S) (extension : SpatialVectorField M)
    (hequal : extension (surface.map point) = surface.differential point (field point)) :
    mvfderiv (I := 𝓡∂ 3) function (surface.map point) (extension (surface.map point)) =
      mvfderiv (I := 𝓡 2) (function ∘ surface.map) point (field point) := by
  have hchain := mvfderiv_comp_apply point hfunction
    (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp)) (field point)
  rw [hequal]
  exact hchain.symm

theorem secondScalarDerivative_of_tangent_extensions (surface : EmbeddedSurface M S)
    {point : S} (function : M → ℝ)
    (first second : SurfaceVectorField S) (ambientFirst ambientSecond : SpatialVectorField M)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (surface.map point))
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hfirstValue : ambientFirst (surface.map point) = surface.differential point (first point))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other)) :
    mvfderiv (I := 𝓡∂ 3)
        (fun x => mvfderiv (I := 𝓡∂ 3) function x (ambientSecond x))
        (surface.map point) (ambientFirst (surface.map point)) =
      mvfderiv (I := 𝓡 2)
        (fun other => mvfderiv (I := 𝓡 2) (function ∘ surface.map) other (second other))
        point (first point) := by
  have hderivative := hfunction.mvfderiv (m := 1) hsecond (by norm_num)
  rw [surface.scalarDerivative_of_tangent_extension
    (hderivative.mdifferentiableAt (by norm_num)) first ambientFirst hfirstValue]
  have hnear : ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function x :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hfunction.of_le (by simp))
  have hequal : ((fun x => mvfderiv (I := 𝓡∂ 3) function x (ambientSecond x)) ∘ surface.map)
      =ᶠ[𝓝 point]
        (fun other => mvfderiv (I := 𝓡 2) (function ∘ surface.map) other (second other)) := by
    filter_upwards [hsecondEqual, surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hnear]
      with other hext hsmooth
    exact surface.scalarDerivative_of_tangent_extension
      (hsmooth.mdifferentiableAt (by simp)) second ambientSecond hext
  exact congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative (first point))
    hequal.mfderiv_eq

theorem bracket_of_tangent_extensions (surface : EmbeddedSurface M S)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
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
    VectorField.mlieBracket (𝓡∂ 3) ambientFirst ambientSecond (surface.map point) =
      surface.differential point (VectorField.mlieBracket (𝓡 2) first second point) := by
  apply chart.chart_differentiable.mfderiv_injective hpoint
  change @Eq SpatialPoint _ _
  ext index
  let coordinate : M → ℝ := fun x => chart.chart x index
  have hcoordinate : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coordinate (surface.map point) :=
    (EuclideanSpace.proj index).contDiff.contMDiff.contMDiffAt.comp (surface.map point)
      (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hpoint))
  have hscalar := chart.scalarLieBracket_apply hpoint coordinate ambientFirst ambientSecond
    (hcoordinate.of_le (by simp)) hambientFirst hambientSecond
  rw [surface.secondScalarDerivative_of_tangent_extensions coordinate first second
      ambientFirst ambientSecond (hcoordinate.of_le (by simp)) hambientSecond hfirstEqual.self_of_nhds hsecondEqual,
    surface.secondScalarDerivative_of_tangent_extensions coordinate second first
      ambientSecond ambientFirst (hcoordinate.of_le (by simp)) hambientFirst hsecondEqual.self_of_nhds hfirstEqual]
    at hscalar
  have hsurface := surfaceScalarLieBracket_apply (coordinate ∘ surface.map) first second
    ((hcoordinate.comp point surface.smoothEmbedding.contMDiff.contMDiffAt).of_le (by simp)) hfirst hsecond
  have hchain := mvfderiv_comp_apply point (hcoordinate.mdifferentiableAt (by simp))
    (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    (VectorField.mlieBracket (𝓡 2) first second point)
  have hequal : mvfderiv (I := 𝓡∂ 3) coordinate (surface.map point)
      (VectorField.mlieBracket (𝓡∂ 3) ambientFirst ambientSecond (surface.map point)) =
    mvfderiv (I := 𝓡∂ 3) coordinate (surface.map point)
      (surface.differential point (VectorField.mlieBracket (𝓡 2) first second point)) :=
    hscalar.trans (hsurface.symm.trans hchain)
  have hcoordinateDerivative (vector : SpatialTangent (surface.map point)) :
      mvfderiv (I := 𝓡∂ 3) coordinate (surface.map point) vector =
        (show SpatialPoint from
          mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart.chart (surface.map point) vector) index := by
    have h := mvfderiv_comp_apply (surface.map point)
      (EuclideanSpace.proj index).differentiableAt.mdifferentiableAt
      (chart.chart_differentiable.mdifferentiableAt hpoint) vector
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
    exact h
  simpa only [hcoordinateDerivative] using hequal

theorem metricDerivative_of_tangent_extensions (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {point : S}
    (direction first second : SurfaceVectorField S)
    (ambientDirection ambientFirst ambientSecond : SpatialVectorField M)
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientFirst x)) (surface.map point))
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (ambientSecond x)) (surface.map point))
    (hdirectionValue : ambientDirection (surface.map point) =
      surface.differential point (direction point))
    (hfirstEqual : ∀ᶠ other in 𝓝 point,
      ambientFirst (surface.map other) = surface.differential other (first other))
    (hsecondEqual : ∀ᶠ other in 𝓝 point,
      ambientSecond (surface.map other) = surface.differential other (second other)) :
    mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (ambientFirst x) (ambientSecond x))
        (surface.map point) (ambientDirection (surface.map point)) =
      mvfderiv (I := 𝓡 2) (fun other => surface.inducedMetric data other (first other) (second other))
        point (direction point) := by
  have hscalar := SmoothInitialData.tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (x := surface.map point) (by simp))
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  rw [surface.scalarDerivative_of_tangent_extension hscalar direction ambientDirection hdirectionValue]
  have hequal : ((fun x => data.metric.inner x (ambientFirst x) (ambientSecond x)) ∘ surface.map)
      =ᶠ[𝓝 point] (fun other => surface.inducedMetric data other (first other) (second other)) := by
    filter_upwards [hfirstEqual, hsecondEqual] with other hfirstOther hsecondOther
    change data.metric.inner (surface.map other) (ambientFirst (surface.map other))
      (ambientSecond (surface.map other)) = _
    rw [hfirstOther, hsecondOther]
    rfl
  exact congrArg (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative (direction point))
    hequal.mfderiv_eq

theorem surfaceConnection_pairing_of_tangent_extensions (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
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
    surface.bracket_of_tangent_extensions chart hpoint first test ambientFirst ambientTest
      hfirst htest hambientFirst hambientTest hfirstEqual htestEqual,
    surface.bracket_of_tangent_extensions chart hpoint second first ambientSecond ambientFirst
      hsecond hfirst hambientSecond hambientFirst hsecondEqual hfirstEqual,
    surface.bracket_of_tangent_extensions chart hpoint test second ambientTest ambientSecond
      htest hsecond hambientTest hambientSecond htestEqual hsecondEqual,
    hfirstEqual.self_of_nhds, hsecondEqual.self_of_nhds, htestEqual.self_of_nhds]
  rfl

theorem surfaceConnection_eq_tangentAdjoint (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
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
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro testVector
  let test := extend SurfacePoint testVector
  have htest : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (test x)) point :=
    contMDiffAt_extend (𝓡 2) SurfacePoint testVector
  obtain ⟨ambientTest, hambientTest, htestEqual⟩ :=
    surface.exists_smooth_tangent_extension point test htest
  have hequal := surface.surfaceConnection_pairing_of_tangent_extensions data chart hpoint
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

theorem UnitNormalField.ambientConnection_eq_tangent_sub_normal
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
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
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hprojection := surface.surfaceConnection_eq_tangentAdjoint data chart hpoint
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

theorem UnitNormalField.secondFundamentalForm_symmetric
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) (first second : SurfaceTangent point) :
    normal.secondFundamentalForm point first second =
      normal.secondFundamentalForm point second first := by
  let firstField := extend SurfacePoint first
  let secondField := extend SurfacePoint second
  have hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (firstField x)) point :=
    contMDiffAt_extend (𝓡 2) SurfacePoint first
  have hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (secondField x)) point :=
    contMDiffAt_extend (𝓡 2) SurfacePoint second
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point firstField hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point secondField hsecond
  have hfirstValue : ambientFirst (surface.map point) = surface.differential point first := by
    simpa only [firstField, extend_apply_self] using hfirstEqual.self_of_nhds
  have hsecondValue : ambientSecond (surface.map point) = surface.differential point second := by
    simpa only [secondField, extend_apply_self] using hsecondEqual.self_of_nhds
  have htangentFirst : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (normal.value other) (ambientFirst (surface.map other)) = 0 := by
    filter_upwards [hfirstEqual] with other hother
    rw [hother]
    exact (normal.isUnitNormal other).2 _
  have htangentSecond : ∀ᶠ other in 𝓝 point,
      data.metric.inner (surface.map other) (normal.value other) (ambientSecond (surface.map other)) = 0 := by
    filter_upwards [hsecondEqual] with other hother
    rw [hother]
    exact (normal.isUnitNormal other).2 _
  have hnormalFirst := normal.normalComponent_connection_of_tangent point ambientFirst
    (hambientFirst.mdifferentiableAt (by simp)) htangentFirst second first hfirstValue
  have hnormalSecond := normal.normalComponent_connection_of_tangent point ambientSecond
    (hambientSecond.mdifferentiableAt (by simp)) htangentSecond first second hsecondValue
  have hbracket := surface.bracket_of_tangent_extensions chart hpoint
    firstField secondField ambientFirst ambientSecond
    (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
    (hambientFirst.of_le (by simp)) (hambientSecond.of_le (by simp)) hfirstEqual hsecondEqual
  have htorsion := data.connection_torsion_free
    (hambientFirst.mdifferentiableAt (by simp)) (hambientSecond.mdifferentiableAt (by simp))
  have hpaired := congrArg (fun vector : SpatialTangent (surface.map point) =>
    data.metric.inner (surface.map point) (normal.value point) vector) htorsion
  rw [hfirstValue, hsecondValue, hbracket, map_sub,
    (normal.isUnitNormal point).2 _, hnormalFirst, hnormalSecond] at hpaired
  linarith

end

end JSPPenrose.EmbeddedSurface
