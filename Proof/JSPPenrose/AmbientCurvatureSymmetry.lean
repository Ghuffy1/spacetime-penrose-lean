module

public import JSPPenrose.ManifoldLieDerivative
public import JSPPenrose.IntrinsicScalarCurvature

/-!
Metric compatibility makes the actual ambient curvature skew in its
last metric pairing. The identity is proved on an ordinary smooth chart
and requires no curvature symmetry hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem metric_secondDerivative (data : SmoothInitialData M)
    {first second last test : SpatialVectorField M} {point : M}
    (hfirst : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (second x)) point)
    (hlast : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (last x)) point)
    (htest : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (test x)) point) :
    mvfderiv (I := 𝓡∂ 3)
      (fun x => mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (last y) (test y))
        x (second x)) point (first point) =
      data.metric.inner point (data.covariantDerivative first (data.covariantDerivative second last) point)
        (test point) +
      data.metric.inner point (data.covariantDerivative second last point)
        (data.covariantDerivative first test point) +
      data.metric.inner point (data.covariantDerivative first last point)
        (data.covariantDerivative second test point) +
      data.metric.inner point (last point)
        (data.covariantDerivative first (data.covariantDerivative second test) point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let secondLast := data.covariantDerivative second last
  let secondTest := data.covariantDerivative second test
  have hsecondLast := data.connection_apply_smooth hsecond hlast
  have hsecondTest := data.connection_apply_smooth hsecond htest
  have hleft := hsecondLast.inner_bundle htest
  have hright := hlast.inner_bundle hsecondTest
  have hequal : (fun x => mvfderiv (I := 𝓡∂ 3)
      (fun y => data.metric.inner y (last y) (test y)) x (second x)) =ᶠ[𝓝 point]
      (fun x => data.metric.inner x (secondLast x) (test x) +
        data.metric.inner x (last x) (secondTest x)) := by
    have hlastNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (hlast.of_le (by simp))
    have htestNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
      (htest.of_le (by simp))
    filter_upwards [hlastNear, htestNear] with other hl ht
    have h := data.connection_metricDerivative_zero (second other)
      (hl.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
    unfold tensorDerivativeOnFields at h
    change mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (last y) (test y))
      other (second other) = _
    change mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (last y) (test y))
      other (second other) - data.metric.inner other (secondLast other) (test other) -
      data.metric.inner other (last other) (secondTest other) = 0 at h
    linarith
  have hderivative : mvfderiv (I := 𝓡∂ 3)
      (fun x => mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (last y) (test y))
        x (second x)) point =
      mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (secondLast x) (test x) +
        data.metric.inner x (last x) (secondTest x)) point := by
    ext vector
    change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun x => mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (last y) (test y))
        x (second x)) point vector =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => data.metric.inner x (secondLast x) (test x) +
        data.metric.inner x (last x) (secondTest x)) point vector
    exact congrArg (fun derivative => derivative vector)
      (hequal.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)))
  have hleftDifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun x => data.metric.inner x (secondLast x) (test x)) point := by
    simpa +instances only [secondLast, covariantDerivative] using!
      hleft.mdifferentiableAt (by simp)
  have hrightDifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun x => data.metric.inner x (last x) (secondTest x)) point := by
    simpa +instances only [secondTest, covariantDerivative] using!
      hright.mdifferentiableAt (by simp)
  have hadd : mvfderiv (I := 𝓡∂ 3)
      (fun x => data.metric.inner x (secondLast x) (test x) +
        data.metric.inner x (last x) (secondTest x)) point =
      mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (secondLast x) (test x)) point +
        mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (last x) (secondTest x)) point := by
    exact mvfderiv_fun_add
      (g := fun x => data.metric.inner x (secondLast x) (test x))
      (g' := fun x => data.metric.inner x (last x) (secondTest x))
      hleftDifferentiable hrightDifferentiable
  rw [hderivative, hadd, ContinuousLinearMap.add_apply]
  have hmetricLeft := data.connection_metricDerivative_zero (first point)
    (hsecondLast.mdifferentiableAt (by simp)) (htest.mdifferentiableAt (by simp))
  have hmetricRight := data.connection_metricDerivative_zero (first point)
    (hlast.mdifferentiableAt (by simp)) (hsecondTest.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at hmetricLeft hmetricRight
  change mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (secondLast x) (test x))
    point (first point) +
    mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (last x) (secondTest x))
    point (first point) = _
  change mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (secondLast x) (test x))
    point (first point) -
    data.metric.inner point (data.covariantDerivative first secondLast point) (test point) -
    data.metric.inner point (secondLast point) (data.covariantDerivative first test point) = 0
    at hmetricLeft
  change mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (last x) (secondTest x))
    point (first point) -
    data.metric.inner point (data.covariantDerivative first last point) (secondTest point) -
    data.metric.inner point (last point) (data.covariantDerivative first secondTest point) = 0
    at hmetricRight
  linarith

theorem riemannTensor_skew_pairing_in_chart (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (first second last test : SpatialTangent point) :
    data.metric.inner point (data.riemannTensor point first second last) test +
      data.metric.inner point last (data.riemannTensor point first second test) = 0 := by
  let firstField := extend SpatialPoint first
  let secondField := extend SpatialPoint second
  let lastField := extend SpatialPoint last
  let testField := extend SpatialPoint test
  have hfirst := contMDiffAt_extend (𝓡∂ 3) SpatialPoint first (k := ∞)
  have hsecond := contMDiffAt_extend (𝓡∂ 3) SpatialPoint second (k := ∞)
  have hlast := contMDiffAt_extend (𝓡∂ 3) SpatialPoint last (k := ∞)
  have htest := contMDiffAt_extend (𝓡∂ 3) SpatialPoint test (k := ∞)
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hscalar : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun x => data.metric.inner x (lastField x) (testField x)) point :=
    hlast.inner_bundle htest
  have hcommutator := chart.scalarLieBracket_apply hpoint
    (fun x => data.metric.inner x (lastField x) (testField x)) firstField secondField
    (hscalar.of_le (by simp)) (hfirst.of_le (by simp)) (hsecond.of_le (by simp))
  rw [data.metric_secondDerivative hfirst hsecond hlast htest,
    data.metric_secondDerivative hsecond hfirst hlast htest] at hcommutator
  have hbracket := data.connection_metricDerivative_zero
    (VectorField.mlieBracket (𝓡∂ 3) firstField secondField point)
    (hlast.mdifferentiableAt (by simp)) (htest.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at hbracket
  change mvfderiv (I := 𝓡∂ 3)
      (fun x => data.metric.inner x (lastField x) (testField x)) point
        (VectorField.mlieBracket (𝓡∂ 3) firstField secondField point) -
      data.metric.inner point
        (data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) firstField secondField)
          lastField point) (testField point) -
      data.metric.inner point (lastField point)
        (data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) firstField secondField)
          testField point) = 0 at hbracket
  have hlastCurvature := data.riemannTensor_eq hfirst hsecond hlast
  have htestCurvature := data.riemannTensor_eq hfirst hsecond htest
  simp only [firstField, secondField, lastField, testField, extend_apply_self]
    at hlastCurvature htestCurvature
  rw [hlastCurvature, htestCurvature]
  simp only [curvatureOnFields, Pi.sub_apply, map_sub, ContinuousLinearMap.sub_apply]
  change _ + _ = 0
  dsimp only [firstField, secondField, lastField, testField] at hcommutator hbracket
  simp only [extend_apply_self] at hcommutator hbracket
  linarith

@[simp] theorem riemannTensor_self (data : SmoothInitialData M)
    (point : M) (first last : SpatialTangent point) :
    data.riemannTensor point first first last = 0 := by
  change data.curvatureOnFields (extend SpatialPoint first)
    (extend SpatialPoint first) (extend SpatialPoint last) point = 0
  simpa only [Pi.zero_apply] using congrFun
    (data.curvatureOnFields_self (extend SpatialPoint first) (extend SpatialPoint last)) point

theorem riemannTensor_swap (data : SmoothInitialData M)
    (point : M) (first second last : SpatialTangent point) :
    data.riemannTensor point second first last = -data.riemannTensor point first second last := by
  change data.curvatureOnFields (extend SpatialPoint second)
    (extend SpatialPoint first) (extend SpatialPoint last) point =
      -data.curvatureOnFields (extend SpatialPoint first)
        (extend SpatialPoint second) (extend SpatialPoint last) point
  simpa only [Pi.neg_apply] using congrFun
    (data.curvatureOnFields_swap (extend SpatialPoint first) (extend SpatialPoint second)
      (extend SpatialPoint last)) point

theorem sectional_pair_swap (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (first second : SpatialTangent point) :
    data.metric.inner point first (data.riemannTensor point first second second) =
      data.metric.inner point second (data.riemannTensor point second first first) := by
  have h := data.riemannTensor_skew_pairing_in_chart chart hpoint first second first second
  rw [data.riemannTensor_swap point first second first, map_neg]
  rw [data.metric.symm point (data.riemannTensor point first second first) second] at h
  linarith

end

end JSPPenrose.SmoothInitialData
