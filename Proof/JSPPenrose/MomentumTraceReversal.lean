module

public import JSPPenrose.ContractionRegularity

/-!
The momentum covector is the divergence of the trace-reversed second
fundamental form. This identifies the intrinsic definition with the
trace-reversed divergence in the original problem statement.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold
open scoped Manifold ContDiff BigOperators

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def traceReversedData (data : SmoothInitialData M) : SmoothInitialData M where
  metric := data.metric
  secondFundamentalForm := fun x => data.secondFundamentalForm x -
    (data.intrinsicTrace data.secondFundamentalForm x) • data.metric.inner x
  tensor_symmetric x v w := by
    change data.secondFundamentalForm x v w -
        data.intrinsicTrace data.secondFundamentalForm x * data.metric.inner x v w =
      data.secondFundamentalForm x w v -
        data.intrinsicTrace data.secondFundamentalForm x * data.metric.inner x w v
    rw [data.tensor_symmetric x v w, data.metric.symm x v w]
  tensor_smooth := by
    have htrace : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace data.secondFundamentalForm) :=
      fun x => data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))
    have hscaled : ContMDiff (𝓡∂ 3)
        ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) x
          ((data.intrinsicTrace data.secondFundamentalForm x) • data.metric.inner x)) :=
      htrace.smul_section data.metric.contMDiff
    exact data.tensor_smooth.sub_section hscaled
  compact_boundary := data.compact_boundary

@[simp] theorem traceReversedData_connection (data : SmoothInitialData M) :
    data.traceReversedData.connection = data.connection := rfl

theorem traceReversedData_apply (data : SmoothInitialData M) (x : M) (v w : SpatialTangent x) :
    data.traceReversedData.secondFundamentalForm x v w = data.secondFundamentalForm x v w -
      data.intrinsicTrace data.secondFundamentalForm x * data.metric.inner x v w := rfl

theorem traceReversedData_derivativeOnFields (data : SmoothInitialData M)
    {x : M} (u : SpatialTangent x) {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    data.traceReversedData.tensorDerivativeOnFields data.traceReversedData.secondFundamentalForm x u X Y =
      data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y -
        mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x u *
          data.metric.inner x (X x) (Y x) := by
  have hk := tensorEvaluation_mdifferentiableAt
    (data.tensor_smooth.mdifferentiableAt (by simp)) hX hY
  have hg := tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (by simp)) hX hY
  have ht := (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))).mdifferentiableAt (by simp)
  have hmetric := data.connection_metricDerivative_zero u hX hY
  unfold tensorDerivativeOnFields at hmetric
  have hmetric' :
      mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (X y) (Y y)) x u =
        data.metric.inner x (data.connection X x u) (Y x) +
          data.metric.inner x (X x) (data.connection Y x u) := by linarith
  have hmul : (data.intrinsicTrace data.secondFundamentalForm *
      (fun y => data.metric.inner y (X y) (Y y))) =
      (fun y => data.intrinsicTrace data.secondFundamentalForm y * data.metric.inner y (X y) (Y y)) := by
    funext y
    rfl
  have hproduct : mvfderiv (I := 𝓡∂ 3)
      (fun y => data.intrinsicTrace data.secondFundamentalForm y * data.metric.inner y (X y) (Y y)) x u =
      data.intrinsicTrace data.secondFundamentalForm x *
        mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (X y) (Y y)) x u +
      data.metric.inner x (X x) (Y x) *
        mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x u := by
    have h := congrArg (fun derivative => derivative u) (mvfderiv_mul ht hg)
    rw [hmul] at h
    simpa only [add_apply, smul_apply, smul_eq_mul] using h
  have hderivative : mvfderiv (I := 𝓡∂ 3)
      (fun y => data.secondFundamentalForm y (X y) (Y y) -
        data.intrinsicTrace data.secondFundamentalForm y * data.metric.inner y (X y) (Y y)) x u =
      mvfderiv (I := 𝓡∂ 3) (fun y => data.secondFundamentalForm y (X y) (Y y)) x u -
        mvfderiv (I := 𝓡∂ 3)
          (fun y => data.intrinsicTrace data.secondFundamentalForm y * data.metric.inner y (X y) (Y y)) x u := by
    have h := congrArg (fun derivative => derivative u) (mvfderiv_sub hk (ht.mul hg))
    have hsub : ((fun y => data.secondFundamentalForm y (X y) (Y y)) -
        data.intrinsicTrace data.secondFundamentalForm * (fun y => data.metric.inner y (X y) (Y y))) =
        (fun y => data.secondFundamentalForm y (X y) (Y y) -
          data.intrinsicTrace data.secondFundamentalForm y * data.metric.inner y (X y) (Y y)) := by
      funext y
      rfl
    rw [hsub, hmul] at h
    simpa only [sub_apply] using h
  simp only [tensorDerivativeOnFields, traceReversedData_connection, traceReversedData_apply]
  rw [hderivative, hproduct, hmetric']
  ring

theorem traceReversedData_derivative (data : SmoothInitialData M) (x : M)
    (u v w : SpatialTangent x) :
    data.traceReversedData.secondFundamentalDerivative x u v w =
      data.secondFundamentalDerivative x u v w -
        mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x u *
          data.metric.inner x v w := by
  rw [data.traceReversedData.secondFundamentalDerivative_eq_extend,
    data.secondFundamentalDerivative_eq_extend]
  simpa only [extend_apply_self] using data.traceReversedData_derivativeOnFields u
    (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint v)
    (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint w)

theorem momentum_eq_traceReversed_divergence (data : SmoothInitialData M) (x : M) :
    data.momentumCovector x = data.traceReversedData.intrinsicDivergence x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent x)
  ext w
  have hreverse : data.traceReversedData.intrinsicDivergence x w =
      ∑ i, data.traceReversedData.secondFundamentalDerivative x (basis i) (basis i) w :=
    data.traceReversedData.intrinsicDivergence_eq_sum x basis w
  rw [data.momentumCovector_apply,
    data.intrinsicDivergence_eq_sum x basis,
    hreverse]
  simp_rw [data.traceReversedData_derivative]
  rw [Finset.sum_sub_distrib]
  have htrace : (∑ i, mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x
      (basis i) * data.metric.inner x (basis i) w) =
      mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x w := by
    conv_rhs => rw [← basis.sum_repr' w]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change _ = data.metric.inner x (basis i) w * _
    ring
  rw [htrace]

end SmoothInitialData

end

end JSPPenrose
