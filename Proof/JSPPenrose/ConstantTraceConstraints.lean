module

public import JSPPenrose.ConstantTraceInitialData
public import JSPPenrose.ContractionRegularity

/-!
The intrinsic Levi-Civita derivative, momentum covector, and energy density
of constant affine changes of the second fundamental form.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold
open scoped BigOperators Manifold ContDiff

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem mvfderiv_constant_mul {function : M → ℝ} {x : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function x)
    (a : ℝ) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (fun y => a * function y) x v =
      a * mvfderiv (I := 𝓡∂ 3) function x v := by
  have h := congrArg (fun derivative => derivative v)
    (mvfderiv_fun_mul (f := fun _ : M => a) (g := function)
      mdifferentiableAt_const hfunction)
  simpa only [Pi.mul_apply, mvfderiv_const, add_apply, smul_apply,
    smul_eq_mul, zero_apply, mul_zero, add_zero] using h

theorem affineSecondFundamental_derivativeOnFields (data : SmoothInitialData M)
    (a b : ℝ) {x : M} (u : SpatialTangent x) {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    (data.affineSecondFundamental a b).tensorDerivativeOnFields
        (data.affineSecondFundamental a b).secondFundamentalForm x u X Y =
      a * data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y := by
  have hk := tensorEvaluation_mdifferentiableAt
    (data.tensor_smooth.mdifferentiableAt (by simp)) hX hY
  have hg := tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (by simp)) hX hY
  have hak : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun y => a * data.secondFundamentalForm y (X y) (Y y)) x :=
    mdifferentiableAt_const.mul hk
  have hbg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun y => b * data.metric.inner y (X y) (Y y)) x :=
    mdifferentiableAt_const.mul hg
  have hsum : mvfderiv (I := 𝓡∂ 3)
      (fun y => a * data.secondFundamentalForm y (X y) (Y y) +
        b * data.metric.inner y (X y) (Y y)) x u =
      mvfderiv (I := 𝓡∂ 3)
        (fun y => a * data.secondFundamentalForm y (X y) (Y y)) x u +
      mvfderiv (I := 𝓡∂ 3)
        (fun y => b * data.metric.inner y (X y) (Y y)) x u := by
    have h := congrArg (fun derivative => derivative u) (mvfderiv_fun_add hak hbg)
    simpa only [Pi.add_apply, add_apply] using h
  calc
    _ = a * data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y +
        b * data.tensorDerivativeOnFields data.metric.inner x u X Y := by
      simp only [tensorDerivativeOnFields, affineSecondFundamental_connection,
        affineSecondFundamental_apply]
      rw [hsum, mvfderiv_constant_mul hk, mvfderiv_constant_mul hg]
      ring
    _ = _ := by
      rw [data.connection_metricDerivative_zero u hX hY]
      ring

theorem affineSecondFundamental_derivative (data : SmoothInitialData M)
    (a b : ℝ) (x : M) (u v w : SpatialTangent x) :
    (data.affineSecondFundamental a b).secondFundamentalDerivative x u v w =
      a * data.secondFundamentalDerivative x u v w := by
  rw [(data.affineSecondFundamental a b).secondFundamentalDerivative_eq_extend,
    data.secondFundamentalDerivative_eq_extend]
  simpa only [extend_apply_self] using
    data.affineSecondFundamental_derivativeOnFields a b u
      (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint v)
      (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint w)

theorem affineSecondFundamental_divergence (data : SmoothInitialData M)
    (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).intrinsicDivergence x =
      a • data.intrinsicDivergence x := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent x)
  ext w
  rw [(data.affineSecondFundamental a b).intrinsicDivergence_eq_sum x basis]
  simp only [data.affineSecondFundamental_derivative, smul_apply, smul_eq_mul,
    ← Finset.mul_sum, data.intrinsicDivergence_eq_sum x basis]
  rfl

theorem affineSecondFundamental_trace_derivative (data : SmoothInitialData M)
    (a b : ℝ) (x : M) (u : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3)
        ((data.affineSecondFundamental a b).intrinsicTrace
          (data.affineSecondFundamental a b).secondFundamentalForm) x u =
      a * mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x u := by
  have htrace : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (data.intrinsicTrace data.secondFundamentalForm) x :=
    (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))).mdifferentiableAt
      (by simp)
  have hscaled : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun y => a * data.intrinsicTrace data.secondFundamentalForm y) x :=
    mdifferentiableAt_const.mul htrace
  have hfunction : (data.affineSecondFundamental a b).intrinsicTrace
      (data.affineSecondFundamental a b).secondFundamentalForm =
      (fun y => a * data.intrinsicTrace data.secondFundamentalForm y + 3 * b) := by
    funext y
    exact data.affineSecondFundamental_trace a b y
  rw [hfunction]
  have h := congrArg (fun derivative => derivative u)
    (mvfderiv_fun_add hscaled (mdifferentiableAt_const (c := 3 * b)))
  have hsum : mvfderiv (I := 𝓡∂ 3)
      (fun y => a * data.intrinsicTrace data.secondFundamentalForm y + 3 * b) x u =
      mvfderiv (I := 𝓡∂ 3)
        (fun y => a * data.intrinsicTrace data.secondFundamentalForm y) x u := by
    simpa only [Pi.add_apply, mvfderiv_const, add_apply, zero_apply, add_zero] using h
  rw [hsum, mvfderiv_constant_mul htrace]

theorem affineSecondFundamental_momentum (data : SmoothInitialData M)
    (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).momentumCovector x =
      a • data.momentumCovector x := by
  ext u
  simp only [momentumCovector_apply, affineSecondFundamental_divergence,
    affineSecondFundamental_trace_derivative, smul_apply, smul_eq_mul]
  ring

theorem affineSecondFundamental_momentumNormSq (data : SmoothInitialData M)
    (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).intrinsicMomentumNormSq x =
      a ^ 2 * data.intrinsicMomentumNormSq x := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [(data.affineSecondFundamental a b).intrinsicMomentumNormSq_eq_sum x basis,
    data.intrinsicMomentumNormSq_eq_sum x basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [data.affineSecondFundamental_momentum]
  change (a * data.momentumCovector x (basis index)) ^ 2 =
    a ^ 2 * (data.momentumCovector x (basis index)) ^ 2
  ring

@[simp] theorem affineSecondFundamental_scalarCurvature (data : SmoothInitialData M)
    (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).scalarCurvature x = data.scalarCurvature x := rfl

theorem affineSecondFundamental_energy (data : SmoothInitialData M)
    (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).intrinsicEnergyDensity x =
      (data.scalarCurvature x + a ^ 2 *
        ((data.intrinsicTrace data.secondFundamentalForm x) ^ 2 -
          data.intrinsicTensorNormSq data.secondFundamentalForm x)) / 2 +
        2 * a * b * data.intrinsicTrace data.secondFundamentalForm x + 3 * b ^ 2 := by
  rw [intrinsicEnergyDensity, affineSecondFundamental_scalarCurvature,
    affineSecondFundamental_trace, affineSecondFundamental_normSq]
  ring

theorem traceShift_momentum (data : SmoothInitialData M)
    (sign : HorizonSign) (c : ℝ) (x : M) :
    (data.traceShift sign c).momentumCovector x = sign.factor • data.momentumCovector x :=
  data.affineSecondFundamental_momentum sign.factor (-(c / 2)) x

theorem traceShift_momentumNormSq (data : SmoothInitialData M)
    (sign : HorizonSign) (c : ℝ) (x : M) :
    (data.traceShift sign c).intrinsicMomentumNormSq x = data.intrinsicMomentumNormSq x := by
  rw [traceShift, affineSecondFundamental_momentumNormSq]
  cases sign <;> simp [HorizonSign.factor]

theorem traceShift_energy (data : SmoothInitialData M)
    (sign : HorizonSign) (c : ℝ) (x : M) :
    (data.traceShift sign c).intrinsicEnergyDensity x =
      data.intrinsicEnergyDensity x -
        c * (sign.factor * data.intrinsicTrace data.secondFundamentalForm x) + 3 * c ^ 2 / 4 := by
  rw [traceShift, affineSecondFundamental_energy, intrinsicEnergyDensity]
  cases sign <;> simp only [HorizonSign.factor] <;> ring

end SmoothInitialData

end

end JSPPenrose
