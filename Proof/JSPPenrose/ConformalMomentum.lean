module

public import JSPPenrose.ConformalTensorDerivative

/-!
Conformal differentiation of the trace and the momentum constraint.
All contractions are taken in the indicated initial-data metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Module Manifold
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem inverseSquare_derivative (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun x => (factor x ^ 2)⁻¹) point direction =
      -2 * (factor point ^ 3)⁻¹ * mvfderiv (I := 𝓡∂ 3) factor point direction := by
  have hfactor := hsmooth.mdifferentiableAt (x := point) (by simp)
  have hpower : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => factor x ^ 2) point :=
    hfactor.pow 2
  have hinverse : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => (factor x ^ 2)⁻¹) point :=
    hpower.inv (pow_ne_zero _ (hpositive point).ne')
  have hidentity : (fun x => factor x ^ 2 * (factor x ^ 2)⁻¹) = fun _ : M => (1 : ℝ) := by
    funext x
    exact mul_inv_cancel₀ (pow_ne_zero _ (hpositive x).ne')
  have hproduct := congrArg (fun derivative => derivative direction) (mvfderiv_fun_mul hpower hinverse)
  rw [hidentity] at hproduct
  simp only [mvfderiv_const, zero_apply, add_apply, smul_apply, smul_eq_mul,
    scalarSquare_derivative hfactor] at hproduct
  apply mul_left_cancel₀ (pow_ne_zero 2 (hpositive point).ne')
  calc
    _ = -(factor point ^ 2)⁻¹ *
        (2 * factor point * mvfderiv (I := 𝓡∂ 3) factor point direction) := by
      linear_combination -hproduct
    _ = _ := by field_simp [(hpositive point).ne']

theorem conformal_trace_derivative (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3)
        ((data.conformal factor hsmooth hpositive).intrinsicTrace
          (data.conformal factor hsmooth hpositive).secondFundamentalForm) point direction =
      (factor point ^ 2)⁻¹ * mvfderiv (I := 𝓡∂ 3)
          (data.intrinsicTrace data.secondFundamentalForm) point direction -
        2 * (factor point ^ 3)⁻¹ * mvfderiv (I := 𝓡∂ 3) factor point direction *
          data.intrinsicTrace data.secondFundamentalForm point := by
  have hidentity :
      (data.conformal factor hsmooth hpositive).intrinsicTrace
          (data.conformal factor hsmooth hpositive).secondFundamentalForm =
        fun x => (factor x ^ 2)⁻¹ * data.intrinsicTrace data.secondFundamentalForm x := by
    funext x
    exact data.conformal_trace_secondFundamentalForm factor hsmooth hpositive x
  have hfactor := hsmooth.mdifferentiableAt (x := point) (by simp)
  have hpower : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => factor x ^ 2) point :=
    hfactor.pow 2
  have hinverse : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => (factor x ^ 2)⁻¹) point :=
    hpower.inv (pow_ne_zero _ (hpositive point).ne')
  have htrace := (data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).mdifferentiableAt
    (by simp)
  rw [hidentity, mvfderiv_fun_mul hinverse htrace]
  simp only [add_apply, smul_apply, smul_eq_mul, inverseSquare_derivative factor hsmooth hpositive]
  ring

theorem intrinsicDivergence_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (data : SmoothInitialData M) (point : M) (basis : Basis ι ℝ (SpatialTangent point))
    (vector : SpatialTangent point) :
    data.intrinsicDivergence point vector =
      ∑ i, ∑ j, (data.metricInBasis point basis)⁻¹ i j *
        data.secondFundamentalDerivative point (basis i) (basis j) vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change MetricContraction.trace _ = _
  rw [MetricContraction.trace_eq_inverse_gram basis]
  have hgram : Matrix.gram ℝ basis = data.metricInBasis point basis := rfl
  rw [hgram]
  rfl

theorem conformal_divergence_eq_sum (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (basis : OrthonormalBasis ι ℝ (SpatialTangent point)) (vector : SpatialTangent point),
      (data.conformal factor hsmooth hpositive).intrinsicDivergence point vector =
        (factor point ^ 4)⁻¹ * ∑ i,
          (data.conformal factor hsmooth hpositive).secondFundamentalDerivative point
            (basis i) (basis i) vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro ι _ _ basis vector
  have hgram : data.metricInBasis point basis.toBasis = 1 := by
    change Matrix.gram ℝ basis = 1
    exact Matrix.gram_eq_one_iff_orthonormal.mpr basis.orthonormal
  rw [(data.conformal factor hsmooth hpositive).intrinsicDivergence_eq_basis point basis.toBasis vector,
    data.conformal_metricInverse_in_basis factor hsmooth hpositive point basis.toBasis,
    hgram, inv_one]
  simp [Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum]

theorem conformal_divergence (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (vector : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).intrinsicDivergence point vector =
      (factor point ^ 2)⁻¹ * data.intrinsicDivergence point vector +
        4 * (factor point ^ 3)⁻¹ * data.secondFundamentalForm point (data.gradient factor point) vector -
        2 * (factor point ^ 3)⁻¹ * data.intrinsicTrace data.secondFundamentalForm point *
          mvfderiv (I := 𝓡∂ 3) factor point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hunit (index) : data.metric.inner point (basis index) (basis index) = 1 :=
    basis.inner_eq_one index
  have hgradient : (∑ index, mvfderiv (I := 𝓡∂ 3) factor point (basis index) • basis index) =
      data.gradient factor point := by
    have hpairing (index) : inner ℝ (basis index) (data.gradient factor point) =
        mvfderiv (I := 𝓡∂ 3) factor point (basis index) := by
      change data.metric.inner point (basis index) (data.gradient factor point) = _
      rw [data.metric.symm, data.gradient_pairing]
    simpa only [hpairing] using basis.sum_repr' (data.gradient factor point)
  have hvector : (∑ index, data.metric.inner point (basis index) vector • basis index) = vector :=
    basis.sum_repr' vector
  have hgradientContraction :
      (∑ index, mvfderiv (I := 𝓡∂ 3) factor point (basis index) *
        data.secondFundamentalForm point (basis index) vector) =
      data.secondFundamentalForm point (data.gradient factor point) vector := by
    have hsum := congrArg (fun tangent => data.secondFundamentalForm point tangent vector) hgradient
    simpa only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul] using hsum
  have hvectorContraction :
      (∑ index, data.metric.inner point (basis index) vector *
        data.secondFundamentalForm point (basis index) (data.gradient factor point)) =
      data.secondFundamentalForm point vector (data.gradient factor point) := by
    have hsum := congrArg (fun tangent =>
      data.secondFundamentalForm point tangent (data.gradient factor point)) hvector
    simpa only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul] using hsum
  have htrace := data.intrinsicTrace_eq_sum data.secondFundamentalForm point basis
  have hdivergence := data.intrinsicDivergence_eq_sum point basis vector
  rw [data.conformal_divergence_eq_sum factor hsmooth hpositive point basis vector]
  simp_rw [data.conformal_secondFundamentalDerivative factor hsmooth hpositive,
    hunit, one_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimension]
  rw [hgradientContraction, hvectorContraction, ← htrace, ← hdivergence,
    data.tensor_symmetric point vector (data.gradient factor point)]
  field_simp [(hpositive point).ne']
  ring

theorem conformal_momentumCovector_apply (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (vector : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).momentumCovector point vector =
      (factor point ^ 2)⁻¹ *
        (data.momentumCovector point vector + 4 * (factor point)⁻¹ *
          data.secondFundamentalForm point (data.gradient factor point) vector) := by
  rw [momentumCovector_apply, conformal_divergence, conformal_trace_derivative,
    momentumCovector_apply]
  field_simp [(hpositive point).ne']
  ring

theorem conformal_momentumCovector (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).momentumCovector point =
      (factor point ^ 2)⁻¹ • (data.momentumCovector point +
        (4 * (factor point)⁻¹) • data.secondFundamentalForm point (data.gradient factor point)) := by
  ext vector
  simpa only [add_apply, smul_apply, smul_eq_mul] using
    data.conformal_momentumCovector_apply factor hsmooth hpositive point vector

end

end JSPPenrose.SmoothInitialData
