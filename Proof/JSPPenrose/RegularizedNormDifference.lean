module

public import JSPPenrose.ScalarEquationCoefficients

/-!
The difference of two regularized norms is an inner product with a vector
of norm at most one. Applied to gradients, this supplies the bounded drift
in the difference of two regularized scalar equations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

namespace RegularizedNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def value (regularizer : ℝ) (vector : V) : ℝ :=
  Real.sqrt (‖vector‖ ^ 2 + regularizer ^ 2)

omit [InnerProductSpace ℝ V] in
theorem value_pos {regularizer : ℝ} (hpositive : 0 < regularizer) (vector : V) :
    0 < value regularizer vector := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hpositive 2)

omit [InnerProductSpace ℝ V] in
theorem norm_le_value (regularizer : ℝ) (vector : V) : ‖vector‖ ≤ value regularizer vector := by
  have hsquare := Real.sq_sqrt (add_nonneg (sq_nonneg ‖vector‖) (sq_nonneg regularizer))
  have hnonnegative := Real.sqrt_nonneg (‖vector‖ ^ 2 + regularizer ^ 2)
  change _ ≤ Real.sqrt _
  nlinarith [norm_nonneg vector, sq_nonneg regularizer]

def differenceVector (regularizer : ℝ) (first second : V) : V :=
  (value regularizer first + value regularizer second)⁻¹ • (first + second)

theorem differenceVector_norm_le {regularizer : ℝ} (hpositive : 0 < regularizer)
    (first second : V) : ‖differenceVector regularizer first second‖ ≤ 1 := by
  have hdenominator : 0 < value regularizer first + value regularizer second :=
    add_pos (value_pos hpositive first) (value_pos hpositive second)
  have hsum : ‖first + second‖ ≤ value regularizer first + value regularizer second :=
    (norm_add_le first second).trans (add_le_add (norm_le_value regularizer first) (norm_le_value regularizer second))
  unfold differenceVector
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdenominator.le)]
  calc
    _ ≤ (value regularizer first + value regularizer second)⁻¹ *
        (value regularizer first + value regularizer second) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hdenominator.le)
    _ = 1 := inv_mul_cancel₀ hdenominator.ne'

theorem differenceVector_inner {regularizer : ℝ} (hpositive : 0 < regularizer)
    (first second : V) :
    inner ℝ (differenceVector regularizer first second) (first - second) =
      value regularizer first - value regularizer second := by
  have hdenominator : value regularizer first + value regularizer second ≠ 0 :=
    (add_pos (value_pos hpositive first) (value_pos hpositive second)).ne'
  have hfirst := Real.sq_sqrt (add_nonneg (sq_nonneg ‖first‖) (sq_nonneg regularizer))
  have hsecond := Real.sq_sqrt (add_nonneg (sq_nonneg ‖second‖) (sq_nonneg regularizer))
  have hinner : inner ℝ (first + second) (first - second) =
      (value regularizer first - value regularizer second) *
        (value regularizer first + value regularizer second) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm second first]
    dsimp only [value]
    nlinarith
  unfold differenceVector
  rw [real_inner_smul_left, hinner]
  field_simp

end RegularizedNorm

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem regularizedGradientNorm_smooth (data : SmoothInitialData M)
    (function regularizer : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hpositive : ∀ point, 0 < regularizer point) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.regularizedGradientNorm function regularizer) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  intro point
  have hgradient := data.gradient_smooth (hfunction.contMDiffAt (x := point))
  have hsum := (hgradient.inner_bundle hgradient).add ((hregularizer.contMDiffAt (x := point)).pow 2)
  have hbase : 0 < data.metric.inner point (data.gradient function point) (data.gradient function point) +
      regularizer point ^ 2 := by
    rw [← data.tangentNorm_sq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hpositive point) 2)
  have h := (Real.contDiffAt_sqrt hbase.ne').contMDiffAt.comp point hsum
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro other
  dsimp only [regularizedGradientNorm, Function.comp_def, Pi.add_apply]
  rw [data.tangentNorm_sq]
  rfl

theorem gradient_sub (data : SmoothInitialData M) (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) (point : M) :
    data.gradient (fun other => first other - second other) point =
      data.gradient first point - data.gradient second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_sub (g := first) (g' := second)
    (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp)), map_sub]

theorem regularizedGradientNorm_difference (data : SmoothInitialData M)
    (first second regularizer : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hpositive : ∀ point, 0 < regularizer point) :
    ∃ vector : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun point => TotalSpace.mk' SpatialPoint point (vector point)) ∧
      (∀ point, data.tangentNorm point (vector point) ≤ 1) ∧
      ∀ point, data.regularizedGradientNorm first regularizer point -
          data.regularizedGradientNorm second regularizer point =
        data.metric.inner point (vector point) (data.gradient (fun other => first other - second other) point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let vector : SpatialVectorField M := fun point =>
    (data.regularizedGradientNorm first regularizer point + data.regularizedGradientNorm second regularizer point)⁻¹ •
      (data.gradient first point + data.gradient second point)
  have hvector (point : M) : vector point = RegularizedNorm.differenceVector (regularizer point)
      (data.gradient first point) (data.gradient second point) := by
    simp only [vector, RegularizedNorm.differenceVector, RegularizedNorm.value,
      regularizedGradientNorm, data.tangentNorm_eq_bundle_norm]
  refine ⟨vector, ?_, ?_, ?_⟩
  · intro point
    have hfirstNorm := data.regularizedGradientNorm_smooth first regularizer hfirst hregularizer hpositive
    have hsecondNorm := data.regularizedGradientNorm_smooth second regularizer hsecond hregularizer hpositive
    have hdenominator : 0 < data.regularizedGradientNorm first regularizer point +
        data.regularizedGradientNorm second regularizer point := by
      have hfirstPositive : 0 < data.regularizedGradientNorm first regularizer point := by
        apply Real.sqrt_pos.mpr
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hpositive point) 2)
      have hsecondPositive : 0 < data.regularizedGradientNorm second regularizer point := by
        apply Real.sqrt_pos.mpr
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hpositive point) 2)
      exact add_pos hfirstPositive hsecondPositive
    exact ((hfirstNorm.contMDiffAt.add hsecondNorm.contMDiffAt).inv₀ hdenominator.ne').smul_section
      ((data.gradient_smooth (hfirst.contMDiffAt (x := point))).add_section
        (data.gradient_smooth (hsecond.contMDiffAt (x := point))))
  · intro point
    rw [hvector, data.tangentNorm_eq_bundle_norm]
    exact RegularizedNorm.differenceVector_norm_le (hpositive point) _ _
  · intro point
    rw [data.gradient_sub first second hfirst hsecond point, hvector]
    unfold regularizedGradientNorm
    rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
    change RegularizedNorm.value (regularizer point) (data.gradient first point) -
      RegularizedNorm.value (regularizer point) (data.gradient second point) = _
    exact (RegularizedNorm.differenceVector_inner (hpositive point)
      (data.gradient first point) (data.gradient second point)).symm

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem regularizedSource_difference (coefficients : ScalarEquationCoefficients endChart data)
    (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second) :
    ∃ vector : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun point => TotalSpace.mk' SpatialPoint point (vector point)) ∧
      (∀ point, data.tangentNorm point (vector point) ≤ coefficients.drift point) ∧
      ∀ point, data.regularizedLaplacianSource first coefficients.drift coefficients.regularizer coefficients.forcing point -
          data.regularizedLaplacianSource second coefficients.drift coefficients.regularizer coefficients.forcing point =
        data.metric.inner point (vector point) (data.gradient (fun other => first other - second other) point) := by
  obtain ⟨direction, hsmooth, hnorm, hdifference⟩ := data.regularizedGradientNorm_difference
    first second coefficients.regularizer hfirst hsecond coefficients.regularizer_smooth coefficients.regularizer_pos
  refine ⟨fun point => coefficients.drift point • direction point, ?_, ?_, ?_⟩
  · intro point
    exact coefficients.drift_smooth.contMDiffAt.smul_section (hsmooth.contMDiffAt (x := point))
  · intro point
    have hnonnegative : 0 ≤ coefficients.drift point :=
      (Real.sqrt_nonneg _).trans (coefficients.drift_dominates point)
    rw [data.tangentNorm_smul, abs_of_nonneg hnonnegative]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hnorm point) hnonnegative
  · intro point
    simp only [SmoothInitialData.regularizedLaplacianSource, map_smul, smul_apply, smul_eq_mul]
    rw [← hdifference point]
    ring

end ScalarEquationCoefficients

end

end JSPPenrose
