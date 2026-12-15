module

public import JSPPenrose.CurvatureRemainder
public import JSPPenrose.ADMFlux

/-!
Comparison of the scalar-curvature connection flux with the ordinary
coordinate vector defining the ADM energy flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def energyFluxVector (metric : TensorField) (x : SpatialPoint) (m : SpatialIndex) : ℝ :=
  ∑ j, (partialDerivative j (fun y => metric y m j) x -
    partialDerivative m (fun y => metric y j j) x)

def connectionFluxExpression (inverse : CovariantTensor) (derivative : SpatialIndex → CovariantTensor)
    (m : SpatialIndex) : ℝ :=
  (∑ i, ∑ j, ∑ l, inverse i j * inverse m l *
    (derivative i l j + derivative j i l - derivative l i j)) / 2 -
  (∑ i, ∑ a, ∑ l, inverse i m * inverse a l *
    (derivative i l a + derivative a i l - derivative l i a)) / 2

theorem energyFluxIntegrand_eq_vector (metric : TensorField) (x : SpatialPoint) :
    energyFluxIntegrand metric x = ∑ i, energyFluxVector metric x i * (x i / ‖x‖) := by
  simp only [energyFluxIntegrand, energyFluxVector, Finset.sum_mul]

theorem scalarCurvatureFluxVector_eq_expression (metric : TensorField) (x : SpatialPoint)
    (m : SpatialIndex) :
    scalarCurvatureFluxVector metric x m =
      connectionFluxExpression (metric x)⁻¹ (fun i => tensorPartialDerivative i metric x) m := by
  unfold scalarCurvatureFluxVector coordinateChristoffel connectionFluxExpression
  simp only [tensorPartialDerivative, Finset.mul_sum, Finset.sum_div, mul_div_assoc, mul_assoc]

theorem connectionFluxExpression_one (derivative : SpatialIndex → CovariantTensor)
    (hsymm : ∀ i a b, derivative i a b = derivative i b a) (m : SpatialIndex) :
    connectionFluxExpression 1 derivative m =
      ∑ j, (derivative j m j - derivative m j j) := by
  simp [connectionFluxExpression, Matrix.one_apply]
  have hdiag (i : SpatialIndex) : derivative i i m = derivative i m i := hsymm i i m
  simp only [hdiag]
  simp only [Finset.sum_add_distrib]
  ring

theorem connectionFluxExpression_sub (A : CovariantTensor)
    (derivative : SpatialIndex → CovariantTensor) (m : SpatialIndex) :
    connectionFluxExpression A derivative m - connectionFluxExpression 1 derivative m =
      (∑ i, ∑ j, ∑ l, (A i j * A m l - (1 : CovariantTensor) i j * (1 : CovariantTensor) m l) *
        (derivative i l j + derivative j i l - derivative l i j)) / 2 -
      (∑ i, ∑ a, ∑ l, (A i m * A a l - (1 : CovariantTensor) i m * (1 : CovariantTensor) a l) *
        (derivative i l a + derivative a i l - derivative l i a)) / 2 := by
  unfold connectionFluxExpression
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

theorem norm_entry_product_sub_one_le (A : CovariantTensor) (hA : ‖A‖ ≤ 2)
    (i j k l : SpatialIndex) :
    ‖A i j * A k l - (1 : CovariantTensor) i j * (1 : CovariantTensor) k l‖ ≤ 3 * ‖A - 1‖ := by
  have hfirst : ‖A i j - (1 : CovariantTensor) i j‖ ≤ ‖A - 1‖ :=
    Matrix.norm_apply_le_norm (A - 1)
  have hsecond : ‖A k l - (1 : CovariantTensor) k l‖ ≤ ‖A - 1‖ :=
    Matrix.norm_apply_le_norm (A - 1)
  have hentry : ‖A k l‖ ≤ 2 := (Matrix.norm_apply_le_norm A).trans hA
  have hone : ‖(1 : CovariantTensor) i j‖ ≤ 1 := by
    simpa using Matrix.norm_apply_le_norm (1 : CovariantTensor) (i := i) (j := j)
  have heq : A i j * A k l - (1 : CovariantTensor) i j * (1 : CovariantTensor) k l =
      (A i j - (1 : CovariantTensor) i j) * A k l +
        (1 : CovariantTensor) i j * (A k l - (1 : CovariantTensor) k l) := by ring
  rw [heq]
  calc
    _ ≤ ‖(A i j - (1 : CovariantTensor) i j) * A k l‖ +
        ‖(1 : CovariantTensor) i j * (A k l - (1 : CovariantTensor) k l)‖ := norm_add_le _ _
    _ ≤ ‖A - 1‖ * 2 + 1 * ‖A - 1‖ := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hfirst hentry (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hone hsecond (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem norm_connectionFluxExpression_sub_one_le (A : CovariantTensor) (hA : ‖A‖ ≤ 2)
    (derivative : SpatialIndex → CovariantTensor) {bound : ℝ}
    (hderivative : ∀ i, ‖derivative i‖ ≤ bound) (m : SpatialIndex) :
    ‖connectionFluxExpression A derivative m - connectionFluxExpression 1 derivative m‖ ≤
      243 * ‖A - 1‖ * bound := by
  have hentry (i a b : SpatialIndex) : ‖derivative i a b‖ ≤ bound :=
    (Matrix.norm_apply_le_norm _).trans (hderivative i)
  have hbracket (i j l : SpatialIndex) :
      ‖derivative i l j + derivative j i l - derivative l i j‖ ≤ 3 * bound := by
    calc
      _ ≤ ‖derivative i l j + derivative j i l‖ + ‖derivative l i j‖ := norm_sub_le _ _
      _ ≤ (‖derivative i l j‖ + ‖derivative j i l‖) + ‖derivative l i j‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (bound + bound) + bound := by gcongr <;> exact hentry _ _ _
      _ = _ := by ring
  have htriple (coefficient : SpatialIndex → SpatialIndex → SpatialIndex → ℝ)
      (hcoefficient : ∀ i j l, ‖coefficient i j l‖ ≤ 3 * ‖A - 1‖) :
      ‖∑ i, ∑ j, ∑ l, coefficient i j l *
          (derivative i l j + derivative j i l - derivative l i j)‖ ≤
        243 * ‖A - 1‖ * bound := by
    calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, ∑ _l : SpatialIndex,
          (3 * ‖A - 1‖) * (3 * bound) := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        apply norm_sum_le_of_le
        intro l _
        rw [norm_mul]
        exact mul_le_mul (hcoefficient i j l)
          (hbracket i j l) (norm_nonneg _) (by positivity)
      _ = _ := by simp [Finset.sum_const]; ring
  rw [connectionFluxExpression_sub]
  calc
    _ ≤ ‖(∑ i, ∑ j, ∑ l, (A i j * A m l - (1 : CovariantTensor) i j * (1 : CovariantTensor) m l) *
          (derivative i l j + derivative j i l - derivative l i j)) / 2‖ +
        ‖(∑ i, ∑ a, ∑ l, (A i m * A a l - (1 : CovariantTensor) i m * (1 : CovariantTensor) a l) *
          (derivative i l a + derivative a i l - derivative l i a)) / 2‖ := norm_sub_le _ _
    _ ≤ (243 * ‖A - 1‖ * bound) / 2 + (243 * ‖A - 1‖ * bound) / 2 := by
      simp only [norm_div, Real.norm_ofNat]
      exact add_le_add
        (div_le_div_of_nonneg_right
          (htriple (fun i j l => A i j * A m l - (1 : CovariantTensor) i j * (1 : CovariantTensor) m l)
            (fun i j l => norm_entry_product_sub_one_le A hA i j m l)) (by norm_num))
        (div_le_div_of_nonneg_right
          (htriple (fun i a l => A i m * A a l - (1 : CovariantTensor) i m * (1 : CovariantTensor) a l)
            (fun i a l => norm_entry_product_sub_one_le A hA i m a l)) (by norm_num))
    _ = _ := by ring

theorem tensorPartialDerivative_symmetric {metric : TensorField}
    (hsymm : ∀ y i j, metric y i j = metric y j i) (x : SpatialPoint)
    (m i j : SpatialIndex) :
    tensorPartialDerivative m metric x i j = tensorPartialDerivative m metric x j i := by
  exact congrArg (fun f : SpatialPoint → ℝ => partialDerivative m f x)
    (funext fun y => hsymm y i j)

theorem norm_scalarCurvatureFluxVector_sub_energyFluxVector_le {metric : TensorField}
    {x : SpatialPoint} (hmetric : DifferentiableAt ℝ metric x)
    (hsymm : ∀ y i j, metric y i j = metric y j i) (hinverse : ‖(metric x)⁻¹‖ ≤ 2)
    (m : SpatialIndex) :
    ‖scalarCurvatureFluxVector metric x m - energyFluxVector metric x m‖ ≤
      243 * ‖(metric x)⁻¹ - 1‖ * ‖fderiv ℝ metric x‖ := by
  have hflat : connectionFluxExpression 1 (fun i => tensorPartialDerivative i metric x) m =
      energyFluxVector metric x m := by
    rw [connectionFluxExpression_one _ (tensorPartialDerivative_symmetric hsymm x) m]
    rfl
  rw [scalarCurvatureFluxVector_eq_expression, ← hflat]
  exact norm_connectionFluxExpression_sub_one_le _ hinverse _
    (fun i => tensorPartialDerivative_norm_le hmetric i) m

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_energyFluxVector_comparison_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      endChart.radius ≤ radius ∧ ∀ x : SpatialPoint, radius < ‖x‖ → ∀ m : SpatialIndex,
        ‖scalarCurvatureFluxVector (endChart.metricInCoordinates data) x m -
          energyFluxVector (endChart.metricInCoordinates data) x m‖ ≤
            constant * ‖x‖ ^ (-(2 * rate + 1)) := by
  obtain ⟨rate, hrate, constant, hc, decayRadius, hr, hrend, hbound⟩ :=
    endChart.exists_inverseMetric_and_connection_decay data hdecay
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max decayRadius inverseRadius
  have hrdecay : decayRadius ≤ radius := le_max_left _ _
  have hrinverse : inverseRadius ≤ radius := le_max_right _ _
  refine ⟨rate, hrate, 243 * constant ^ 2, by positivity, radius, hr.trans_le hrdecay,
    hrend.trans hrdecay, ?_⟩
  intro x hx m
  have hx0 : 0 < ‖x‖ := (hr.trans_le hrdecay).trans hx
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hrend.trans hrdecay).trans_lt hx
  have hpoint := hbound x (hrdecay.trans_lt hx)
  calc
    _ ≤ 243 * ‖(endChart.metricInCoordinates data x)⁻¹ - 1‖ *
        ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ :=
      norm_scalarCurvatureFluxVector_sub_energyFluxVector_le
        ((endChart.metricInCoordinates_contDiffAt data htarget).differentiableAt (by simp))
        (endChart.metricInCoordinates_symmetric data) (hinverse x (hrinverse.trans_lt hx)) m
    _ ≤ 243 * (constant * ‖x‖ ^ (-rate)) * (constant * ‖x‖ ^ (-(rate + 1))) := by
      gcongr
      · exact hpoint.1
      · exact hpoint.2.1
    _ = (243 * constant ^ 2) * (‖x‖ ^ (-rate) * ‖x‖ ^ (-(rate + 1))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx0]
      congr 2
      ring

end AsymptoticEnd

end

end JSPPenrose
