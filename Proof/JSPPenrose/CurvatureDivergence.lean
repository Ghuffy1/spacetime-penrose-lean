module

public import JSPPenrose.ConnectionDecay

/-!
Scalar curvature as an ordinary coordinate divergence plus terms quadratic
in the first derivatives of the metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem partialDerivative_sub {f g : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : SpatialIndex) :
    partialDerivative i (fun y => f y - g y) x =
      partialDerivative i f x - partialDerivative i g x := by
  unfold partialDerivative
  rw [fderiv_fun_sub hf hg]
  rfl

theorem partialDerivative_doubleSum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f g : ι → κ → SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ∀ a b, DifferentiableAt ℝ (f a b) x)
    (hg : ∀ a b, DifferentiableAt ℝ (g a b) x) (i : SpatialIndex) :
    partialDerivative i (fun y => ∑ a, ∑ b, f a b y * g a b y) x =
      ∑ a, ∑ b, (partialDerivative i (f a b) x * g a b x +
        f a b x * partialDerivative i (g a b) x) := by
  classical
  have hinner (a : ι) : DifferentiableAt ℝ (fun y => ∑ b, f a b y * g a b y) x := by
    exact DifferentiableAt.fun_sum (A := fun b y => f a b y * g a b y)
      (u := Finset.univ) (fun b _ => (hf a b).mul (hg a b))
  rw [partialDerivative_sum (f := fun a y => ∑ b, f a b y * g a b y)
    Finset.univ (fun a _ => hinner a) i]
  apply Finset.sum_congr rfl
  intro a _
  rw [partialDerivative_sum (f := fun b y => f a b y * g a b y)
    Finset.univ (fun b _ => (hf a b).mul (hg a b)) i]
  simp_rw [partialDerivative_mul (hf a _) (hg a _)]

def scalarCurvatureFluxVector (metric : TensorField) (x : SpatialPoint)
    (m : SpatialIndex) : ℝ :=
  (∑ i, ∑ j, (metric x)⁻¹ i j * coordinateChristoffel metric x m i j) -
    ∑ i, ∑ a, (metric x)⁻¹ i m * coordinateChristoffel metric x a i a

def scalarCurvatureDivergence (metric : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ m, partialDerivative m (fun y => scalarCurvatureFluxVector metric y m) x

def scalarCurvatureQuadraticRemainder (metric : TensorField) (x : SpatialPoint) : ℝ :=
  (∑ i, ∑ j, (metric x)⁻¹ i j *
    ∑ a, ∑ b, (coordinateChristoffel metric x a a b * coordinateChristoffel metric x b i j -
      coordinateChristoffel metric x a j b * coordinateChristoffel metric x b i a)) -
  ∑ m, ((∑ i, ∑ j, partialDerivative m (fun y => (metric y)⁻¹ i j) x *
      coordinateChristoffel metric x m i j) -
    ∑ i, ∑ a, partialDerivative m (fun y => (metric y)⁻¹ i m) x *
      coordinateChristoffel metric x a i a)

theorem partialDerivative_scalarCurvatureFluxVector {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (hdet : (metric x).det ≠ 0)
    (m : SpatialIndex) :
    partialDerivative m (fun y => scalarCurvatureFluxVector metric y m) x =
      (∑ i, ∑ j, (partialDerivative m (fun y => (metric y)⁻¹ i j) x *
        coordinateChristoffel metric x m i j + (metric x)⁻¹ i j *
        partialDerivative m (fun y => coordinateChristoffel metric y m i j) x)) -
      ∑ i, ∑ a, (partialDerivative m (fun y => (metric y)⁻¹ i m) x *
        coordinateChristoffel metric x a i a + (metric x)⁻¹ i m *
        partialDerivative m (fun y => coordinateChristoffel metric y a i a) x) := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => (metric y)⁻¹ i j) x :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp x hinverse
  have hΓ (a i j : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a i j
  have hfirst : DifferentiableAt ℝ
      (fun y => ∑ i, ∑ j, (metric y)⁻¹ i j * coordinateChristoffel metric y m i j) x :=
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hentry i j).mul (hΓ m i j)).differentiableAt (by simp)
  have hsecond : DifferentiableAt ℝ
      (fun y => ∑ i, ∑ a, (metric y)⁻¹ i m * coordinateChristoffel metric y a i a) x :=
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ =>
      (hentry i m).mul (hΓ a i a)).differentiableAt (by simp)
  unfold scalarCurvatureFluxVector
  rw [partialDerivative_sub hfirst hsecond m]
  rw [partialDerivative_doubleSum_mul (fun i j => (hentry i j).differentiableAt (by simp))
    (fun i j => (hΓ m i j).differentiableAt (by simp)) m]
  rw [partialDerivative_doubleSum_mul (fun i _ => (hentry i m).differentiableAt (by simp))
    (fun i a => (hΓ a i a).differentiableAt (by simp)) m]

theorem scalarCurvature_eq_divergence_add_remainder {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (hdet : (metric x).det ≠ 0) :
    coordinateScalarCurvature metric x =
      scalarCurvatureDivergence metric x + scalarCurvatureQuadraticRemainder metric x := by
  have hfirst :
      (∑ m, ∑ i, ∑ j, (metric x)⁻¹ i j *
        partialDerivative m (fun y => coordinateChristoffel metric y m i j) x) =
      ∑ i, ∑ j, (metric x)⁻¹ i j *
        ∑ m, partialDerivative m (fun y => coordinateChristoffel metric y m i j) x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hsecond :
      (∑ m, ∑ i, ∑ a, (metric x)⁻¹ i m *
        partialDerivative m (fun y => coordinateChristoffel metric y a i a) x) =
      ∑ i, ∑ j, (metric x)⁻¹ i j *
        ∑ a, partialDerivative j (fun y => coordinateChristoffel metric y a i a) x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  have hdiv : scalarCurvatureDivergence metric x =
      (∑ m, ((∑ i, ∑ j, partialDerivative m (fun y => (metric y)⁻¹ i j) x *
        coordinateChristoffel metric x m i j) -
        ∑ i, ∑ a, partialDerivative m (fun y => (metric y)⁻¹ i m) x *
          coordinateChristoffel metric x a i a)) +
      ∑ i, ∑ j, (metric x)⁻¹ i j *
        ∑ a, (partialDerivative a (fun y => coordinateChristoffel metric y a i j) x -
          partialDerivative j (fun y => coordinateChristoffel metric y a i a) x) := by
    unfold scalarCurvatureDivergence
    simp_rw [partialDerivative_scalarCurvatureFluxVector hmetric hdet]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiv]
  unfold coordinateScalarCurvature coordinateRicci scalarCurvatureQuadraticRemainder
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem intrinsicScalarCurvature_eq_divergence_add_remainder (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.scalarCurvature (endChart.chart.symm x) =
      scalarCurvatureDivergence (endChart.metricInCoordinates data) x +
        scalarCurvatureQuadraticRemainder (endChart.metricInCoordinates data) x := by
  rw [endChart.scalarCurvature_eq_coordinates data hx]
  exact scalarCurvature_eq_divergence_add_remainder
    (endChart.metricInCoordinates_contDiffAt data hx)
    (endChart.metricInCoordinates_posDef data hx).det_pos.ne'

end AsymptoticEnd

end

end JSPPenrose
