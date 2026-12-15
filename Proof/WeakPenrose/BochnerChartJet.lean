module

public import WeakPenrose.InteriorBochnerGreen
public import JSPPenrose.CoordinateCovariantHessian
public import JSPPenrose.LocalCoordinateScalarCurvature
public import JSPPenrose.LocalCoordinateVolumeDensity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle ContinuousLinearMap Manifold Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Elementwise

local notation "Derivative" => SpatialPoint →L[ℝ] ℝ
local notation "SecondDerivative" => SpatialPoint →L[ℝ] Derivative

/-- The finite jet used by the weak Bochner pairing consists of the first
two derivatives of the potential and the value and first derivative of the test. -/
abbrev BochnerJet := Derivative × SecondDerivative × ℝ × Derivative

def bochnerJet (function test : SpatialPoint → ℝ) (point : SpatialPoint) : BochnerJet :=
  (fderiv ℝ function point, fderiv ℝ (fderiv ℝ function) point, test point, fderiv ℝ test point)

def jetGradient (metric : TensorField) (point : SpatialPoint)
    (derivative : Derivative) (row : SpatialIndex) : ℝ :=
  ∑ column, (metric point)⁻¹ row column * derivative (spatialDirection column)

def jetHessian (metric : TensorField) (point : SpatialPoint)
    (first : Derivative) (second : SecondDerivative) (row column : SpatialIndex) : ℝ :=
  second (spatialDirection row) (spatialDirection column) -
    ∑ upper, coordinateChristoffel metric point upper row column * first (spatialDirection upper)

def bochnerJetIntegrand (metric : TensorField) (density : SpatialPoint → ℝ)
    (input : SpatialPoint × BochnerJet) : ℝ :=
  let point := input.1
  let jet := input.2
  let grad := jetGradient metric point jet.1
  let gradTest := jetGradient metric point jet.2.2.2
  let hess := jetHessian metric point jet.1 jet.2.1
  let trace := tensorTrace metric (fun _ => hess) point
  let normSquare := tensorNormSq metric (fun _ => hess) point
  let ricci := ∑ row, ∑ column, grad row * grad column * coordinateRicci metric point row column
  let testedHessian := ∑ row, ∑ column, grad row * gradTest column * hess row column
  let testDerivative := ∑ row, grad row * jet.2.2.2 (spatialDirection row)
  density point * (testedHessian - trace * testDerivative +
    jet.2.2.1 * (normSquare - trace ^ 2 + ricci))

private theorem coordinateRicci_contDiffAt
    {metric : TensorField} {point : SpatialPoint} (hmetric : ContDiffAt ℝ ∞ metric point)
    (hdet : (metric point).det ≠ 0) (row column : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun x => coordinateRicci metric x row column) point := by
  have hchristoffel (a b c : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a b c
  have hpartial (i a b c : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative i (fun x => coordinateChristoffel metric x a b c)) point :=
    ((hchristoffel a b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold coordinateRicci
  exact (ContDiffAt.sum fun a _ =>
    (hpartial a a row column).sub (hpartial column a row a)).add
      (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
        ((hchristoffel a a b).mul (hchristoffel b row column)).sub
          ((hchristoffel a column b).mul (hchristoffel b row a)))

/-- The jet integrand depends smoothly on the point and the jet wherever
the metric is smooth and nonsingular. -/
theorem bochnerJetIntegrand_contDiffAt
    {metric : TensorField} {density : SpatialPoint → ℝ} {input : SpatialPoint × BochnerJet}
    (hmetric : ContDiffAt ℝ ∞ metric input.1) (hdet : (metric input.1).det ≠ 0)
    (hdensity : ContDiffAt ℝ ∞ density input.1) :
    ContDiffAt ℝ ∞ (bochnerJetIntegrand metric density) input := by
  let point := fun z : SpatialPoint × BochnerJet => z.1
  let first := fun z : SpatialPoint × BochnerJet => z.2.1
  let second := fun z : SpatialPoint × BochnerJet => z.2.2.1
  let test := fun z : SpatialPoint × BochnerJet => z.2.2.2.1
  let testFirst := fun z : SpatialPoint × BochnerJet => z.2.2.2.2
  have hp : ContDiffAt ℝ ∞ point input := contDiff_fst.contDiffAt
  have hf : ContDiffAt ℝ ∞ first input := contDiff_snd.fst.contDiffAt
  have hs : ContDiffAt ℝ ∞ second input := contDiff_snd.snd.fst.contDiffAt
  have ht : ContDiffAt ℝ ∞ test input := contDiff_snd.snd.snd.fst.contDiffAt
  have htf : ContDiffAt ℝ ∞ testFirst input := contDiff_snd.snd.snd.snd.contDiffAt
  have hi (i j : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun z => (metric (point z))⁻¹ i j) input :=
    ((tensorEntryMap i j).contDiff.contDiffAt.comp _ (contDiffAt_tensor_inverse hmetric hdet)).comp _ hp
  have hg (i : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun z => jetGradient metric (point z) (first z) i) input := by
    unfold jetGradient
    exact ContDiffAt.sum fun j _ => (hi i j).mul (hf.clm_apply contDiffAt_const)
  have hgt (i : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun z => jetGradient metric (point z) (testFirst z) i) input := by
    unfold jetGradient
    exact ContDiffAt.sum fun j _ => (hi i j).mul (htf.clm_apply contDiffAt_const)
  have hh (i j : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun z => jetHessian metric (point z) (first z) (second z) i j) input := by
    unfold jetHessian
    exact ((hs.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
      (ContDiffAt.sum fun k _ =>
        ((contDiffAt_coordinateChristoffel hmetric hdet k i j).comp _ hp).mul
          (hf.clm_apply contDiffAt_const))
  have hlap : ContDiffAt ℝ ∞
      (fun z => tensorTrace metric (fun _ => jetHessian metric (point z) (first z) (second z)) (point z))
      input := ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hi i j).mul (hh i j)
  have hn : ContDiffAt ℝ ∞
      (fun z => tensorNormSq metric (fun _ => jetHessian metric (point z) (first z) (second z)) (point z))
      input := ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
          (((hi i k).mul (hi j l)).mul (hh i j)).mul (hh k l)
  have hr : ContDiffAt ℝ ∞ (fun z => ∑ i, ∑ j,
      jetGradient metric (point z) (first z) i * jetGradient metric (point z) (first z) j *
        coordinateRicci metric (point z) i j) input :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((hg i).mul (hg j)).mul ((coordinateRicci_contDiffAt hmetric hdet i j).comp _ hp)
  have hpair : ContDiffAt ℝ ∞ (fun z => ∑ i, ∑ j,
      jetGradient metric (point z) (first z) i * jetGradient metric (point z) (testFirst z) j *
        jetHessian metric (point z) (first z) (second z) i j) input :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ((hg i).mul (hgt j)).mul (hh i j)
  have htestDerivative : ContDiffAt ℝ ∞ (fun z => ∑ i,
      jetGradient metric (point z) (first z) i * testFirst z (spatialDirection i)) input :=
    ContDiffAt.sum fun i _ =>
      (hg i).mul (htf.clm_apply (contDiffAt_const (c := spatialDirection i)))
  exact (hdensity.comp _ hp).mul ((hpair.sub (hlap.mul htestDerivative)).add
    (ht.mul ((hn.sub (hlap.pow 2)).add hr)))

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private theorem tensor_gradients_eq_coordinate_sum
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (first second : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first (chart.chart.symm point))
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second (chart.chart.symm point)) :
    tensor (chart.chart.symm point) (data.gradient first (chart.chart.symm point))
      (data.gradient second (chart.chart.symm point)) =
        ∑ i, ∑ j, coordinateGradient (chart.metricInCoordinates data) (first ∘ chart.chart.symm) point i *
          coordinateGradient (chart.metricInCoordinates data) (second ∘ chart.chart.symm) point j *
          tensor (chart.chart.symm point) (chart.coordinateVector i (chart.chart.symm point))
            (chart.coordinateVector j (chart.chart.symm point)) := by
  rw [chart.gradient_eq_coordinates_at data first hpoint hfirst,
    chart.gradient_eq_coordinates_at data second hpoint hsecond]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bochnerGreenIntegrand_eq_jetIntegrand
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function test : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point))
    (htest : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) test (chart.chart.symm point)) :
    chart.volumeDensity data point * data.bochnerGreenIntegrand function test (chart.chart.symm point) =
    bochnerJetIntegrand (chart.metricInCoordinates data) (chart.volumeDensity data)
      (point, bochnerJet (function ∘ chart.chart.symm) (test ∘ chart.chart.symm) point) := by
  let metric := chart.metricInCoordinates data
  let localFunction := function ∘ chart.chart.symm
  let localTest := test ∘ chart.chart.symm
  have hlocal := chart.scalar_contDiffAt_of_contMDiffAt_two function hpoint hfunction
  have hdiff := hfunction.mdifferentiableAt (by norm_num)
  have hhess :
      coordinateHessian metric localFunction point =
        jetHessian metric point (fderiv ℝ localFunction point) (fderiv ℝ (fderiv ℝ localFunction) point) := by
    funext i j
    unfold coordinateHessian jetHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hlocal i j]
    rfl
  have hderivative : mvfderiv (I := 𝓡∂ 3) test (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) =
        ∑ i, coordinateGradient metric localFunction point i * partialDerivative i localTest point := by
    rw [chart.gradient_eq_coordinates_at data function hpoint hdiff]
    simp only [map_sum, map_smul, smul_eq_mul, chart.coordinateVector_derivative _ hpoint htest]
    rfl
  have hpair := tensor_gradients_eq_coordinate_sum chart data (data.hessianTensor function) function test
    hpoint hdiff htest
  simp_rw [chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data function _ _ hpoint hfunction] at hpair
  have hricci := tensor_gradients_eq_coordinate_sum chart data data.ricciTensor function function
    hpoint hdiff hdiff
  simp_rw [chart.ricciTensor_eq_coordinates data _ _ hpoint] at hricci
  rw [SmoothInitialData.bochnerGreenIntegrand, hpair, ← data.ricciTensor_apply, hricci, hderivative,
    chart.laplacian_eq_coordinates_of_contMDiffAt_two data function hpoint hfunction,
    chart.hessian_normSquare_eq_coordinate data function hpoint hfunction]
  change _ = bochnerJetIntegrand metric (chart.volumeDensity data) (point, bochnerJet localFunction localTest point)
  simp only [coordinateLaplacian, tensorTrace, tensorNormSq]
  dsimp only [metric, localFunction] at hhess
  simp_rw [hhess]
  rfl

end

end JSPPenrose.SmoothCoordinateChart
