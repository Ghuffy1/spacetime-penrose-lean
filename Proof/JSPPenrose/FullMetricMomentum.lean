module

public import JSPPenrose.CoordinateCurvatureJets
public import JSPPenrose.MomentumFlux

/-!
Finite coordinate divergence and inverse trace reversal for a full symmetric
metric matrix. All normal and tangential metric entries occur in the formulas.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def fullTensorTrace (metric tensor : CovariantTensor) : ℝ :=
  ∑ first, ∑ second, metric⁻¹ first second * tensor first second

def fullReconstructedTensor (metric momentumTensor : CovariantTensor) : CovariantTensor :=
  momentumTensor - (fullTensorTrace metric momentumTensor / 2) • metric

def fullTensorNormSquare (metric tensor : CovariantTensor) : ℝ :=
  ∑ first, ∑ second, ∑ third, ∑ fourth,
    metric⁻¹ first third * metric⁻¹ second fourth * tensor first second * tensor third fourth

def fullTensorDivergenceJet (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (tensor : CovariantTensor)
    (tensorFirst : SpatialIndex → CovariantTensor) (index : SpatialIndex) : ℝ :=
  ∑ first, ∑ second, metric⁻¹ first second *
    (tensorFirst first second index -
      (∑ upper, metricChristoffelJet metric metricFirst upper first second * tensor upper index) -
      (∑ upper, metricChristoffelJet metric metricFirst upper first index * tensor second upper))

def fullDivergenceFromPrincipal (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (tensor : CovariantTensor)
    (principal : SpatialIndex → ℝ) (index : SpatialIndex) : ℝ :=
  principal index - ∑ first, ∑ second, metric⁻¹ first second *
    ((∑ upper, metricChristoffelJet metric metricFirst upper first second * tensor upper index) +
      (∑ upper, metricChristoffelJet metric metricFirst upper first index * tensor second upper))

theorem fullTensorDivergenceJet_eq_principal (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (tensor : CovariantTensor)
    (tensorFirst : SpatialIndex → CovariantTensor) (index : SpatialIndex) :
    fullTensorDivergenceJet metric metricFirst tensor tensorFirst index =
      fullDivergenceFromPrincipal metric metricFirst tensor
        (fun index => ∑ first, ∑ second, metric⁻¹ first second * tensorFirst first second index) index := by
  unfold fullTensorDivergenceJet fullDivergenceFromPrincipal
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem fullTensorTrace_sub_smul (metric first second : CovariantTensor) (scalar : ℝ) :
    fullTensorTrace metric (first - scalar • second) =
      fullTensorTrace metric first - scalar * fullTensorTrace metric second := by
  unfold fullTensorTrace
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem fullTensorTrace_metric (metric : CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0) :
    fullTensorTrace metric metric = 3 := by
  have hrow (row : SpatialIndex) :
      (∑ column, metric⁻¹ row column * metric row column) = 1 := by
    calc
      _ = (metric⁻¹ * metric) row row := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun column _ => by rw [hsymmetric.apply row column]
      _ = 1 := by simp only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_apply_eq]
  simp only [fullTensorTrace, hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

theorem fullReconstructedTensor_trace (metric tensor : CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0) :
    fullTensorTrace metric (fullReconstructedTensor metric tensor) =
      -(fullTensorTrace metric tensor / 2) := by
  rw [fullReconstructedTensor, fullTensorTrace_sub_smul,
    fullTensorTrace_metric metric hsymmetric hdet]
  ring

theorem fullReconstructedTensor_traceReversal (metric tensor : CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0) :
    fullReconstructedTensor metric tensor -
        fullTensorTrace metric (fullReconstructedTensor metric tensor) • metric = tensor := by
  rw [fullReconstructedTensor_trace metric tensor hsymmetric hdet]
  ext row column
  simp only [fullReconstructedTensor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem inverse_contract_metric (metric : CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0)
    (first second : SpatialIndex) :
    (∑ upper, metric⁻¹ upper first * metric upper second) =
      (1 : CovariantTensor) first second := by
  calc
    _ = (metric⁻¹ * metric) first second := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun upper _ => by rw [hsymmetric.inv.apply first upper]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]

theorem metricChristoffelJet_lower (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0)
    (first second last : SpatialIndex) :
    (∑ upper, metricChristoffelJet metric metricFirst upper first second * metric upper last) =
      (metricFirst first last second + metricFirst second first last -
        metricFirst last first second) / 2 := by
  calc
    _ = ∑ upper, ((∑ lower, metric⁻¹ upper lower *
        (metricFirst first lower second + metricFirst second first lower -
          metricFirst lower first second)) * metric upper last) / 2 := by
      apply Finset.sum_congr rfl
      intro upper _
      rw [metricChristoffelJet, div_mul_eq_mul_div₀]
    _ = (∑ upper, ∑ lower, (metric⁻¹ upper lower * metric upper last) *
        (metricFirst first lower second + metricFirst second first lower -
          metricFirst lower first second)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro upper _
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro lower _
      ring
    _ = (∑ lower, (∑ upper, metric⁻¹ upper lower * metric upper last) *
        (metricFirst first lower second + metricFirst second first lower -
          metricFirst lower first second)) / 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp only [inverse_contract_metric metric hsymmetric hdet, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem metricChristoffelJet_compatibility (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor)
    (hsymmetric : metric.IsSymm) (hdet : metric.det ≠ 0)
    (hfirst : ∀ direction, (metricFirst direction).IsSymm)
    (first second last : SpatialIndex) :
    metricFirst first second last -
      (∑ upper, metricChristoffelJet metric metricFirst upper first second * metric upper last) -
      (∑ upper, metricChristoffelJet metric metricFirst upper first last * metric second upper) = 0 := by
  have hlast : (∑ upper, metricChristoffelJet metric metricFirst upper first last * metric second upper) =
      (metricFirst first second last + metricFirst last first second -
        metricFirst second first last) / 2 := by
    calc
      _ = ∑ upper, metricChristoffelJet metric metricFirst upper first last * metric upper second := by
        exact Finset.sum_congr rfl fun upper _ => by rw [hsymmetric.apply upper second]
      _ = _ := metricChristoffelJet_lower metric metricFirst hsymmetric hdet first last second
  rw [metricChristoffelJet_lower metric metricFirst hsymmetric hdet, hlast,
    (hfirst first).apply second last]
  ring

theorem fullTensorDivergenceJet_scaled_metric (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (scalar : ℝ)
    (scalarFirst : SpatialIndex → ℝ) (hsymmetric : metric.IsSymm)
    (hdet : metric.det ≠ 0) (hfirst : ∀ direction, (metricFirst direction).IsSymm)
    (index : SpatialIndex) :
    fullTensorDivergenceJet metric metricFirst (scalar • metric)
      (fun direction => scalarFirst direction • metric + scalar • metricFirst direction) index =
      scalarFirst index := by
  calc
    _ = ∑ first, ∑ second, metric⁻¹ first second *
        (scalarFirst first * metric second index + scalar *
          (metricFirst first second index -
            (∑ upper, metricChristoffelJet metric metricFirst upper first second * metric upper index) -
            (∑ upper, metricChristoffelJet metric metricFirst upper first index * metric second upper))) := by
      unfold fullTensorDivergenceJet
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      congr 1
      have hfirstSum : (∑ upper,
          metricChristoffelJet metric metricFirst upper first second * (scalar * metric upper index)) =
          scalar * ∑ upper, metricChristoffelJet metric metricFirst upper first second * metric upper index := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun upper _ => by ring
      have hsecondSum : (∑ upper,
          metricChristoffelJet metric metricFirst upper first index * (scalar * metric second upper)) =
          scalar * ∑ upper, metricChristoffelJet metric metricFirst upper first index * metric second upper := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun upper _ => by ring
      rw [hfirstSum, hsecondSum]
      ring
    _ = ∑ first, ∑ second, metric⁻¹ first second * (scalarFirst first * metric second index) := by
      simp only [metricChristoffelJet_compatibility metric metricFirst hsymmetric hdet hfirst,
        mul_zero, add_zero]
    _ = ∑ first, scalarFirst first * (1 : CovariantTensor) first index := by
      apply Finset.sum_congr rfl
      intro first _
      calc
        _ = scalarFirst first * (metric⁻¹ * metric) first index := by
          simp only [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun second _ => by ring
        _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
    _ = _ := by simp [Matrix.one_apply]

theorem tensorDivergence_eq_fullJet (metric tensor : TensorField) (point : SpatialPoint)
    (index : SpatialIndex) :
    tensorDivergence metric tensor point index =
      fullTensorDivergenceJet (metric point)
        (fun direction => tensorPartialDerivative direction metric point) (tensor point)
        (fun direction => tensorPartialDerivative direction tensor point) index := by
  rfl

theorem fullTensorDivergenceJet_add_first (metric : CovariantTensor)
    (metricFirst : SpatialIndex → CovariantTensor) (tensor : CovariantTensor)
    (tensorFirst extra : SpatialIndex → CovariantTensor) (index : SpatialIndex) :
    fullTensorDivergenceJet metric metricFirst tensor (fun direction => tensorFirst direction + extra direction) index =
      fullTensorDivergenceJet metric metricFirst tensor tensorFirst index +
        ∑ first, ∑ second, metric⁻¹ first second * extra first second index := by
  unfold fullTensorDivergenceJet
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro first _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro second _
  simp only [Matrix.add_apply]
  ring

theorem tensorDivergence_sub_full (metric first second : TensorField)
    (point : SpatialPoint) (hfirst : DifferentiableAt ℝ first point)
    (hsecond : DifferentiableAt ℝ second point) (index : SpatialIndex) :
    tensorDivergence metric (fun other => first other - second other) point index =
      tensorDivergence metric first point index - tensorDivergence metric second point index := by
  have hpartial (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => (first other - second other) row column) point =
        partialDerivative direction (fun other => first other row column) point -
          partialDerivative direction (fun other => second other row column) point :=
    partialDerivative_sub
      ((tensorEntryMap row column).differentiableAt.comp point hfirst)
      ((tensorEntryMap row column).differentiableAt.comp point hsecond) direction
  unfold tensorDivergence
  simp only [Matrix.sub_apply] at hpartial ⊢
  simp only [hpartial, mul_sub, Finset.sum_sub_distrib]
  ring

theorem tensorDivergence_full_scaled_metric (metric : TensorField) (scalar : SpatialPoint → ℝ)
    (point : SpatialPoint) (hmetric : ContDiffAt ℝ ∞ metric point)
    (hscalar : ContDiffAt ℝ ∞ scalar point)
    (hsymmetric : ∀ other, (metric other).IsSymm) (hdet : (metric point).det ≠ 0)
    (index : SpatialIndex) :
    tensorDivergence metric (fun other => scalar other • metric other) point index =
      partialDerivative index scalar point := by
  rw [tensorDivergence_eq_fullJet]
  have hfirst : (fun direction => tensorPartialDerivative direction
      (fun other => scalar other • metric other) point) =
      (fun direction => partialDerivative direction scalar point • metric point +
        scalar point • tensorPartialDerivative direction metric point) := by
    funext direction row column
    exact partialDerivative_mul (hscalar.differentiableAt (by simp))
      ((tensorEntryMap row column).differentiableAt.comp point
        (hmetric.differentiableAt (by simp))) direction
  rw [hfirst]
  apply fullTensorDivergenceJet_scaled_metric _ _ _ _ (hsymmetric point) hdet _ index
  intro direction
  change (tensorPartialDerivative direction metric point)ᵀ = _
  ext row column
  change partialDerivative direction (fun other => metric other column row) point =
    partialDerivative direction (fun other => metric other row column) point
  exact congrArg (fun function : SpatialPoint → ℝ => partialDerivative direction function point)
    (funext fun other => (hsymmetric other).apply row column)

def fullInverseTraceReversal (metric momentumTensor : TensorField) : TensorField :=
  fun point => fullReconstructedTensor (metric point) (momentumTensor point)

theorem fullInverseTraceReversal_contDiffAt (metric momentumTensor : TensorField)
    (point : SpatialPoint) (hmetric : ContDiffAt ℝ ∞ metric point)
    (htensor : ContDiffAt ℝ ∞ momentumTensor point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (fullInverseTraceReversal metric momentumTensor) point :=
  htensor.sub (((contDiffAt_tensorTrace hmetric htensor hdet).div_const 2).smul hmetric)

theorem fullInverseTraceReversal_momentum (metric momentumTensor : TensorField)
    (point : SpatialPoint) (hmetric : ContDiffAt ℝ ∞ metric point)
    (htensor : ContDiffAt ℝ ∞ momentumTensor point) (hdet : (metric point).det ≠ 0)
    (hsymmetric : ∀ other, (metric other).IsSymm) (index : SpatialIndex) :
    momentumDensity metric (fullInverseTraceReversal metric momentumTensor) point index =
      tensorDivergence metric momentumTensor point index := by
  let scalar := fun other => tensorTrace metric momentumTensor other / 2
  have hscalar : ContDiffAt ℝ ∞ scalar point :=
    (contDiffAt_tensorTrace hmetric htensor hdet).div_const 2
  have hscaled : ContDiffAt ℝ ∞ (fun other => scalar other • metric other) point :=
    hscalar.smul hmetric
  have hdetNear := (contDiffAt_tensor_det fun row column =>
    (tensorEntryMap row column).contDiff.contDiffAt.comp point hmetric).continuousAt.eventually_ne hdet
  have htrace : tensorTrace metric (fullInverseTraceReversal metric momentumTensor) =ᶠ[𝓝 point]
      (fun other => -scalar other) := by
    filter_upwards [hdetNear] with other hother
    exact fullReconstructedTensor_trace (metric other) (momentumTensor other)
      (hsymmetric other) hother
  have htraceDerivative : partialDerivative index
      (tensorTrace metric (fullInverseTraceReversal metric momentumTensor)) point =
        -partialDerivative index scalar point := by
    have h := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
      (htrace.fderiv_eq (𝕜 := ℝ))
    change partialDerivative index (tensorTrace metric (fullInverseTraceReversal metric momentumTensor))
      point = partialDerivative index (fun other => -scalar other) point at h
    simpa only [partialDerivative_neg] using h
  change tensorDivergence metric (fun other => momentumTensor other - scalar other • metric other)
      point index -
    partialDerivative index (tensorTrace metric (fullInverseTraceReversal metric momentumTensor)) point = _
  rw [tensorDivergence_sub_full metric momentumTensor (fun other => scalar other • metric other) point
    (htensor.differentiableAt (by simp)) (hscaled.differentiableAt (by simp)) index,
    tensorDivergence_full_scaled_metric metric scalar point hmetric hscalar hsymmetric hdet index,
    htraceDerivative]
  ring

end

end JSPPenrose.CollarCoordinates
