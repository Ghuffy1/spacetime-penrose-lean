module

public import JSPPenrose.BoundedInverseWeakDerivative
public import JSPPenrose.BoundedMetricWeakDerivative
public import JSPPenrose.CoordinateJangFlux

/-!
The viscous coordinate Jang flux has genuine L2 weak first derivatives
for bounded H1 gradient components. Its derivative is obtained from
finite product rules and a compact positive reciprocal chain rule.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace JSPPenrose.Jang

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace
open WeakRegularizedSource

def coordinateLinearWeakDerivative
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (row : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  ∑ column : SpatialIndex,
    (coefficient point row column • vectorDerivative column point +
      vector point column • coefficientDerivative row column point)

def coordinateWeightWeakDerivative
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (1 / (2 * coefficientWeight (Elliptic.matrixCLM (coefficient point)) (vector point))) •
    metricRadicandWeakDerivative coefficient vector (fun _ => 1)
      coefficientDerivative vectorDerivative (fun _ => 0) point

def coordinateViscousFluxWeakDerivative
    (density : SpatialPoint → ℝ) (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (densityDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (viscosity : ℝ) (row : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  let weight := coefficientWeight (Elliptic.matrixCLM (coefficient point)) (vector point)
  let linear := (Elliptic.matrixCLM (coefficient point) (vector point)) row
  (density point * (weight⁻¹ + viscosity)) •
      coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row point +
    linear • ((weight⁻¹ + viscosity) • densityDerivative point +
      density point • (-((weight ^ 2)⁻¹) •
        coordinateWeightWeakDerivative coefficient vector coefficientDerivative vectorDerivative point))

theorem bounded_coordinate_flux_hasWeakFDerivOn
    (region : Opens SpatialPoint) [IsFiniteMeasure (volume.restrict (region : Set SpatialPoint))]
    (density : SpatialPoint → ℝ) (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (densityDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hdensity : EllipticPdes.HasWeakFDerivOn region density densityDerivative volume)
    (hcoefficient : ∀ row column, EllipticPdes.HasWeakFDerivOn region
      (fun point => coefficient point row column) (coefficientDerivative row column) volume)
    (hvector : ∀ row, EllipticPdes.HasWeakFDerivOn region
      (fun point => vector point row) (vectorDerivative row) volume)
    (hdensityL2 : MemLp densityDerivative 2 (volume.restrict region))
    (hcoefficientL2 : ∀ row column, MemLp (coefficientDerivative row column) 2 (volume.restrict region))
    (hvectorL2 : ∀ row, MemLp (vectorDerivative row) 2 (volume.restrict region))
    (bound : ℝ) (hbound : 1 ≤ bound)
    (hdensityBound : ∀ᵐ point ∂volume.restrict region, |density point| ≤ bound)
    (hcoefficientBound : ∀ row column, ∀ᵐ point ∂volume.restrict region,
      |coefficient point row column| ≤ bound)
    (hvectorBound : ∀ row, ∀ᵐ point ∂volume.restrict region, |vector point row| ≤ bound)
    (hpositive : ∀ᵐ point ∂volume.restrict region,
      0 ≤ inner ℝ (Elliptic.matrixCLM (coefficient point) (vector point)) (vector point))
    (viscosity : ℝ) :
    ∀ row, EllipticPdes.HasWeakFDerivOn region
        (fun point => (weightedViscousCoefficientFlux (density point)
          (Elliptic.matrixCLM (coefficient point)) viscosity (vector point)) row)
        (coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
          coefficientDerivative vectorDerivative viscosity row) volume ∧
      MemLp (coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
          coefficientDerivative vectorDerivative viscosity row) 2 (volume.restrict region) := by
  classical
  have hboundNonnegative : 0 ≤ bound := zero_le_one.trans hbound
  have hconstant (value : ℝ) : EllipticPdes.HasWeakFDerivOn region
      (fun _ : SpatialPoint => value) (fun _ => 0) volume := by
    have h := EllipticPdes.hasWeakFDerivOn_fderiv (Ω := region) (μ := volume)
      (u := fun _ : SpatialPoint => value) contDiffOn_const
    apply h.congr_ae EventuallyEq.rfl
    exact Eventually.of_forall fun point => fderiv_const_apply value
  let weight := fun point => coefficientWeight (Elliptic.matrixCLM (coefficient point)) (vector point)
  have hweightLower : ∀ᵐ point ∂volume.restrict region, 1 ≤ weight point := by
    filter_upwards [hpositive] with point hpoint
    change 1 ≤ Real.sqrt (1 + inner ℝ (Elliptic.matrixCLM (coefficient point) (vector point)) (vector point))
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have hroot := bounded_metric_source_hasWeakFDerivOn (region := region) coefficient vector
    (fun _ => 1) (fun _ => 1) (fun _ => 0) coefficientDerivative vectorDerivative
    (fun _ => 0) (fun _ => 0) (fun _ => 0) hcoefficient hvector
    (hconstant 1) (hconstant 1) (hconstant 0) hcoefficientL2 hvectorL2
      (by
        exact memLp_const (0 : SpatialPoint →L[ℝ] ℝ))
    bound 1 hboundNonnegative (by norm_num) hcoefficientBound hvectorBound
    (Eventually.of_forall fun _ => by simpa only [abs_one] using hbound)
    (Eventually.of_forall fun _ => by simpa only [abs_one] using hbound)
    (hpositive.mono fun point hpoint => by simpa only [one_pow] using le_add_of_nonneg_left hpoint)
  have hweightWeak : EllipticPdes.HasWeakFDerivOn region weight
      (coordinateWeightWeakDerivative coefficient vector coefficientDerivative vectorDerivative) volume := by
    have hvalue :
        (fun point => (1 : ℝ) * RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (vector point) 1 + 0) = weight := by
      funext point
      simp only [weight, coefficientWeight, RegularizedNorm.metricValue,
        one_pow, one_mul, add_zero, zero_add, add_comm]
    have hderivative :
        metricSourceWeakDerivative coefficient vector (fun _ => 1) (fun _ => 1) (fun _ => 0)
          coefficientDerivative vectorDerivative (fun _ => 0) (fun _ => 0) (fun _ => 0) =
        coordinateWeightWeakDerivative coefficient vector coefficientDerivative vectorDerivative := by
      funext point
      simp only [metricSourceWeakDerivative, coordinateWeightWeakDerivative, coefficientWeight,
        RegularizedNorm.metricValue, one_pow, one_smul, smul_zero, add_zero, zero_add, add_comm]
    rw [hvalue, hderivative] at hroot
    exact hroot
  let quadraticDerivative := metricRadicandWeakDerivative coefficient vector (fun _ => 1)
    coefficientDerivative vectorDerivative (fun _ => 0)
  have hquadraticMem : MemLp quadraticDerivative 2 (volume.restrict region) := by
    have hterms (row column : SpatialIndex) : MemLp (fun point =>
        (coefficient point row column * vector point row) • vectorDerivative column point +
          vector point column • (coefficient point row column • vectorDerivative row point +
            vector point row • coefficientDerivative row column point)) 2 (volume.restrict region) := by
      have hproductBound : ∀ᵐ point ∂volume.restrict region,
          |coefficient point row column * vector point row| ≤ bound * bound := by
        filter_upwards [hcoefficientBound row column, hvectorBound row] with point hc hv
        rw [abs_mul]
        exact mul_le_mul hc hv (abs_nonneg _) hboundNonnegative
      exact (memLp_smul_of_bounded
        ((hcoefficient row column 0).locallyIntegrableOn_fun.aestronglyMeasurable.mul
          (hvector row 0).locallyIntegrableOn_fun.aestronglyMeasurable)
        (hvectorL2 column) hproductBound).add
          (memLp_smul_of_bounded (hvector column 0).locallyIntegrableOn_fun.aestronglyMeasurable
            ((memLp_smul_of_bounded (hcoefficient row column 0).locallyIntegrableOn_fun.aestronglyMeasurable
              (hvectorL2 row) (hcoefficientBound row column)).add
              (memLp_smul_of_bounded (hvector row 0).locallyIntegrableOn_fun.aestronglyMeasurable
                (hcoefficientL2 row column) (hvectorBound row))) (hvectorBound column))
    let term (row column : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
      (coefficient point row column * vector point row) • vectorDerivative column point +
        vector point column • (coefficient point row column • vectorDerivative row point +
          vector point row • coefficientDerivative row column point)
    have hrow (row : SpatialIndex) : MemLp
        (fun point => ∑ column : SpatialIndex, term row column point) 2 (volume.restrict region) := by
      change MemLp (∑ column : SpatialIndex, term row column) 2 (volume.restrict region)
      exact memLp_finsetSum' (μ := volume.restrict region) (p := 2)
        (f := term row) Finset.univ (fun column _ => hterms row column)
    have hsum : MemLp (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        term row column point) 2 (volume.restrict region) := by
      change MemLp (∑ row : SpatialIndex, fun point => ∑ column : SpatialIndex,
        term row column point) 2 (volume.restrict region)
      exact memLp_finsetSum' (μ := volume.restrict region) (p := 2)
        (f := fun row point => ∑ column : SpatialIndex, term row column point)
        Finset.univ (fun row _ => hrow row)
    have hformula : quadraticDerivative =
        (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex, term row column point) := by
      funext point
      change (∑ row : SpatialIndex, ∑ column : SpatialIndex, term row column point) +
        (2 * (1 : ℝ)) • (0 : SpatialPoint →L[ℝ] ℝ) = _
      simp only [smul_zero, add_zero]
    rw [hformula]
    exact hsum
  have hweightFactor : ∀ᵐ point ∂volume.restrict region, |1 / (2 * weight point)| ≤ 1 := by
    filter_upwards [hweightLower] with point hpoint
    rw [abs_of_pos (by positivity : 0 < 1 / (2 * weight point))]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hweightMem : MemLp (coordinateWeightWeakDerivative coefficient vector
      coefficientDerivative vectorDerivative) 2 (volume.restrict region) := by
    have hfactorMeasurable : AEStronglyMeasurable (fun point => 1 / (2 * weight point))
        (volume.restrict region) := by
      simpa +instances only [one_div, Pi.inv_apply, Pi.mul_apply, one_mul] using!
        ((hweightWeak 0).locallyIntegrableOn_fun.aestronglyMeasurable.const_mul 2).inv₀
    exact memLp_smul_of_bounded hfactorMeasurable hquadraticMem hweightFactor
  have hweightBound : ∀ᵐ point ∂volume.restrict region, weight point ≤ Real.sqrt (1 + 9 * bound ^ 3) := by
    filter_upwards [ae_all_iff.mpr (fun row => ae_all_iff.mpr (hcoefficientBound row)),
      ae_all_iff.mpr hvectorBound] with point hc hv
    apply Real.sqrt_le_sqrt
    apply add_le_add_right
    rw [← coordinate_quadratic_eq_inner]
    calc
      (∑ row, ∑ column, coefficient point row column * vector point row * vector point column) ≤
          ∑ _row : SpatialIndex, ∑ _column : SpatialIndex, bound ^ 3 := by
        apply Finset.sum_le_sum
        intro row _
        apply Finset.sum_le_sum
        intro column _
        have h := mul_le_mul (mul_le_mul (hc row column) (hv row) (abs_nonneg _) hboundNonnegative)
          (hv column) (abs_nonneg _) (mul_nonneg hboundNonnegative hboundNonnegative)
        exact (le_abs_self _).trans (by simpa only [abs_mul, pow_succ, pow_one, pow_zero, one_mul] using h)
      _ = 9 * bound ^ 3 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hweightRange : ∀ᵐ point ∂volume.restrict region,
      weight point ∈ Icc 1 (Real.sqrt (1 + 9 * bound ^ 3)) :=
    hweightLower.and hweightBound
  obtain ⟨hinverse, hinverseMem⟩ := weak_inverse_of_positive_range hweightWeak
    (by norm_num : (0 : ℝ) < 1) hweightRange hweightMem
  have hinverseBound : ∀ᵐ point ∂volume.restrict region, |(weight point)⁻¹| ≤ 1 := by
    filter_upwards [hweightLower] with point hpoint
    rw [abs_inv, abs_of_pos (lt_of_lt_of_le zero_lt_one hpoint)]
    exact inv_le_one_of_one_le₀ hpoint
  let scalar := fun point => (weight point)⁻¹ + viscosity
  let scalarDerivative := fun point => -((weight point) ^ 2)⁻¹ •
    coordinateWeightWeakDerivative coefficient vector coefficientDerivative vectorDerivative point
  have hscalarWeak : EllipticPdes.HasWeakFDerivOn region scalar scalarDerivative volume := by
    have h := hinverse.add (hconstant viscosity)
    apply h.congr_ae EventuallyEq.rfl
    exact Eventually.of_forall fun point => add_zero _
  have hscalarBound : ∀ᵐ point ∂volume.restrict region, |scalar point| ≤ 1 + |viscosity| :=
    hinverseBound.mono fun point hpoint => (abs_add_le _ _).trans (add_le_add hpoint le_rfl)
  have hfactorWeak := weak_mul_of_bounded hdensity hscalarWeak hdensityBound hscalarBound
  have hfactorBound : ∀ᵐ point ∂volume.restrict region,
      |density point * scalar point| ≤ bound * (1 + |viscosity|) := by
    filter_upwards [hdensityBound, hscalarBound] with point hd hs
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) hboundNonnegative
  have hfactorMem : MemLp (fun point => density point • scalarDerivative point +
      scalar point • densityDerivative point) 2 (volume.restrict region) :=
    (memLp_smul_of_bounded (hdensity 0).locallyIntegrableOn_fun.aestronglyMeasurable hinverseMem hdensityBound).add
      (memLp_smul_of_bounded (hscalarWeak 0).locallyIntegrableOn_fun.aestronglyMeasurable hdensityL2 hscalarBound)
  intro row
  let linear := fun point => (Elliptic.matrixCLM (coefficient point) (vector point)) row
  let dterm := fun (i : SpatialIndex) (x : SpatialPoint) =>
    coefficient x row i • vectorDerivative i x + vector x i • coefficientDerivative row i x
  have derivativeSum : (∑ i : SpatialIndex, dterm i) =
      coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row := by
    funext x
    simp only [Finset.sum_apply,dterm,coordinateLinearWeakDerivative]
  have hlinearWeak : EllipticPdes.HasWeakFDerivOn region linear
      (coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row) volume := by
    have hsum := EllipticPdes.HasWeakFDerivOn.sum (Ω := region) (μ := volume)
      (Finset.univ : Finset SpatialIndex) (fun column _ =>
        weak_mul_of_bounded (hcoefficient row column) (hvector column)
          (hcoefficientBound row column) (hvectorBound column))
    have valueSum : (∑ i : SpatialIndex, fun x => coefficient x row i * vector x i) = linear := by
      funext x
      simp only [Finset.sum_apply,linear,Elliptic.matrixCLM_apply]
    rw [←valueSum,←derivativeSum]
    exact hsum
  have hlinearMem : MemLp (coordinateLinearWeakDerivative coefficient vector
      coefficientDerivative vectorDerivative row) 2 (volume.restrict region) := by
    rw [←derivativeSum]
    have each (column : SpatialIndex) : MemLp (dterm column) 2 (volume.restrict region) := by
      have a := memLp_smul_of_bounded (hcoefficient row column 0).locallyIntegrableOn_fun.aestronglyMeasurable
        (hvectorL2 column) (hcoefficientBound row column)
      have b := memLp_smul_of_bounded (hvector column 0).locallyIntegrableOn_fun.aestronglyMeasurable
        (hcoefficientL2 row column) (hvectorBound column)
      exact a.add b
    exact memLp_finsetSum' (f := dterm) (p := 2) (μ := volume.restrict region)
      (Finset.univ : Finset SpatialIndex) (fun i _ => each i)
  have hlinearBound : ∀ᵐ point ∂volume.restrict region, |linear point| ≤ 3 * bound ^ 2 := by
    filter_upwards [ae_all_iff.mpr (hcoefficientBound row), ae_all_iff.mpr hvectorBound] with point hc hv
    change |∑ column, coefficient point row column * vector point column| ≤ _
    calc
      _ ≤ ∑ column, |coefficient point row column * vector point column| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _column : SpatialIndex, bound ^ 2 := Finset.sum_le_sum fun column _ => by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hc column) (hv column) (abs_nonneg _) hboundNonnegative
      _ = _ := by norm_num [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hproduct := weak_mul_of_bounded hfactorWeak hlinearWeak hfactorBound hlinearBound
  have hproductMem : MemLp (fun point => (density point * scalar point) •
      coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row point +
      linear point • (density point • scalarDerivative point + scalar point • densityDerivative point))
      2 (volume.restrict region) :=
    (memLp_smul_of_bounded (hfactorWeak 0).locallyIntegrableOn_fun.aestronglyMeasurable
      hlinearMem hfactorBound).add
      (memLp_smul_of_bounded (hlinearWeak 0).locallyIntegrableOn_fun.aestronglyMeasurable
        hfactorMem hlinearBound)
  have hvalueFormula (point : SpatialPoint) : density point * scalar point * linear point =
      weightedViscousCoefficientFlux (density point) (Elliptic.matrixCLM (coefficient point))
        viscosity (vector point) row := by
    simp only [scalar, weight, linear, weightedViscousCoefficientFlux, viscousCoefficientFlux,
      coefficientFlux, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hderivativeFormula : (fun point => (density point * scalar point) •
      coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row point +
      linear point • (density point • scalarDerivative point + scalar point • densityDerivative point)) =
      coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
        coefficientDerivative vectorDerivative viscosity row := by
    funext point
    dsimp only [coordinateViscousFluxWeakDerivative, scalar, scalarDerivative, weight, linear]
    congr 1
    congr 1
    exact add_comm _ _
  exact ⟨hproduct.congr_ae (Eventually.of_forall hvalueFormula)
    (Eventually.of_forall fun point => congrFun hderivativeFormula point), hderivativeFormula ▸ hproductMem⟩

end

end JSPPenrose.Jang
