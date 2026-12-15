module

public import JSPPenrose.WeakRegularizedSourceH1
public import JSPPenrose.CoordinateRegularizedNormDerivative
public import JSPPenrose.ScalarSourceH1
public import JSPPenrose.CoordinateWeakSourceH1
public import JSPPenrose.MetricRegularizedSourceL2

/-!
The bounded-vector weak chain rule retains its explicit derivative.
The derivative estimate cancels the vector size against the positive
metric norm, so its constant is independent of the vector bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

def metricRadicandWeakDerivative
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    ((coefficient point first second * vector point first) • vectorDerivative second point +
      vector point second • (coefficient point first second • vectorDerivative first point +
        vector point first • coefficientDerivative first second point))) +
    (2 * regularizer point) • regularizerDerivative point

def metricSourceWeakDerivative
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  weight point • ((1 / (2 * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point))) •
      metricRadicandWeakDerivative coefficient vector regularizer coefficientDerivative
        vectorDerivative regularizerDerivative point) +
    RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
      (vector point) (regularizer point) • weightDerivative point + forcingDerivative point

variable {region : Opens SpatialPoint}

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
theorem bounded_metric_source_hasWeakFDerivOn
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ first second, EllipticPdes.HasWeakFDerivOn region
      (fun point => coefficient point first second) (coefficientDerivative first second) volume)
    (hvector : ∀ index, EllipticPdes.HasWeakFDerivOn region
      (fun point => vector point index) (vectorDerivative index) volume)
    (hregularizer : EllipticPdes.HasWeakFDerivOn region regularizer regularizerDerivative volume)
    (hweight : EllipticPdes.HasWeakFDerivOn region weight weightDerivative volume)
    (hforcing : EllipticPdes.HasWeakFDerivOn region forcing forcingDerivative volume)
    (hcoefficientL2 : ∀ first second, MemLp (coefficientDerivative first second) 2 (volume.restrict region))
    (hvectorL2 : ∀ index, MemLp (vectorDerivative index) 2 (volume.restrict region))
    (hregularizerL2 : MemLp regularizerDerivative 2 (volume.restrict region))
    (bound lower : ℝ) (hbound : 0 ≤ bound) (hlower : 0 < lower)
    (hcoefficientBound : ∀ first second, ∀ᵐ point ∂volume.restrict region,
      |coefficient point first second| ≤ bound)
    (hvectorBound : ∀ index, ∀ᵐ point ∂volume.restrict region, |vector point index| ≤ bound)
    (hregularizerBound : ∀ᵐ point ∂volume.restrict region, |regularizer point| ≤ bound)
    (hweightBound : ∀ᵐ point ∂volume.restrict region, |weight point| ≤ bound)
    (hpositive : ∀ᵐ point ∂volume.restrict region,
      lower ≤ ⟪Elliptic.matrixCLM (coefficient point) (vector point), vector point⟫ +
        regularizer point ^ 2) :
    EllipticPdes.HasWeakFDerivOn region
      (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
      (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative) volume := by
  let term (first second : SpatialIndex) (point : SpatialPoint) : ℝ :=
    coefficient point first second * vector point first * vector point second
  let termDerivative (first second : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
    (coefficient point first second * vector point first) • vectorDerivative second point +
      vector point second • (coefficient point first second • vectorDerivative first point +
        vector point first • coefficientDerivative first second point)
  have hterm (first second : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (term first second) (termDerivative first second) volume := by
    have hproduct := weak_mul_of_bounded (hcoefficient first second) (hvector first)
      (hcoefficientBound first second) (hvectorBound first)
    have hproductBound : ∀ᵐ point ∂volume.restrict region,
        |coefficient point first second * vector point first| ≤ bound * bound := by
      filter_upwards [hcoefficientBound first second, hvectorBound first] with point hc hv
      rw [abs_mul]
      exact mul_le_mul hc hv (abs_nonneg _) hbound
    exact weak_mul_of_bounded hproduct (hvector second) hproductBound (hvectorBound second)
  have htermMem (first second : SpatialIndex) :
      MemLp (termDerivative first second) 2 (volume.restrict region) := by
    have hfirst := memLp_smul_of_bounded
      (hcoefficient first second 0).locallyIntegrableOn_fun.aestronglyMeasurable
      (hvectorL2 first) (hcoefficientBound first second)
    have hsecond := memLp_smul_of_bounded
      (hvector first 0).locallyIntegrableOn_fun.aestronglyMeasurable
      (hcoefficientL2 first second) (hvectorBound first)
    have hproductBound : ∀ᵐ point ∂volume.restrict region,
        |coefficient point first second * vector point first| ≤ bound * bound := by
      filter_upwards [hcoefficientBound first second, hvectorBound first] with point hc hv
      rw [abs_mul]
      exact mul_le_mul hc hv (abs_nonneg _) hbound
    exact (memLp_smul_of_bounded
      ((hcoefficient first second 0).locallyIntegrableOn_fun.aestronglyMeasurable.mul
        (hvector first 0).locallyIntegrableOn_fun.aestronglyMeasurable)
      (hvectorL2 second) hproductBound).add
        (memLp_smul_of_bounded (hvector second 0).locallyIntegrableOn_fun.aestronglyMeasurable
          (hfirst.add hsecond) (hvectorBound second))
  let row (first : SpatialIndex) : SpatialPoint → ℝ := ∑ second, term first second
  let rowDerivative (first : SpatialIndex) : SpatialPoint → SpatialPoint →L[ℝ] ℝ :=
    ∑ second, termDerivative first second
  have hrow (first : SpatialIndex) : EllipticPdes.HasWeakFDerivOn region
      (row first) (rowDerivative first) volume := by
    change EllipticPdes.HasWeakFDerivOn region (∑ second : SpatialIndex, term first second)
      (∑ second : SpatialIndex, termDerivative first second) volume
    exact EllipticPdes.HasWeakFDerivOn.sum (E := SpatialPoint) (F := ℝ) (Ω := region) (μ := volume)
      (u := term first) (G := termDerivative first) (Finset.univ : Finset SpatialIndex)
      (fun second _ => hterm first second)
  have hrowMem (first : SpatialIndex) : MemLp (rowDerivative first) 2 (volume.restrict region) := by
    change MemLp (∑ second : SpatialIndex, termDerivative first second) 2 (volume.restrict region)
    exact memLp_finsetSum' (μ := volume.restrict region) (p := 2)
      (f := termDerivative first) (Finset.univ : Finset SpatialIndex) (fun second _ => htermMem first second)
  let sumValue : SpatialPoint → ℝ := ∑ first, row first
  let sumDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ := ∑ first, rowDerivative first
  have hsum : EllipticPdes.HasWeakFDerivOn region sumValue sumDerivative volume := by
    change EllipticPdes.HasWeakFDerivOn region (∑ first : SpatialIndex, row first)
      (∑ first : SpatialIndex, rowDerivative first) volume
    exact EllipticPdes.HasWeakFDerivOn.sum (E := SpatialPoint) (F := ℝ) (Ω := region) (μ := volume)
      (u := row) (G := rowDerivative) (Finset.univ : Finset SpatialIndex) (fun first _ => hrow first)
  have hsumMem : MemLp sumDerivative 2 (volume.restrict region) := by
    change MemLp (∑ first : SpatialIndex, rowDerivative first) 2 (volume.restrict region)
    exact memLp_finsetSum' (μ := volume.restrict region) (p := 2)
      (f := rowDerivative) (Finset.univ : Finset SpatialIndex) (fun first _ => hrowMem first)
  let radicand (point : SpatialPoint) : ℝ := sumValue point + regularizer point ^ 2
  let radicandDerivative (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
    sumDerivative point + (2 * regularizer point) • regularizerDerivative point
  have hsquare := weak_square_of_bounded hregularizer hregularizerBound
  have hradicand : EllipticPdes.HasWeakFDerivOn region radicand radicandDerivative volume := by
    have h := hsum.add hsquare
    exact h.congr_ae (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hradicandMem : MemLp radicandDerivative 2 (volume.restrict region) := by
    have htwiceBound : ∀ᵐ point ∂volume.restrict region, |2 * regularizer point| ≤ 2 * bound := by
      filter_upwards [hregularizerBound] with point hp
      simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)
    exact hsumMem.add (memLp_smul_of_bounded
      (aestronglyMeasurable_const.mul (hregularizer 0).locallyIntegrableOn_fun.aestronglyMeasurable)
      hregularizerL2 htwiceBound)
  let upper := 9 * bound ^ 3 + bound ^ 2
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (vector point), vector point⟫ + regularizer point ^ 2 := by
    dsimp only [radicand, sumValue, row, term]
    simp only [Finset.sum_apply]
    rw [coordinate_quadratic_eq_inner]
  have hvalues : ∀ᵐ point ∂volume.restrict region, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_all_iff.2 (fun first => ae_all_iff.2 (hcoefficientBound first)),
      ae_all_iff.2 hvectorBound, hregularizerBound, hpositive] with point hc hv he hp
    refine ⟨by rwa [hradicandEq], ?_⟩
    have htermBound (first second : SpatialIndex) : |term first second point| ≤ bound ^ 3 := by
      dsimp only [term]
      rw [abs_mul, abs_mul]
      have h := mul_le_mul (mul_le_mul (hc first second) (hv first) (abs_nonneg _) hbound)
        (hv second) (abs_nonneg _) (mul_nonneg hbound hbound)
      convert h using 1 <;> ring
    have hsumBound : sumValue point ≤ 9 * bound ^ 3 := by
      calc
        sumValue point ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex, |term first second point| := by
          dsimp only [sumValue, row]
          simp only [Finset.sum_apply]
          exact Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => le_abs_self _
        _ ≤ ∑ _first : SpatialIndex, ∑ _second : SpatialIndex, bound ^ 3 :=
          Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => htermBound first second
        _ = 9 * bound ^ 3 := by simp [SpatialIndex]; ring
    have hsquareBound : regularizer point ^ 2 ≤ bound ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.mp he).1]) (abs_le.mp he).2
    dsimp only [radicand, upper]
    exact add_le_add hsumBound hsquareBound
  obtain ⟨hsqrt, _hsqrtMem⟩ := exists_weak_sqrt_memLp hradicand hlower hvalues hradicandMem
  have hsqrtBound : ∀ᵐ point ∂volume.restrict region, |Real.sqrt (radicand point)| ≤ Real.sqrt upper := by
    filter_upwards [hvalues] with point hp
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hp.2
  have hsource := (weak_mul_of_bounded hweight hsqrt hweightBound hsqrtBound).add hforcing
  refine hsource.congr_ae (Eventually.of_forall fun point => ?_)
    (Eventually.of_forall fun point => ?_)
  · simp only [Pi.add_apply, RegularizedNorm.metricValue, hradicandEq]
  · simp only [Pi.add_apply, metricSourceWeakDerivative, RegularizedNorm.metricValue,
      metricRadicandWeakDerivative, radicandDerivative, sumDerivative, rowDerivative,
      termDerivative, Finset.sum_apply, hradicandEq]

theorem metricRadicandWeakDerivative_norm_le
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) (coefficientBound derivativeBound : ℝ)
    (hcoefficientBound : 0 ≤ coefficientBound) (hderivativeBound : 0 ≤ derivativeBound)
    (hcoefficient : ∀ first second, |coefficient point first second| ≤ coefficientBound)
    (hderivative : ∀ first second, ‖coefficientDerivative first second point‖ ≤ derivativeBound) :
    ‖metricRadicandWeakDerivative coefficient vector regularizer coefficientDerivative
      vectorDerivative regularizerDerivative point‖ ≤
      18 * coefficientBound * ‖vector point‖ * (∑ index : SpatialIndex, ‖vectorDerivative index point‖) +
        9 * derivativeBound * ‖vector point‖ ^ 2 +
          2 * |regularizer point| * ‖regularizerDerivative point‖ := by
  let sumDerivative := ∑ index : SpatialIndex, ‖vectorDerivative index point‖
  have hentry (index : SpatialIndex) : |vector point index| ≤ ‖vector point‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (vector point) index
  have hentryDerivative (index : SpatialIndex) : ‖vectorDerivative index point‖ ≤ sumDerivative := by
    change ‖vectorDerivative index point‖ ≤ ∑ next : SpatialIndex, ‖vectorDerivative next point‖
    exact Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun next => ‖vectorDerivative next point‖)
      (fun next _ => norm_nonneg (vectorDerivative next point)) (Finset.mem_univ index)
  have hterm (first second : SpatialIndex) :
      ‖(coefficient point first second * vector point first) • vectorDerivative second point +
        vector point second • (coefficient point first second • vectorDerivative first point +
          vector point first • coefficientDerivative first second point)‖ ≤
      2 * coefficientBound * ‖vector point‖ * sumDerivative + derivativeBound * ‖vector point‖ ^ 2 := by
    have hfirst : ‖(coefficient point first second * vector point first) • vectorDerivative second point‖ ≤
        coefficientBound * ‖vector point‖ * sumDerivative := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (mul_le_mul (hcoefficient first second) (hentry first) (abs_nonneg _) hcoefficientBound)
        (hentryDerivative second) (norm_nonneg _) (mul_nonneg hcoefficientBound (norm_nonneg _))
    have hsecond : ‖coefficient point first second • vectorDerivative first point‖ ≤
        coefficientBound * sumDerivative := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcoefficient first second) (hentryDerivative first)
        (norm_nonneg _) hcoefficientBound
    have hthird : ‖vector point first • coefficientDerivative first second point‖ ≤
        ‖vector point‖ * derivativeBound := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hentry first) (hderivative first second) (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ coefficientBound * ‖vector point‖ * sumDerivative +
          |vector point second| *
            ‖coefficient point first second • vectorDerivative first point +
              vector point first • coefficientDerivative first second point‖ := by
        exact (norm_add_le _ _).trans (add_le_add hfirst (by rw [norm_smul, Real.norm_eq_abs]))
      _ ≤ coefficientBound * ‖vector point‖ * sumDerivative +
          ‖vector point‖ * (coefficientBound * sumDerivative + ‖vector point‖ * derivativeBound) := by
        apply add_le_add le_rfl
        exact mul_le_mul (hentry second) ((norm_add_le _ _).trans (add_le_add hsecond hthird))
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hsum : ‖∑ first : SpatialIndex, ∑ second : SpatialIndex,
      ((coefficient point first second * vector point first) • vectorDerivative second point +
        vector point second • (coefficient point first second • vectorDerivative first point +
          vector point first • coefficientDerivative first second point))‖ ≤
      18 * coefficientBound * ‖vector point‖ * sumDerivative +
        9 * derivativeBound * ‖vector point‖ ^ 2 := by
    calc
      _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
          ‖(coefficient point first second * vector point first) • vectorDerivative second point +
            vector point second • (coefficient point first second • vectorDerivative first point +
              vector point first • coefficientDerivative first second point)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun first _ => norm_sum_le _ _)
      _ ≤ ∑ _first : SpatialIndex, ∑ _second : SpatialIndex,
          (2 * coefficientBound * ‖vector point‖ * sumDerivative +
            derivativeBound * ‖vector point‖ ^ 2) :=
        Finset.sum_le_sum fun first _ => Finset.sum_le_sum fun second _ => hterm first second
      _ = _ := by simp [SpatialIndex]; ring
  have hregularizer : ‖(2 * regularizer point) • regularizerDerivative point‖ =
      2 * |regularizer point| * ‖regularizerDerivative point‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold metricRadicandWeakDerivative
  exact (norm_add_le _ _).trans (add_le_add hsum hregularizer.le)

theorem metricSourceWeakDerivative_norm_le
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) (ellipticity coefficientBound derivativeBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hderivativeBound : 0 ≤ derivativeBound)
    (hcoefficient : ∀ first second, |coefficient point first second| ≤ coefficientBound)
    (hderivative : ∀ first second, ‖coefficientDerivative first second point‖ ≤ derivativeBound)
    (hcoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) (vector point), vector point⟫)
    (hregularizer : regularizer point ≠ 0) :
    ‖metricSourceWeakDerivative coefficient vector regularizer weight forcing coefficientDerivative
      vectorDerivative regularizerDerivative weightDerivative forcingDerivative point‖ ≤
      |weight point| *
        (9 * coefficientBound / Real.sqrt ellipticity *
          (∑ index : SpatialIndex, ‖vectorDerivative index point‖) +
          9 * derivativeBound / (2 * Real.sqrt ellipticity) * ‖vector point‖ +
          ‖regularizerDerivative point‖) +
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (vector point) (regularizer point) * ‖weightDerivative point‖ +
        ‖forcingDerivative point‖ := by
  let value := RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
    (vector point) (regularizer point)
  have hvalue : 0 < value := RegularizedNorm.metricValue_pos_of_nonzero
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point)
    ellipticity hellipticity hcoercive (Or.inr hregularizer)
  have hroot : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hellipticity
  obtain ⟨hvectorLower, hregularizerLower⟩ := RegularizedNorm.metricValue_lower_bounds
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point)
    ellipticity hellipticity hcoercive
  have hvectorRatio : ‖vector point‖ / value ≤ 1 / Real.sqrt ellipticity := by
    apply (div_le_div_iff₀ hvalue hroot).mpr
    simpa only [one_mul, mul_comm] using hvectorLower
  have hregularizerRatio : |regularizer point| / value ≤ 1 :=
    (div_le_one hvalue).mpr hregularizerLower
  have hradicand := metricRadicandWeakDerivative_norm_le coefficient vector regularizer
    coefficientDerivative vectorDerivative regularizerDerivative point coefficientBound derivativeBound
    hcoefficientBound hderivativeBound hcoefficient hderivative
  have hsqrt : ‖(1 / (2 * value)) • metricRadicandWeakDerivative coefficient vector regularizer
      coefficientDerivative vectorDerivative regularizerDerivative point‖ ≤
      9 * coefficientBound / Real.sqrt ellipticity *
        (∑ index : SpatialIndex, ‖vectorDerivative index point‖) +
        9 * derivativeBound / (2 * Real.sqrt ellipticity) * ‖vector point‖ +
        ‖regularizerDerivative point‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (mul_pos (by norm_num) hvalue))]
    calc
      _ ≤ (1 / (2 * value)) *
          (18 * coefficientBound * ‖vector point‖ * (∑ index : SpatialIndex, ‖vectorDerivative index point‖) +
            9 * derivativeBound * ‖vector point‖ ^ 2 +
              2 * |regularizer point| * ‖regularizerDerivative point‖) :=
        mul_le_mul_of_nonneg_left hradicand (by positivity)
      _ = (9 * coefficientBound * (∑ index : SpatialIndex, ‖vectorDerivative index point‖)) *
          (‖vector point‖ / value) +
          (9 * derivativeBound / 2 * ‖vector point‖) * (‖vector point‖ / value) +
          (|regularizer point| / value) * ‖regularizerDerivative point‖ := by ring
      _ ≤ (9 * coefficientBound * (∑ index : SpatialIndex, ‖vectorDerivative index point‖)) *
          (1 / Real.sqrt ellipticity) +
          (9 * derivativeBound / 2 * ‖vector point‖) * (1 / Real.sqrt ellipticity) +
          1 * ‖regularizerDerivative point‖ := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hvectorRatio (by positivity)
          · exact mul_le_mul_of_nonneg_left hvectorRatio (by positivity)
        · exact mul_le_mul_of_nonneg_right hregularizerRatio (norm_nonneg _)
      _ = _ := by ring
  unfold metricSourceWeakDerivative
  calc
    _ ≤ ‖weight point • ((1 / (2 * value)) • metricRadicandWeakDerivative coefficient vector regularizer
          coefficientDerivative vectorDerivative regularizerDerivative point) +
        value • weightDerivative point‖ + ‖forcingDerivative point‖ := norm_add_le _ _
    _ ≤ ‖weight point • ((1 / (2 * value)) • metricRadicandWeakDerivative coefficient vector regularizer
          coefficientDerivative vectorDerivative regularizerDerivative point)‖ +
        ‖value • weightDerivative point‖ + ‖forcingDerivative point‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = |weight point| * ‖(1 / (2 * value)) •
          metricRadicandWeakDerivative coefficient vector regularizer coefficientDerivative
            vectorDerivative regularizerDerivative point‖ + value * ‖weightDerivative point‖ +
        ‖forcingDerivative point‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hvalue]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)) le_rfl) le_rfl

theorem metricSourceWeakDerivative_linear_growth
    (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (regularizerDerivative weightDerivative forcingDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (point : SpatialPoint) (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hcoefficient : ∀ first second, |coefficient point first second| ≤ bound)
    (hderivative : ∀ first second, ‖coefficientDerivative first second point‖ ≤ bound)
    (hoperator : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hweight : |weight point| ≤ bound) (hregularizerValue : |regularizer point| ≤ bound)
    (hregularizerDerivative : ‖regularizerDerivative point‖ ≤ bound)
    (hweightDerivative : ‖weightDerivative point‖ ≤ bound)
    (hforcingDerivative : ‖forcingDerivative point‖ ≤ bound)
    (hcoercive : ellipticity * ‖vector point‖ ^ 2 ≤
      ⟪Elliptic.matrixCLM (coefficient point) (vector point), vector point⟫)
    (hregularizer : regularizer point ≠ 0) :
    ‖metricSourceWeakDerivative coefficient vector regularizer weight forcing coefficientDerivative
      vectorDerivative regularizerDerivative weightDerivative forcingDerivative point‖ ≤
      (9 * bound ^ 2 / Real.sqrt ellipticity + bound * Real.sqrt bound + 2 * bound ^ 2 + bound) *
        (1 + ‖vector point‖ + ∑ index : SpatialIndex, ‖vectorDerivative index point‖) := by
  let derivativeSum := ∑ index : SpatialIndex, ‖vectorDerivative index point‖
  let fullSize := 1 + ‖vector point‖ + derivativeSum
  let firstCoefficient := 9 * bound ^ 2 / Real.sqrt ellipticity
  let secondCoefficient := bound * Real.sqrt bound
  let thirdCoefficient := 2 * bound ^ 2 + bound
  have hsum : 0 ≤ derivativeSum :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ => norm_nonneg _)
  have hfull : 0 ≤ fullSize := by dsimp only [fullSize]; positivity
  have hfirst : 0 ≤ firstCoefficient := by dsimp only [firstCoefficient]; positivity
  have hsecond : 0 ≤ secondCoefficient := by dsimp only [secondCoefficient]; positivity
  have hthird : 0 ≤ thirdCoefficient := by dsimp only [thirdCoefficient]; positivity
  have hsumSize : derivativeSum + ‖vector point‖ ≤ fullSize := by dsimp only [fullSize]; linarith
  have hvectorSize : ‖vector point‖ ≤ fullSize := by dsimp only [fullSize]; linarith
  have honeSize : 1 ≤ fullSize := by dsimp only [fullSize]; linarith [norm_nonneg (vector point)]
  have hrough := metricSourceWeakDerivative_norm_le coefficient vector regularizer weight forcing
    coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative
    point ellipticity bound bound hellipticity hbound hbound hcoefficient hderivative hcoercive hregularizer
  have hvalue := RegularizedNorm.metricValue_le_operator_bound
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) bound hbound hoperator
  have hmiddle : ‖metricSourceWeakDerivative coefficient vector regularizer weight forcing
      coefficientDerivative vectorDerivative regularizerDerivative weightDerivative forcingDerivative point‖ ≤
      bound * (9 * bound / Real.sqrt ellipticity * derivativeSum +
        9 * bound / (2 * Real.sqrt ellipticity) * ‖vector point‖ + bound) +
      (Real.sqrt bound * ‖vector point‖ + bound) * bound + bound := by
    refine hrough.trans (add_le_add (add_le_add ?_ ?_) hforcingDerivative)
    · exact mul_le_mul hweight
        (add_le_add (add_le_add le_rfl le_rfl) hregularizerDerivative)
        (by positivity) hbound
    · apply mul_le_mul
      · exact hvalue.trans (add_le_add le_rfl hregularizerValue)
      · exact hweightDerivative
      · exact norm_nonneg _
      · positivity
  have hhalf : 9 * bound / (2 * Real.sqrt ellipticity) ≤ 9 * bound / Real.sqrt ellipticity := by
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hellipticity)
    linarith [Real.sqrt_pos.mpr hellipticity]
  calc
    _ ≤ bound * (9 * bound / Real.sqrt ellipticity * derivativeSum +
        9 * bound / (2 * Real.sqrt ellipticity) * ‖vector point‖ + bound) +
        (Real.sqrt bound * ‖vector point‖ + bound) * bound + bound := hmiddle
    _ ≤ firstCoefficient * (derivativeSum + ‖vector point‖) +
        secondCoefficient * ‖vector point‖ + thirdCoefficient := by
      calc
        _ ≤ bound * (9 * bound / Real.sqrt ellipticity * derivativeSum +
            9 * bound / Real.sqrt ellipticity * ‖vector point‖ + bound) +
            (Real.sqrt bound * ‖vector point‖ + bound) * bound + bound := by
          apply add_le_add (add_le_add ?_ le_rfl) le_rfl
          exact mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_right hhalf (norm_nonneg (vector point)))) le_rfl) hbound
        _ = _ := by
          dsimp only [firstCoefficient, secondCoefficient, thirdCoefficient]
          ring
    _ ≤ firstCoefficient * fullSize + secondCoefficient * fullSize + thirdCoefficient * fullSize :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hsumSize hfirst)
        (mul_le_mul_of_nonneg_left hvectorSize hsecond))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left honeSize hthird)
    _ = _ := by dsimp only [firstCoefficient, secondCoefficient, thirdCoefficient, fullSize, derivativeSum]; ring

end JSPPenrose.WeakRegularizedSource
