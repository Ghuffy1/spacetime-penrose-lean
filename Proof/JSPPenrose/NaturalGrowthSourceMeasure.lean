module

public import JSPPenrose.MorreyNewtonianPotential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The scalar natural-growth majorant is an actual absolutely continuous Morrey measure. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

def naturalGrowthSourceMeasure (constant coefficient : ℝ)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal constant • volume +
    ENNReal.ofReal coefficient • volume.withDensity (fun point => ENNReal.ofReal (density point))

instance naturalGrowthSourceMeasure_sfinite (constant coefficient : ℝ)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) :
    SFinite (naturalGrowthSourceMeasure constant coefficient density) := by
  unfold naturalGrowthSourceMeasure
  infer_instance

theorem naturalGrowthSourceMeasure_absolutelyContinuous (constant coefficient : ℝ)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) :
    naturalGrowthSourceMeasure constant coefficient density ≪ volume :=
  Measure.AbsolutelyContinuous.add_left
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
    ((withDensity_absolutelyContinuous volume _).smul_left _)

theorem naturalGrowthSourceMeasure_eq_withDensity (constant coefficient : ℝ)
    (hconstant : 0 ≤ constant) (hcoefficient : 0 ≤ coefficient)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) (hdensity : Measurable density)
    (hnonnegative : ∀ point, 0 ≤ density point) :
    naturalGrowthSourceMeasure constant coefficient density =
      volume.withDensity (fun point => ENNReal.ofReal (constant + coefficient * density point)) := by
  symm
  calc
    _ = volume.withDensity ((fun _ => ENNReal.ofReal constant) +
        ENNReal.ofReal coefficient • (fun point => ENNReal.ofReal (density point))) := by
      congr 1
      funext point
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_add hconstant (mul_nonneg hcoefficient (hnonnegative point)),
        ENNReal.ofReal_mul hcoefficient]
    _ = _ := by
      rw [withDensity_add_left measurable_const, withDensity_const,
        withDensity_smul _ hdensity.ennreal_ofReal]
      rfl

theorem naturalGrowthSourceMeasure_integral (constant coefficient : ℝ)
    (hconstant : 0 ≤ constant) (hcoefficient : 0 ≤ coefficient)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) (hdensity : Measurable density)
    (hnonnegative : ∀ point, 0 ≤ density point)
    (region : Set (EuclideanSpace ℝ (Fin 3))) (hregion : MeasurableSet region)
    (test : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ point in region, test point ∂naturalGrowthSourceMeasure constant coefficient density) =
      ∫ point in region, (constant + coefficient * density point) * test point := by
  rw [naturalGrowthSourceMeasure_eq_withDensity constant coefficient hconstant hcoefficient
    density hdensity hnonnegative]
  have hm : Measurable (fun x => ENNReal.ofReal (constant + coefficient * density x)) :=
    (measurable_const.add (measurable_const.mul hdensity)).ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) test hregion]
  apply integral_congr_ae
  filter_upwards with point
  rw [ENNReal.toReal_ofReal (add_nonneg hconstant (mul_nonneg hcoefficient (hnonnegative point))),
    smul_eq_mul]

theorem naturalGrowthSourceMeasure_integral_of_ae_nonnegative (constant coefficient : ℝ)
    (hconstant : 0 ≤ constant) (hcoefficient : 0 ≤ coefficient)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) (hdensity : Measurable density)
    (region : Set (EuclideanSpace ℝ (Fin 3))) (hregion : MeasurableSet region)
    (hnonnegative : ∀ᵐ point ∂volume.restrict region, 0 ≤ density point)
    (test : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ point in region, test point ∂naturalGrowthSourceMeasure constant coefficient density) =
      ∫ point in region, (constant + coefficient * density point) * test point := by
  let positiveDensity := fun point => max (density point) 0
  have hpositiveMeasurable : Measurable positiveDensity := hdensity.max measurable_const
  have hequal : (volume.restrict region).withDensity (fun point => ENNReal.ofReal (density point)) =
      (volume.restrict region).withDensity (fun point => ENNReal.ofReal (positiveDensity point)) := by
    apply withDensity_congr_ae
    filter_upwards [hnonnegative] with point hpoint
    simp only [positiveDensity, max_eq_left hpoint]
  have hmeasureEqual : (naturalGrowthSourceMeasure constant coefficient density).restrict region =
      (naturalGrowthSourceMeasure constant coefficient positiveDensity).restrict region := by
    simp only [naturalGrowthSourceMeasure, Measure.restrict_add, Measure.restrict_smul,
      restrict_withDensity hregion]
    rw [hequal]
  rw [hmeasureEqual]
  change (∫ point in region, test point ∂naturalGrowthSourceMeasure constant coefficient positiveDensity) = _
  rw [naturalGrowthSourceMeasure_integral constant coefficient hconstant hcoefficient
    positiveDensity hpositiveMeasurable (fun _ => le_max_right _ _) region hregion test]
  apply integral_congr_ae
  filter_upwards [hnonnegative] with point hpoint
  simp only [positiveDensity, max_eq_left hpoint]

theorem naturalGrowthSourceMeasure_closedBall_bound
    (constant coefficient commonRadius massCoefficient beta : ℝ)
    (hconstant : 0 ≤ constant) (hcoefficient : 0 ≤ coefficient)
    (hcommonRadius : commonRadius ≤ 1) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : beta ≤ 2) (density : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hmorrey : ∀ center size, 0 < size → size ≤ commonRadius →
      (∫⁻ point in ball center size, ENNReal.ofReal (density point)) ≤
        ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) :
    ∀ center size, 0 < size → size ≤ commonRadius / 2 →
      naturalGrowthSourceMeasure constant coefficient density (closedBall center size) ≤
        ENNReal.ofReal (((constant * (Real.pi * 4 / 3) + coefficient * massCoefficient) *
          (2 : ℝ) ^ (1 + beta)) * size ^ (1 + beta)) := by
  have hopen := natural_growth_source_measure_morrey (fun point => ENNReal.ofReal (density point))
    commonRadius massCoefficient beta constant coefficient hcommonRadius hmassCoefficient
    hconstant hcoefficient hbeta hmorrey
  intro center size hsize hsmall
  calc
    _ ≤ naturalGrowthSourceMeasure constant coefficient density (ball center (2 * size)) :=
      measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal ((constant * (Real.pi * 4 / 3) + coefficient * massCoefficient) *
        (2 * size) ^ (1 + beta)) :=
      hopen center (2 * size) (by positivity) (by linarith)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hsize.le]
      congr 1
      ring

end

end JSPPenrose
