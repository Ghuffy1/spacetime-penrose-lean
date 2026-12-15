module

public import JSPPenrose.MorreyCorrectorEnergy
public import JSPPenrose.LaplaceWeakGradientPairing
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive and negative source measures retain the original integrable scalar datum. -/

@[expose] public section

namespace JSPPenrose

noncomputable section
set_option maxHeartbeats 1600000

open Filter MeasureTheory Metric Set EllipticPdes
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans
open scoped ENNReal RealInnerProductSpace Topology

def positiveSourceMeasure (source : SpatialPoint → ℝ) : Measure SpatialPoint :=
  volume.withDensity (fun point => ENNReal.ofReal (max (source point) 0))

def negativeSourceMeasure (source : SpatialPoint → ℝ) : Measure SpatialPoint :=
  volume.withDensity (fun point => ENNReal.ofReal (max (-source point) 0))

theorem signed_source_measure_integral
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (source : SpatialPoint → ℝ) (hsource : Measurable source)
    (hintegrable : IntegrableOn source region)
    (test : SpatialPoint → ℝ) (htest : Measurable test)
    (bound : ℝ) (hbound : ∀ point ∈ region, ‖test point‖ ≤ bound) :
    (∫ point in region, test point ∂positiveSourceMeasure source) -
        (∫ point in region, test point ∂negativeSourceMeasure source) =
      ∫ point in region, source point * test point := by
  have hpositive : IntegrableOn (fun point => max (source point) 0) region :=
    hintegrable.sup (integrable_zero ..)
  have hnegative : IntegrableOn (fun point => max (-source point) 0) region :=
    hintegrable.neg.sup (integrable_zero ..)
  have htestBound : ∀ᵐ point ∂volume.restrict region, ‖test point‖ ≤ bound :=
    (ae_restrict_mem hregion).mono fun point hp => hbound point hp
  have hpositiveProduct : IntegrableOn (fun point => max (source point) 0 * test point) region :=
    hpositive.mul_bdd htest.aestronglyMeasurable htestBound
  have hnegativeProduct : IntegrableOn (fun point => max (-source point) 0 * test point) region :=
    hnegative.mul_bdd htest.aestronglyMeasurable htestBound
  have hpositiveIntegral : (∫ point in region, test point ∂positiveSourceMeasure source) =
      ∫ point in region, max (source point) 0 * test point := by
    unfold positiveSourceMeasure
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (hsource.max measurable_const).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) test hregion]
    simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  have hnegativeIntegral : (∫ point in region, test point ∂negativeSourceMeasure source) =
      ∫ point in region, max (-source point) 0 * test point := by
    unfold negativeSourceMeasure
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      ((show Measurable (fun x => -source x) from hsource.neg).max measurable_const).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) test hregion]
    simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]
  rw [hpositiveIntegral, hnegativeIntegral, ← integral_sub hpositiveProduct hnegativeProduct]
  apply integral_congr_ae
  filter_upwards [] with point
  have hsplit : max (source point) 0 - max (-source point) 0 = source point := by
    by_cases hp : 0 ≤ source point
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
    · have hn : source point ≤ 0 := (lt_of_not_ge hp).le
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
      ring
  rw [← sub_mul, hsplit]

theorem signed_source_measures_le_absolute (source : SpatialPoint → ℝ) :
    positiveSourceMeasure source ≤ volume.withDensity (fun point => ENNReal.ofReal |source point|) ∧
      negativeSourceMeasure source ≤ volume.withDensity (fun point => ENNReal.ofReal |source point|) := by
  constructor
  · apply withDensity_mono
    exact Eventually.of_forall fun point => ENNReal.ofReal_le_ofReal
      (max_le (le_abs_self _) (abs_nonneg _))
  · apply withDensity_mono
    exact Eventually.of_forall fun point => ENNReal.ofReal_le_ofReal
      (max_le (neg_le_abs _) (abs_nonneg _))

theorem exists_uniform_bounded_scalar_morrey_correction
    (commonRadius massCoefficient beta : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) :
    ∃ constant > (0 : ℝ),
      ∀ (center : SpatialPoint) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
      ∀ source : SpatialPoint → ℝ, Measurable source →
        IntegrableOn source (ball center radius) →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          (volume.withDensity (fun point => ENNReal.ofReal |source point|))
              (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∃ correction : EllipticPdes.Sobolev.H01 (ball center radius),
          (∀ test : SpatialPoint → ℝ, EllipticPdes.Sobolev.IsTestFn (ball center radius) test →
            (∫ point in ball center radius, inner ℝ
              (NonlinearEvans.vectorOfClasses
                (fun row => (correction : EllipticPdes.Sobolev.H1amb (ball center radius)) row.succ) point)
              (gradient test point)) = ∫ point in ball center radius, source point * test point) ∧
          (∀ᵐ point ∂volume.restrict (ball center radius),
            |(correction : EllipticPdes.Sobolev.H1amb (ball center radius)) 0 point| ≤
              constant * radius ^ beta) ∧
          (∑ row : SpatialIndex,
            ‖(correction : EllipticPdes.Sobolev.H1amb (ball center radius)) row.succ‖ ^ 2) ≤
            (constant * massCoefficient) * radius ^ (1 + 2 * beta) := by
  obtain ⟨constant, hconstant, hcorrector⟩ :=
    exists_uniform_signed_morrey_corrector_energy commonRadius massCoefficient beta
      hcommonRadius hmassCoefficient hbeta
  refine ⟨constant, hconstant, ?_⟩
  intro center radius hradius hunit hsmall source hsource hintegrable hmorrey
  let positive := positiveSourceMeasure source
  let negative := negativeSourceMeasure source
  let : SFinite positive := by dsimp only [positive, positiveSourceMeasure]; infer_instance
  let : SFinite negative := by dsimp only [negative, negativeSourceMeasure]; infer_instance
  have hpositive : positive ≪ volume := withDensity_absolutelyContinuous _ _
  have hnegative : negative ≪ volume := withDensity_absolutelyContinuous _ _
  have hpositiveMorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      positive (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta)) := by
    intro point hp size hs hsize
    exact (Measure.le_iff'.mp (signed_source_measures_le_absolute source).1 _).trans
      (hmorrey point hp size hs hsize)
  have hnegativeMorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      negative (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta)) := by
    intro point hp size hs hsize
    exact (Measure.le_iff'.mp (signed_source_measures_le_absolute source).2 _).trans
      (hmorrey point hp size hs hsize)
  obtain ⟨function, hequation, hvalueBound, henergy⟩ := hcorrector center radius hradius hunit hsmall
    positive negative hpositive hnegative hpositiveMorrey hnegativeMorrey
  let correction := (H1Graph.h01Equiv (ball center radius)).symm function
  have hequal : H1Graph.h01Equiv (ball center radius) correction = function :=
    LinearIsometryEquiv.apply_symm_apply _ _
  refine ⟨correction, ?_, ?_, ?_⟩
  · intro test htest
    let coordinateTest : EllipticPdes.Sobolev.H01 (ball center radius) :=
      ⟨htest.testGraph, testGraph_mem_H01 htest⟩
    have hweak := hequation (H1Graph.h01Equiv (ball center radius) coordinateTest)
    have hleft : (∫ point in ball center radius, inner ℝ (H1Graph.gradL function.val point)
        (H1Graph.gradL (H1Graph.h01Equiv (ball center radius) coordinateTest).val point)) =
        ∫ point in ball center radius, inner ℝ
          (NonlinearEvans.vectorOfClasses
            (fun row => (correction : EllipticPdes.Sobolev.H1amb (ball center radius)) row.succ) point)
          (gradient test point) := by
      rw [← hequal, CompactFlatHessian.h01_gradient_pairing_graph_equiv]
      change (∑ row : SpatialIndex,
        inner ℝ ((correction : H1amb (ball center radius)) row.succ)
          (htest.testGraph row.succ)) = _
      exact CompactFlatHessian.laplace_gradient_pairing_test _ _ _ htest
    have hright (measure : Measure SpatialPoint) (hac : measure ≪ volume) :
        (∫ point in ball center radius,
          H1Graph.fnL (H1Graph.h01Equiv (ball center radius) coordinateTest).val point ∂measure) =
        ∫ point in ball center radius, test point ∂measure := by
      apply integral_congr_ae
      apply (hac.restrict _).ae_le
      simpa only [H1Graph.fnL_h01Equiv, coordinateTest,
        EllipticPdes.Sobolev.IsTestFn.testGraph_zero] using! htest.coeFn_testCls
    rw [hleft, hright positive hpositive, hright negative hnegative] at hweak
    exact hweak.trans (signed_source_measure_integral _ measurableSet_ball source hsource hintegrable
      test htest.continuous.measurable htest.supNorm (fun point _ => by
        simpa only [Real.norm_eq_abs] using htest.abs_le_supNorm point))
  · rw [← hequal, H1Graph.fnL_h01Equiv] at hvalueBound
    exact hvalueBound
  · have hnorm := H1Graph.norm_gradL_h01Equiv_sq (ball center radius) correction
    rw [hequal] at hnorm
    rw [← hnorm]
    exact henergy

theorem exists_uniform_scalar_morrey_correction
    (commonRadius massCoefficient beta : ℝ)
    (hcommonRadius : 0 < commonRadius) (hmassCoefficient : 0 ≤ massCoefficient)
    (hbeta : 0 < beta) :
    ∃ constant > (0 : ℝ),
      ∀ (center : SpatialPoint) (radius : ℝ),
        0 < radius → radius ≤ 1 → 2 * radius ≤ commonRadius →
      ∀ source : SpatialPoint → ℝ, Measurable source →
        IntegrableOn source (ball center radius) →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          (volume.withDensity (fun point => ENNReal.ofReal |source point|))
              (closedBall point size) ≤ ENNReal.ofReal (massCoefficient * size ^ (1 + beta))) →
        ∃ correction : EllipticPdes.Sobolev.H01 (ball center radius),
          (∀ test : SpatialPoint → ℝ, EllipticPdes.Sobolev.IsTestFn (ball center radius) test →
            (∫ point in ball center radius, inner ℝ
              (NonlinearEvans.vectorOfClasses
                (fun row => (correction : EllipticPdes.Sobolev.H1amb (ball center radius)) row.succ) point)
              (gradient test point)) = ∫ point in ball center radius, source point * test point) ∧
          (∑ row : SpatialIndex,
            ‖(correction : EllipticPdes.Sobolev.H1amb (ball center radius)) row.succ‖ ^ 2) ≤
            (constant * massCoefficient) * radius ^ (1 + 2 * beta) := by
  obtain ⟨constant, hconstant, hcorrector⟩ :=
    exists_uniform_bounded_scalar_morrey_correction commonRadius massCoefficient beta
      hcommonRadius hmassCoefficient hbeta
  refine ⟨constant, hconstant, ?_⟩
  intro center radius hradius hunit hsmall source hsource hintegrable hmorrey
  obtain ⟨correction, hequation, _hbound, henergy⟩ :=
    hcorrector center radius hradius hunit hsmall source hsource hintegrable hmorrey
  exact ⟨correction, hequation, henergy⟩

end

end JSPPenrose
