module

public import JSPPenrose.RegularizedSourceLipschitz
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
The regularized gradient source defines a genuine L2 map of an L2 vector
field. A fixed lift is included in that field. Its Lipschitz estimate is
independent of the lift, the regularizer, and the forcing term.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory
open scoped Topology NNReal

namespace JSPPenrose.RegularizedNorm

variable {X V : Type*} [MeasurableSpace X] {measure : Measure X}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem value_memLp_two {vector : X → V} {regularizer : X → ℝ}
    (hvector : MemLp vector 2 measure) (hregularizer : MemLp regularizer 2 measure) :
    MemLp (fun point => value (regularizer point) (vector point)) 2 measure := by
  have hcontinuous : Continuous (fun pair : V × ℝ => value pair.2 pair.1) := by
    unfold value
    fun_prop
  apply (hvector.norm.add hregularizer.norm).mono'
    (hcontinuous.comp_aestronglyMeasurable
      (hvector.aestronglyMeasurable.prodMk hregularizer.aestronglyMeasurable))
  exact Eventually.of_forall fun point => by
    have hnonnegative : 0 ≤ value (regularizer point) (vector point) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonnegative]
    simpa only [Pi.add_apply, Real.norm_eq_abs] using
      value_le_norm_add_abs (regularizer point) (vector point)

theorem weighted_value_memLp_two
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    {vector : X → V} {regularizer forcing : X → ℝ}
    (hvector : MemLp vector 2 measure) (hregularizer : MemLp regularizer 2 measure)
    (hforcing : MemLp forcing 2 measure) :
    MemLp (fun point => weight point * value (regularizer point) (vector point) + forcing point)
      2 measure := by
  have hvalue := value_memLp_two hvector hregularizer
  have hweighted : MemLp (fun point => weight point * value (regularizer point) (vector point))
      2 measure := by
    apply hvalue.of_le_mul (c := bound) (hweight.mul hvalue.aestronglyMeasurable)
    filter_upwards [hbound] with point hpoint
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hpoint
      (abs_nonneg (value (regularizer point) (vector point)))
  have hsum := hweighted.add hforcing
  apply hsum.ae_eq
  exact Eventually.of_forall fun point => Pi.add_apply _ _ point

def weightedValueL2 (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    (regularizer forcing : Lp ℝ 2 measure) (vector : Lp V 2 measure) : Lp ℝ 2 measure :=
  (weighted_value_memLp_two weight hweight bound hbound (Lp.memLp vector)
    (Lp.memLp regularizer) (Lp.memLp forcing)).toLp
      (fun point => weight point * value (regularizer point) (vector point) + forcing point)

theorem weightedValueL2_coeFn (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    (regularizer forcing : Lp ℝ 2 measure) (vector : Lp V 2 measure) :
    weightedValueL2 weight hweight bound hbound regularizer forcing vector =ᵐ[measure]
      fun point => weight point * value (regularizer point) (vector point) + forcing point :=
  MemLp.coeFn_toLp _

theorem weightedValueL2_lipschitzWith
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    (regularizer forcing : Lp ℝ 2 measure) :
    LipschitzWith (Real.toNNReal bound)
      (weightedValueL2 (V := V) weight hweight bound hbound regularizer forcing) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hboundNonnegative]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedValueL2_coeFn weight hweight bound hbound regularizer forcing first,
    weightedValueL2_coeFn weight hweight bound hbound regularizer forcing second,
    Lp.coeFn_sub (weightedValueL2 weight hweight bound hbound regularizer forcing first)
      (weightedValueL2 weight hweight bound hbound regularizer forcing second),
    Lp.coeFn_sub first second, hbound] with point hfirst hsecond hdifference hvectors hweightBound
  simp only [Pi.sub_apply] at hdifference hvectors
  rw [hdifference, hfirst, hsecond, hvectors, Real.norm_eq_abs]
  change |weight point * value (regularizer point) (first point) + forcing point -
      (weight point * value (regularizer point) (second point) + forcing point)| ≤
    bound * ‖first point - second point‖
  have hequal : weight point * value (regularizer point) (first point) + forcing point -
      (weight point * value (regularizer point) (second point) + forcing point) =
      weight point * (value (regularizer point) (first point) - value (regularizer point) (second point)) := by ring
  rw [hequal, abs_mul]
  exact mul_le_mul hweightBound (value_abs_sub_le_norm (regularizer point) (first point) (second point))
    (abs_nonneg _) hboundNonnegative

theorem weightedValueL2_shifted_lipschitzWith
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    (regularizer forcing : Lp ℝ 2 measure) (liftGradient : Lp V 2 measure) :
    LipschitzWith (Real.toNNReal bound)
      (fun vector => weightedValueL2 weight hweight bound hbound regularizer forcing (vector + liftGradient)) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  have h := (weightedValueL2_lipschitzWith (V := V) weight hweight bound hboundNonnegative hbound
    regularizer forcing).dist_le_mul (first + liftGradient) (second + liftGradient)
  simpa only [dist_add_right] using h

theorem weightedValueL2_shifted_growth
    (weight : X → ℝ) (hweight : AEStronglyMeasurable weight measure)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ᵐ point ∂measure, |weight point| ≤ bound)
    (regularizer forcing : Lp ℝ 2 measure) (liftGradient vector : Lp V 2 measure) :
    ‖weightedValueL2 weight hweight bound hbound regularizer forcing (vector + liftGradient)‖ ≤
      bound * ‖vector‖ + ‖weightedValueL2 weight hweight bound hbound regularizer forcing liftGradient‖ := by
  let source := weightedValueL2 (V := V) weight hweight bound hbound regularizer forcing
  have hdifference : ‖source (vector + liftGradient) - source liftGradient‖ ≤ bound * ‖vector‖ := by
    have h := (weightedValueL2_lipschitzWith (V := V) weight hweight bound hboundNonnegative hbound
      regularizer forcing).dist_le_mul (vector + liftGradient) liftGradient
    simpa only [dist_eq_norm, Real.coe_toNNReal _ hboundNonnegative, add_sub_cancel_right] using h
  calc
    ‖source (vector + liftGradient)‖ =
        ‖(source (vector + liftGradient) - source liftGradient) + source liftGradient‖ := by
          rw [sub_add_cancel]
    _ ≤ ‖source (vector + liftGradient) - source liftGradient‖ + ‖source liftGradient‖ := norm_add_le _ _
    _ ≤ bound * ‖vector‖ + ‖source liftGradient‖ := add_le_add hdifference le_rfl

end JSPPenrose.RegularizedNorm
