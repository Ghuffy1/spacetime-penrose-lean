module

public import JSPPenrose.ScalarSourceL2Bound
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Sequences

/-!
A bounded continuous scalar multiplier evaluated on an L2-convergent
sequence converges after multiplication by any one fixed L2 function.
The fixed weight supplies the integrable dominating function, so the
argument applies on an arbitrary measure space. This is the multiplier
step in the fixed-anchor proof for intrinsic smooth composition.

The proof uses mathlib convergence in measure, subsequence extraction
and dominated convergence. It requires no uniform continuity of the
scalar multiplier.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace JSPPenrose.WeightedScalarComposition

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem weightedDifference_memLp
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (weight first second : Lp ℝ 2 measure) :
    MemLp (fun point => (scalar (first point) - scalar (second point)) * weight point)
      2 measure := by
  have hmultiplier : AEStronglyMeasurable
      (fun point => scalar (first point) - scalar (second point)) measure :=
    (hcontinuous.comp_aestronglyMeasurable (Lp.memLp first).aestronglyMeasurable).sub
      (hcontinuous.comp_aestronglyMeasurable (Lp.memLp second).aestronglyMeasurable)
  have hmultiplierBound : ∀ point,
      |scalar (first point) - scalar (second point)| ≤ 2 * bound := by
    intro point
    exact (abs_sub _ _).trans ((add_le_add (hbound _) (hbound _)).trans_eq (two_mul bound).symm)
  have htop : MemLp (fun point => scalar (first point) - scalar (second point)) ⊤ measure :=
    memLp_top_of_bound hmultiplier (2 * bound)
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hmultiplierBound point)
  exact htop.mul (Lp.memLp weight)

def weightedDifference
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (weight first second : Lp ℝ 2 measure) : Lp ℝ 2 measure :=
  (weightedDifference_memLp scalar hcontinuous bound hbound weight first second).toLp
    (fun point => (scalar (first point) - scalar (second point)) * weight point)

theorem weightedDifference_ae
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hbound : ∀ value, |scalar value| ≤ bound)
    (weight first second : Lp ℝ 2 measure) :
    (weightedDifference scalar hcontinuous bound hbound weight first second : X → ℝ)
      =ᵐ[measure] fun point => (scalar (first point) - scalar (second point)) * weight point :=
  (weightedDifference_memLp scalar hcontinuous bound hbound weight first second).coeFn_toLp

theorem weightedDifference_tendsto_zero
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |scalar value| ≤ bound)
    (weight : Lp ℝ 2 measure) (sequence : ℕ → Lp ℝ 2 measure)
    (limit : Lp ℝ 2 measure) (hlimit : Tendsto sequence atTop (𝓝 limit)) :
    Tendsto (fun index => weightedDifference scalar hcontinuous bound hbound weight
      (sequence index) limit) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro indices hindices
  have hsubsequence : Tendsto (fun index => sequence (indices index)) atTop (𝓝 limit) :=
    hlimit.comp hindices
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hsubsequence
  obtain ⟨further, _hfurther, hpointwise⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨further, ?_⟩
  let difference := fun index point =>
    (scalar (sequence (indices (further index)) point) - scalar (limit point)) * weight point
  have hdifference (index : ℕ) : MemLp (difference index) 2 measure :=
    weightedDifference_memLp scalar hcontinuous bound hbound weight
      (sequence (indices (further index))) limit
  have hboundSquare : Integrable (fun point => (2 * bound) ^ 2 * weight point ^ 2) measure :=
    (Lp.memLp weight).integrable_sq.const_mul ((2 * bound) ^ 2)
  have hsquareLimit : Tendsto (fun index => ∫ point, difference index point ^ 2 ∂measure)
      atTop (𝓝 0) := by
    have hdominated : Tendsto (fun index => ∫ point, difference index point ^ 2 ∂measure)
        atTop (𝓝 (∫ _point : X, (0 : ℝ) ∂measure)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun point => (2 * bound) ^ 2 * weight point ^ 2)
        (fun index => (hdifference index).aestronglyMeasurable.pow 2) hboundSquare
      · intro index
        exact Eventually.of_forall fun point => by
          have hscalar : |scalar (sequence (indices (further index)) point) - scalar (limit point)| ≤
              2 * bound :=
            (abs_sub _ _).trans ((add_le_add (hbound _) (hbound _)).trans_eq (two_mul bound).symm)
          have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * bound)).mpr hscalar
          rw [sq_abs] at hsquare
          change |difference index point ^ 2| ≤ (2 * bound) ^ 2 * weight point ^ 2
          rw [abs_of_nonneg (sq_nonneg _)]
          dsimp only [difference]
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
      · filter_upwards [hpointwise] with point hpoint
        have hscalar := (hcontinuous.tendsto (limit point)).comp hpoint
        have hzero : Tendsto (fun index =>
            (scalar (sequence (indices (further index)) point) - scalar (limit point)) * weight point)
            atTop (𝓝 0) := by
          have hconstant : Tendsto (fun _ : ℕ => scalar (limit point)) atTop
              (𝓝 (scalar (limit point))) := tendsto_const_nhds
          have hproduct := (hscalar.sub hconstant).mul_const (weight point)
          simpa only [Function.comp_def, sub_self, zero_mul] using hproduct
        change Tendsto (fun index =>
          ((scalar (sequence (indices (further index)) point) - scalar (limit point)) * weight point) ^ 2)
          atTop (𝓝 0)
        simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hzero.pow 2
    simpa only [integral_zero] using hdominated
  have hnormSquared : Tendsto (fun index =>
      ‖weightedDifference scalar hcontinuous bound hbound weight
        (sequence (indices (further index))) limit‖ ^ 2) atTop (𝓝 0) := by
    have hequal (index : ℕ) :
        ‖weightedDifference scalar hcontinuous bound hbound weight
          (sequence (indices (further index))) limit‖ ^ 2 =
          ∫ point, difference index point ^ 2 ∂measure := by
      change ‖(hdifference index).toLp (difference index)‖ ^ 2 = _
      exact lp_norm_sq_eq_integral_sq (hdifference index)
    simpa only [hequal] using hsquareLimit
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hnormSquared
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot

theorem weightedDifference_continuous
    (scalar : ℝ → ℝ) (hcontinuous : Continuous scalar)
    (bound : ℝ) (hboundNonnegative : 0 ≤ bound)
    (hbound : ∀ value, |scalar value| ≤ bound)
    (weight : Lp ℝ 2 measure) (limit : Lp ℝ 2 measure) :
    ContinuousAt (fun value => weightedDifference scalar hcontinuous bound hbound weight value limit) limit := by
  have hzero : weightedDifference scalar hcontinuous bound hbound weight limit limit = 0 := by
    apply Lp.ext
    filter_upwards [weightedDifference_ae scalar hcontinuous bound hbound weight limit limit,
      Lp.coeFn_zero ℝ 2 measure] with point hpoint hzero
    rw [hpoint, hzero, Pi.zero_apply, sub_self, zero_mul]
  rw [ContinuousAt, hzero]
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro sequence hsequence
  exact weightedDifference_tendsto_zero scalar hcontinuous bound hboundNonnegative hbound
    weight sequence limit hsequence

end JSPPenrose.WeightedScalarComposition
