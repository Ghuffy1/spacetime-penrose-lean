module

public import JSPPenrose.ScreenedHessianMultiplier
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.Contracting

/-! The actual screened Hessian gives a contraction for a measurable Frobenius defect. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ScreenedLaplacian

open Filter FourierTransform MeasureTheory TemperedDistribution
open scoped BigOperators ENNReal SchwartzMap LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Index : Type*} [Fintype Index]

/-- Fix the unique L2 representatives of the actual normalized screened Hessian. -/
def screenedHessian (basis : OrthonormalBasis Index ℝ E)
    (source : Lp ℂ 2 (volume : Measure E)) : Index → Index → Lp ℂ 2 (volume : Measure E) :=
  Classical.choose (exists_screened_hessian basis source)

theorem screenedHessian_distribution (basis : OrthonormalBasis Index ℝ E)
    (source : Lp ℂ 2 (volume : Measure E)) (first second : Index) :
    (screenedHessian basis source first second : 𝓢'(E, ℂ)) =
      ((2 * Real.pi) ^ 2 : ℝ)⁻¹ •
        (∂_{basis first} (∂_{basis second}
          (besselPotential E ℂ (-2) (source : 𝓢'(E, ℂ))))) :=
  (Classical.choose_spec (exists_screened_hessian basis source)).1 first second

theorem screenedHessian_norm_square (basis : OrthonormalBasis Index ℝ E)
    (source : Lp ℂ 2 (volume : Measure E)) :
    (∑ pair : Index × Index, ‖screenedHessian basis source pair.1 pair.2‖ ^ 2) ≤ ‖source‖ ^ 2 := by
  simpa only [Fintype.sum_prod_type, screenedHessian] using
    (Classical.choose_spec (exists_screened_hessian basis source)).2

private theorem L2_eq_of_distribution_eq {first second : Lp ℂ 2 (volume : Measure E)}
    (hequal : (first : 𝓢'(E, ℂ)) = (second : 𝓢'(E, ℂ))) : first = second := by
  have hinjective : Function.Injective
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    (LinearMap.ker_eq_bot).mp Lp.ker_toTemperedDistributionCLM_eq_bot
  exact hinjective hequal

theorem screenedHessian_sub (basis : OrthonormalBasis Index ℝ E)
    (first second : Lp ℂ 2 (volume : Measure E)) (row column : Index) :
    screenedHessian basis (first - second) row column =
      screenedHessian basis first row column - screenedHessian basis second row column := by
  apply L2_eq_of_distribution_eq
  have hinput : ((first - second : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (first : 𝓢'(E, ℂ)) - (second : 𝓢'(E, ℂ)) :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_sub first second
  have houtput :
      ((screenedHessian basis first row column -
        screenedHessian basis second row column : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) =
      (screenedHessian basis first row column : 𝓢'(E, ℂ)) -
        (screenedHessian basis second row column : 𝓢'(E, ℂ)) :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2).map_sub _ _
  rw [houtput, screenedHessian_distribution, screenedHessian_distribution,
    screenedHessian_distribution, second_derivative_screened_inverse,
    second_derivative_screened_inverse, second_derivative_screened_inverse,
    hinput, map_sub]

theorem defect_entry_bound
    (defect : Index × Index → E → ℂ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2) (pair : Index × Index) :
    ∀ᵐ point ∂(volume : Measure E), ‖defect pair point‖ ≤ bound :=
  hdefect.mono fun point hpoint =>
    (sq_le_sq₀ (norm_nonneg _) hbound).mp
      ((Finset.single_le_sum (fun other _ => sq_nonneg ‖defect other point‖)
        (Finset.mem_univ pair)).trans hpoint)

def defectMultiplier
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (pair : Index × Index) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound (hmeasurable pair) bound
    (defect_entry_bound defect bound hbound hdefect pair)).toLp (defect pair)

/-- Contract the actual normalized screened Hessian with the measurable defect. -/
def screenedDefectAction (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  ∑ pair : Index × Index,
    defectMultiplier defect hmeasurable bound hbound hdefect pair •
      screenedHessian basis source pair.1 pair.2

theorem screenedDefectAction_coe (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) :
    screenedDefectAction basis defect hmeasurable bound hbound hdefect source
      =ᵐ[volume] fun point => ∑ pair : Index × Index,
        defect pair point * screenedHessian basis source pair.1 pair.2 point := by
  classical
  let product := fun pair : Index × Index =>
    defectMultiplier defect hmeasurable bound hbound hdefect pair •
      screenedHessian basis source pair.1 pair.2
  have hproduct (pair : Index × Index) : (product pair : E → ℂ)
      =ᵐ[volume] fun point => defect pair point *
        screenedHessian basis source pair.1 pair.2 point := by
    have hmultiplier := (memLp_top_of_bound (hmeasurable pair) bound
      (defect_entry_bound defect bound hbound hdefect pair)).coeFn_toLp
    filter_upwards [Lp.coeFn_lpSMul (r := 2)
      (defectMultiplier defect hmeasurable bound hbound hdefect pair)
      (screenedHessian basis source pair.1 pair.2), hmultiplier]
      with point hproduct hcoefficient
    change (defectMultiplier defect hmeasurable bound hbound hdefect pair) point =
      defect pair point at hcoefficient
    simpa only [product, Pi.smul_apply', hcoefficient, smul_eq_mul] using hproduct
  filter_upwards [Lp.coeFn_finsetSum Finset.univ product, ae_all_iff.mpr hproduct]
    with point hsum hproducts
  change (∑ pair, product pair) point = _ at hsum ⊢
  rw [hsum]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun pair _ => hproducts pair

theorem screenedDefectAction_norm (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ‖screenedDefectAction basis defect hmeasurable bound hbound hdefect source‖ ≤
      bound * ‖source‖ := by
  classical
  let action := screenedDefectAction basis defect hmeasurable bound hbound hdefect source
  have henergy (pair : Index × Index) : Integrable
      (fun point => ‖screenedHessian basis source pair.1 pair.2 point‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (screenedHessian basis source pair.1 pair.2))).mp (Lp.memLp _)
  have hpointwise : ∀ᵐ point ∂(volume : Measure E), ‖action point‖ ^ 2 ≤
      bound ^ 2 * ∑ pair : Index × Index,
        ‖screenedHessian basis source pair.1 pair.2 point‖ ^ 2 := by
    filter_upwards [screenedDefectAction_coe basis defect hmeasurable bound hbound hdefect source,
      hdefect] with point haction hcoefficient
    rw [haction]
    have htriangle := norm_sum_le Finset.univ (fun pair : Index × Index =>
      defect pair point * screenedHessian basis source pair.1 pair.2 point)
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun pair : Index × Index => ‖defect pair point‖)
      (fun pair : Index × Index => ‖screenedHessian basis source pair.1 pair.2 point‖)
    have hnonnegative : 0 ≤ ∑ pair : Index × Index,
        ‖defect pair point‖ * ‖screenedHessian basis source pair.1 pair.2 point‖ :=
      Finset.sum_nonneg fun pair _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ (∑ pair : Index × Index,
          ‖defect pair point‖ * ‖screenedHessian basis source pair.1 pair.2 point‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hnonnegative).mpr (by
          simpa only [norm_mul] using htriangle)
      _ ≤ (∑ pair : Index × Index, ‖defect pair point‖ ^ 2) *
          ∑ pair : Index × Index, ‖screenedHessian basis source pair.1 pair.2 point‖ ^ 2 := hcauchy
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoefficient
        (Finset.sum_nonneg fun pair _ => sq_nonneg _)
  have hnormSquare :
      ‖action‖ ^ 2 ≤ bound ^ 2 * ‖source‖ ^ 2 := by
    rw [complex_L2_norm_square]
    calc
      _ ≤ ∫ point, bound ^ 2 * ∑ pair : Index × Index,
          ‖screenedHessian basis source pair.1 pair.2 point‖ ^ 2 :=
        integral_mono_ae
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable action)).mp (Lp.memLp action))
          ((integrable_finsetSum _ (fun pair _ => henergy pair)).const_mul _) hpointwise
      _ = bound ^ 2 * ∑ pair : Index × Index,
          ‖screenedHessian basis source pair.1 pair.2‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ (fun pair _ => henergy pair)]
        simp only [← complex_L2_norm_square]
      _ ≤ _ := mul_le_mul_of_nonneg_left (screenedHessian_norm_square basis source) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg _))).mp
  simpa only [mul_pow] using hnormSquare

theorem screenedDefectAction_sub (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (first second : Lp ℂ 2 (volume : Measure E)) :
    screenedDefectAction basis defect hmeasurable bound hbound hdefect (first - second) =
      screenedDefectAction basis defect hmeasurable bound hbound hdefect first -
        screenedDefectAction basis defect hmeasurable bound hbound hdefect second := by
  classical
  apply Lp.ext
  filter_upwards
    [screenedDefectAction_coe basis defect hmeasurable bound hbound hdefect (first - second),
      screenedDefectAction_coe basis defect hmeasurable bound hbound hdefect first,
      screenedDefectAction_coe basis defect hmeasurable bound hbound hdefect second,
      Lp.coeFn_sub
        (screenedDefectAction basis defect hmeasurable bound hbound hdefect first)
        (screenedDefectAction basis defect hmeasurable bound hbound hdefect second),
      ae_all_iff.mpr (fun pair : Index × Index =>
        Lp.coeFn_sub (screenedHessian basis first pair.1 pair.2)
          (screenedHessian basis second pair.1 pair.2))]
    with point hdifference hfirst hsecond houtput hentries
  have hentry (pair : Index × Index) :
      screenedHessian basis (first - second) pair.1 pair.2 point =
        screenedHessian basis first pair.1 pair.2 point -
          screenedHessian basis second pair.1 pair.2 point := by
    rw [screenedHessian_sub]
    exact hentries pair
  rw [houtput, Pi.sub_apply, hdifference, hfirst, hsecond]
  simp only [hentry, mul_sub, Finset.sum_sub_distrib]

theorem exists_unique_screened_residual (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound) (hsmall : bound < 1)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∃! residual : Lp ℂ 2 (volume : Measure E),
      residual = source + screenedDefectAction basis defect hmeasurable bound hbound hdefect residual := by
  let action := screenedDefectAction basis defect hmeasurable bound hbound hdefect
  let update := fun residual => source + action residual
  have hcontract : ContractingWith ⟨bound, hbound⟩ update := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro first second
    simp only [dist_eq_norm]
    change ‖(source + action first) - (source + action second)‖ ≤ bound * ‖first - second‖
    rw [show (source + action first) - (source + action second) = action first - action second by abel,
      ← screenedDefectAction_sub]
    exact screenedDefectAction_norm basis defect hmeasurable bound hbound hdefect (first - second)
  refine ⟨ContractingWith.fixedPoint update hcontract, hcontract.fixedPoint_isFixedPt.eq.symm, ?_⟩
  intro residual hresidual
  exact hcontract.fixedPoint_unique (show Function.IsFixedPt update residual from hresidual.symm)

theorem screened_residual_norm (basis : OrthonormalBasis Index ℝ E)
    (defect : Index × Index → E → ℂ)
    (hmeasurable : ∀ pair, AEStronglyMeasurable (defect pair) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound) (hsmall : bound < 1)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair, ‖defect pair point‖ ^ 2) ≤ bound ^ 2)
    (source residual : Lp ℂ 2 (volume : Measure E))
    (hequation : residual = source +
      screenedDefectAction basis defect hmeasurable bound hbound hdefect residual) :
    ‖residual‖ ≤ ‖source‖ / (1 - bound) := by
  have hnorm : ‖residual‖ ≤ ‖source‖ + bound * ‖residual‖ := by
    calc
      ‖residual‖ = ‖source +
          screenedDefectAction basis defect hmeasurable bound hbound hdefect residual‖ :=
        congrArg norm hequation
      _ ≤ ‖source‖ + ‖screenedDefectAction basis defect hmeasurable bound hbound hdefect residual‖ :=
        norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl
        (screenedDefectAction_norm basis defect hmeasurable bound hbound hdefect residual)
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  nlinarith only [hnorm]

/-- The matrix convention here is A minus the identity, for u - c A : D²u = source. -/
theorem exists_unique_matrix_screened_residual [DecidableEq Index]
    (basis : OrthonormalBasis Index ℝ E)
    (matrix : Index → Index → E → ℂ)
    (hmeasurable : ∀ row column, AEStronglyMeasurable (matrix row column) (volume : Measure E))
    (bound : ℝ) (hbound : 0 ≤ bound) (hsmall : bound < 1)
    (hdefect : ∀ᵐ point ∂(volume : Measure E),
      (∑ pair : Index × Index,
        ‖matrix pair.1 pair.2 point - (if pair.1 = pair.2 then 1 else 0)‖ ^ 2) ≤ bound ^ 2)
    (source : Lp ℂ 2 (volume : Measure E)) :
    ∃! residual : Lp ℂ 2 (volume : Measure E),
      residual = source +
        screenedDefectAction basis
          (fun pair point => matrix pair.1 pair.2 point - (if pair.1 = pair.2 then 1 else 0))
          (fun pair => (hmeasurable pair.1 pair.2).sub aestronglyMeasurable_const)
          bound hbound hdefect residual := by
  exact exists_unique_screened_residual basis _ _ bound hbound hsmall hdefect source

end JSPPenrose.ScreenedLaplacian

