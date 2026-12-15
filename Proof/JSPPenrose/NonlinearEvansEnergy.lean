module

public import JSPPenrose.NonlinearEvansTest
public import JSPPenrose.ScalarEnergyEstimate
public import EllipticPdes.Sobolev.GraphEuclidean

/-!
The nonlinear difference-quotient energy calculation allows a spatial
commutator in the monotonicity inequality. The error is controlled by
the original gradient and absorbed with the coercive part.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem pointwise_energy
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gradient flux cutoffGradient : V)
    (ellipticity lipschitz commutator originalGradient cutoff value : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz)
    (hcommutator : 0 ≤ commutator) (horiginal : 0 ≤ originalGradient)
    (hcoercive : ellipticity * ‖gradient‖ ^ 2 ≤
      inner ℝ flux gradient + commutator * originalGradient * ‖gradient‖)
    (hflux : ‖flux‖ ≤ lipschitz * ‖gradient‖ + commutator * originalGradient) :
    ellipticity / 2 * (cutoff ^ 2 * ‖gradient‖ ^ 2) ≤
      inner ℝ flux (cutoff ^ 2 • gradient + (2 * cutoff * value) • cutoffGradient) +
        (commutator ^ 2 / ellipticity + commutator) * cutoff ^ 2 * originalGradient ^ 2 +
        (4 * lipschitz ^ 2 / ellipticity + commutator) * value ^ 2 * ‖cutoffGradient‖ ^ 2 := by
  have hfirst := young_product_energy_bound hellipticity
    (|cutoff| * ‖gradient‖) (commutator * |cutoff| * originalGradient)
  have hsecond := young_product_energy_bound hellipticity
    (|cutoff| * ‖gradient‖) (2 * lipschitz * |value| * ‖cutoffGradient‖)
  have hthird : 2 * commutator * (|cutoff| * originalGradient) * (|value| * ‖cutoffGradient‖) ≤
      commutator * (cutoff ^ 2 * originalGradient ^ 2 + value ^ 2 * ‖cutoffGradient‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left
      (two_mul_le_add_sq (|cutoff| * originalGradient) (|value| * ‖cutoffGradient‖)) hcommutator
    simpa only [mul_pow, sq_abs, mul_assoc, mul_left_comm, mul_comm] using h
  have hcross : -(2 * cutoff * value * inner ℝ flux cutoffGradient) ≤
      2 * |cutoff| * |value| *
        (lipschitz * ‖gradient‖ + commutator * originalGradient) * ‖cutoffGradient‖ := by
    calc
      _ ≤ |2 * cutoff * value * inner ℝ flux cutoffGradient| := neg_le_abs _
      _ = 2 * |cutoff| * |value| * |inner ℝ flux cutoffGradient| := by
        simp only [abs_mul, show |(2 : ℝ)| = 2 from by norm_num]
      _ ≤ 2 * |cutoff| * |value| * (‖flux‖ * ‖cutoffGradient‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hflux (norm_nonneg cutoffGradient))
          (show 0 ≤ 2 * |cutoff| * |value| by positivity)
        simpa only [mul_assoc] using h
  have hleading := mul_le_mul_of_nonneg_left hcoercive (sq_nonneg cutoff)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [mul_pow, sq_abs] at hfirst hsecond
  have hfirst' : cutoff ^ 2 * commutator * originalGradient * ‖gradient‖ ≤
      ellipticity / 4 * (cutoff ^ 2 * ‖gradient‖ ^ 2) +
        (commutator ^ 2 / ellipticity) * cutoff ^ 2 * originalGradient ^ 2 := by
    calc
      _ = (|cutoff| * ‖gradient‖) * (commutator * |cutoff| * originalGradient) := by
        rw [← sq_abs cutoff]
        ring
      _ ≤ _ := hfirst
      _ = _ := by ring
  have hsecond' : 2 * |cutoff| * |value| * lipschitz * ‖gradient‖ * ‖cutoffGradient‖ ≤
      ellipticity / 4 * (cutoff ^ 2 * ‖gradient‖ ^ 2) +
        (4 * lipschitz ^ 2 / ellipticity) * value ^ 2 * ‖cutoffGradient‖ ^ 2 := by
    convert hsecond using 1 <;> ring
  have hcross' : -(2 * cutoff * value * inner ℝ flux cutoffGradient) ≤
      2 * |cutoff| * |value| * lipschitz * ‖gradient‖ * ‖cutoffGradient‖ +
        2 * commutator * (|cutoff| * originalGradient) * (|value| * ‖cutoffGradient‖) := by
    convert hcross using 1 <;> ring
  nlinarith only [hthird, hcross', hleading, hfirst', hsecond']

theorem integrated_energy
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (measure : Measure X) (gradient flux cutoffGradient : X → V)
    (cutoff value originalGradient : X → ℝ)
    (ellipticity lipschitz commutator : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hgradient : Integrable (fun point => cutoff point ^ 2 * ‖gradient point‖ ^ 2) measure)
    (horiginal : Integrable (fun point => cutoff point ^ 2 * originalGradient point ^ 2) measure)
    (hvalue : Integrable (fun point => value point ^ 2 * ‖cutoffGradient point‖ ^ 2) measure)
    (htest : Integrable (fun point => inner ℝ (flux point)
      (cutoff point ^ 2 • gradient point + (2 * cutoff point * value point) • cutoffGradient point)) measure)
    (hcoefficients : ∀ᵐ point ∂measure, cutoff point ≠ 0 →
      0 ≤ originalGradient point ∧
      ellipticity * ‖gradient point‖ ^ 2 ≤
        inner ℝ (flux point) (gradient point) + commutator * originalGradient point * ‖gradient point‖ ∧
      ‖flux point‖ ≤ lipschitz * ‖gradient point‖ + commutator * originalGradient point) :
    ellipticity / 2 * (∫ point, cutoff point ^ 2 * ‖gradient point‖ ^ 2 ∂measure) ≤
      (∫ point, inner ℝ (flux point)
        (cutoff point ^ 2 • gradient point + (2 * cutoff point * value point) • cutoffGradient point) ∂measure) +
      (commutator ^ 2 / ellipticity + commutator) *
        (∫ point, cutoff point ^ 2 * originalGradient point ^ 2 ∂measure) +
      (4 * lipschitz ^ 2 / ellipticity + commutator) *
        (∫ point, value point ^ 2 * ‖cutoffGradient point‖ ^ 2 ∂measure) := by
  have hleft := hgradient.const_mul (ellipticity / 2)
  have hfirst := horiginal.const_mul (commutator ^ 2 / ellipticity + commutator)
  have hsecond := hvalue.const_mul (4 * lipschitz ^ 2 / ellipticity + commutator)
  have htestFirst : Integrable (fun point =>
      inner ℝ (flux point) (cutoff point ^ 2 • gradient point +
        (2 * cutoff point * value point) • cutoffGradient point) +
      (commutator ^ 2 / ellipticity + commutator) *
        (cutoff point ^ 2 * originalGradient point ^ 2)) measure := by
    simpa +instances only [Pi.add_apply] using! htest.add hfirst
  have hsum : Integrable (fun point =>
      inner ℝ (flux point) (cutoff point ^ 2 • gradient point +
        (2 * cutoff point * value point) • cutoffGradient point) +
      (commutator ^ 2 / ellipticity + commutator) * (cutoff point ^ 2 * originalGradient point ^ 2) +
      (4 * lipschitz ^ 2 / ellipticity + commutator) *
        (value point ^ 2 * ‖cutoffGradient point‖ ^ 2)) measure := by
    simpa +instances only [Pi.add_apply] using! htestFirst.add hsecond
  have hbound := integral_mono_ae hleft hsum (by
    filter_upwards [hcoefficients] with point hpoint
    by_cases hnonzero : cutoff point ≠ 0
    · obtain ⟨horiginalAt, hcoercive, hflux⟩ := hpoint hnonzero
      simpa only [mul_assoc] using pointwise_energy (gradient point) (flux point) (cutoffGradient point)
        ellipticity lipschitz commutator (originalGradient point) (cutoff point) (value point)
        hellipticity hlipschitz hcommutator horiginalAt hcoercive hflux
    · have hzero : cutoff point = 0 := not_ne_iff.mp hnonzero
      have hnonnegative : (0 : ℝ) ≤
          (4 * lipschitz ^ 2 / ellipticity + commutator) *
            (value point ^ 2 * ‖cutoffGradient point‖ ^ 2) := by
        positivity
      simpa +instances only [hzero, zero_pow two_ne_zero, zero_mul, mul_zero,
        zero_smul, add_zero, inner_zero_right, zero_add] using! hnonnegative)
  rw [integral_add htestFirst hsecond, integral_add htest hfirst] at hbound
  simpa only [integral_const_mul] using hbound

theorem evans_test_value_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff outerCutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (houter : IsTestFn region outerCutoff) {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) :
    ‖(evansTest hregion hcutoff houter hadmissible function : H1amb region) 0‖ ≤
      hcutoff.supNorm * ‖mulTest hcutoff (diffQuotD direction step hregion
        ((function : H1amb region) direction.succ))‖ +
      (isTestFn_mul hcutoff hcutoff).partialSupNorm direction *
        ‖diffQuotD direction step hregion ((function : H1amb region) 0)‖ := by
  rw [evans_test_coordinate hregion hcutoff houter hadmissible function 0, norm_neg]
  have hblock : cutoffMul (isTestFn_mul hcutoff hcutoff)
      (diffQuotG direction step hregion (function : H1amb region)) ∈ H01 region :=
    cutoffMul_diffQuotG_mem_H01 (isTestFn_mul hcutoff hcutoff) direction hregion
      hadmissible.shift_in function.property
  refine (norm_diffQuotD_le_grad hregion direction ⟨_, hblock⟩ (-step)).trans ?_
  change ‖(cutoffMul (isTestFn_mul hcutoff hcutoff)
    (diffQuotG direction step hregion (function : H1amb region))) direction.succ‖ ≤ _
  rw [cutoffMulOn_apply_succ, diffQuotG_apply, diffQuotG_apply]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (norm_mulTestPartial_le_supNorm _ _ _)
  have hproduct : mulTest (isTestFn_mul hcutoff hcutoff)
      (diffQuotD direction step hregion ((function : H1amb region) direction.succ)) =
      mulTest hcutoff (mulTest hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) direction.succ))) := by
    apply Lp.ext
    filter_upwards [mulCutoff_coeFn (isTestFn_mul hcutoff hcutoff)
      (diffQuotD direction step hregion ((function : H1amb region) direction.succ)),
      mulCutoff_coeFn hcutoff (mulTest hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) direction.succ))),
      mulCutoff_coeFn hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) direction.succ))]
      with point hsquare houter hinner
    rw [hsquare, houter, hinner]
    ring
  rw [hproduct]
  exact norm_mulTest_le_supNorm _ _

theorem integrated_flux_energy
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff)
    (differenceGradient flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (originalGradient value : L2D region)
    (ellipticity lipschitz commutator : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz) (hcommutator : 0 ≤ commutator)
    (hcoefficients : ∀ᵐ point ∂volume.restrict region, cutoff point ≠ 0 →
      0 ≤ originalGradient point ∧
      ellipticity * ‖differenceGradient point‖ ^ 2 ≤ inner ℝ (flux point) (differenceGradient point) +
        commutator * originalGradient point * ‖differenceGradient point‖ ∧
      ‖flux point‖ ≤ lipschitz * ‖differenceGradient point‖ + commutator * originalGradient point) :
    ellipticity / 2 * (∫ point in region, cutoff point ^ 2 * ‖differenceGradient point‖ ^ 2) ≤
      (∫ point in region, inner ℝ (flux point)
        (cutoff point ^ 2 • differenceGradient point +
          (2 * cutoff point * value point) • gradient cutoff point)) +
      (commutator ^ 2 / ellipticity + commutator) *
        (∫ point in region, cutoff point ^ 2 * originalGradient point ^ 2) +
      (4 * lipschitz ^ 2 / ellipticity + commutator) *
        (∫ point in region, value point ^ 2 * ‖gradient cutoff point‖ ^ 2) := by
  let cutoffGradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) :=
    _root_.gradient cutoff
  have hcutoffGradientContinuous : Continuous cutoffGradient := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm
      (fderiv ℝ cutoff point))
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm.continuous.comp
      (hcutoff.1.continuous_fderiv (by simp))
  have hcutoffGradientSupport : HasCompactSupport cutoffGradient := by
    exact (hcutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm) (map_zero _)
  obtain ⟨gradientBound, hgradientBound⟩ := hcutoffGradientSupport.exists_bound_of_continuous
    hcutoffGradientContinuous
  have hcutoffSquare : MemLp (fun point => cutoff point ^ 2) ⊤ (volume.restrict region) := by
    apply memLp_top_of_bound (hcutoff.continuous.pow 2).aestronglyMeasurable (hcutoff.supNorm ^ 2)
    exact Eventually.of_forall fun point => by
      change ‖cutoff point ^ 2‖ ≤ hcutoff.supNorm ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) hcutoff.supNorm_nonneg).mpr (hcutoff.abs_le_supNorm point)
  have hcutoffMem : MemLp cutoff ⊤ (volume.restrict region) :=
    memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable hcutoff.supNorm
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hcutoff.abs_le_supNorm point)
  have hgradientMem : MemLp cutoffGradient ⊤ (volume.restrict region) :=
    memLp_top_of_bound hcutoffGradientContinuous.aestronglyMeasurable gradientBound
      (Eventually.of_forall hgradientBound)
  have hweightedGradient : MemLp (fun point => cutoff point ^ 2 • differenceGradient point) 2
      (volume.restrict region) := hcutoffSquare.smul (Lp.memLp differenceGradient)
  have hcross : MemLp (fun point => (2 * cutoff point * value point) • cutoffGradient point) 2
      (volume.restrict region) := by
    have hscalar : MemLp (fun point => 2 * cutoff point * value point) 2 (volume.restrict region) := by
      have hproduct : MemLp (fun point => cutoff point * value point) 2 (volume.restrict region) :=
        hcutoffMem.mul (Lp.memLp value)
      simpa only [mul_assoc] using hproduct.const_mul 2
    exact hscalar.smul hgradientMem
  have htestMem : MemLp (fun point => cutoff point ^ 2 • differenceGradient point +
      (2 * cutoff point * value point) • cutoffGradient point) 2 (volume.restrict region) :=
    hweightedGradient.add hcross
  have htest : Integrable (fun point => inner ℝ (flux point)
      (cutoff point ^ 2 • differenceGradient point +
        (2 * cutoff point * value point) • cutoffGradient point)) (volume.restrict region) := by
    exact ((Lp.memLp flux).norm.integrable_mul htestMem.norm).mono'
      ((Lp.memLp flux).aestronglyMeasurable.inner htestMem.aestronglyMeasurable)
      (Eventually.of_forall fun point => norm_inner_le_norm _ _)
  have hcutoffGradient : Integrable (fun point => cutoff point ^ 2 * ‖differenceGradient point‖ ^ 2)
      (volume.restrict region) := by
    have hmem : MemLp (fun point => cutoff point • differenceGradient point) 2
        (volume.restrict region) := hcutoffMem.smul (Lp.memLp differenceGradient)
    have h := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  have hcutoffOriginal : Integrable (fun point => cutoff point ^ 2 * originalGradient point ^ 2)
      (volume.restrict region) := by
    have hmem : MemLp (fun point => cutoff point * originalGradient point) 2
        (volume.restrict region) := hcutoffMem.mul (Lp.memLp originalGradient)
    have h := hmem.integrable_sq
    simpa only [mul_pow] using h
  have hvalueCutoff : Integrable (fun point => value point ^ 2 * ‖cutoffGradient point‖ ^ 2)
      (volume.restrict region) := by
    have hmem : MemLp (fun point => value point • cutoffGradient point) 2
        (volume.restrict region) := (Lp.memLp value).smul hgradientMem
    have h := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  exact integrated_energy (volume.restrict region) differenceGradient flux cutoffGradient cutoff value originalGradient
    ellipticity lipschitz commutator hellipticity hlipschitz hcommutator hcutoffGradient hcutoffOriginal
    hvalueCutoff htest hcoefficients

def vectorOfClasses {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (components : Fin dimension → L2D region) :
    Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region) :=
  (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm (WithLp.toLp 2 components)

theorem vectorOfClasses_ae {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (components : Fin dimension → L2D region) :
    vectorOfClasses components =ᵐ[volume.restrict region]
      fun point => WithLp.toLp 2 (fun index => components index point) :=
  EllipticPdes.H1Graph.coeFn_piLpLpₗ (volume.restrict region) (WithLp.toLp 2 components)

theorem vectorOfClasses_inner {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (first second : Fin dimension → L2D region) :
    inner ℝ (vectorOfClasses first) (vectorOfClasses second) =
      ∑ index, inner ℝ (first index) (second index) := by
  rw [← (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).inner_map_map]
  simp only [vectorOfClasses, LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply]

theorem cutoff_vector_norm_sq {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) (components : Fin dimension → L2D region) :
    (∫ point in region, cutoff point ^ 2 * ‖vectorOfClasses components point‖ ^ 2) =
      ∑ index, ‖mulTest hcutoff (components index)‖ ^ 2 := by
  have hpoint : ∀ᵐ point ∂volume.restrict region,
      cutoff point ^ 2 * ‖vectorOfClasses components point‖ ^ 2 =
        ∑ index, (mulTest hcutoff (components index) point) ^ 2 := by
    filter_upwards [vectorOfClasses_ae components,
      ae_all_iff.mpr (fun index => mulCutoff_coeFn hcutoff (components index))]
      with point hvector hproduct
    rw [hvector, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    rw [hproduct index, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hpoint, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro index _
    exact (L2.norm_sq_eq_integral_sq _).symm
  · intro index _
    exact (Lp.memLp (mulTest hcutoff (components index))).integrable_sq

theorem cutoff_gradient_pairing {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) (components : Fin dimension → L2D region)
    (value : L2D region) :
    vectorOfClasses (fun index => mulTest (isTestFn_mul hcutoff hcutoff) (components index) +
      mulTestPartial (isTestFn_mul hcutoff hcutoff) index value) =ᵐ[volume.restrict region]
      fun point => cutoff point ^ 2 • vectorOfClasses components point +
        (2 * cutoff point * value point) • gradient cutoff point := by
  have hgradient (point : EuclideanSpace ℝ (Fin dimension)) (index : Fin dimension) :
      gradient cutoff point index = partialD index cutoff point := by
    change gradient cutoff point index = fderiv ℝ cutoff point (EuclideanSpace.single index 1)
    simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using
      (EllipticPdes.inner_gradient_right cutoff point (EuclideanSpace.single index 1))
  filter_upwards [vectorOfClasses_ae (fun index =>
      mulTest (isTestFn_mul hcutoff hcutoff) (components index) +
        mulTestPartial (isTestFn_mul hcutoff hcutoff) index value),
    vectorOfClasses_ae components,
    ae_all_iff.mpr (fun index => Lp.coeFn_add
      (mulTest (isTestFn_mul hcutoff hcutoff) (components index))
      (mulTestPartial (isTestFn_mul hcutoff hcutoff) index value)),
    ae_all_iff.mpr (fun index => mulCutoff_coeFn (isTestFn_mul hcutoff hcutoff) (components index)),
    ae_all_iff.mpr (fun index => mulCutoffPartial_coeFn (isTestFn_mul hcutoff hcutoff) index value)]
    with point hvector hcomponents hadd hproduct hpartial
  rw [hvector, hcomponents]
  ext index
  change (mulTest (isTestFn_mul hcutoff hcutoff) (components index) +
    mulTestPartial (isTestFn_mul hcutoff hcutoff) index value) point = _
  rw [hadd index, Pi.add_apply]
  change mulCutoff region (isTestFn_mul hcutoff hcutoff) (components index) point +
    mulCutoffPartial region (isTestFn_mul hcutoff hcutoff) index value point = _
  rw [hproduct index, hpartial index]
  simp only [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hgradient, partialD_mul hcutoff.differentiable hcutoff.differentiable]
  ring

theorem cutoff_scalar_energy_le {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) (function : L2D region) :
    (∫ point in region, cutoff point ^ 2 * function point ^ 2) ≤
      hcutoff.supNorm ^ 2 * ‖function‖ ^ 2 := by
  have hequal : (∫ point in region, cutoff point ^ 2 * function point ^ 2) =
      ‖mulTest hcutoff function‖ ^ 2 := by
    rw [L2.norm_sq_eq_integral_sq]
    apply integral_congr_ae
    filter_upwards [mulCutoff_coeFn hcutoff function] with point hpoint
    rw [hpoint, mul_pow]
  rw [hequal]
  have hnorm := norm_mulTest_le_supNorm hcutoff function
  have hnonnegative : 0 ≤ hcutoff.supNorm * ‖function‖ :=
    mul_nonneg hcutoff.supNorm_nonneg (norm_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg _) hnonnegative).mpr hnorm).trans_eq (mul_pow _ _ _)

theorem cutoff_gradient_energy_le
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcutoff : IsTestFn region cutoff) (function : L2D region)
    (bound : ℝ) (hbound : 0 ≤ bound) (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ bound) :
    (∫ point in region, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      bound ^ 2 * ‖function‖ ^ 2 := by
  have hgradientMem : MemLp (gradient cutoff) ⊤ (volume.restrict region) := by
    apply memLp_top_of_bound
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm.continuous.comp
        (hcutoff.contDiff.continuous_fderiv (by simp))).aestronglyMeasurable bound
    exact Eventually.of_forall hgradient
  have hproduct : MemLp (fun point => function point • gradient cutoff point) 2
      (volume.restrict region) := (Lp.memLp function).smul hgradientMem
  have hintegrable : Integrable (fun point => function point ^ 2 * ‖gradient cutoff point‖ ^ 2)
      (volume.restrict region) := by
    have h := (memLp_two_iff_integrable_sq_norm hproduct.aestronglyMeasurable).mp hproduct
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using h
  calc
    _ ≤ ∫ point in region, bound ^ 2 * function point ^ 2 := by
      apply integral_mono_ae hintegrable ((Lp.memLp function).integrable_sq.const_mul _)
      exact Eventually.of_forall fun point => by
        have hnorm := (sq_le_sq₀ (norm_nonneg _) hbound).mpr (hgradient point)
        nlinarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg (function point))]
    _ = _ := by rw [integral_const_mul, ← L2.norm_sq_eq_integral_sq]

theorem discrete_energy_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {cutoff outerCutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (houter : IsTestFn region outerCutoff) {direction : Fin dimension} {step : ℝ}
    (hadmissible : ShiftAdmissible region cutoff outerCutoff direction step)
    (function : H01 region) (flux : Fin dimension → L2D region) (forcing originalGradient : L2D region)
    (ellipticity lipschitz commutator gradientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hlipschitz : 0 ≤ lipschitz)
    (hcommutator : 0 ≤ commutator) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound)
    (hweak : (∑ index, inner ℝ (flux index)
        ((evansTest hregion hcutoff houter hadmissible function : H1amb region) index.succ)) =
      inner ℝ forcing ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0))
    (hcoefficients : ∀ᵐ point ∂volume.restrict region, cutoff point ≠ 0 →
      let differenceGradient := vectorOfClasses (fun index =>
        diffQuotD direction step hregion ((function : H1amb region) index.succ)) point
      let differenceFlux := vectorOfClasses (fun index =>
        diffQuotD direction step hregion (flux index)) point
      0 ≤ originalGradient point ∧
      ellipticity * ‖differenceGradient‖ ^ 2 ≤ inner ℝ differenceFlux differenceGradient +
        commutator * originalGradient point * ‖differenceGradient‖ ∧
      ‖differenceFlux‖ ≤ lipschitz * ‖differenceGradient‖ + commutator * originalGradient point) :
    ellipticity / 4 * (∑ index : Fin dimension, ‖mulTest hcutoff
      (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2) ≤
      (hcutoff.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 +
      (commutator ^ 2 / ellipticity + commutator) * hcutoff.supNorm ^ 2 * ‖originalGradient‖ ^ 2 +
      ((4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
        (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2) *
          ‖(function : H1amb region) direction.succ‖ ^ 2 := by
  classical
  let differenceGradient (index : Fin dimension) :=
    diffQuotD direction step hregion ((function : H1amb region) index.succ)
  let differenceFlux (index : Fin dimension) := diffQuotD direction step hregion (flux index)
  let differenceValue := diffQuotD direction step hregion ((function : H1amb region) 0)
  let block := cutoffMul (isTestFn_mul hcutoff hcutoff)
    (diffQuotG direction step hregion (function : H1amb region))
  have hpair : (∫ point in region, inner ℝ (vectorOfClasses differenceFlux point)
      (cutoff point ^ 2 • vectorOfClasses differenceGradient point +
        (2 * cutoff point * differenceValue point) • gradient cutoff point)) =
      inner ℝ forcing ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0) := by
    calc
      _ = inner ℝ (vectorOfClasses differenceFlux)
          (vectorOfClasses (fun index => block index.succ)) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        have hblock : (fun index => block index.succ) = fun index =>
            mulTest (isTestFn_mul hcutoff hcutoff) (differenceGradient index) +
              mulTestPartial (isTestFn_mul hcutoff hcutoff) index differenceValue := by
          funext index
          simp only [block, cutoffMulOn_apply_succ, diffQuotG_apply,
            differenceGradient, differenceValue]
        rw [hblock]
        exact (cutoff_gradient_pairing hcutoff differenceGradient differenceValue).mono
          (fun point hpoint => congrArg
            (fun vector => inner ℝ (vectorOfClasses differenceFlux point) vector) hpoint.symm)
      _ = ∑ index, inner ℝ (differenceFlux index) (block index.succ) :=
        vectorOfClasses_inner _ _
      _ = _ := by
        rw [← evans_flux_identity hregion hcutoff houter hadmissible function flux]
        exact hweak
  have henergy := integrated_flux_energy hcutoff (vectorOfClasses differenceGradient)
    (vectorOfClasses differenceFlux) originalGradient differenceValue ellipticity lipschitz commutator
    hellipticity hlipschitz hcommutator hcoefficients
  rw [cutoff_vector_norm_sq hcutoff differenceGradient, hpair] at henergy
  have horiginal := cutoff_scalar_energy_le hcutoff originalGradient
  have hvalue := cutoff_gradient_energy_le hcutoff differenceValue gradientBound hgradientBound hgradient
  have hfirstNonnegative : 0 ≤ commutator ^ 2 / ellipticity + commutator := by positivity
  have hsecondNonnegative : 0 ≤ 4 * lipschitz ^ 2 / ellipticity + commutator := by positivity
  have henergyBound := henergy.trans (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left horiginal hfirstNonnegative) _)
    (mul_le_mul_of_nonneg_left hvalue hsecondNonnegative))
  let energy := ∑ index, ‖mulTest hcutoff (differenceGradient index)‖ ^ 2
  have hsingle : ‖mulTest hcutoff (differenceGradient direction)‖ ^ 2 ≤ energy := by
    simpa +instances only [energy] using!
      (Finset.single_le_sum
        (f := fun index : Fin dimension => ‖mulTest hcutoff (differenceGradient index)‖ ^ 2)
        (fun index _ => sq_nonneg ‖mulTest hcutoff (differenceGradient index)‖)
        (Finset.mem_univ direction))
  have hvalueNorm : ‖differenceValue‖ ≤ ‖(function : H1amb region) direction.succ‖ :=
    norm_diffQuotD_le_grad hregion direction function step
  have hvalueSquare := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hvalueNorm
  have hforcing : inner ℝ forcing
      ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0) ≤
      ellipticity / 4 * energy +
        (hcutoff.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 +
        (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2 * ‖differenceValue‖ ^ 2 := by
    have hpairBound := (real_inner_le_norm forcing
      ((evansTest hregion hcutoff houter hadmissible function : H1amb region) 0)).trans
        (mul_le_mul_of_nonneg_left
          (evans_test_value_bound hregion hcutoff houter hadmissible function) (norm_nonneg forcing))
    have hfirst := young_product_energy_bound hellipticity
      ‖mulTest hcutoff (differenceGradient direction)‖ (hcutoff.supNorm * ‖forcing‖)
    have hsecond := young_product_energy_bound (by norm_num : (0 : ℝ) < 1)
      ‖forcing‖ ((isTestFn_mul hcutoff hcutoff).partialSupNorm direction * ‖differenceValue‖)
    have hsingleWeighted := mul_le_mul_of_nonneg_left hsingle (by positivity : 0 ≤ ellipticity / 4)
    dsimp only [differenceGradient, differenceValue] at hfirst hsecond hsingleWeighted hpairBound ⊢
    simp only [mul_pow, div_one] at hfirst hsecond
    have hfirstProduct :
        ‖forcing‖ * (hcutoff.supNorm * ‖mulTest hcutoff
          (diffQuotD direction step hregion ((function : H1amb region) direction.succ))‖) ≤
        ellipticity / 4 * ‖mulTest hcutoff
          (diffQuotD direction step hregion ((function : H1amb region) direction.succ))‖ ^ 2 +
          hcutoff.supNorm ^ 2 * ‖forcing‖ ^ 2 / ellipticity := by
      calc
        _ = ‖mulTest hcutoff
            (diffQuotD direction step hregion ((function : H1amb region) direction.succ))‖ *
            (hcutoff.supNorm * ‖forcing‖) := by ring
        _ ≤ _ := hfirst
    rw [mul_add] at hpairBound
    refine hpairBound.trans ((add_le_add hfirstProduct hsecond).trans ?_)
    calc
      _ = ellipticity / 4 * ‖mulTest hcutoff
          (diffQuotD direction step hregion ((function : H1amb region) direction.succ))‖ ^ 2 +
          (hcutoff.supNorm ^ 2 / ellipticity + 1 / 4) * ‖forcing‖ ^ 2 +
          (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2 *
            ‖diffQuotD direction step hregion ((function : H1amb region) 0)‖ ^ 2 := by ring
      _ ≤ _ := by
        have hforcingWeighted :
            (hcutoff.supNorm ^ 2 / ellipticity + 1 / 4) * ‖forcing‖ ^ 2 ≤
              (hcutoff.supNorm ^ 2 / ellipticity + 1) * ‖forcing‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖forcing‖)
        exact add_le_add (add_le_add hsingleWeighted hforcingWeighted) (le_refl _)
  have hvalueWeighted := mul_le_mul_of_nonneg_left hvalueSquare
    (show 0 ≤ (4 * lipschitz ^ 2 / ellipticity + commutator) * gradientBound ^ 2 +
      (isTestFn_mul hcutoff hcutoff).partialSupNorm direction ^ 2 by positivity)
  dsimp only [energy, differenceGradient, differenceValue] at *
  nlinarith [hforcing, henergyBound, hvalueWeighted]

end

end JSPPenrose.NonlinearEvans
