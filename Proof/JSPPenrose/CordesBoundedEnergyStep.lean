module

public import JSPPenrose.ConcentricSecondOrderCutoff
public import JSPPenrose.LocalCordesL2
public import JSPPenrose.CutoffGradientInterpolation
public import JSPPenrose.FrobeniusHessian

/-! A local Cordes energy step with a scalar bound and a contractive outer energy term. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff BigOperators RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem square_integral_le_volume
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint) (hregion : IsCompact region)
    (hfunction : ContinuousOn function region) (bound : ℝ) (hbound : 0 ≤ bound)
    (hvalue : ∀ point ∈ region, |function point| ≤ bound) :
    (∫ point in region, function point ^ 2) ≤ bound ^ 2 * volume.real region := by
  calc
    _ ≤ ∫ _ in region, bound ^ 2 :=
      setIntegral_mono_on ((hfunction.pow 2).integrableOn_compact hregion)
        (integrableOn_const hregion.measure_ne_top) hregion.measurableSet
        (fun point hpoint => by
          change function point ^ 2 ≤ bound ^ 2
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hbound).mpr (hvalue point hpoint))
    _ = _ := by rw [setIntegral_const]; simp only [smul_eq_mul, mul_comm]

private theorem total_square_integral_le_volume
    (function : SpatialPoint → ℝ) (hfunction : Continuous function)
    (region : Set SpatialPoint) (hregion : IsCompact region)
    (hsupport : Function.support function ⊆ region)
    (bound : ℝ) (hbound : 0 ≤ bound) (hvalue : ∀ point, |function point| ≤ bound) :
    (∫ point, function point ^ 2) ≤ bound ^ 2 * volume.real region := by
  have hzero : ∀ point ∉ region, function point ^ 2 = 0 := by
    intro point hpoint
    have hfunctionZero : function point = 0 := by
      by_contra hne
      exact hpoint (hsupport hne)
    rw [hfunctionZero, zero_pow two_ne_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact square_integral_le_volume function region hregion hfunction.continuousOn bound hbound
    (fun point _ => hvalue point)

private theorem hessian_continuous (function : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function) : Continuous (hessianSquare function) := by
  have h := (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
    (fun _ _ => hfunction.contDiffAt))).norm.pow 2
  change Continuous (fun y => ‖frobeniusHessian function y‖^2) at h
  simpa only [norm_frobeniusHessian_sq] using h

private theorem hessian_integral_mono (function : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    {first second : Set SpatialPoint} (hsecond : IsCompact second) (hsubset : first ⊆ second) :
    (∫ point in first, hessianSquare function point) ≤
      ∫ point in second, hessianSquare function point :=
  setIntegral_mono_set ((hessian_continuous function hfunction).continuousOn.integrableOn_compact hsecond)
    (Eventually.of_forall fun point => hessianSquare_nonnegative function point)
    (Eventually.of_forall fun _ hpoint => hsubset hpoint)

theorem gradient_energy_from_cutoff
    (function cutoff : SpatialPoint → ℝ)
    (hfunction : ContDiff ℝ (⊤ : ℕ∞) function)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hcompact : HasCompactSupport cutoff)
    (center : SpatialPoint) (middle outer : ℝ)
    (hsupport : tsupport cutoff ⊆ closedBall center outer)
    (hone : ∀ point ∈ closedBall center middle, cutoff point = 1)
    (hcutoffBound : ∀ point, |cutoff point| ≤ 1)
    (derivativeBound amplitude : ℝ) (hderivativeBound : 0 ≤ derivativeBound)
    (hamplitude : 0 ≤ amplitude)
    (hfirst : ∀ point row, |partialD row cutoff point| ≤ derivativeBound)
    (hvalue : ∀ point ∈ closedBall center outer, |function point| ≤ amplitude) :
    (∫ point in closedBall center middle, ‖gradient function point‖ ^ 2) ≤
      12 * amplitude ^ 2 * derivativeBound ^ 2 * volume.real (closedBall center outer) +
        6 * amplitude * Real.sqrt (volume.real (closedBall center outer) *
          (∫ point in closedBall center outer, hessianSquare function point)) := by
  let volumeOuter := volume.real (closedBall center outer)
  let energyOuter := ∫ point in closedBall center outer, hessianSquare function point
  have henergyOuter : 0 ≤ energyOuter :=
    integral_nonneg fun point => hessianSquare_nonnegative function point
  have hcutoffFourth : (∫ point, cutoff point ^ 4) ≤ volumeOuter := by
    have h := total_square_integral_le_volume (fun point => cutoff point ^ 2)
      (hcutoff.continuous.pow 2) (closedBall center outer) (isCompact_closedBall _ _)
      (fun point hpoint => hsupport (subset_tsupport cutoff (by
        intro hzero
        exact hpoint (by change cutoff point ^ 2=0; rw [hzero, zero_pow two_ne_zero])))) 1 (by norm_num)
      (fun point => by
        rw [abs_pow]
        simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0≤(1:ℝ))).mpr (hcutoffBound point))
    simpa only [volumeOuter, one_pow, one_mul, ← pow_mul] using h
  have hpartialBound (index : SpatialIndex) :
      (∫ point in closedBall center middle, (partialD index function point) ^ 2) ≤
        4 * amplitude ^ 2 * derivativeBound ^ 2 * volumeOuter +
          2 * amplitude * Real.sqrt (volumeOuter * energyOuter) := by
    have hderivativeEnergy : (∫ point, (partialD index cutoff point) ^ 2) ≤
        derivativeBound ^ 2 * volumeOuter :=
      total_square_integral_le_volume (partialD index cutoff)
        (contDiff_partialD hcutoff index).continuous (closedBall center outer)
        (isCompact_closedBall _ _) (fun point hpoint =>
          hsupport (tsupport_partialD_subset index cutoff (subset_tsupport _ hpoint)))
        derivativeBound hderivativeBound (fun point => hfirst point index)
    have hsecondEnergy : (∫ point in tsupport cutoff,
        (partialD index (partialD index function) point) ^ 2) ≤ energyOuter := by
      have hcontinuous := (contDiff_partialD (contDiff_partialD hfunction index) index).continuous
      calc
        _ ≤ ∫ point in tsupport cutoff, hessianSquare function point :=
          setIntegral_mono_on ((hcontinuous.pow 2).continuousOn.integrableOn_compact hcompact)
            ((hessian_continuous function hfunction).continuousOn.integrableOn_compact hcompact)
            (isClosed_tsupport _).measurableSet
            (fun point _ => (partial_sq_le_gradient_sq (partialD index function) index point).trans
              (partial_gradient_sq_le_hessianSquare function index point))
        _ ≤ _ := hessian_integral_mono function hfunction (isCompact_closedBall _ _) hsupport
    have h := CutoffGradientInterpolation.partial_energy_le_on_one_region function cutoff
      hfunction hcutoff hcompact (closedBall center middle) isClosed_closedBall.measurableSet
      hone index amplitude energyOuter hamplitude (fun point hpoint => hvalue point (hsupport hpoint))
      hsecondEnergy
    have hsqrt := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right hcutoffFourth henergyOuter)
    exact h.trans (by
      have hfirstTerm := mul_le_mul_of_nonneg_left hderivativeEnergy
        (show 0 ≤ 4 * amplitude ^ 2 by positivity)
      have hsecondTerm := mul_le_mul_of_nonneg_left hsqrt
        (show 0 ≤ 2 * amplitude by positivity)
      nlinarith only [hfirstTerm, hsecondTerm])
  rw [show (fun point => ‖gradient function point‖ ^ 2) =
    fun point => ∑ index : SpatialIndex, (partialD index function point) ^ 2 by
      funext point; exact gradient_norm_sq_eq_sum function point]
  simp only [Fin.sum_univ_three]
  have hi (i : SpatialIndex) : IntegrableOn (fun y => partialD i function y ^ 2) (closedBall center middle) :=
    ((contDiff_partialD hfunction i).continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h01 : IntegrableOn (fun y => partialD 0 function y ^ 2 + partialD 1 function y ^ 2) (closedBall center middle) := (hi 0).add (hi 1)
  rw [integral_add h01 (hi 2),integral_add (hi 0) (hi 1)]
  rw [←Fin.sum_univ_three (f := fun i : SpatialIndex => ∫ y in closedBall center middle, partialD i function y ^ 2)]

  calc
    _ ≤ ∑ _index : SpatialIndex,
        (4 * amplitude ^ 2 * derivativeBound ^ 2 * volumeOuter +
          2 * amplitude * Real.sqrt (volumeOuter * energyOuter)) :=
      Finset.sum_le_sum fun index _ => hpartialBound index
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem exists_bounded_cordes_energy_step
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ constant > (0 : ℝ), ∀ (coefficient : TensorField)
      (function source : SpatialPoint → ℝ) (center : SpatialPoint)
      (inner outer ambient amplitude sourceBound : ℝ),
      0 ≤ inner → inner < outer → outer ≤ ambient → 0 ≤ amplitude → 0 ≤ sourceBound →
      ContDiff ℝ (⊤ : ℕ∞) function →
      (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
      ContinuousOn source (closedBall center ambient) →
      (∀ point ∈ closedBall center ambient, |function point| ≤ amplitude) →
      (∀ point ∈ closedBall center ambient, |source point| ≤ sourceBound) →
      (∀ point ∈ closedBall center ambient,
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
      (∀ point ∈ closedBall center ambient, ∀ row column, |coefficient point row column| ≤ matrixBound) →
      (∀ point ∈ closedBall center ambient, principalValue coefficient function point = source point) →
      (∫ point in closedBall center inner, hessianSquare function point) ≤
        (1 / 32 : ℝ) * (∫ point in closedBall center outer, hessianSquare function point) +
          constant * volume.real (closedBall center ambient) *
            (sourceBound ^ 2 + amplitude ^ 2 / (outer - inner) ^ 4) := by
  obtain ⟨cutoffConstant, hcutoffConstant, hcutoffs⟩ := exists_concentric_second_order_cutoff
  let gap := (1 - defect) ^ 2
  let firstWeight := 5184 * matrixBound ^ 2 * cutoffConstant ^ 2
  let secondWeight := 5184 * matrixBound ^ 2 * cutoffConstant ^ 2
  let crossWeight := 6 * firstWeight / gap
  let valueWeight := (48 * firstWeight * cutoffConstant ^ 2 + secondWeight) / gap +
    8 * crossWeight ^ 2
  let constant := 4 / gap + valueWeight + 1
  have hgapRoot : 0 < 1 - defect := sub_pos.mpr hdefectSmall
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hcutoffNonnegative : 0 ≤ cutoffConstant := le_trans (by norm_num) hcutoffConstant
  have hfirstWeight : 0 ≤ firstWeight := by dsimp only [firstWeight]; positivity
  have hsecondWeight : 0 ≤ secondWeight := by dsimp only [secondWeight]; positivity
  have hcrossWeight : 0 ≤ crossWeight := by dsimp only [crossWeight]; positivity
  have hvalueWeight : 0 ≤ valueWeight := by dsimp only [valueWeight]; positivity
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro coefficient function source center inner outer ambient amplitude sourceBound hinner hradii
    hambient hamplitude hsourceBound hfunction hcoefficient hsource hvalue hsourceEstimate hclose hentries hequation
  let middle := (inner + outer) / 2
  let distance := outer - inner
  let volumeAmbient := volume.real (closedBall center ambient)
  let energyOuter := ∫ point in closedBall center outer, hessianSquare function point
  have hdistance : 0 < distance := sub_pos.mpr hradii
  have hfirstRadius : inner < middle := by dsimp only [middle]; linarith
  have hsecondRadius : middle < outer := by dsimp only [middle]; linarith
  have hmiddleNonnegative : 0 ≤ middle := hinner.trans hfirstRadius.le
  have hfirstGap : middle - inner = distance / 2 := by dsimp only [middle, distance]; ring
  have hsecondGap : outer - middle = distance / 2 := by dsimp only [middle, distance]; ring
  have hmiddleAmbient : closedBall center middle ⊆ closedBall center ambient :=
    closedBall_subset_closedBall (hsecondRadius.le.trans hambient)
  have houterAmbient : closedBall center outer ⊆ closedBall center ambient :=
    closedBall_subset_closedBall hambient
  have henergyOuter : 0 ≤ energyOuter := integral_nonneg fun point => hessianSquare_nonnegative function point
  obtain ⟨first, hfirst, hfirstCompact, hfirstSupport, hfirstOne, hfirstValue, hfirstPartial, hfirstSecond⟩ :=
    hcutoffs center hinner hfirstRadius
  obtain ⟨second, hsecond, hsecondCompact, hsecondSupport, hsecondOne, hsecondValue, hsecondPartial, hsecondSecond⟩ :=
    hcutoffs center hmiddleNonnegative hsecondRadius
  have hfirstDerivative (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row first point| ≤ 2 * cutoffConstant / distance := by
    exact (hfirstPartial point row).trans_eq (by rw [hfirstGap]; ring)
  have hfirstHessian (point : SpatialPoint) (row column : SpatialIndex) :
      |partialD row (partialD column first) point| ≤ 4 * cutoffConstant / distance ^ 2 := by
    exact (hfirstSecond point row column).trans_eq (by rw [hfirstGap]; ring)
  have hsecondDerivative (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row second point| ≤ 2 * cutoffConstant / distance := by
    exact (hsecondPartial point row).trans_eq (by rw [hsecondGap]; ring)
  have hgradient := gradient_energy_from_cutoff function second hfunction hsecond hsecondCompact
    center middle outer hsecondSupport (fun point hpoint => (hsecondOne point hpoint).self_of_nhds)
    hsecondValue (2 * cutoffConstant / distance) amplitude (by positivity) hamplitude
    hsecondDerivative (fun point hpoint => hvalue point (houterAmbient hpoint))
  have hvolumeOuter : volume.real (closedBall center outer) ≤ volumeAmbient :=
    measureReal_mono houterAmbient measure_closedBall_lt_top.ne
  have hgradientAmbient : (∫ point in closedBall center middle, ‖gradient function point‖ ^ 2) ≤
      48 * cutoffConstant ^ 2 * amplitude ^ 2 * volumeAmbient / distance ^ 2 +
        6 * amplitude * Real.sqrt (volumeAmbient * energyOuter) := by
    have hfirstTerm := mul_le_mul_of_nonneg_left hvolumeOuter
      (show 0 ≤ 12 * amplitude ^ 2 * (2 * cutoffConstant / distance) ^ 2 by positivity)
    have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvolumeOuter henergyOuter)
    have hsecondTerm := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 6 * amplitude by positivity)
    have hbounded := hgradient.trans (add_le_add hfirstTerm hsecondTerm)
    convert hbounded using 1
    field_simp [hdistance.ne']
    ring
  have hinnerSupport : closedBall center inner ⊆ tsupport first := by
    intro point hpoint
    apply subset_tsupport first
    change first point ≠ 0
    rw [(hfirstOne point hpoint).self_of_nhds]
    exact one_ne_zero
  have hlocal := local_affine_residual_hessian_energy coefficient first function source 0 0
    hfirst hfirstCompact (fun _ _ => hfunction.contDiffAt) hcoefficient
    (hsource.mono (hfirstSupport.trans hmiddleAmbient))
    (closedBall center inner) isClosed_closedBall.measurableSet hinnerSupport hfirstOne
    matrixBound 1 (2 * cutoffConstant / distance) (4 * cutoffConstant / distance ^ 2)
    hmatrix (by norm_num) (by positivity) (by positivity) defect hdefect hdefectSmall
    (fun point hpoint => hclose point (hmiddleAmbient (hfirstSupport hpoint)))
    (fun point hpoint => hentries point (hmiddleAmbient (hfirstSupport hpoint)))
    hfirstValue hfirstDerivative hfirstHessian
    (fun point hpoint => hequation point (hmiddleAmbient (hfirstSupport hpoint)))
  simp only [zero_apply, zero_add, sub_zero, one_pow, mul_one] at hlocal
  have hsourceIntegral : (∫ point in tsupport first, source point ^ 2) ≤ sourceBound ^ 2 * volumeAmbient := by
    have hmono := setIntegral_mono_set (μ:=volume) ((hsource.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun point => sq_nonneg (source point))
      (Eventually.of_forall fun _ hpoint => hmiddleAmbient (hfirstSupport hpoint))
    exact hmono.trans (square_integral_le_volume source (closedBall center ambient)
      (isCompact_closedBall _ _) hsource sourceBound hsourceBound hsourceEstimate)
  have hvalueIntegral : (∫ point in tsupport first, function point ^ 2) ≤ amplitude ^ 2 * volumeAmbient := by
    have hmono := setIntegral_mono_set (μ:=volume)
      ((hfunction.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall center ambient))
      (Eventually.of_forall fun point => sq_nonneg (function point))
      (Eventually.of_forall fun _ hpoint => hmiddleAmbient (hfirstSupport hpoint))
    exact hmono.trans (square_integral_le_volume function (closedBall center ambient)
      (isCompact_closedBall _ _) hfunction.continuous.continuousOn amplitude hamplitude hvalue)
  have hgradientIntegral : (∫ point in tsupport first, ‖gradient function point‖ ^ 2) ≤
      48 * cutoffConstant ^ 2 * amplitude ^ 2 * volumeAmbient / distance ^ 2 +
        6 * amplitude * Real.sqrt (volumeAmbient * energyOuter) := by
    have hgradientContinuous : Continuous (gradient function) :=
      (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
        (hfunction.continuous_fderiv (by simp))
    exact (setIntegral_mono_set ((hgradientContinuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall center middle))
      (Eventually.of_forall fun point => sq_nonneg ‖gradient function point‖)
      (Eventually.of_forall fun _ hpoint => hfirstSupport hpoint)).trans hgradientAmbient
  have hraw := hlocal.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hsourceIntegral (by norm_num))
      (mul_le_mul_of_nonneg_left hgradientIntegral (by positivity)))
    (mul_le_mul_of_nonneg_left hvalueIntegral (by positivity)))
  have hdivided : (∫ point in closedBall center inner, hessianSquare function point) ≤
      4 / gap * sourceBound ^ 2 * volumeAmbient +
        ((48 * firstWeight * cutoffConstant ^ 2 + secondWeight) / gap) *
          amplitude ^ 2 * volumeAmbient / distance ^ 4 +
        crossWeight * amplitude / distance ^ 2 * Real.sqrt (volumeAmbient * energyOuter) := by
    have h := (le_div_iff₀ hgap).mpr (show (∫ point in closedBall center inner,
      hessianSquare function point) * gap ≤ _ from by simpa only [gap, mul_comm] using hraw)
    exact h.trans_eq (by
      dsimp only [firstWeight, secondWeight, crossWeight]
      field_simp [hdistance.ne', hgap.ne']
      ring)
  have hsqrtProduct : Real.sqrt (volumeAmbient * energyOuter) =
      Real.sqrt volumeAmbient * Real.sqrt energyOuter := Real.sqrt_mul measureReal_nonneg _
  let cross := crossWeight * amplitude / distance ^ 2 * Real.sqrt volumeAmbient
  have hyoung : cross * Real.sqrt energyOuter ≤ (1 / 32 : ℝ) * energyOuter + 8 * cross ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt energyOuter - 16 * cross), Real.sq_sqrt henergyOuter]
  have hcrossSquare : cross ^ 2 = crossWeight ^ 2 * amplitude ^ 2 * volumeAmbient / distance ^ 4 := by
    dsimp only [cross]
    have hvol : 0 ≤ volumeAmbient := measureReal_nonneg
    simp only [mul_pow, div_pow, Real.sq_sqrt hvol]
    ring
  have hstep : (∫ point in closedBall center inner, hessianSquare function point) ≤
      (1 / 32 : ℝ) * energyOuter + 4 / gap * sourceBound ^ 2 * volumeAmbient +
        valueWeight * amplitude ^ 2 * volumeAmbient / distance ^ 4 := by
    rw [hsqrtProduct] at hdivided
    have hcrossTerm : crossWeight * amplitude / distance ^ 2 *
        (Real.sqrt volumeAmbient * Real.sqrt energyOuter) = cross * Real.sqrt energyOuter := by
      dsimp only [cross]; ring
    rw [hcrossTerm] at hdivided
    rw [hcrossSquare] at hyoung
    dsimp only [valueWeight]
    linear_combination (norm := ring_nf) hdivided + hyoung
    exact le_rfl
  have hsourceCoefficient : 4 / gap ≤ constant := by dsimp only [constant]; linarith
  have hvalueCoefficient : valueWeight ≤ constant := by
    dsimp only [constant]
    have : 0 ≤ 4 / gap := by positivity
    linarith
  exact hstep.trans (by
    have hsourceTerm := mul_le_mul_of_nonneg_right hsourceCoefficient
      (show 0 ≤ sourceBound ^ 2 * volumeAmbient by positivity)
    have hvalueTerm := mul_le_mul_of_nonneg_right hvalueCoefficient
      (show 0 ≤ amplitude ^ 2 * volumeAmbient / distance ^ 4 by positivity)
    dsimp only [distance, energyOuter, volumeAmbient] at *
    linear_combination (norm := ring_nf) hsourceTerm + hvalueTerm
    exact le_rfl)

end JSPPenrose.CompactFlatHessian
