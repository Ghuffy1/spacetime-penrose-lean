module

public import PoissonPorts.NormalizedPoissonExcess
public import PoissonPorts.WeakHessianPoissonSource
public import PoissonPorts.CampanatoGradientHolder
public import JSPPenrose.CampanatoRMS
public import JSPPenrose.CampanatoRatioChoice
public import JSPPenrose.OscillationIteration
public import JSPPenrose.LocalW12Restriction
public import JSPPenrose.WeakHopfC1

/-! Scalar-source Morrey control produces a common Holder modulus for the actual weak gradient. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace ContDiff
open EllipticPdes.Sobolev EllipticPdes.Regularity
open Campanato NonlinearEvans

private theorem poisson_volume (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) :
    volume.real (ball center radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

private theorem poisson_rms_congr {measure : Measure SpatialPoint}
    {first second : SpatialPoint → SpatialPoint} (hequal : first =ᵐ[measure] second) :
    rmsDeviation measure first = rmsDeviation measure second := by
  have henergy : deviationEnergy measure first (average measure second) =
      deviationEnergy measure second (average measure second) :=
    integral_congr_ae (hequal.mono fun point hpoint => by dsimp only; rw [hpoint])
  unfold rmsDeviation
  rw [average_congr hequal, henergy]

/-- The common constants precede the solution, datum, and its actual continuous representative. -/
theorem exists_uniform_poisson_gradient_holder
    (center : SpatialPoint) (radius exponent morreyBound gradientBound : ℝ)
    (hradius : 0 < radius) (hexponent : 0 < exponent)
    (hmorreyBound : 0 ≤ morreyBound) (hgradientBound : 0 ≤ gradientBound) :
    ∃ innerRadius > (0 : ℝ), innerRadius < radius ∧
      ∃ holderExponent > (0 : ℝ), ∃ holderBound ≥ (0 : ℝ),
      ∀ (graph : H1amb (ball center (2 * radius))) (source : L2D (ball center (2 * radius))),
      IsLocalWeakSolution FixedAxis.laplaceOperator (ball center (2 * radius)) graph source →
      ‖vectorOfClasses (fun index => graph index.succ)‖ ≤ gradientBound →
      (∀ point ∈ ball center radius, ∀ scale : ℝ, 0 < scale → scale ≤ radius →
        (∫ other in ball point scale, source other ^ 2) ≤
          morreyBound * scale ^ (1 + 2 * exponent)) →
      ∀ function : SpatialPoint → ℝ,
      ContinuousOn function (ball center (2 * radius)) →
      ((graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center (2 * radius))] function) →
      ContDiffOn ℝ 1 function (ball center innerRadius) ∧
        HolderOnWith (Real.toNNReal holderBound) (Real.toNNReal holderExponent)
          (gradient function) (ball center innerRadius) := by
  obtain ⟨constant, hconstant, hstep⟩ :=
    exists_normalized_scalar_poisson_excess_step 1 1 (by norm_num) (by norm_num)
  let ratio := campanatoRatio constant
  let scale := ratio / 2048
  let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  let volumeConstant := Real.pi * 4 / 3
  let errorConstant := (4 * factor + 2) * (2 / 3) * morreyBound / (scale ^ 3 * volumeConstant)
  let perturbation := Real.sqrt errorConstant
  let initialBound := gradientBound / Real.sqrt (volume.real (ball center radius))
  have hratio : 0 < ratio := campanatoRatio_positive constant hconstant
  have hratioSmall : ratio < 1 / 2 := campanatoRatio_lt_half constant hconstant
  have hscale : 0 < scale := div_pos hratio (by norm_num)
  have hscaleSmall : scale < 1 := by dsimp only [scale]; linarith
  have hvolumeConstant : 0 < volumeConstant := by dsimp only [volumeConstant]; positivity
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have herrorConstant : 0 ≤ errorConstant := by dsimp only [errorConstant]; positivity
  have hperturbation : 0 ≤ perturbation := Real.sqrt_nonneg _
  have hperturbationSq : perturbation ^ 2 = errorConstant := Real.sq_sqrt herrorConstant
  have hinitialBound : 0 ≤ initialBound := div_nonneg hgradientBound (Real.sqrt_nonneg _)
  have hvolume : 0 < volume.real (ball center radius) := by
    rw [poisson_volume center hradius]
    positivity
  have habsorption : 4 * factor / scale ^ 3 ≤ (1 / 4 : ℝ) := by
    have hold : (4 * factor) * (((ratio / 8192) ^ 3)⁻¹) ≤ (1 / 4 : ℝ) := by
      simpa only [factor, ratio, mul_assoc] using campanatoRatio_absorption constant hconstant
    have hid : 4 * factor / scale ^ 3 =
        ((4 * factor) * (((ratio / 8192) ^ 3)⁻¹)) / 64 := by
      dsimp only [scale]
      field_simp [hratio.ne'] <;> ring
    rw [hid]
    linarith
  let spatialRate := scale ^ exponent
  have hspatialRate : 0 ≤ spatialRate := Real.rpow_nonneg hscale.le exponent
  have hspatialRateSmall : spatialRate < 1 := Real.rpow_lt_one hscale.le hscaleSmall hexponent
  let forcingBound := perturbation * radius ^ exponent
  have hforcingBound : 0 ≤ forcingBound := mul_nonneg hperturbation (Real.rpow_nonneg hradius.le _)
  let majorant : ℕ → ℝ := Nat.rec initialBound
    (fun index previous => (1 / 2 : ℝ) * previous + forcingBound * spatialRate ^ index)
  have hmajorantZero : majorant 0 = initialBound := rfl
  have hmajorantStep (index : ℕ) : majorant (index + 1) =
      (1 / 2 : ℝ) * majorant index + forcingBound * spatialRate ^ index := rfl
  obtain ⟨rate, hrate, hrateSmall, bound, hbound, hmajorant⟩ :=
    DeGiorgi.inhomogeneous_oscillation_iteration (oscillation := majorant)
      (by norm_num) (by norm_num) hspatialRate hspatialRateSmall hforcingBound
      (fun index => (hmajorantStep index).le)
  obtain ⟨holderExponent, hholderExponent, hscaleExponent⟩ :=
    DeGiorgi.exists_geometric_holder_exponent hscale hscaleSmall hrate hrateSmall
  let innerRadius := (1 - scale) * radius / 2
  let holderBound := 2 * (Real.sqrt ((scale ^ 3)⁻¹) * bound / (1 - rate)) /
    (scale * (1 - scale) * radius) ^ holderExponent
  have hinnerRadius : 0 < innerRadius := by dsimp only [innerRadius]; positivity
  have hinnerSmall : innerRadius < radius := by dsimp only [innerRadius]; nlinarith
  have hholderBound : 0 ≤ holderBound := by dsimp only [holderBound]; positivity
  refine ⟨innerRadius, hinnerRadius, hinnerSmall, holderExponent, hholderExponent,
    holderBound, hholderBound, ?_⟩
  intro graph source hsolution hgradientBoundActual hsourceMorrey function hfunction hvalue
  let domain := ball center (2 * radius)
  let field := vectorOfClasses (fun index => graph index.succ)
  let radii := fun index : ℕ => radius * scale ^ index
  have hradii (index : ℕ) : 0 < radii index := mul_pos hradius (pow_pos hscale index)
  have hradiiLe (index : ℕ) : radii index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := index) hscale.le hscaleSmall.le) hradius.le).trans_eq
      (mul_one radius)
  have hradiiSucc (index : ℕ) : radii (index + 1) = radii index * scale := by
    dsimp only [radii]
    rw [pow_succ]
    ring
  have hsubset (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      ball point (radii index) ⊆ domain := by
    apply ball_subset_ball'
    have hdistance : dist point center < radius := hpoint
    change radii index + dist point center ≤ 2 * radius
    linarith [hradiiLe index]
  have hmem (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      MemLp field 2 (volume.restrict (ball point (radii index))) :=
    (Lp.memLp field).mono_measure (Measure.restrict_mono (hsubset point hpoint index) le_rfl)
  let error := fun (point : SpatialPoint) (index : ℕ) =>
    rmsDeviation (volume.restrict (ball point (radii index))) field
  have hinitial (point : SpatialPoint) (hpoint : point ∈ ball center radius) :
      error point 0 ≤ initialBound := by
    let measure := volume.restrict (ball point radius)
    letI : IsFiniteMeasure measure := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hmeasure : measure.real univ = volume.real (ball center radius) := by
      simp only [measure, measureReal_restrict_apply_univ]
      rw [poisson_volume point hradius, poisson_volume center hradius]
    have henergy : (∫ other, ‖field other‖ ^ 2 ∂measure) ≤ gradientBound ^ 2 := by
      calc
        _ ≤ ∫ other in domain, ‖field other‖ ^ 2 :=
          setIntegral_mono_set
            ((memLp_two_iff_integrable_sq_norm (Lp.memLp field).aestronglyMeasurable).mp (Lp.memLp field))
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall fun other hother => hsubset point hpoint 0
              (by simpa only [radii, pow_zero, mul_one] using hother))
        _ = ‖field‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq field, L2.inner_def]
          exact integral_congr_ae (Eventually.of_forall fun _ => (real_inner_self_eq_norm_sq _).symm)
        _ ≤ gradientBound ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hgradientBound).mpr hgradientBoundActual
    have hdecomposition := normalized_energy_decomposition measure field
      (by simpa only [radii, pow_zero, mul_one, measure] using hmem point hpoint 0)
      (by rw [hmeasure]; exact hvolume)
    have hsquare : error point 0 ^ 2 ≤ gradientBound ^ 2 / volume.real (ball center radius) := by
      have hnormalized : rmsDeviation measure field ^ 2 + ‖average measure field‖ ^ 2 ≤
          gradientBound ^ 2 / volume.real (ball center radius) := by
        rw [← hdecomposition, hmeasure]
        exact div_le_div_of_nonneg_right henergy hvolume.le
      simpa only [error, radii, pow_zero, mul_one, measure] using
        (le_add_of_nonneg_right (sq_nonneg ‖average measure field‖)).trans hnormalized
    have hinitialSquare : initialBound ^ 2 = gradientBound ^ 2 / volume.real (ball center radius) := by
      dsimp only [initialBound]
      rw [div_pow, Real.sq_sqrt hvolume.le]
    exact (sq_le_sq₀ (rmsDeviation_nonnegative _ _) hinitialBound).mp (hsquare.trans_eq hinitialSquare.symm)
  have herrorStep (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      error point (index + 1) ≤ (1 / 2 : ℝ) * error point index +
        perturbation * (radii index) ^ exponent := by
    let r := radii index
    let smaller := ball point r
    have hinside := hsubset point hpoint index
    let restricted := localGraphRestriction isOpen_ball.measurableSet smaller graph
    have hrestricted : restricted ∈ W12 smaller :=
      localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
        hinside graph hsolution.1
    have hcomponents (component : Fin 4) : (restricted component : SpatialPoint → ℝ)
        =ᵐ[volume.restrict smaller] (graph component : SpatialPoint → ℝ) :=
      localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hinside graph component
    let localSource := restrictL2 (Ω := smaller) (extendL2 isOpen_ball.measurableSet source)
    have hsourceAE : (localSource : SpatialPoint → ℝ) =ᵐ[volume.restrict smaller] source :=
      coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hinside source
    have hplain := (isLocalWeakSolution_iff_localWeakSol FixedAxis.laplaceOperator hsolution.1
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
    have hlocal : IsLocalWeakSolution FixedAxis.laplaceOperator smaller restricted localSource :=
      (isLocalWeakSolution_iff_localWeakSol FixedAxis.laplaceOperator hrestricted
        (hcomponents 0) (fun component => hcomponents component.succ) hsourceAE).mpr
        (WeakComparison.localWeakSol_restrict hinside hplain)
    have hsourceNorm : ‖localSource‖ ^ 2 ≤ morreyBound * r ^ (1 + 2 * exponent) := by
      rw [L2.norm_sq_eq_integral_sq]
      calc
        _ = ∫ other in smaller, source other ^ 2 := integral_congr_ae
          (hsourceAE.mono fun other hother => congrArg (fun t : ℝ => t ^ 2) hother)
        _ ≤ _ := hsourceMorrey point hpoint r (hradii index) (hradiiLe index)
    have hgrad : vectorOfClasses (fun component => restricted component.succ) =ᵐ[volume.restrict smaller] field := by
      have hcomp : ∀ᵐ x ∂volume.restrict smaller, ∀ i : SpatialIndex, restricted i.succ x = graph i.succ x :=
        ae_all_iff.mpr (fun i : SpatialIndex => hcomponents i.succ)
      have hfirst := vectorOfClasses_ae (region := smaller) (fun i : SpatialIndex => restricted i.succ)
      have hsecond := ae_restrict_of_ae_restrict_of_subset hinside
        (vectorOfClasses_ae (region := ball center (2*radius)) (fun i : SpatialIndex => graph i.succ))
      filter_upwards [hfirst, hsecond, hcomp] with other h₁ h₂ hc
      exact h₁.trans ((congrArg (WithLp.toLp 2) (funext hc)).trans h₂.symm)
    have hgradInner := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (show r * scale ≤ r by nlinarith [hradii index])) hgrad
    have hnormalized := hstep (1 : CovariantTensor)
      (by intro row column; by_cases h : row = column <;> simp [Matrix.one_apply, h])
      (by intro row column; simp)
      (by intro vector; simp [Elliptic.matrixCLM, real_inner_self_eq_norm_sq])
      (by simp [Elliptic.matrixCLM])
      (by intro x y; simp [Elliptic.matrixCLM])
      point (hradii index) restricted localSource hlocal hratio hratioSmall
    change rmsDeviation (volume.restrict (ball point (r * scale)))
        (vectorOfClasses (fun component => restricted component.succ)) ^ 2 ≤
      (4 * factor / scale ^ 3) * rmsDeviation (volume.restrict smaller)
        (vectorOfClasses (fun component => restricted component.succ)) ^ 2 +
      ((4 * factor + 2) * ((2 * r ^ 2 / 3) / (1 : ℝ) ^ 2) * ‖localSource‖ ^ 2) /
        (scale ^ 3 * volume.real smaller) at hnormalized
    rw [poisson_rms_congr hgradInner, poisson_rms_congr hgrad] at hnormalized
    have hsourceError :
        ((4 * factor + 2) * ((2 * r ^ 2 / 3) / (1 : ℝ) ^ 2) * ‖localSource‖ ^ 2) /
          (scale ^ 3 * volume.real smaller) ≤ errorConstant * r ^ (2 * exponent) := by
      have hbound := mul_le_mul_of_nonneg_left hsourceNorm
        (show 0 ≤ (4 * factor + 2) * ((2 * r ^ 2 / 3) / (1 : ℝ) ^ 2) by positivity)
      apply (div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ scale ^ 3 * volume.real smaller)).trans_eq
      have hpower : r ^ 2 * r ^ (1 + 2 * exponent) = r ^ 3 * r ^ (2 * exponent) := by
        calc
          _ = r ^ (2 : ℝ) * r ^ (1 + 2 * exponent) := by rw [Real.rpow_two]
          _ = r ^ ((2 : ℝ) + (1 + 2 * exponent)) := (Real.rpow_add (hradii index) _ _).symm
          _ = r ^ ((3 : ℝ) + 2 * exponent) := by congr 1; ring
          _ = r ^ (3 : ℝ) * r ^ (2 * exponent) := Real.rpow_add (hradii index) _ _
          _ = _ := by norm_num
      change _ = errorConstant * r ^ (2 * exponent)
      dsimp only [smaller]
      rw [poisson_volume point (hradii index)]
      simp only [one_pow, div_one]
      dsimp only [errorConstant, volumeConstant]
      have hrewrite : (4 * factor + 2) * (2 * r ^ 2 / 3) *
          (morreyBound * r ^ (1 + 2 * exponent)) =
          ((4 * factor + 2) * (2 / 3) * morreyBound) *
            (r ^ 2 * r ^ (1 + 2 * exponent)) := by ring
      rw [hrewrite, hpower]
      field_simp [(hradii index).ne', hscale.ne', Real.pi_ne_zero] <;> ring
    have hsquared : error point (index + 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * error point index ^ 2 +
        perturbation ^ 2 * (r ^ exponent) ^ 2 * (1 ^ 2 + 0 ^ 2 * (0 ^ 2 + error point index ^ 2)) := by
      change rmsDeviation (volume.restrict (ball point (radii (index + 1)))) field ^ 2 ≤ _
      rw [hradiiSucc]
      have hpower : r ^ (2 * exponent) = (r ^ exponent) ^ 2 := by
        rw [mul_comm (2 : ℝ) exponent]
        exact Real.rpow_mul_natCast (hradii index).le exponent 2
      have hbound := hnormalized.trans (add_le_add
        (mul_le_mul_of_nonneg_right habsorption (sq_nonneg _)) hsourceError)
      simpa only [hperturbationSq, hpower, one_pow, zero_pow two_ne_zero, zero_mul, add_zero, mul_one,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using hbound
    simpa only [one_mul, mul_one, zero_mul, add_zero] using
      CampanatoIteration.error_le_of_squared_recurrence
        (rmsDeviation_nonnegative _ _) (rmsDeviation_nonnegative _ _) (show 0 ≤ (0 : ℝ) by norm_num)
        (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ (0 : ℝ) by norm_num)
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) hperturbation (Real.rpow_nonneg (hradii index).le _) hsquared
  have hdecay (point : SpatialPoint) (hpoint : point ∈ ball center radius) (index : ℕ) :
      error point index ≤ bound * rate ^ index := by
    have hdominated : ∀ index, error point index ≤ majorant index := by
      intro index
      induction index with
      | zero => exact (hinitial point hpoint).trans_eq hmajorantZero.symm
      | succ index hinduction =>
        have hpower : radii index ^ exponent = radius ^ exponent * spatialRate ^ index := by
          dsimp only [radii, spatialRate]
          rw [Real.mul_rpow hradius.le (pow_nonneg hscale.le index),
            ← Real.rpow_natCast_mul hscale.le index exponent,
            mul_comm (index : ℝ) exponent, Real.rpow_mul_natCast hscale.le exponent index]
        rw [hmajorantStep]
        calc
          _ ≤ (1 / 2 : ℝ) * error point index + perturbation * radii index ^ exponent :=
            herrorStep point hpoint index
          _ ≤ (1 / 2 : ℝ) * majorant index + forcingBound * spatialRate ^ index := by
            rw [hpower]
            exact add_le_add (mul_le_mul_of_nonneg_left hinduction (by norm_num))
              (by dsimp only [forcingBound]; exact le_of_eq (by ring))
    exact (hdominated index).trans (hmajorant index)
  exact gradient_holder_of_graph_geometric_excess center radius scale rate bound holderExponent
    hradius hscale hscaleSmall hrate hrateSmall hbound hholderExponent hscaleExponent
    function hfunction graph hsolution.1 hvalue hdecay

end

end JSPPenrose.CompactFlatHessian
