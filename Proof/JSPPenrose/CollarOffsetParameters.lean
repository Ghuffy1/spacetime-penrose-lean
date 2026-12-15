import JSPPenrose.CollarOffsetSmall
import JSPPenrose.CollarOffsetEarly

/-! One set of scale, height and terminal parameters for every sufficiently small translation of the seam coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open EmbeddedSurface
open scoped Interval
variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
set_option maxHeartbeats 600000
theorem offset_parameters [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (scaleBound : ℝ) (hscaleBound : 0 < scaleBound)
    (gap tolerance : ℝ) (hgap : 0 < gap) (htolerance : 0 < tolerance)
    (hoperator : ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point,
      gap * logLapseInterpolation first second parameter point ≤
        surface.surfaceDriftOperator data (surface.gaussCurvature data) (parameter • field)
          (logLapseInterpolation first second parameter) point) :
    ∃ terminal scale height length regularizer : ℝ,
      0 < terminal ∧ 0 < scale ∧ scale < scaleBound ∧ 0 < height ∧ 0 < length ∧ length < 1 / 8 ∧
      0 < regularizer ∧ height * length ≤ 1 ∧
      ∀ u ∈ Icc (0:ℝ) 1,
      (∀ point : S, 1 ≤ terminal - offset initial u point ∧
        1 ≤ (terminal + offset initial u point) / 2) ∧
      ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        (1 + tolerance)⁻¹ ^ 2 ≤
          Real.exp (2 * collarFactor first second (offset initial u) terminal length scale (point, time)) ∧
        gap / 2 ≤ collarNullEnergy surface data field first second (offset initial u) terminal length scale time point ∧
        gap / 4 ≤ collarNullEnergy surface data field first second (offset initial u) terminal length scale time point -
          collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point -
          Real.sqrt ((collarNormalMomentum surface data field first second (offset initial u)
              terminal height length regularizer scale time point) ^ 2 +
            (collarTangentialMomentumSize surface data field first second (offset initial u)
              terminal length scale time point) ^ 2) := by
  obtain ⟨t,ht,h₀⟩ := exists_positive_terminal_coefficient initial hinitial.continuous
  let terminal := t+1
  have hterminal := add_pos ht zero_lt_one
  have hterminalBound (z : S) :
      2 ≤ terminal - initial z ∧ 1 ≤ (terminal + initial z)/2 := by
    unfold terminal
    constructor <;> linarith only [(h₀ z).1,(h₀ z).2]
  obtain ⟨smallScale, hsmallScale, hnull⟩ := offset_small_bounds
    surface data field first second initial terminal hfirst hsecond hinitial hfirstPositive hsecondPositive
      gap tolerance hgap htolerance hoperator
  obtain ⟨constant, coefficient, earlyScale, hconstant, hcoefficient, hearlyScale, hearly⟩ :=
    offset_early_bounds surface data field first second initial terminal
      hfield hfirst hsecond hinitial hfirstPositive hsecondPositive
      (fun point => (hterminalBound point).1) (fun point => (hterminalBound point).2)
  let scale := min (min smallScale earlyScale) scaleBound / 2
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have hminimum : 0 < min (min smallScale earlyScale) scaleBound :=
    lt_min (lt_min hsmallScale hearlyScale) hscaleBound
  have hscaleMinimum : scale < min (min smallScale earlyScale) scaleBound := by
    dsimp only [scale]
    linarith only [hminimum]
  have hscaleSmall : scale < smallScale :=
    hscaleMinimum.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hscaleEarly : scale < earlyScale :=
    hscaleMinimum.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hscaleBounded : scale < scaleBound := hscaleMinimum.trans_le (min_le_right _ _)
  obtain ⟨height, hheight, hheightBound⟩ :=
    CollarConstraint.exists_large_parameter_controlling_momentum constant coefficient scale gap
      hconstant.le hcoefficient hscale hgap
  let length := min (1 / 16 : ℝ) (1 / (2 * (height + 1)))
  have hlength : 0 < length := by dsimp only [length]; positivity
  have hlengthSmall : length < 1 / 8 := by
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hheightLength : height * length ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (height + 1))).mp
      (min_le_right (1 / 16 : ℝ) (1 / (2 * (height + 1))))
    change length * (2 * (height + 1)) ≤ 1 at h
    nlinarith only [h, hlength, hheight, mul_nonneg hheight.le hlength.le]
  obtain ⟨smallRegularizer, hsmallRegularizer, hlate⟩ :=
    offset_late_bounds surface data field first second initial
      terminal scale gap hterminal.le hscale hgap hfirst hsecond hinitial hfirstPositive hsecondPositive
  let regularizer := smallRegularizer / 2
  have hregularizer : 0 < regularizer := by dsimp only [regularizer]; positivity
  have hregularizerSmall : regularizer < smallRegularizer := by
    dsimp only [regularizer]
    linarith only [hsmallRegularizer]
  refine ⟨terminal, scale, height, length, regularizer, hterminal, hscale, hscaleBounded, hheight, hlength,
    hlengthSmall, hregularizer, hheightLength, ?_⟩
  intro u hu
  refine ⟨fun z => ?_,?_⟩
  · unfold offset
    constructor <;> linarith only [(hterminalBound z).1,(hterminalBound z).2,hu.1,hu.2]
  intro time htime point
  have hlengthHalf : length < 1 / 2 := by linarith only [hlengthSmall]
  have hpointNull := hnull u hu length hlength hlengthHalf scale hscale hscaleSmall time htime point
  have hnullBound : gap / 2 ≤ collarNullEnergy surface data field first second (offset initial u)
      terminal length scale time point := hpointNull.2
  refine ⟨hpointNull.1, hnullBound, ?_⟩
  by_cases hearlyTime : time ≤ 1 / 2
  · have hmomentum := hearly u hu scale hscale hscaleEarly length hlength hlengthHalf height hheight.le
      hheightLength regularizer time ⟨htime.1, hearlyTime⟩ point
    have hcontrol := hheightBound height le_rfl
      (collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point)
      (collarTangentialMomentumSize surface data field first second (offset initial u) terminal length scale time point)
      hmomentum.1 hmomentum.2
    have hmargin := CollarConstraint.first_interval_energy_margin
      (collarNullEnergy surface data field first second (offset initial u) terminal length scale time point -
        collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point)
      (collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point)
      ((collarTangentialMomentumSize surface data field first second (offset initial u) terminal length scale time point) ^ 2)
      gap (sq_nonneg _) (by simpa only [sub_add_cancel] using hnullBound) hcontrol.2.1 hcontrol.2.2
    exact hmargin.le
  · have hlateTime : time ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge hearlyTime, htime.2⟩
    have hmomentum := hlate u regularizer hregularizer hregularizerSmall length hlength hlengthHalf
      height hheight.le time hlateTime point
    have hmargin := CollarConstraint.second_interval_energy_margin
      (collarNullEnergy surface data field first second (offset initial u) terminal length scale time point -
        collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point)
      (collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point)
      gap hgap.le (by simpa only [sub_add_cancel] using hnullBound) hmomentum.1
    simpa only [hmomentum.2, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using hmargin

end JSPPenrose.FixedProfileJet.ExhaustionData
