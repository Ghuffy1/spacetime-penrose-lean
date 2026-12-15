import JSPPenrose.CollarOffsetBounds

/-! Uniform small scale and terminal regularization choices under incoming offsets. -/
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
theorem offset_small_bounds [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (gap tolerance : ℝ) (hgap : 0 < gap) (htolerance : 0 < tolerance)
    (hoperator : ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point,
      gap * logLapseInterpolation first second parameter point ≤
        surface.surfaceDriftOperator data (surface.gaussCurvature data) (parameter • field)
          (logLapseInterpolation first second parameter) point) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ length : ℝ, 0 < length → length < 1 / 2 →
      ∀ scale : ℝ, 0 < scale → scale < threshold → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        let factor := fullHorizontalCollarFactor first second (offset initial u) terminal length scale time
        let lapse := scale • logLapseInterpolation first second (CollarConstraint.driftCutoff time)
        (1 + tolerance)⁻¹ ^ 2 ≤ Real.exp (2 * factor point) ∧
        gap / 2 ≤ Real.exp (-(2 * factor point)) *
          (surface.surfaceDriftOperator data (surface.gaussCurvature data)
              ((CollarConstraint.driftCutoff time) • field) lapse point / lapse point -
            surface.surfaceLaplacian data factor point) := by
  obtain ⟨constant, hconstant, hbounds⟩ := offset_factor_bound
    surface data first second initial terminal hfirst hsecond hinitial hfirstPositive hsecondPositive
  let error := min (1 / 6 : ℝ) (min (gap / 4) (Real.log (1 + tolerance)))
  have hlog : 0 < Real.log (1 + tolerance) := Real.log_pos (by linarith)
  have herror : 0 < error := lt_min (by norm_num) (lt_min (by positivity) hlog)
  refine ⟨error / constant, div_pos herror hconstant, ?_⟩
  intro u hu length hlength hlengthSmall scale hscale hscaleSmall time htime point
  dsimp only
  let factor := fullHorizontalCollarFactor first second (offset initial u) terminal length scale time
  let baseLapse := logLapseInterpolation first second (CollarConstraint.driftCutoff time)
  have hproduct : scale * constant < error := (lt_div_iff₀ hconstant).mp hscaleSmall
  have hbound := hbounds u hu length hlength hlengthSmall scale hscale.le time htime point
  have hfactor : |factor point| ≤ error := hbound.1.trans hproduct.le
  have hlaplacian : |surface.surfaceLaplacian data factor point| ≤ error := hbound.2.trans hproduct.le
  have hfactorSmall : |factor point| ≤ 1 / 6 := hfactor.trans (min_le_left _ _)
  have hfactorMetric : |factor point| ≤ Real.log (1 + tolerance) :=
    hfactor.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlaplacianSmall : |surface.surfaceLaplacian data factor point| ≤ gap / 4 :=
    hlaplacian.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbasePositive : 0 < baseLapse point := logLapseInterpolation_positive first second _ _
  have hbaseSmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ baseLapse :=
    logLapseInterpolation_contMDiff hfirst hsecond hfirstPositive hsecondPositive _
  have hbaseOperator : gap ≤ surface.surfaceDriftOperator data (surface.gaussCurvature data)
      ((CollarConstraint.driftCutoff time) • field) baseLapse point / baseLapse point :=
    (le_div_iff₀ hbasePositive).mpr
      (hoperator (CollarConstraint.driftCutoff time) (CollarConstraint.driftCutoff_range time) point)
  have hratio := surface.surfaceDriftOperator_scaled_ratio data (surface.gaussCurvature data)
    ((CollarConstraint.driftCutoff time) • field) scale baseLapse hscale.ne' hbaseSmooth point hbasePositive
  refine ⟨CollarConstraint.conformal_factor_lower_bound_of_small_factor
    (factor point) tolerance htolerance hfactorMetric, ?_⟩
  change gap / 2 ≤ Real.exp (-(2 * factor point)) *
    (surface.surfaceDriftOperator data (surface.gaussCurvature data)
      ((CollarConstraint.driftCutoff time) • field) (scale • baseLapse) point /
        (scale * baseLapse point) - surface.surfaceLaplacian data factor point)
  rw [hratio]
  exact CollarConstraint.null_energy_lower_bound_of_small_factor (factor point)
    (surface.surfaceLaplacian data factor point)
    (surface.surfaceDriftOperator data (surface.gaussCurvature data)
      ((CollarConstraint.driftCutoff time) • field) baseLapse point / baseLapse point)
    gap hgap hfactorSmall hlaplacianSmall hbaseOperator

theorem offset_late_bounds [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal scale gap : ℝ) (hterminal : 0 ≤ terminal) (hscale : 0 < scale) (hgap : 0 < gap)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ u : ℝ, ∀ regularizer : ℝ, 0 < regularizer → regularizer < threshold →
      ∀ length : ℝ, 0 < length → length < 1 / 2 → ∀ height : ℝ, 0 ≤ height →
      ∀ time ∈ Icc (1 / 2 : ℝ) 1, ∀ point : S,
        collarNormalMomentum surface data field first second (offset initial u) terminal height length regularizer scale time point ≤
          gap / 8 ∧
        collarTangentialMomentumSize surface data field first second (offset initial u) terminal length scale time point = 0 := by
  let region : Set (ℝ × S) := Icc (1 / 2 : ℝ) 1 ×ˢ univ
  have hregion : IsCompact region := isCompact_Icc.prod isCompact_univ
  let denominator : ℝ × S → ℝ := fun pair => CollarConstraint.terminalCoefficient terminal pair.1
  let numerator : ℝ × S → ℝ := fun pair => deriv (CollarConstraint.terminalCoefficient terminal) pair.1
  let lapse : ℝ × S → ℝ := fun pair => collarLapse first second scale (pair.2, pair.1)
  have hdenominator : Continuous denominator :=
    (CollarConstraint.terminalCoefficient_smooth terminal).continuous.comp continuous_fst
  have hnumerator : Continuous numerator :=
    ((CollarConstraint.terminalCoefficient_smooth terminal).continuous_deriv (by simp)).comp continuous_fst
  have hlapse : Continuous lapse :=
    (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive).continuous.comp
      (continuous_snd.prodMk continuous_fst)
  obtain ⟨threshold, hthreshold, hnormal⟩ :=
    CollarConstraint.exists_small_parameter_controlling_normal_momentum_on_compact hregion
      denominator numerator lapse hdenominator hnumerator hlapse
      (fun pair _ => CollarConstraint.terminalCoefficient_nonnegative terminal pair.1 hterminal)
      (fun pair _ => CollarConstraint.terminalCoefficient_zero_derivative terminal pair.1 hterminal)
      (fun pair _ => collarLapse_positive first second scale hscale (pair.2, pair.1)) gap hgap
  refine ⟨threshold, hthreshold, ?_⟩
  intro u regularizer hregularizer hsmall length hlength hlengthSmall height hheight time htime point
  constructor
  · rw [surface.collarNormalMomentum_terminal data field first second (offset initial u) terminal height length
      regularizer scale time point htime.1]
    have hupper := CollarConstraint.fullCoefficient_second_interval_normal_upper_bound
      ((offset initial u) point) terminal height length regularizer time (collarLapse first second scale (point, time))
      hheight hlength hlengthSmall hterminal hregularizer htime.1
      (collarLapse_positive first second scale hscale (point, time))
    have htail := hnormal regularizer hregularizer hsmall (time, point) ⟨htime, mem_univ point⟩
    exact hupper.trans ((le_abs_self _).trans htail.le)
  · unfold collarTangentialMomentumSize
    rw [surface.collarTangentialMomentumVector_terminal data field first second (offset initial u)
      terminal length scale time (offset_smooth hinitial u) hlength hlengthSmall htime.1 point]
    simp only [map_zero, Real.sqrt_zero, mul_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
