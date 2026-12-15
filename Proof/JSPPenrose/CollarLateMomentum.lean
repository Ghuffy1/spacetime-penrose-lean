import JSPPenrose.CollarMomentumProfiles

/-!
One terminal regularizer controls the actual late-interval normal momentum
uniformly over the compact surface. The tangential profile is exactly zero.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_small_regularizer_collar_late_momentum [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal scale gap : ℝ) (hterminal : 0 ≤ terminal) (hscale : 0 < scale) (hgap : 0 < gap)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ regularizer : ℝ, 0 < regularizer → regularizer < threshold →
      ∀ length : ℝ, 0 < length → length < 1 / 2 → ∀ height : ℝ, 0 ≤ height →
      ∀ time ∈ Icc (1 / 2 : ℝ) 1, ∀ point : S,
        collarNormalMomentum surface data field first second initial terminal height length regularizer scale time point ≤
          gap / 8 ∧
        collarTangentialMomentumSize surface data field first second initial terminal length scale time point = 0 := by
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
  intro regularizer hregularizer hsmall length hlength hlengthSmall height hheight time htime point
  constructor
  · rw [surface.collarNormalMomentum_terminal data field first second initial terminal height length
      regularizer scale time point htime.1]
    have hupper := CollarConstraint.fullCoefficient_second_interval_normal_upper_bound
      (initial point) terminal height length regularizer time (collarLapse first second scale (point, time))
      hheight hlength hlengthSmall hterminal hregularizer htime.1
      (collarLapse_positive first second scale hscale (point, time))
    have htail := hnormal regularizer hregularizer hsmall (time, point) ⟨htime, mem_univ point⟩
    exact hupper.trans ((le_abs_self _).trans htail.le)
  · unfold collarTangentialMomentumSize
    rw [surface.collarTangentialMomentumVector_terminal data field first second initial
      terminal length scale time hinitial hlength hlengthSmall htime.1 point]
    simp only [map_zero, Real.sqrt_zero, mul_zero]

end

end JSPPenrose.EmbeddedSurface
