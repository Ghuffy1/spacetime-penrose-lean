import JSPPenrose.CollarFullFactor
import JSPPenrose.SurfaceStabilityGap
import JSPPenrose.CollarNullBound

/-!
The full collar profile, including its terminal cutoff, has the required
metric and null-energy lower bounds after one lapse-scale choice. The scale
threshold is independent of the later short transition length.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_small_scale_full_collar_bounds [CompactSpace S]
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
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ length : ℝ, 0 < length → length < 1 / 2 →
      ∀ scale : ℝ, 0 < scale → scale < threshold → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        let factor := fullHorizontalCollarFactor first second initial terminal length scale time
        let lapse := scale • logLapseInterpolation first second (CollarConstraint.driftCutoff time)
        (1 + tolerance)⁻¹ ^ 2 ≤ Real.exp (2 * factor point) ∧
        gap / 2 ≤ Real.exp (-(2 * factor point)) *
          (surface.surfaceDriftOperator data (surface.gaussCurvature data)
              ((CollarConstraint.driftCutoff time) • field) lapse point / lapse point -
            surface.surfaceLaplacian data factor point) := by
  obtain ⟨constant, hconstant, hbounds⟩ := exists_uniform_fullHorizontalCollarFactor_bound
    surface data first second initial terminal hfirst hsecond hinitial hfirstPositive hsecondPositive
  let error := min (1 / 6 : ℝ) (min (gap / 4) (Real.log (1 + tolerance)))
  have hlog : 0 < Real.log (1 + tolerance) := Real.log_pos (by linarith)
  have herror : 0 < error := lt_min (by norm_num) (lt_min (by positivity) hlog)
  refine ⟨error / constant, div_pos herror hconstant, ?_⟩
  intro length hlength hlengthSmall scale hscale hscaleSmall time htime point
  dsimp only
  let factor := fullHorizontalCollarFactor first second initial terminal length scale time
  let baseLapse := logLapseInterpolation first second (CollarConstraint.driftCutoff time)
  have hproduct : scale * constant < error := (lt_div_iff₀ hconstant).mp hscaleSmall
  have hbound := hbounds length hlength hlengthSmall scale hscale.le time htime point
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

end

end JSPPenrose.EmbeddedSurface
