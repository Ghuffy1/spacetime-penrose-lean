module

public import JSPPenrose.CoupledSpatialFlux
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
The coupled profile flux transported by a continuous field of linear
frames and a positive volume density. Its Gram operator gives the
inverse-metric principal part in a coordinate chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped NNReal RealInnerProductSpace

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def metricProfileFlux (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (point : X) (slope : V) : V :=
  density point • (frame point).adjoint
    (profileSpatialFlux scale hscale prescribed point (frame point slope))

set_option maxHeartbeats 900000 in
theorem metricProfileFlux_continuous (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (hframe : Continuous frame)
    (density prescribed : X → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed) :
    Continuous (fun pair : X × V =>
      metricProfileFlux scale hscale frame density prescribed pair.1 pair.2) := by
  have htransformed : Continuous (fun pair : X × V => frame pair.1 pair.2) :=
    (hframe.comp continuous_fst).clm_apply continuous_snd
  have hflux : Continuous (fun pair : X × V =>
      profileSpatialFlux scale hscale prescribed pair.1 (frame pair.1 pair.2)) := by
    have pair : Continuous (fun v : X × V => (v.1, frame v.1 v.2)) := continuous_fst.prodMk htransformed
    have original := profileSpatialFlux_continuous (V := V) scale hscale prescribed hprescribed
    have composed := original.comp pair
    exact composed
  have hadjoint : Continuous (fun pair : X × V => (frame pair.1).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (hframe.comp continuous_fst)
  have scalar : Continuous (fun pair : X × V => density pair.1) := hdensity.comp continuous_fst
  have composed := hadjoint.clm_apply hflux
  exact scalar.smul composed

theorem metricProfileFlux_zero (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ) (point : X) :
    metricProfileFlux scale hscale frame density prescribed point 0 = 0 := by
  simp only [metricProfileFlux, map_zero, profileSpatialFlux_zero, smul_zero]

theorem metricProfileFlux_gram (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (point : X) (slope : V) :
    metricProfileFlux scale hscale frame density prescribed point slope =
      (density point * fluxWeight (profileLapse scale)
        (profileHeight scale hscale (prescribed point, frame point slope))
        (frame point slope)) • ((frame point).adjoint.comp (frame point)) slope := by
  simp only [metricProfileFlux, profileSpatialFlux, scalarFlux, normalizedSlope,
    map_smul, smul_smul, ContinuousLinearMap.comp_apply]

theorem frame_norm_sq_eq_gram (frame : V →L[ℝ] V) (slope : V) :
    ‖frame slope‖ ^ 2 = inner ℝ slope ((frame.adjoint.comp frame) slope) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

theorem metricProfileFlux_monotone (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (hdensity : ∀ point, 0 ≤ density point) (point : X) (first second : V) :
    0 ≤ inner ℝ
      (metricProfileFlux scale hscale frame density prescribed point first -
        metricProfileFlux scale hscale frame density prescribed point second)
      (first - second) := by
  have hmono := profileSpatialFlux_monotone scale hscale prescribed point
    (frame point first) (frame point second)
  rw [← map_sub] at hmono
  simpa only [metricProfileFlux, ← smul_sub, ← map_sub, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left] using mul_nonneg (hdensity point) hmono

theorem metricProfileFlux_lipschitz_bound (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (frameBound densityBound : ℝ) (hframeBound : 0 ≤ frameBound)
    (hdensityBound : 0 ≤ densityBound)
    (hframe : ∀ point, ‖frame point‖ ≤ frameBound)
    (hdensity : ∀ point, |density point| ≤ densityBound)
    (point : X) (first second : V) :
    ‖metricProfileFlux scale hscale frame density prescribed point first -
        metricProfileFlux scale hscale frame density prescribed point second‖ ≤
      (densityBound * Real.exp 1 * frameBound ^ 2) * ‖first - second‖ := by
  have hflux := (profileSpatialFlux_lipschitz scale hscale prescribed point).norm_sub_le
    (frame point first) (frame point second)
  rw [← map_sub] at hflux
  have hadjoint : ‖(frame point).adjoint‖ = ‖frame point‖ :=
    ContinuousLinearMap.adjoint.norm_map (frame point)
  have hframeDifference : ‖frame point (first - second)‖ ≤
      frameBound * ‖first - second‖ :=
    ((frame point).le_opNorm (first - second)).trans
      (mul_le_mul_of_nonneg_right (hframe point) (norm_nonneg _))
  rw [metricProfileFlux, metricProfileFlux, ← smul_sub, ← map_sub,
    norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ densityBound * (‖(frame point).adjoint‖ *
        ‖profileSpatialFlux scale hscale prescribed point (frame point first) -
          profileSpatialFlux scale hscale prescribed point (frame point second)‖) :=
      mul_le_mul (hdensity point) ((frame point).adjoint.le_opNorm _)
        (norm_nonneg _) hdensityBound
    _ ≤ densityBound * (frameBound * (Real.exp 1 * (frameBound * ‖first - second‖))) := by
      rw [hadjoint]
      gcongr
      · exact hframe point
      · exact hflux.trans (mul_le_mul_of_nonneg_left hframeDifference (Real.exp_pos 1).le)
    _ = _ := by ring

theorem metricProfileFlux_lipschitz (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (frameBound densityBound : ℝ) (hframeBound : 0 ≤ frameBound)
    (hdensityBound : 0 ≤ densityBound)
    (hframe : ∀ point, ‖frame point‖ ≤ frameBound)
    (hdensity : ∀ point, |density point| ≤ densityBound) (point : X) :
    LipschitzWith ⟨densityBound * Real.exp 1 * frameBound ^ 2, by positivity⟩
      (metricProfileFlux scale hscale frame density prescribed point) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm]
  exact metricProfileFlux_lipschitz_bound scale hscale
    frame density prescribed frameBound densityBound hframeBound hdensityBound hframe hdensity
      point first second

end

end JSPPenrose.CoupledWarp
