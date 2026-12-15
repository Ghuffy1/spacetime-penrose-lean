module

public import JSPPenrose.CoupledSpatialFlux

/-!
The profile flux in the gradient coordinates determined by a positive
square-root volume weight. Its Lipschitz constant is independent of
that weight, and its monotonicity is preserved.
-/

@[expose] public section

set_option maxHeartbeats 2000000

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped NNReal RealInnerProductSpace

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def weightedProfileFlux (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (point : X) (slope : V) : V :=
  weight point • profileSpatialFlux scale hscale prescribed point ((weight point)⁻¹ • slope)

theorem weightedProfileFlux_continuous (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (hweight : Continuous weight)
    (hpositive : ∀ point, 0 < weight point) (hprescribed : Continuous prescribed) :
    Continuous (fun pair : X × V => weightedProfileFlux scale hscale weight prescribed pair.1 pair.2) := by
  have hinverse : Continuous (fun point => (weight point)⁻¹) :=
    hweight.inv₀ (fun point => (hpositive point).ne')
  have hargument : Continuous (fun pair : X × V => (pair.1, (weight pair.1)⁻¹ • pair.2)) :=
    continuous_fst.prodMk ((hinverse.comp continuous_fst).smul continuous_snd)
  have original := profileSpatialFlux_continuous (V := V) scale hscale prescribed hprescribed
  have composed := original.comp hargument
  have scalar : Continuous (fun pair : X × V => weight pair.1) := hweight.comp continuous_fst
  exact scalar.smul composed

theorem weightedProfileFlux_zero (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (point : X) :
    weightedProfileFlux scale hscale weight prescribed point (0 : V) = 0 := by
  simp only [weightedProfileFlux, smul_zero, profileSpatialFlux_zero]

theorem weightedProfileFlux_monotone (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (hpositive : ∀ point, 0 < weight point)
    (point : X) (first second : V) :
    0 ≤ inner ℝ
      (weightedProfileFlux scale hscale weight prescribed point first -
        weightedProfileFlux scale hscale weight prescribed point second) (first - second) := by
  have hmono := profileSpatialFlux_monotone scale hscale prescribed point
    ((weight point)⁻¹ • first) ((weight point)⁻¹ • second)
  have hdifference : first - second = weight point •
      ((weight point)⁻¹ • first - (weight point)⁻¹ • second) := by
    rw [← smul_sub, smul_smul, mul_inv_cancel₀ (hpositive point).ne', one_smul]
  change 0 ≤ inner ℝ (weight point •
    profileSpatialFlux scale hscale prescribed point ((weight point)⁻¹ • first) -
      weight point • profileSpatialFlux scale hscale prescribed point ((weight point)⁻¹ • second))
        (first - second)
  rw [← smul_sub, hdifference, real_inner_smul_left, real_inner_smul_right]
  exact mul_nonneg (hpositive point).le (mul_nonneg (hpositive point).le hmono)

theorem weightedProfileFlux_lipschitz (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (hpositive : ∀ point, 0 < weight point) (point : X) :
    LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩
      (weightedProfileFlux (V := V) scale hscale weight prescribed point) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  have hflux := (profileSpatialFlux_lipschitz scale hscale prescribed point).norm_sub_le
    ((weight point)⁻¹ • first) ((weight point)⁻¹ • second)
  rw [← smul_sub] at hflux
  have hcancel : weight point * ‖(weight point)⁻¹ • (first - second)‖ = ‖first - second‖ := by
    calc
      _ = ‖weight point • ((weight point)⁻¹ • (first - second))‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hpositive point)]
      _ = _ := by rw [smul_smul, mul_inv_cancel₀ (hpositive point).ne', one_smul]
  rw [dist_eq_norm, dist_eq_norm, weightedProfileFlux, weightedProfileFlux,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hpositive point)]
  calc
    _ ≤ weight point * (Real.exp 1 * ‖(weight point)⁻¹ • (first - second)‖) :=
      mul_le_mul_of_nonneg_left hflux (hpositive point).le
    _ = Real.exp 1 * (weight point * ‖(weight point)⁻¹ • (first - second)‖) := by ring
    _ = Real.exp 1 * ‖first - second‖ := by rw [hcancel]

theorem weightedProfileFlux_frame_identity (scale : ℝ) (hscale : 0 < scale)
    (weight prescribed : X → ℝ) (hpositive : ∀ point, 0 < weight point)
    (frame : X → V →L[ℝ] V) (point : X) (slope test : V) :
    inner ℝ (weightedProfileFlux scale hscale weight prescribed point
      (weight point • frame point slope)) (weight point • frame point test) =
        weight point ^ 2 * inner ℝ (profileSpatialFlux scale hscale prescribed point
          (frame point slope)) (frame point test) := by
  rw [weightedProfileFlux, smul_smul, inv_mul_cancel₀ (hpositive point).ne', one_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

end

end JSPPenrose.CoupledWarp
