import JSPPenrose.SearchTranslatedNormal

/-! The horizontal factor depends affinely on a constant change in the incoming coefficient. -/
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

def offset (a : S → ℝ) (u : ℝ) : S → ℝ := fun z => a z + u

omit [IsManifold (𝓡 2) ∞ S] in
theorem offset_smooth {a : S → ℝ} (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) (u : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (offset a u) :=
  ha.add contMDiff_const

theorem offset_gradient (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    (a : S → ℝ) (ha : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ a) (u : ℝ) :
    Y.surfaceGradient data (offset a u) = Y.surfaceGradient data a := by
  funext z
  have hf : offset a u = fun z => 1 * a z + 1 * u := by
    funext y
    simp only [offset,one_mul]
  have he := Y.surfaceGradient_real_linear_combination data a (fun _ => u) 1 1 z
    (ha.mdifferentiableAt (by simp)) mdifferentiableAt_const
  have hzero : Y.surfaceGradient data (fun _ : S => u) z = 0 :=
    (Y.surfaceGradient_eq_zero_iff data _ z).mpr (mvfderiv_const u)
  rw [hf,he,hzero,smul_zero,add_zero,one_smul]

theorem factor_offset (f g a : S → ℝ) (u terminal length scale time : ℝ)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ g)
    (hfp : ∀ z, 0 < f z) (hgp : ∀ z, 0 < g z) :
    fullHorizontalCollarFactor f g (offset a u) terminal length scale time =
      fullHorizontalCollarFactor f g a terminal length scale time +
        u • fullHorizontalCollarFactor f g (fun _ => 1) 0 length scale time := by
  funext z
  let L (v : ℝ) := logLapseInterpolation f g (CollarConstraint.driftCutoff v) z
  let A (v : ℝ) := L v * CollarConstraint.fullCoefficient (a z) terminal length v
  let B (v : ℝ) := L v * CollarConstraint.fullCoefficient 1 0 length v
  have hmap : Continuous (fun t : ℝ => (CollarConstraint.driftCutoff t,z)) :=
    CollarConstraint.driftCutoff_smooth.continuous.prodMk continuous_const
  have hL := (logLapseInterpolation_joint_contMDiff hf hg hfp hgp).continuous.comp hmap
  simp only [Function.comp_def] at hL
  have hA : Continuous A := hL.mul (CollarConstraint.fullCoefficient_smooth (a z) terminal length).continuous
  have hB : Continuous B := hL.mul (CollarConstraint.fullCoefficient_smooth 1 0 length).continuous
  have h : (fun v => L v * CollarConstraint.fullCoefficient (offset a u z) terminal length v) =
      (fun v => A v + u * B v) := by
    funext v
    dsimp only [A,B,offset,CollarConstraint.fullCoefficient,CollarConstraint.initialCoefficient]
    ring
  change -scale * (∫ v in (0:ℝ)..time, L v * CollarConstraint.fullCoefficient
    (offset a u z) terminal length v) = -scale * (∫ v in (0:ℝ)..time, A v) +
      u * (-scale * (∫ v in (0:ℝ)..time, B v))
  have hu : Continuous (fun v => u * B v) := continuous_const.mul hB
  rw [h,intervalIntegral.integral_add (hA.intervalIntegrable _ _)
    (hu.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData
