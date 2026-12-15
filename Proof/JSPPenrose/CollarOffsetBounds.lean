import JSPPenrose.CollarOffsetFactor

/-! A single bound works for every constant offset between zero and one. -/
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
theorem offset_factor_bound [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ constant : ℝ, 0 < constant ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ length : ℝ, 0 < length → length < 1 / 2 →
      ∀ scale : ℝ, 0 ≤ scale → ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
        |fullHorizontalCollarFactor first second (offset initial u) terminal length scale time point| ≤
          scale * constant ∧
        |surface.surfaceLaplacian data
          (fullHorizontalCollarFactor first second (offset initial u) terminal length scale time) point| ≤
          scale * constant := by
  obtain ⟨A,hA,h⟩ := exists_uniform_fullHorizontalCollarFactor_bound surface data
    first second initial terminal hfirst hsecond hinitial hfirstPositive hsecondPositive
  obtain ⟨B,hB,h'⟩ := exists_uniform_fullHorizontalCollarFactor_bound surface data
    first second (fun _ => 1) 0 hfirst hsecond contMDiff_const hfirstPositive hsecondPositive
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro u hu l hl hl' s hs t ht z
  have add (v w : ℝ) (hv : |v| ≤ s*A) (hw : |w| ≤ s*B) :
      |v + u*w| ≤ s*(A+B) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu.1,mul_add]
    exact add_le_add hv ((mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hw)
  have ha := h l hl hl' s hs t ht z
  have hb := h' l hl hl' s hs t ht z
  rw [factor_offset _ _ _ _ _ _ _ _ hfirst hsecond hfirstPositive hsecondPositive]
  refine ⟨add _ _ ha.1 hb.1,?_⟩
  have hF := fullHorizontalCollarFactor_smooth first second initial terminal l s t hl hl'
    hfirst hsecond hinitial hfirstPositive hsecondPositive
  have hG := fullHorizontalCollarFactor_smooth first second (fun _ => 1) 0 l s t hl hl'
    hfirst hsecond contMDiff_const hfirstPositive hsecondPositive
  have hG' : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (u • fullHorizontalCollarFactor first second (fun _ => 1) 0 l s t) :=
    (contMDiff_const (c:=u)).mul hG
  rw [surface.surfaceLaplacian_add data _ _ hF hG' z,
    surface.surfaceLaplacian_const_smul data _ _ hG]
  exact add _ _ ha.2 hb.2

theorem offset_momentum_bound [CompactSpace S]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ) (terminal : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ u ∈ Icc (0:ℝ) 1, |terminal| ≤ bound ∧
      (∀ time ∈ Icc (0 : ℝ) 1, |deriv CollarConstraint.driftCutoff time| ≤ bound) ∧
      (∀ point : S, |offset initial u point| ≤ bound ∧
        |surface.surfaceDivergence data field point| ≤ bound ∧
        surfaceFieldSize surface data field point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceGradient data (offset initial u)) point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data first) point ≤ bound ∧
        surfaceFieldSize surface data (surface.surfaceLogarithmicGradient data second) point ≤ bound) ∧
      ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point : S,
        bound⁻¹ ≤ logLapseInterpolation first second parameter point ∧
        logLapseInterpolation first second parameter point ≤ bound := by
  obtain ⟨b,hb,ht,hc,hd,hl⟩ := exists_collar_momentum_data_bound surface data field
    first second initial terminal hfield hfirst hsecond hinitial hfirstPositive hsecondPositive
  have h : b ≤ b+1 := le_add_of_nonneg_right zero_le_one
  refine ⟨b+1,hb.trans h,fun u hu => ⟨ht.trans h,fun t h' => (hc t h').trans h,?_,?_⟩⟩
  · intro z
    rw [offset_gradient surface data _ hinitial]
    obtain ⟨ha,hv,hf,hg,h₁,h₂⟩ := hd z
    exact ⟨(abs_add_le _ _).trans (add_le_add ha ((abs_of_nonneg hu.1).le.trans hu.2)),
      hv.trans h,hf.trans h,hg.trans h,h₁.trans h,h₂.trans h⟩
  · intro t ht z
    have hp := zero_lt_one.trans_le hb
    exact ⟨(one_div (b+1)).symm.le.trans ((one_div_le_one_div_of_le hp h).trans
      ((one_div b).le.trans (hl t ht z).1)),(hl t ht z).2.trans h⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
