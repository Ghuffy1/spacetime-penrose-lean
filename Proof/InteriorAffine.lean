module

public import ProofAffine.GradientAffine
import all ProofAffine.GradientAffine
public import JSPPenrose.DeGiorgiBallCutoff

@[expose] public section

noncomputable section
namespace JSPPenrose.InteriorAffine

open MeasureTheory Metric Set Filter Manifold SmoothCoordinateChart FixedProfileJet GradientDrop GradientPhase
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A normalized interior solution either drops in squared slope throughout the quarter ball,
or approximates a single affine function of nonzero slope uniformly on the sixteenth ball.
The thresholds depend only on the fixed geometric and ellipticity bounds and target accuracy.
The tensor energy and the measure of the low-slope region are derived from the chart equation. -/
theorem normalized_drop_or_affine [T2Space M] (center : SpatialPoint) {κ Λ α G ν ε : ℝ}
    (hκ : 0 < κ) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hG : 0 ≤ G) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ), γ ≤ 1/2 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
    ∀ U : Set SpatialPoint, IsOpen U → U ⊆ c.chart.target → closedBall center 1 ⊆ U →
    ∀ (F : M → ℝ) (scale τ a : ℝ) (hscale : 0 < scale) (Z : SpatialPoint → ℝ) (K : TensorField),
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates data
      let q := c.profileSlopeSquareInChart data f
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      let E := fun y => c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
      (∀ y ∈ ball center 1, ChartTraceEquation c data scale τ a hscale Z f K y) →
      (∀ y ∈ U, q y ≤ 1) →
      ContinuousOn B (closedBall center 1) →
      (∀ y ∈ ball center 1, ‖A y‖ ≤ Λ) →
      (∀ y ∈ ball center 1, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y ∈ ball center 1, ‖B y‖ ≤ δ) →
      (∀ y ∈ ball center 1, α*E y-δ ≤ c.bochnerDivergenceDensity data f y) →
      (∀ y ∈ ball center (1/8), ‖Elliptic.matrixCLM (g y)⁻¹-1‖ ≤ 1/16) →
      (∀ y ∈ ball center (1/8), ν ≤ c.volumeDensity data y) →
      (∀ y ∈ ball center (1/8), ∀ i, g y i i ≤ G) →
      (∀ y ∈ ball center (1/8), ∀ k i j, |coordinateChristoffel g y k i j| ≤ δ) →
      (∀ y ∈ ball center (1/4), q y ≤ 1-γ) ∨
        ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ, 1/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
          ∀ y ∈ closedBall center (1/16), |f y-(p y+b)| ≤ ε := by
  let O := ball center (1/8)
  let J := closedBall center (1/3)
  let m := volume.real O/2
  have hm : 0 < m := half_pos (ENNReal.toReal_pos
    (measure_ball_pos volume center (by norm_num : 0 < (1/8:ℝ))).ne' measure_ball_ne_top)
  obtain ⟨T,hT,hflat⟩ := GradientAffine.chart_affine_of_small_intrinsic_energy (M := M)
    center (r := 1/8) (by norm_num) hε hG hν
  obtain ⟨L₀,hL₀,hder⟩ := DeGiorgi.exists_ballCutoff_gradient_bound
  let η := DeGiorgi.ballCutoff center (1/8) (1/4)
  let L := L₀/((1/4:ℝ)-1/8)
  have hL : 0 ≤ L := div_nonneg hL₀ (by norm_num)
  let C := flatEnergyConstant κ Λ L*(2*volume.real J+1)
  have hC₀ : 0 ≤ flatEnergyConstant κ Λ L := by unfold flatEnergyConstant; positivity
  have hC : 0 ≤ C := mul_nonneg hC₀ (by positivity)
  let u := α*T/(C+1)
  have hu₀ : 0 < u := div_pos (mul_pos hα hT) (by positivity)
  have hCu : C*u ≤ α*T := by
    have id : u*(C+1) = α*T := div_mul_cancel₀ _ (by positivity)
    linarith only [id,hu₀]
  obtain ⟨d,hd,t,ht,henergy⟩ := normalized_chart_energy_of_near_maximum (M := M)
    center κ Λ L u hκ hΛ hL hu₀
  obtain ⟨σ,hσ,θ,hθ,_,hphase⟩ := exists_chart_small_phase (M := M) κ Λ m hκ hΛ hm
  let V := (volume.real (ball center 1))^(1/6:ℝ)
  have hV : 0 ≤ V := Real.rpow_nonneg measureReal_nonneg _
  let δ := min T (min d (σ/(16*(V+1))))
  have hδ : 0 < δ := lt_min hT (lt_min hd (div_pos hσ (by positivity)))
  have hδT : δ ≤ T := min_le_left _ _
  have hδd : δ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hδσ : δ*(16*(V+1)) ≤ σ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  let γ := min (1/2) (min t ((1/8)*θ))
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min ht (mul_pos (by norm_num) hθ))
  have hγt : γ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hγθ : γ ≤ (1/8)*θ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,γ,hγ,min_le_left _ _,?_⟩
  intro c data hint U hU hu hclose F scale τ a hscale Z K hreg f g q A B E
    htrace hq hB hA hAc hBδ hboch hginv hν' hdiag hΓ
  by_cases drop : ∀ y ∈ ball center (1/4), q y ≤ 1-γ
  · exact Or.inl drop
  right
  push Not at drop
  obtain ⟨x,hx,hxq⟩ := drop
  have hxγ : 1-q x < γ := by linarith only [hxq]
  have h1U : ball center 1 ⊆ U := ball_subset_closedBall.trans hclose
  have hJ1 : J ⊆ ball center 1 := closedBall_subset_ball (by norm_num)
  have hOU : closedBall center (1/8) ⊆ U := (closedBall_subset_closedBall (by norm_num)).trans hclose
  have hOJ : O ⊆ J := (ball_subset_ball (by norm_num : (1/8:ℝ) ≤ 1/3)).trans ball_subset_closedBall
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hreg y hy)).contDiffWithinAt
  have hE : ContinuousOn E U := (show ContinuousOn (c.volumeDensity data) U from fun y hy =>
    (c.volumeDensity_contDiffAt data (hu hy)).continuousAt.continuousWithinAt).mul
      (GradientAffine.chart_hessian_energy_continuous c data F hu hreg)
  have hE₀ (y : SpatialPoint) (hy : y ∈ ball center 1) : 0 ≤ E y :=
    mul_nonneg (c.volumeDensity_pos data (hu (h1U hy))).le (data.intrinsicTensorNormSq_nonneg _ _)
  have hη := DeGiorgi.ballCutoff_smooth center (1/8) (1/4)
  have hηc : ContDiffOn ℝ 1 η U := (hη.of_le (by norm_num)).contDiffOn
  have hηs := DeGiorgi.ballCutoff_support center (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num : (1/8:ℝ)<1/4)
  have hηk : HasCompactSupport η := (isCompact_closedBall center (1/4)).of_isClosed_subset (isClosed_tsupport _) hηs
  have hηJ : tsupport η ⊆ interior J := by
    rw [show interior J = ball center (1/3) from interior_closedBall _ (by norm_num)]
    exact hηs.trans (closedBall_subset_ball (by norm_num))
  have hηL (y : SpatialPoint) : ‖fderiv ℝ η y‖ ≤ L := by
    rw [←toDual_gradient,LinearIsometryEquiv.norm_map]
    exact hder center (by norm_num) (by norm_num) y
  have hW := henergy c data hint U hU hu hclose scale τ a 1 hscale f Z η (fun y => α*E y) K hf hηc
    (continuousOn_const.mul hE) htrace hB (fun y hy => sub_nonneg.mpr (hq y hy))
    (fun y hy => sub_le_self _ (c.profileSlopeSquareInChart_nonneg data f (hu (h1U (hJ1 hy))))) hA hAc
    (fun y hy => (hBδ y hy).trans hδd) (fun y hy => mul_nonneg hα.le (hE₀ y hy))
    (fun y hy => (sub_le_sub_left hδd _).trans (hboch y hy)) hηk hηJ
    (fun y _ => (DeGiorgi.ballCutoff_bounds center (1/8) (1/4) y).1)
    (fun y _ => (DeGiorgi.ballCutoff_bounds center (1/8) (1/4) y).2)
    (fun y _ => hηL y) ⟨x,hx,hxγ.trans_le hγt⟩
  have hW' : (∫ y in J, α*E y*η y^2) ≤ α*T := hW.trans hCu
  have hweighted : (∫ y in O, α*E y*η y^2) ≤ ∫ y in J, α*E y*η y^2 :=
    setIntegral_mono_set (((continuousOn_const.mul hE).mul (hη.continuous.continuousOn.pow 2)).mono
      (hJ1.trans h1U) |>.integrableOn_compact (isCompact_closedBall _ _))
      ((ae_restrict_mem isClosed_closedBall.measurableSet).mono fun y hy =>
        mul_nonneg (mul_nonneg hα.le (hE₀ y (hJ1 hy))) (sq_nonneg _))
      (Eventually.of_forall fun _ hy => hOJ hy)
  have hlocal : (∫ y in O, E y) ≤ T := by
    have heq : (∫ y in O, α*E y*η y^2) = ∫ y in O, α*E y := setIntegral_congr_fun measurableSet_ball
      (fun y hy => by
        have he : η y = 1 := DeGiorgi.ballCutoff_eq_one center (by norm_num) (by norm_num) (ball_subset_closedBall hy)
        rw [he,one_pow,mul_one])
    rw [heq,integral_const_mul] at hweighted
    exact (le_of_mul_le_mul_left (hweighted.trans hW') hα)
  have hn : (1:ℝ)^(1/2:ℝ)*((δ+δ*1/3)*V) ≤ σ*(1/8) := by
    rw [Real.one_rpow]; nlinarith only [hδσ,mul_nonneg hδ.le hV,hδ.le]
  have hm' := hphase c data hint U hU hu center 1 (1/8) δ δ one_pos (by norm_num) hδ.le hδ.le
    hclose scale τ a 1 hscale f Z K hf htrace hB (fun y hy => sub_nonneg.mpr (hq y (h1U hy))) hA hAc hBδ
    (fun y hy => by have hz := mul_nonneg hα.le (hE₀ y hy); linarith only [hboch y hy,hz]) hn
    ⟨x,hx,hxγ.trans_le hγθ⟩
  change (volume.restrict (ball center (1/2))).real {y | 1/8 ≤ 1-q y} < m*1^3 at hm'
  rw [one_pow,mul_one,measureReal_restrict_apply' measurableSet_ball] at hm'
  have hmeasure : (volume.restrict O).real {y | 1/8 ≤ 1-q y} ≤ volume.real O/2 := by
    rw [measureReal_restrict_apply' measurableSet_ball]
    exact (measureReal_mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num : (1/8:ℝ)≤1/2)))
      (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)).trans hm'.le
  obtain ⟨p,b,hp₀,hp₁,hp⟩ := hflat c data F U hU hu hOU hreg hginv
    (fun y hy => hq y (hOU (ball_subset_closedBall hy))) hν' hdiag
    (fun y hy k i j => (hΓ y hy k i j).trans hδT) hmeasure hlocal
  refine ⟨p,b,hp₀,hp₁,?_⟩
  intro y hy
  apply hp y
  convert hy using 1
  norm_num

end JSPPenrose.InteriorAffine
