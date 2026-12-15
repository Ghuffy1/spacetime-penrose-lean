module

public import ProofAffine.GradientAffine
import all ProofAffine.GradientAffine
public import JSPPenrose.DeGiorgiBallCutoff

/-! The geometric alternative needs some room to perturb the first affine slope.
This refinement of the normalized interior dichotomy chooses the energy threshold
so a positive mass of gradients at least 3/4 yields an affine slope at least
5/8. The available margin above the freezing threshold 1/2 is then 1/8. -/

@[expose] public section
noncomputable section
namespace JSPPenrose.GradientAffine
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem smooth_affine_of_hessian_energy_with_margin (c : SpatialPoint) {r m ε : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (f : SpatialPoint → ℝ), ContDiff ℝ ∞ f →
      (∀ y ∈ ball c r, ‖fderiv ℝ f y‖ ≤ 3/2) →
      (∃ A : Set SpatialPoint, MeasurableSet A ∧ A ⊆ ball c r ∧ m ≤ volume.real A ∧
        ∀ y ∈ A, 3/4 ≤ ‖fderiv ℝ f y‖) →
      (∫ y in ball c r, CompactFlatHessian.hessianSquare f y) < δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 5/8 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall c (r/2), |f y-(p y+a)| ≤ ε := by
  obtain ⟨P,hP,hmean⟩ := smooth_mean_affine_energy
  let ρ := min (r/2) (ε/8)
  let V := volume.real (ball (0 : SpatialPoint) ρ)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' measure_ball_ne_top
  let δ₁ := (m*(1/8:ℝ)^2)/(P*r)^2
  let δ₂ := (V*(ε/2)^2)/(P*r)^4
  refine ⟨min δ₁ δ₂,lt_min (show 0<δ₁ by dsimp [δ₁]; positivity) (show 0<δ₂ by dsimp [δ₂]; positivity),?_⟩
  intro f hf hnorm hphase henergy
  obtain ⟨A,hA,hAO,hmass,hA'⟩ := hphase
  obtain ⟨p,a,hp,ha⟩ := hmean c r hr f hf
  have hpos : 0 < P*r := mul_pos hP hr
  have hg : (∫ y in ball c r, ‖fderiv ℝ f y-p‖^2) < m*(1/8:ℝ)^2 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hpos)).mp (lt_min_iff.mp henergy).1
    rw [mul_comm] at h; exact hp.trans_lt h
  have hclose : ∃ y ∈ A, ‖fderiv ℝ f y-p‖ < 1/8 := by
    by_contra! hn
    have hfi : IntegrableOn (fun y => ‖fderiv ℝ f y-p‖^2) (ball c r) := continuous_integrableOn_ball c r
      ((((hf.continuous_fderiv (by simp)).sub (continuous_const (y := p))).norm.pow 2).continuousOn)
    have hi := integral_lower_of_subset hA hAO measure_ball_ne_top hfi (fun _ _ => sq_nonneg _)
      measurableSet_ball (fun y hy => pow_le_pow_left₀ (by norm_num : 0 ≤ (1/8:ℝ)) (hn y hy) 2)
    nlinarith only [hg,hi,hmass]
  obtain ⟨z,hz,hdz⟩ := hclose
  have hgap := abs_norm_sub_norm_le (fderiv ℝ f z) p
  have hg₁ : 5/8 ≤ ‖p‖ := by linarith only [(abs_le.mp hgap).2,hA' z hz,hdz]
  have hg₂ : ‖p‖ ≤ 2 := by linarith only [(abs_le.mp hgap).1,hnorm z (hAO hz),hdz]
  refine ⟨p,a,hg₁,hg₂,?_⟩
  let v := fun y => f y-(p y+a)
  have hv : ContDiff ℝ 1 v := (hf.of_le (by simp)).sub (p.contDiff.add contDiff_const)
  have hder (y) : fderiv ℝ v y=fderiv ℝ f y-p := by
    exact (((hf.differentiable (by simp) y).hasFDerivAt).sub (p.hasFDerivAt.add_const a)).fderiv
  apply sup_le_of_small_residual_energy c hr hε v hv (fun y hy => by
    rw [hder]; exact (norm_sub_le _ _).trans (by linarith only [hnorm y hy,hg₂]))
  have h := (lt_div_iff₀ (pow_pos hpos 4)).mp (lt_min_iff.mp henergy).2
  rw [mul_comm] at h; exact ha.trans_lt h

theorem local_affine_of_hessian_energy_with_margin (c : SpatialPoint) {r m ε : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (U : Set SpatialPoint), IsOpen U → closedBall c r ⊆ U →
    ∀ (f : SpatialPoint → ℝ), ContDiffOn ℝ 2 f U →
      (∀ y ∈ ball c r, ‖fderiv ℝ f y‖ ≤ 5/4) →
      (∃ A : Set SpatialPoint, MeasurableSet A ∧ A ⊆ ball c r ∧ m ≤ volume.real A ∧
        ∀ y ∈ A, 7/8 ≤ ‖fderiv ℝ f y‖) →
      (∫ y in ball c r, CompactFlatHessian.hessianSquare f y) < δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 5/8 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall c (r/2), |f y-(p y+a)| ≤ ε := by
  obtain ⟨D,hD,hsmall⟩ := smooth_affine_of_hessian_energy_with_margin c hr hm (half_pos hε)
  refine ⟨D/4,by positivity,?_⟩
  intro U hU hclose f hf hDu hphase hE
  obtain ⟨A,hA,hAO,hmass,hnear⟩ := hphase
  let V := volume.real (ball c r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  let e := min (min (ε/2) (1/8)) (min 1 (D/(36*V)))
  have he : 0 < e := lt_min (lt_min (half_pos hε) (by norm_num)) (lt_min one_pos (by positivity))
  have heε : e ≤ ε/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he₈ : e ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have he₁ : e ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have heD : e*(36*V) ≤ D := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨g,hg,_,_,hjet⟩ := exists_smooth_local_C2_approximation (isCompact_closedBall c r) hU hclose hf he
  have hFg (y : SpatialPoint) (hy : y ∈ ball c r) :
      |‖fderiv ℝ g y‖-‖fderiv ℝ f y‖| ≤ e := (abs_norm_sub_norm_le _ _).trans (hjet y (ball_subset_closedBall hy)).2.1.le
  have hgc := hessianSquare_continuousOn isOpen_univ (hg.contDiffOn.of_le (by simp))
  have hfi := continuous_integrableOn_ball c r ((hessianSquare_continuousOn hU hf).mono hclose)
  have hgi := continuous_integrableOn_ball c r (hgc.mono (subset_univ _))
  have hbound (y : SpatialPoint) (hy : y ∈ ball c r) :
      CompactFlatHessian.hessianSquare g y ≤ 2*CompactFlatHessian.hessianSquare f y+18*e^2 :=
    hessianSquare_of_second_jet_close f g y (hf.contDiffAt (hU.mem_nhds (hclose (ball_subset_closedBall hy))))
      (hg.contDiffAt.of_le (by simp)) (hjet y (ball_subset_closedBall hy)).2.2.le
  let _ : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hb := setIntegral_mono_on hgi ((hfi.const_mul 2).add (integrable_const (18*e^2))) measurableSet_ball hbound
  change _ ≤ ∫ y in ball c r, 2*CompactFlatHessian.hessianSquare f y+18*e^2 at hb
  have hTw : IntegrableOn (fun y => 2*CompactFlatHessian.hessianSquare f y) (ball c r) := hfi.const_mul 2
  rw [integral_add hTw (integrable_const _),integral_const_mul,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hb
  change (∫ y in ball c r, CompactFlatHessian.hessianSquare g y) ≤ 2*(∫ y in ball c r, CompactFlatHessian.hessianSquare f y)+V*(18*e^2) at hb
  have hsmallG : (∫ y in ball c r, CompactFlatHessian.hessianSquare g y)<D := by
    nlinarith only [hb,hE,heD,mul_nonneg (mul_nonneg hV.le he.le) (sub_nonneg.mpr he₁)]
  obtain ⟨p,a,hp₀,hp₁,hp⟩ := hsmall g hg (fun y hy => by
    linarith only [(abs_le.mp (hFg y hy)).2,hDu y hy,he₈]) ⟨A,hA,hAO,hmass,fun y hy => by
    linarith only [hnear y hy,(abs_le.mp (hFg y (hAO hy))).1,he₈]⟩ hsmallG
  refine ⟨p,a,hp₀,hp₁,?_⟩
  intro y hy
  have hcl : y ∈ closedBall c r := closedBall_subset_closedBall (by linarith) hy
  have herr : |f y-g y| ≤ ε/2 := by rw [abs_sub_comm]; exact (hjet y hcl).1.le.trans heε
  exact (abs_sub_le (f y) (g y) (p y+a)).trans (by linarith only [herr,hp y hy])

open Manifold SmoothCoordinateChart
open scoped Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_affine_of_small_intrinsic_energy_with_margin [T2Space M] (center : SpatialPoint)
    {r ε G ν : ℝ} (hr : 0 < r) (hε : 0 < ε) (hG : 0 ≤ G) (hν : 0 < ν) :
    ∃ δ > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (F : M → ℝ)
      (U : Set SpatialPoint), IsOpen U → U ⊆ c.chart.target → closedBall center r ⊆ U →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates data
      let q := c.profileSlopeSquareInChart data f
      let O := ball center r
      (∀ y ∈ O, ‖Elliptic.matrixCLM (g y)⁻¹-1‖ ≤ 1/16) →
      (∀ y ∈ O, q y ≤ 1) →
      (∀ y ∈ O, ν ≤ c.volumeDensity data y) →
      (∀ y ∈ O, ∀ i, g y i i ≤ G) →
      (∀ y ∈ O, ∀ k i j, |coordinateChristoffel g y k i j| ≤ δ) →
      (volume.restrict O).real {y | 1/8 ≤ 1-q y} ≤ volume.real O/2 →
      (∫ y in O, c.volumeDensity data y *
          data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)) ≤ δ →
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ a : ℝ, 5/8 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
        ∀ y ∈ closedBall center (r/2), |f y-(p y+a)| ≤ ε := by
  let vol := volume.real (ball center r)
  have hvol : 0 < vol := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top
  obtain ⟨T,hT,hflat⟩ := local_affine_of_hessian_energy_with_margin center hr (half_pos hvol) hε
  let C := 18*G^2/ν
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := min 1 (T/(2*(C+108*vol+1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hT (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδT : δ*(2*(C+108*vol+1)) ≤ T := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro c data F U hU hu hclose hreg f g q O hmetric hq hρ hdiag hΓ hphase hE
  have hOU : O ⊆ U := ball_subset_closedBall.trans hclose
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (hu hy) (hreg y hy)).contDiffWithinAt
  have hqa : ContinuousOn q O := fun y hy => (c.profileSlopeSquareInChart_contDiffAt data (hu (hOU hy))
    (hf.contDiffAt (hU.mem_nhds (hOU hy)))).continuousAt.continuousWithinAt
  have hnorm (y : SpatialPoint) : ‖fderiv ℝ f y‖ = ‖gradient f y‖ := by
    rw [← toDual_gradient,LinearIsometryEquiv.norm_map]
  have hrel (y : SpatialPoint) (hy : y ∈ O) : |q y-‖fderiv ℝ f y‖^2| ≤ (1/16)*‖fderiv ℝ f y‖^2 := by
    rw [hnorm]; exact slope_relative_error (hmetric y hy)
  have hupper (y : SpatialPoint) (hy : y ∈ O) : ‖fderiv ℝ f y‖ ≤ 5/4 := by
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel y hy)).1,hq y hy,pow_lt_pow_left₀ hbad (by norm_num) two_ne_zero]
  let A := O ∩ q ⁻¹' (Ioi (7/8))
  have hA : MeasurableSet A := (hqa.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hexc : O \ A = {y | 1/8 ≤ 1-q y} ∩ O := by
    ext y; change (y∈O ∧ ¬(y∈O ∧ 7/8<q y)) ↔ (1/8 ≤ 1-q y ∧ y∈O)
    constructor
    · rintro ⟨ho,hn⟩; exact ⟨by have := not_lt.mp (fun z => hn ⟨ho,z⟩); linarith only [this],ho⟩
    · rintro ⟨hz,ho⟩; exact ⟨ho,fun z => by linarith only [z.2,hz]⟩
  have hm : vol/2 ≤ volume.real A := by
    rw [measureReal_restrict_apply' measurableSet_ball,← hexc,measureReal_sdiff inter_subset_left hA measure_ball_ne_top] at hphase
    change vol-volume.real A ≤ vol/2 at hphase; linarith only [hphase]
  have hnear (y : SpatialPoint) (hy : y ∈ A) : 7/8 ≤ ‖fderiv ℝ f y‖ := by
    have hq₁ : 7/8 < q y := hy.2
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel y hy.1)).2,hq₁,pow_lt_pow_left₀ hbad (norm_nonneg _) two_ne_zero]
  apply hflat U hU hclose f hf hupper ⟨A,hA,inter_subset_left,hm,hnear⟩
  let H := fun y => data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
  let E := fun y => c.volumeDensity data y*H y
  have hH : ContinuousOn H U := chart_hessian_energy_continuous c data F hu hreg
  have hden : ContinuousOn (c.volumeDensity data) U := fun y hy =>
    (c.volumeDensity_contDiffAt data (hu hy)).continuousAt.continuousWithinAt
  have heint : IntegrableOn E O := continuous_integrableOn_ball center r ((hden.mul hH).mono hclose)
  have hdint := continuous_integrableOn_ball center r ((hessianSquare_continuousOn hU hf).mono hclose)
  let _ : IsFiniteMeasure (volume.restrict O) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hcmp (y : SpatialPoint) (hy : y ∈ O) : CompactFlatHessian.hessianSquare f y ≤ C*E y+108*δ^2 := by
    have H₀ : 0 ≤ H y := data.intrinsicTensorNormSq_nonneg _ _
    have hweight : 18*G^2*H y ≤ C*E y := by
      have h := mul_le_mul_of_nonneg_right (hρ y hy) (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (18:ℝ)) (sq_nonneg G)) H₀)
      dsimp only [C,E]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hν).2
      nlinarith only [h]
    have hgrad : ‖gradient f y‖^2 ≤ (5/4:ℝ)^2 := by rw [←hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) (hupper y hy) 2
    have h := c.hessianSquare_le_intrinsic_add_christoffel data F (hu (hOU hy)) (hreg y (hOU hy)) G δ hG hδ.le (hdiag y hy) (hΓ y hy)
    change CompactFlatHessian.hessianSquare f y ≤ 18*G^2*H y+54*δ^2*‖gradient f y‖^2 at h
    nlinarith only [h,hweight,mul_le_mul_of_nonneg_left hgrad (show 0 ≤ 54*δ^2 by positivity),sq_nonneg δ]
  have hci : IntegrableOn (fun y => C*E y) O := heint.const_mul C
  have hi := setIntegral_mono_on hdint (hci.add (integrable_const (108*δ^2))) measurableSet_ball hcmp
  change (∫ y in O, CompactFlatHessian.hessianSquare f y) ≤ ∫ y in O, C*E y+108*δ^2 at hi
  rw [integral_add hci (integrable_const _),integral_const_mul,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hi
  change _ ≤ C*(∫ y in O, E y)+vol*(108*δ^2) at hi
  change (∫ y in O, E y) ≤ δ at hE
  nlinarith only [hi,hδT,mul_le_mul_of_nonneg_left hE hC,mul_nonneg (mul_nonneg hvol.le hδ.le) (sub_nonneg.mpr hδ₁),
    mul_nonneg hC hδ.le,mul_nonneg hvol.le hδ.le,hδ]

end JSPPenrose.GradientAffine

namespace JSPPenrose.InteriorAffine

open MeasureTheory Metric Set Filter Manifold SmoothCoordinateChart FixedProfileJet GradientDrop GradientPhase
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A normalized interior solution either drops in squared slope throughout the quarter ball,
or approximates a single affine function of nonzero slope uniformly on the sixteenth ball.
The thresholds depend only on the fixed geometric and ellipticity bounds and target accuracy.
The tensor energy and the measure of the low-slope region are derived from the chart equation. -/
theorem normalized_drop_or_affine_with_margin [T2Space M] (center : SpatialPoint) {κ Λ α G ν ε : ℝ}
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
        ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ, 5/8 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 ∧
          ∀ y ∈ closedBall center (1/16), |f y-(p y+b)| ≤ ε := by
  let O := ball center (1/8)
  let J := closedBall center (1/3)
  let m := volume.real O/2
  have hm : 0 < m := half_pos (ENNReal.toReal_pos
    (measure_ball_pos volume center (by norm_num : 0 < (1/8:ℝ))).ne' measure_ball_ne_top)
  obtain ⟨T,hT,hflat⟩ := GradientAffine.chart_affine_of_small_intrinsic_energy_with_margin (M := M)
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

/-- Starting with the slope furnished by the interior dichotomy, the stated
summable increment budget allows the nonzero-slope step to be applied
inductively at every scale. The step only has to work for slopes at least 1/2. -/
theorem affine_refinements_preserve_slope
    (valid : ℕ → (SpatialPoint →L[ℝ] ℝ) → ℝ → Prop) (p₀ : SpatialPoint →L[ℝ] ℝ) (b₀ D t : ℝ)
    (hstart : valid 0 p₀ b₀) (hp₀ : 5/8 ≤ ‖p₀‖) (hD : 0 ≤ D) (ht : 0 ≤ t) (ht1 : t < 1)
    (hbudget : D/(1-t) ≤ 1/8)
    (hstep : ∀ n p b, valid n p b → 1/2 ≤ ‖p‖ →
      ∃ q d, valid (n+1) q d ∧ ‖q-p‖ ≤ D*t^n) :
    ∀ n, ∃ p b, valid n p b ∧ 1/2 ≤ ‖p‖ ∧ ‖p-p₀‖ ≤ D*(1-t^n)/(1-t) := by
  have hgap : 0 < 1-t := sub_pos.mpr ht1
  have hupper (n : ℕ) : D*(1-t^n)/(1-t) ≤ 1/8 := by
    apply le_trans _ hbudget
    apply div_le_div_of_nonneg_right _ hgap.le
    nlinarith only [mul_nonneg hD (pow_nonneg ht n)]
  intro n
  induction n with
  | zero =>
    exact ⟨p₀,b₀,hstart,by linarith,by simp⟩
  | succ n ih =>
    obtain ⟨p,b,hp,hpn,htravel⟩ := ih
    obtain ⟨q,d,hq,hincr⟩ := hstep n p b hp hpn
    have htelescope : D*t^n + D*(1-t^n)/(1-t) = D*(1-t^(n+1))/(1-t) := by
      rw [pow_succ]
      field_simp [hgap.ne']
      ring
    have htravel' : ‖q-p₀‖ ≤ D*(1-t^(n+1))/(1-t) :=
      (norm_sub_le_norm_sub_add_norm_sub q p p₀).trans ((add_le_add hincr htravel).trans_eq htelescope)
    have hnorm := norm_sub_norm_le p₀ q
    rw [norm_sub_rev] at hnorm
    exact ⟨q,d,hq,by linarith only [hnorm,hp₀,htravel'.trans (hupper (n+1))],htravel'⟩


end JSPPenrose.InteriorAffine
