module
public import ScaledEnergy
public import SlopeMargin
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase GradientAffine CompactFlatHessian EllipticPdes.Embedding
open scoped Manifold Topology ContDiff ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Exact analytic inputs on the rescaled first profile. The flat Hessian is bounded
in mean as a conclusion of the Bochner equation rather than supplied in the hypotheses. -/
theorem scaled_drop_or_affine_of_normalized_jets [T2Space M] (κ Λ β ε : ℝ)
    (hκ : 0<κ) (hΛ : 0≤Λ) (hβ : 0<β) (hε : 0<ε) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ), γ≤1/2 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
    ∀ (U : Set SpatialPoint) (_ : IsOpen U) (_ : U⊆c.chart.target)
      (center : SpatialPoint) (r m : ℝ) (hr : 0<r) (_ : 0<m) (_ : closedBall center r ⊆ U)
      (scale τ a : ℝ) (hscale : 0<scale) (f Z : SpatialPoint → ℝ) (K : TensorField),
      ContDiffOn ℝ 2 f U → (∀ y∈ball center r, ChartTraceEquation c data scale τ a hscale Z f K y) →
      let q := c.profileSlopeSquareInChart data f
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      let T := positiveAffineEquiv center hr
      let O := ball (0 : SpatialPoint) 1
      ContinuousOn B (closedBall center r) → (∀ y∈ball center r, q y ≤ m^2) →
      (∀ y∈ball center r, ‖A y‖≤Λ) → (∀ y∈ball center r, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y∈ball center r, r*‖B y‖ ≤ δ*m^2) →
      ∀ g : SpatialPoint → ℝ, ContDiffOn ℝ 2 g O →
        (∀ x∈O, |(m^2)⁻¹*q (T x)-‖fderiv ℝ g x‖^2| ≤ (1/16)*‖fderiv ℝ g x‖^2) →
        (∀ x∈O, β*hessianSquare g x-δ ≤ r^2/m^2*c.bochnerDivergenceDensity data f (T x)) →
        (∀ y∈ball center (r/4), q y ≤ (1-γ)*m^2) ∨
        ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ, 5/8≤‖p‖ ∧ ‖p‖≤2 ∧
          ∀ x∈closedBall (0 : SpatialPoint) (1/16), |g x-(p x+b)|≤ε := by
  let O := ball (0:SpatialPoint) 1
  let J := closedBall (0:SpatialPoint) (1/3)
  let I := ball (0:SpatialPoint) (1/8)
  let mass := volume.real I/2
  have hmpos : 0<mass := half_pos (ENNReal.toReal_pos
    (measure_ball_pos volume (0:SpatialPoint) (by norm_num : 0<(1/8:ℝ))).ne' measure_ball_ne_top)
  obtain ⟨D,hD,hflat⟩ := local_affine_of_hessian_energy_with_margin (0:SpatialPoint)
    (r:=1/8) (by norm_num) hmpos hε
  obtain ⟨L₀,hL₀,hder⟩ := DeGiorgi.exists_ballCutoff_gradient_bound
  let η := DeGiorgi.ballCutoff (0:SpatialPoint) (1/8) (1/4)
  let L := L₀/((1/4:ℝ)-1/8)
  have hL : 0≤L := div_nonneg hL₀ (by norm_num)
  let C := flatEnergyConstant κ Λ L*(2*volume.real J+1)
  have hC₀ : 0≤flatEnergyConstant κ Λ L := by unfold flatEnergyConstant; positivity
  have hC : 0≤C := mul_nonneg hC₀ (by positivity)
  let u := min 1 (β*D/(2*(C+1)))
  have hu : 0<u := lt_min one_pos (div_pos (mul_pos hβ hD) (by positivity))
  have hCu : C*u < β*D := by
    have := (le_div_iff₀ (by positivity : 0<2*(C+1))).mp (min_le_right 1 (β*D/(2*(C+1))))
    change u*(2*(C+1))≤β*D at this
    nlinarith only [this,hu,mul_nonneg hC hu.le]
  obtain ⟨d,hd,t,ht,_,henergy⟩ := scaled_actual_drop_or_cutoff_energy (M:=M) κ Λ L u
    hκ hΛ hL hu (min_le_left _ _)
  obtain ⟨d',hd',t',ht',_,hphase⟩ := scaled_actual_drop_or_small_phase (M:=M) κ Λ (1/8) mass
    hκ hΛ (by norm_num) (by norm_num) hmpos
  let δ := min d d'
  let γ := min (1/2) (min t t')
  have hγt : γ≤t := (min_le_right _ _).trans (min_le_left _ _)
  have hγt' : γ≤t' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hd hd',γ,lt_min (by norm_num) (lt_min ht ht'),min_le_left _ _,?_⟩
  intro c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf htrace q A B T _
    hB hq hA hκA hdr g hg hrel hload
  by_cases drop : ∀ y∈ball center (r/4), q y≤(1-γ)*m^2
  · exact Or.inl drop
  right
  have hnodrop (b : ℝ) (hb : γ≤b) : ¬∀ y∈ball center (r/4), q y≤(1-b)*m^2 := by
    intro h
    exact drop (fun y hy => (h y hy).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (sq_nonneg _)))
  have him : T '' O = ball center r := by simpa [T,O] using positiveAffineEquiv_image_ball center hr 1
  have hmap : MapsTo T O (ball center r) := fun x hx => him ▸ mem_image_of_mem T hx
  let qn := fun x => (m^2)⁻¹*q (T x)
  let E := fun x => β*hessianSquare g x
  have hE0 (x : SpatialPoint) : 0≤E x := mul_nonneg hβ.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hE : ContinuousOn E O := continuousOn_const.mul (hessianSquare_continuousOn isOpen_ball hg)
  have hη := DeGiorgi.ballCutoff_smooth (0:SpatialPoint) (1/8) (1/4)
  have hηs := DeGiorgi.ballCutoff_support (0:SpatialPoint) (by norm_num : 0≤(1/8:ℝ)) (by norm_num : (1/8:ℝ)<1/4)
  have hηk : HasCompactSupport η := (isCompact_closedBall (0:SpatialPoint) (1/4)).of_isClosed_subset (isClosed_tsupport _) hηs
  have hηJ : tsupport η ⊆ interior J := by
    rw [show interior J = ball 0 (1/3) from interior_closedBall _ (by norm_num)]
    exact hηs.trans (closedBall_subset_ball (by norm_num))
  have hηL (x : SpatialPoint) : ‖fderiv ℝ η x‖≤L := by
    rw [←toDual_gradient,LinearIsometryEquiv.norm_map]; exact hder _ (by norm_num) (by norm_num) x
  have hcut := (henergy c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf
    htrace hB hq hA hκA (fun y hy => (hdr y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    η E (hη.of_le (by norm_num)).contDiffOn hE (fun y _ => hE0 y)
    (fun x hx => (sub_le_sub_left (min_le_left d d') _).trans (hload x hx)) hηk hηJ
    (fun y _ => (DeGiorgi.ballCutoff_bounds _ (1/8) (1/4) y).1)
    (fun y _ => (DeGiorgi.ballCutoff_bounds _ (1/8) (1/4) y).2) (fun y _ => hηL y)).resolve_left (hnodrop t hγt)
  have hphys (y : SpatialPoint) (hy : y∈ball center r) : -(d'*m^2) ≤ r^2*c.bochnerDivergenceDensity data f y := by
    obtain ⟨x,hx,rfl⟩ := him.symm ▸ hy
    have h := hload x hx
    change E x-δ ≤ _ at h
    have hh : -d' ≤ r^2/m^2*c.bochnerDivergenceDensity data f (T x) := by linarith only [h,hE0 x,(show δ≤d' from min_le_right _ _)]
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hm)] at hh
    simpa only [neg_mul] using hh
  have hmeasure := (hphase c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf
    htrace hB hq hA hκA (fun y hy => (hdr y hy).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    hphys).resolve_left (hnodrop t' hγt')
  have hmhalf := corrected_phase_mass center hr hm q (1/8) mass hmeasure
  have hset : {x | (1/8:ℝ)≤(m^2)⁻¹*(m^2-q (T x))} = {x | (1/8:ℝ)≤1-qn x} := by
    ext x
    change (_≤_) ↔ (_≤1-(m^2)⁻¹*q (T x))
    rw [mul_sub,inv_mul_cancel₀ (pow_ne_zero 2 hm.ne')]
  rw [hset,measureReal_restrict_apply' measurableSet_ball] at hmhalf
  have hmeasureI : (volume.restrict I).real {y | 1/8≤1-qn y} ≤ mass := by
    rw [measureReal_restrict_apply' measurableSet_ball]
    exact (measureReal_mono (inter_subset_inter_right _ (ball_subset_ball (by norm_num : (1/8:ℝ)≤1/2)))
      (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)).trans hmhalf.le
  have hIO : I⊆O := ball_subset_ball (by norm_num)
  have hJO : J⊆O := closedBall_subset_ball (by norm_num)
  have hIJ : I⊆J := (ball_subset_ball (by norm_num : (1/8:ℝ)≤1/3)).trans ball_subset_closedBall
  have hi : (∫ x in I, E x*η x^2) ≤ ∫ x in J, E x*η x^2 := setIntegral_mono_set (((hE.mul (hη.continuous.continuousOn.pow 2)).mono hJO).integrableOn_compact
    (isCompact_closedBall _ _)) ((ae_restrict_mem isClosed_closedBall.measurableSet).mono fun y _ =>
    mul_nonneg (hE0 y) (sq_nonneg _)) (Eventually.of_forall fun _ hy => hIJ hy)
  have hident : (∫ x in I, E x*η x^2) = ∫ x in I, β*hessianSquare g x := setIntegral_congr_fun measurableSet_ball
    (fun x hx => by have h : η x=1 := DeGiorgi.ballCutoff_eq_one _ (by norm_num) (by norm_num) (ball_subset_closedBall hx)
                    rw [h,one_pow,mul_one])
  change (∫ x in I, E x*η x^2) ≤ _ at hi
  rw [hident,integral_const_mul] at hi
  have hsmall := lt_of_mul_lt_mul_left ((hi.trans hcut).trans_lt hCu) hβ.le
  have hqcont : ContinuousOn qn I := continuousOn_const.mul ((show ContinuousOn q U from fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (htarget hy) (hf.contDiffAt (hU.mem_nhds hy))).continuousAt.continuousWithinAt).comp
    (contDiff_positiveAffineEquiv center hr).continuous.continuousOn (fun _ hx => hclose (ball_subset_closedBall (hmap (hIO hx)))))
  let S := I ∩ qn ⁻¹' Ioi (7/8)
  have hS : MeasurableSet S := (hqcont.isOpen_inter_preimage isOpen_ball isOpen_Ioi).measurableSet
  have hdiff : I \ S = {x | 1/8≤1-qn x} ∩ I := by
    ext x
    change (x∈I ∧ ¬(x∈I ∧ 7/8<qn x)) ↔ (1/8≤1-qn x ∧ x∈I)
    constructor
    · rintro ⟨hx,hn⟩; exact ⟨by have := not_lt.mp (fun h => hn ⟨hx,h⟩); linarith only [this],hx⟩
    · rintro ⟨h,hx⟩; exact ⟨hx,fun z => by linarith only [z.2,h]⟩
  rw [measureReal_restrict_apply' measurableSet_ball,←hdiff,measureReal_sdiff inter_subset_left hS measure_ball_ne_top] at hmeasureI
  have hmS : mass≤volume.real S := by dsimp only [mass] at *; linarith only [hmeasureI]
  have hupper (x) (hx : x∈I) : ‖fderiv ℝ g x‖≤5/4 := by
    have hb : qn x≤1 := by change (m^2)⁻¹*_≤1; rw [←div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hm),one_mul]; exact hq _ (hmap (hIO hx))
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel x (hIO hx))).1,hb,pow_lt_pow_left₀ hbad (by norm_num) two_ne_zero]
  have hnear (x) (hx : x∈S) : 7/8≤‖fderiv ℝ g x‖ := by
    have hqx : 7/8<qn x := hx.2
    by_contra! hbad
    nlinarith only [(abs_le.mp (hrel x (hIO hx.1))).2,hqx,pow_lt_pow_left₀ hbad (norm_nonneg _) two_ne_zero]
  obtain ⟨p,b,hp,hp',h⟩ := hflat O isOpen_ball (closedBall_subset_ball (by norm_num)) g hg hupper
    ⟨S,hS,inter_subset_left,hmS,hnear⟩ hsmall
  refine ⟨p,b,hp,hp',?_⟩
  convert h using 2 <;> norm_num

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.scaled_drop_or_affine_of_normalized_jets
