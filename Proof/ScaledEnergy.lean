module
public import ScaledPhase
public import JSPPenrose.AffinePhaseMass

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase EllipticPdes.Embedding
open scoped Manifold Topology ContDiff ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem corrected_phase_mass (center : SpatialPoint) {r m : ℝ} (hr : 0<r) (hm : 0<m)
    (q : SpatialPoint → ℝ) (level mass : ℝ)
    (h : (volume.restrict (ball center (r/2))).real {y | level*m^2 ≤ m^2-q y} < mass*r^3) :
    (volume.restrict (ball (0 : SpatialPoint) (1/2))).real
      {x | level ≤ (m^2)⁻¹*(m^2-q (positiveAffineEquiv center hr x))} < mass := by
  let T := positiveAffineEquiv center hr
  have hset : {x | level ≤ (m^2)⁻¹*(m^2-q (T x))} = T ⁻¹' {y | level*m^2 ≤ m^2-q y} := by
    ext x
    change level ≤ _ ↔ level*m^2 ≤ _
    rw [←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hm)]
  have hi := phase_mass_positive_affine center hr (ball (0:SpatialPoint) (1/2))
    {y | level*m^2 ≤ m^2-q y}
  rw [positiveAffineEquiv_image_ball,mul_one_div] at hi
  rw [hset,hi,←div_eq_inv_mul,div_lt_iff₀ (pow_pos hr 3)]
  exact h

/-- The actual chart Bochner equation bounds any nonnegative normalized energy
dominated by the rescaled density plus the load. The conclusion holds with
constants fixed before the physical radius and slope budget. -/
theorem scaled_actual_drop_or_cutoff_energy [T2Space M] (κ Λ L u : ℝ)
    (hκ : 0<κ) (hΛ : 0≤Λ) (hL : 0≤L) (hu₀ : 0<u) (hu₁ : u≤1) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ), γ<1 ∧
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
      let J := closedBall (0 : SpatialPoint) (1/3)
      let O := ball (0 : SpatialPoint) 1
      ContinuousOn B (closedBall center r) → (∀ y∈ball center r, q y ≤ m^2) →
      (∀ y∈ball center r, ‖A y‖≤Λ) → (∀ y∈ball center r, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y∈ball center r, r*‖B y‖ ≤ δ*m^2) →
      ∀ (η E : SpatialPoint → ℝ), ContDiffOn ℝ 1 η O → ContinuousOn E O →
      (∀ x∈O, 0≤E x) → (∀ x∈O, E x-δ ≤ r^2/m^2*c.bochnerDivergenceDensity data f (T x)) →
      HasCompactSupport η → tsupport η ⊆ interior J →
      (∀ x∈J, 0≤η x) → (∀ x∈J, η x≤1) → (∀ x∈J, ‖fderiv ℝ η x‖≤L) →
      (∀ y∈ball center (r/4), q y ≤ (1-γ)*m^2) ∨
      (∫ x in J, E x*η x^2) ≤ flatEnergyConstant κ Λ L * (2*volume.real J+1)*u := by
  obtain ⟨d,hd,γ,hγ,hγ1,hp⟩ := scaled_actual_drop_or_small_phase (M:=M) κ Λ u (u^2)
    hκ hΛ hu₀ hu₁ (sq_pos_of_pos hu₀)
  let δ := min d u
  have hdδ : δ≤d := min_le_left _ _
  have huδ : δ≤u := min_le_right _ _
  refine ⟨δ,lt_min hd hu₀,γ,hγ,hγ1,?_⟩
  intro c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf htrace q A B T J O
    hB hq hA hκA hD η E hη hE hE0 hload hηc hηJ hη0 hη1 hηL
  have him : T '' O = ball center r := by simpa [T,O] using positiveAffineEquiv_image_ball center hr 1
  have mapball : MapsTo T O (ball center r) := fun x hx => him ▸ mem_image_of_mem T hx
  have hOU : O ⊆ T ⁻¹' U := fun x hx => hclose (ball_subset_closedBall (mapball hx))
  have hJO : J ⊆ O := closedBall_subset_ball (by norm_num)
  have hJhalf : J ⊆ ball 0 (1/2) := closedBall_subset_ball (by norm_num)
  have hK : IsCompact J := isCompact_closedBall _ _
  have hphys (y : SpatialPoint) (hy : y∈ball center r) : -(d*m^2) ≤ r^2*c.bochnerDivergenceDensity data f y := by
    obtain ⟨x,hx,rfl⟩ := him.symm ▸ hy
    have hh : -(d:ℝ)≤r^2/m^2*c.bochnerDivergenceDensity data f (T x) := by linarith only [hload x hx,hE0 x hx,hdδ]
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hm)] at hh
    simpa only [neg_mul] using hh
  rcases hp c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf htrace hB hq hA hκA
    (fun y hy => (hD y hy).trans (mul_le_mul_of_nonneg_right hdδ (sq_nonneg _))) hphys with hdrop|hmeasure
  · exact Or.inl hdrop
  right
  let s := fun x => (m^2)⁻¹*(m^2-q (T x))
  let F := fun x => (r/m^2) • deficitFlux c data f (T x)
  let D := fun x => r^2/m^2*c.bochnerDivergenceDensity data f (T x)
  have hcont : Continuous T := (contDiff_positiveAffineEquiv center hr).continuous
  have hqreg : ContDiffOn ℝ 1 q U := fun y hy =>
    (c.profileSlopeSquareInChart_contDiffAt data (htarget hy) (hf.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hs : ContDiffOn ℝ 1 s O := contDiffOn_const.mul (contDiffOn_const.sub
    (hqreg.comp ((contDiff_positiveAffineEquiv center hr).of_le (by simp)).contDiffOn hOU))
  have hFreg : ContinuousOn (deficitFlux c data f) U := by
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    exact (c.bochnerFluxDensity_continuousOn data hU htarget hf i).smul continuousOn_const
  have hF : ContinuousOn F O := fun x hx => (show ContinuousWithinAt (fun _ : SpatialPoint => r/m^2) O x from continuousWithinAt_const).smul
    ((hFreg.comp hcont.continuousOn hOU) x hx)
  have hDreg : ContinuousOn D O := continuousOn_const.mul
    ((c.bochnerDivergenceDensity_continuousOn data hU htarget hf).comp hcont.continuousOn hOU)
  have hs0 (x) (hx : x∈O) : 0≤s x := mul_nonneg (by positivity) (sub_nonneg.mpr (hq _ (mapball hx)))
  have hs1 (x) (hx : x∈J) : s x≤1 := by
    change (m^2)⁻¹*_≤1
    rw [←div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos hm),one_mul]
    exact sub_le_self _ (c.profileSlopeSquareInChart_nonneg data f (htarget (hOU (hJO hx))))
  have hmass := corrected_phase_mass center hr hm q u (u^2) hmeasure
  rw [measureReal_restrict_apply' measurableSet_ball] at hmass
  let bad := {y | y∈J ∧ u≤s y}
  have hbad : MeasurableSet bad := (hK.isClosed.isClosed_le continuousOn_const
    (hs.continuousOn.mono hJO)).measurableSet
  have hsmall : volume.real bad ≤ u^2 := (measureReal_mono
    (show bad ⊆ {y | u≤s y} ∩ ball 0 (1/2) from fun _ hy => ⟨hy.2,hJhalf hy.1⟩)
    (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)).trans hmass.le
  have hsq := deficit_square_of_small_exception hK hbad (fun _ hy => hy.1) (hs.continuousOn.mono hJO)
    (fun x hx => hs0 x (hJO hx)) hs1 (fun y hy hn => le_of_not_ge (fun h => hn ⟨hy,h⟩)) hsmall
  have hcoeff (x : SpatialPoint) (hx : x∈J) :
      κ*‖fderiv ℝ s x‖^2-u*‖fderiv ℝ s x‖≤fderiv ℝ s x (F x) ∧
      ‖F x‖≤Λ*‖fderiv ℝ s x‖+u := by
    let p := fderiv ℝ s x
    let v := gradient s x
    let P := fun _ : SpatialPoint →L[ℝ] ℝ => A (T x) v
    have hn : ‖p‖ = ‖v‖ := by rw [show p=InnerProductSpace.toDual ℝ SpatialPoint v from toDual_gradient.symm]; simp
    have hin : p (P p) = inner ℝ (A (T x) v) v := by rw [real_inner_comm,inner_gradient_left]
    have ha := mapball (hJO hx)
    have heq := scaled_deficit_constitutive c data scale τ a hscale hU htarget f Z K hf center hr hm x
      (hOU (hJO hx)) (htrace _ ha)
    change F x=A (T x) v+(r/m^2) • B (T x) at heq
    apply deficit_flux_bounds_of_ellipticity p P _ κ Λ u
    · rw [hn,hin]; exact hκA _ ha _
    · rw [hn]; exact ((A (T x)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hA _ ha) (norm_nonneg _))
    · change ‖F x-A (T x) v‖≤u
      rw [heq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_eq_mul_div]
      exact ((div_le_iff₀ (sq_pos_of_pos hm)).mpr (hD _ ha)).trans huδ
  have hweak (φ : SpatialPoint → ℝ) (hφ : ContDiffOn ℝ 1 φ O) (hc : HasCompactSupport φ)
      (hφJ : tsupport φ ⊆ interior J) (hφ0 : ∀ x∈J, 0≤φ x) :
      (∫ x in J, (E x-u)*φ x) ≤ ∫ x in J, fderiv ℝ φ x (F x) := by
    let U' := ball center r
    have hpre : T ⁻¹' U' = O := by dsimp only [U']; rw [←him,T.injective.preimage_image]
    have hJU : T '' J ⊆ U' := by dsimp only [U']; rw [←him]; exact image_mono hJO
    have heq := scaled_bochner_weak c data hint isOpen_ball
      (ball_subset_closedBall.trans (hclose.trans htarget)) f (hf.mono (ball_subset_closedBall.trans hclose))
      center hr hm hK hJU φ (hpre ▸ hφ) hc hφJ
    change (∫ x in J, D x*φ x) = _ at heq
    rw [←heq]
    apply setIntegral_mono_on ((((hE.sub continuousOn_const).mul hφ.continuousOn).mono hJO).integrableOn_compact hK)
      (((hDreg.mul hφ.continuousOn).mono hJO).integrableOn_compact hK) hK.measurableSet
    intro x hx
    exact mul_le_mul_of_nonneg_right ((sub_le_sub_left huδ _).trans (hload x (hJO hx))) (hφ0 x hx)
  have he := near_maximal_slope_energy isOpen_ball hK hJO κ Λ L u hκ hΛ hL hu₀ s η E
    (fun _ => u) F hs hη hF hE continuousOn_const hηc hηJ hs0 hη0 hη1 hηL
    (fun x hx => hE0 x (hJO hx)) (fun _ _ => le_rfl) (fun x hx => (hcoeff x hx).1) (fun x hx => (hcoeff x hx).2) hweak
  have hC : 0≤flatEnergyConstant κ Λ L := by unfold flatEnergyConstant; positivity
  apply he.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hdiv : (∫ y in J, s y^2)/u ≤ (volume.real J+1)*u := (div_le_iff₀ hu₀).2 (by nlinarith only [hsq])
  linarith only [hdiv]

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.scaled_actual_drop_or_cutoff_energy
