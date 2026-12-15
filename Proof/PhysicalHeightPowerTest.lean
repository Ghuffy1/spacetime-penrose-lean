import TwoEndVariationalBalance
import SecondAnalyticData
import ProfileEstimates.PowerTest
import JSPPenrose.BoundedWeakTestApproximation

/-! Use the actual weak equation with the exponential-over-lapse test in §4.2. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart CoupledWarp ManifoldMixedGraph
open EllipticPdes EllipticPdes.Sobolev
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Compact C¹ tests are admissible against the actual continuous local flux. -/
theorem cut_C1_test_identity {U : Set SpatialPoint} (center : SpatialPoint) (r : ℝ)
    (hc : closedBall center r⊆U) (J : SpatialPoint → SpatialPoint) (S : SpatialPoint → ℝ)
    (hJ : ContinuousOn J U) (hS : ContinuousOn S U)
    (eqn : ∀ φ : testFunctions (ball center r),
      (∫ y in ball center r, inner ℝ (J y) (_root_.gradient (φ:SpatialPoint→ℝ) y)) =
        ∫ y in ball center r, S y*(φ:SpatialPoint→ℝ) y)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ⊆ball center r) :
    (∫ y in ball center r, inner ℝ (J y) (_root_.gradient φ y)) = ∫ y in ball center r, S y*φ y := by
  have jLp := memLp_on_inner_ball hJ center r hc
  let j := jLp.toLp J
  have rep : (j : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict (ball center r)] J := jLp.coeFn_toLp
  have hsrc : IntegrableOn S (ball center r) volume :=
    ((hS.mono hc).integrableOn_compact (μ:=volume) (isCompact_closedBall center r)).mono_set ball_subset_closedBall
  have dual : (fun y => innerSL ℝ (_root_.gradient φ y)) = fderiv ℝ φ := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    exact _root_.inner_gradient_left (f:=φ) (x:=y) (y:=v)
  have hw : HasWeakFDerivOn ⊤ φ (fun y => innerSL ℝ (_root_.gradient φ y)) volume := by
    rw [dual]
    exact hasWeakFDerivOn_fderiv hφ.contDiffOn
  have hgc : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hgk : HasCompactSupport (_root_.gradient φ) := by
    apply hk.mono'
    intro y hy
    by_contra out
    exact hy (by simp [_root_.gradient,fderiv_of_notMem_tsupport ℝ out])
  obtain ⟨bound,hb⟩ := hk.exists_bound_of_continuous hφ.continuous
  have he := JSPPenrose.flux_identity_of_bounded_weak_test isOpen_ball j hsrc (fun ψ => by
    apply Eq.trans _ (eqn ψ)
    exact integral_congr_ae (rep.mono fun y h => congrArg (fun a : SpatialPoint =>
      inner ℝ a (_root_.gradient (ψ:SpatialPoint→ℝ) y)) h)) hw
    (hφ.continuous.memLp_of_hasCompactSupport hk) (hgc.memLp_of_hasCompactSupport hgk) hk hs
    hφ.continuous.measurable bound (Eventually.of_forall hb)
  exact (integral_congr_ae (rep.symm.mono fun y h => congrArg (fun a : SpatialPoint =>
    inner ℝ a (_root_.gradient φ y)) h)).trans he

private theorem profile_test_regular {U : Set SpatialPoint} (ho : IsOpen U) (n k : ℝ)
    (η z t : SpatialPoint → ℝ) (hη : ContDiff ℝ 1 η) (hs : tsupport η⊆U)
    (hz : ContDiffOn ℝ 1 z U) (ht : ContDiffOn ℝ 1 t U) :
    let φ := fun y => profilePowerTest n k (η y) (z y) (t y)
    tsupport φ⊆tsupport η ∧ ContDiff ℝ 1 φ := by
  intro φ
  have inc : tsupport φ⊆tsupport η := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra out
    exact hy (by simp [φ,profilePowerTest,image_eq_zero_of_notMem_tsupport out])
  refine ⟨inc,contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  by_cases hy : y∈tsupport η
  · have zreg := hz.contDiffAt (ho.mem_nhds (hs hy))
    have treg := ht.contDiffAt (ho.mem_nhds (hs hy))
    have hℓ : ContDiffAt ℝ 1 (fun w => profileLapse n (t w)) y :=
      ((profileLapse_contDiff n).contDiffAt.of_le (m:=1) (by simp)).comp y treg
    exact ((hη.contDiffAt.pow 2).mul (Real.contDiff_exp.contDiffAt.comp y
      (contDiffAt_const.mul zreg))).div ((Real.contDiff_exp.contDiffAt.comp y
      (contDiffAt_const.mul treg)).mul hℓ) (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)).ne'
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (inc h)))

private theorem test_derivative (n k : ℝ) (η z t : SpatialPoint → ℝ) (y v : SpatialPoint)
    (hη : DifferentiableAt ℝ η y) (hz : DifferentiableAt ℝ z y) (ht : DifferentiableAt ℝ t y)
    (hφ : DifferentiableAt ℝ (fun q => profilePowerTest n k (η q) (z q) (t q)) y) :
    fderiv ℝ (fun q => profilePowerTest n k (η q) (z q) (t q)) y v =
      Real.exp (2*k*z y)/(Real.exp (2*t y)*profileLapse n (t y))*
        (2*η y*fderiv ℝ η y v + (η y)^2*(2*k*fderiv ℝ z y v-(profileSlope n (t y)+2)*fderiv ℝ t y v)) := by
  let line := fun s : ℝ => y+s • v
  have at0 : line 0=y := by simp [line]
  have path : HasDerivAt line v 0 := by
    simpa only [line,one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add y)
  have dir (f : SpatialPoint → ℝ) (hf : DifferentiableAt ℝ f y) :
      HasDerivAt (f ∘ line) (fderiv ℝ f y v) 0 := by
    have hh : HasFDerivAt f (fderiv ℝ f y) (line 0) := at0.symm ▸ hf.hasFDerivAt
    exact hh.comp_hasDerivAt 0 path
  have he := hasDerivAt_profilePowerTest n k (dir η hη) (dir z hz) (dir t ht)
  have h := (dir _ hφ).unique he
  simpa only [Function.comp_apply,at0] using h

/-- On an interior ball of a regular global variational solution the manuscript's
power test is legitimate. Its full derivative includes the derivative of the
implicit height in the denominator and the derivatives of both cutoff factors. -/
theorem variational_height_power_identity {D : Set M} (data : SmoothInitialData M) (p : OriginalProfileInput M)
    (sol : RegularVariationalCut data p D) (c : SmoothCoordinateChart M)
    (hint : c.chart.source ⊆ (𝓡∂ 3).interior M) {U : Set SpatialPoint} (ho : IsOpen U)
    (hu : U⊆c.chart.target) (hD : MapsTo c.chart.symm U (interior D))
    (center : SpatialPoint) (r : ℝ) (hc : closedBall center r⊆U)
    (hρ : Continuous p.sourceWeight) (h₀ : Continuous p.penaltyZero) (h₁ : Continuous p.penaltyOne)
    (hp : Continuous p.penalty) (k : ℝ) (η : SpatialPoint → ℝ)
    (hη : ContDiff ℝ 1 η) (hk : HasCompactSupport η) (hs : tsupport η⊆ball center r) :
    let n := p.scale
    let f := p.function ∘ c.chart.symm
    let z := p.prescribed ∘ c.chart.symm
    let t := c.profileHeightInChart data n p.hscale z f
    let J := fun y => originalSecondCoefficient c data n p.hscale f z y (_root_.gradient z y)+
      originalSecondDrift c data n p.homotopy p.hscale f z (c.tensorInCoordinates data) y
    let S := canonicalCoordinateBulk c data n p.homotopy p.delta p.capillarity p.epsilon p.penaltySize p.hscale
      f z (c.tensorInCoordinates data) (p.sourceWeight ∘ c.chart.symm) (p.penaltyZero ∘ c.chart.symm)
      (p.penaltyOne ∘ c.chart.symm) p.penalty
    (∫ y in ball center r, Real.exp (2*k*z y)/(Real.exp (2*t y)*profileLapse n (t y))*
      (2*η y*fderiv ℝ η y (J y)+(η y)^2*(2*k*fderiv ℝ z y (J y)-(profileSlope n (t y)+2)*fderiv ℝ t y (J y)))) =
      ∫ y in ball center r, -S y*profilePowerTest n k (η y) (z y) (t y) := by
  intro n f z t J S
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two p.function (hu hy)
      ((sol.first_regular.mono interior_subset _ (hD hy)).contMDiffAt (isOpen_interior.mem_nhds (hD hy)))).contDiffWithinAt
  have hz : ContDiffOn ℝ 1 z U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_one p.prescribed (hu hy)
      ((sol.second_regular.mono interior_subset _ (hD hy)).contMDiffAt (isOpen_interior.mem_nhds (hD hy)))).contDiffWithinAt
  have ht := c.profileHeightInChart_contDiffOn data n p.hscale ho hu hz hf
  have both := original_second_coefficients_continuous c data n p.homotopy p.hscale ho hu f z hf hz
  have hg : ContinuousOn (_root_.gradient z) U := fun y hy =>
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (((hz.contDiffAt (ho.mem_nhds hy)).fderiv_right (m:=0) (by norm_num)).continuousAt)).continuousWithinAt
  have hJ : ContinuousOn J U := (both.1.clm_apply hg).add both.2
  have hK : ContinuousOn (c.tensorInCoordinates data) U := continuousOn_pi.mpr fun i =>
    continuousOn_pi.mpr fun j => fun y hy => (chart_prepared_tensor_regular c data y (hu hy) i j).continuousAt.continuousWithinAt
  have cs (w : M → ℝ) (hw : Continuous w) : ContinuousOn (w ∘ c.chart.symm) U :=
    hw.comp_continuousOn (c.chart.continuousOn_symm.mono hu)
  have hS := canonical_coordinate_bulk_continuousOn c data n p.homotopy p.delta p.capillarity p.epsilon
    p.penaltySize p.hscale ho hu f z (c.tensorInCoordinates data) hf hz hK _ _ _ p.penalty
    (cs _ hρ) (cs _ h₀) (cs _ h₁) hp
  have inside : ball center r⊆U := ball_subset_closedBall.trans hc
  have eqn := original_second_weak_on_ball D c data p.function p.prescribed n p.homotopy p.delta p.capillarity
    p.epsilon p.penaltySize p.hscale p.sourceWeight p.penaltyZero p.penaltyOne p.penalty sol.interior_equation
    hint ho hu center r hc (fun y hy => ⟨hD (inside hy),hint (c.chart.map_target (hu (inside hy)))⟩) hf hz
  let φ := fun y => profilePowerTest n k (η y) (z y) (t y)
  have preg := profile_test_regular ho n k η z t hη (hs.trans inside) hz ht
  have eqtest := cut_C1_test_identity center r hc J (fun y => -S y) hJ hS.neg eqn φ preg.2
    (hk.of_isClosed_subset (isClosed_tsupport _) preg.1) (preg.1.trans hs)
  apply Eq.trans _ eqtest
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  change _ = inner ℝ (J y) (_root_.gradient φ y)
  rw [← real_inner_comm (J y) (_root_.gradient φ y),_root_.inner_gradient_left]
  exact (test_derivative n k η z t y (J y) (hη.differentiable one_ne_zero y)
    ((hz.contDiffAt (ho.mem_nhds (inside hy))).differentiableAt one_ne_zero)
    ((ht.contDiffAt (ho.mem_nhds (inside hy))).differentiableAt one_ne_zero) (preg.2.differentiable one_ne_zero y)).symm

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.cut_C1_test_identity
#print axioms JSPPenrose.FixedProfileJet.variational_height_power_identity
