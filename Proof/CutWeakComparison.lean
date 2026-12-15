import FirstClosedViscosity

/-! Comparison on the whole cut for weak solutions and supersolutions.
The positive part is a test in the Dirichlet energy space even when the
two fields have no pointwise gradient bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open Bundle Set Filter MeasureTheory Manifold CoupledWarp
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance weakOrderMeas : MeasurableSpace M := borel M
local instance weakOrderBorel : BorelSpace M := ⟨rfl⟩
variable (data : SmoothInitialData M) {Ω : Set M} (hc : IsCompact (closure Ω))
    (n : ℝ) (hn : 0 < n) (Z : M → ℝ) (hz : Continuous Z)

private theorem smooth_difference_monotone (η : ℝ → ℝ) (smooth : ContDiff ℝ ∞ η)
    (zero : η 0 = 0) (slope : ∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1)
    (u v : IntrinsicH1 data Ω hc) :
    let F := profileFluxFunctional data hc n hn Z hz
    0 ≤ (F u - F v) (smoothComposition data hc η smooth zero (u-v)) := by
  intro F
  have bound (t : ℝ) : |deriv η t| ≤ (1 : ℝ) := by
    rw [abs_of_nonneg (slope t).1]
    exact (slope t).2
  have comp := smoothComposition_continuous data hc η smooth zero 1 (by norm_num) bound
  have flux := (profileFluxFunctional_lipschitz data hc n hn Z hz).continuous
  refine UniformSpace.Completion.induction_on u
    (isClosed_le continuous_const ((flux.sub continuous_const).clm_apply
      (comp.comp (continuous_id.sub continuous_const)))) ?_
  intro a
  refine UniformSpace.Completion.induction_on v
    (isClosed_le continuous_const ((continuous_const.sub flux).clm_apply
      (comp.comp (continuous_const.sub continuous_id)))) ?_
  intro b
  let t := EnergyGenerator.smoothComposition data hc η smooth zero (a-b)
  change 0 ≤ (profileFluxFunctional data hc n hn Z hz a - profileFluxFunctional data hc n hn Z hz b) _
  rw [←UniformSpace.Completion.coe_sub, smoothComposition_coe data hc η smooth zero 1 (by norm_num) bound,
    sub_apply, profileFluxFunctional_coe, profileFluxFunctional_coe,
    EnergyGenerator.profileFluxExtendedFunctional_coe, EnergyGenerator.profileFluxExtendedFunctional_coe]
  change 0 ≤ EnergyGenerator.profileFluxPairing data hc n hn Z a t - EnergyGenerator.profileFluxPairing data hc n hn Z b t
  unfold EnergyGenerator.profileFluxPairing
  rw [←integral_sub (EnergyGenerator.profileFluxDensity_integrable data hc n hn Z hz a t)
    (EnergyGenerator.profileFluxDensity_integrable data hc n hn Z hz b t)]
  apply integral_nonneg
  intro q
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let f := EnergyGenerator.toSmooth data hc a
  let g := EnergyGenerator.toSmooth data hc b
  let p := data.gradient f q
  let r := data.gradient g q
  let w := deriv η ((EnergyGenerator.toSmooth data hc (a-b) : M → ℝ) q)
  change 0 ≤ inner ℝ (data.profileFlux n hn Z f q) (data.gradient (EnergyGenerator.toSmooth data hc t) q) -
    inner ℝ (data.profileFlux n hn Z g q) (data.gradient (EnergyGenerator.toSmooth data hc t) q)
  rw [data.profileFlux_eq_fiber, data.profileFlux_eq_fiber, ←inner_sub_left,
    EnergyGenerator.smoothComposition_gradient]
  change 0 ≤ inner ℝ (profileSpatialFlux n hn Z q p - profileSpatialFlux n hn Z q r)
    (w • data.gradient (fun x => (f : M → ℝ) x - (g : M → ℝ) x) q)
  rw [data.gradient_sub f g f.property.1 g.property.1 q, real_inner_smul_right]
  exact mul_nonneg (slope _).1 (profileSpatialFlux_monotone n hn Z q p r)

theorem cut_positive_difference_test (u v : IntrinsicH1 data Ω hc) :
    let F := profileFluxFunctional data hc n hn Z hz
    let J := valueMap data hc
    ∃ t : IntrinsicH1 data Ω hc,
      (J t : M → ℝ) =ᵐ[data.volume] (fun q => max (J u q-J v q) 0) ∧
      0 ≤ (F u-F v) t ∧ 0 ≤ dirichletForm data hc (u-v) t := by
  intro F J
  obtain ⟨t, conv, rep, _⟩ := exists_positivePart data hc 0 (le_refl 0) (u-v)
  refine ⟨t, ?_, ?_, ?_⟩
  · filter_upwards [rep, Lp.coeFn_sub (J u) (J v)] with q eq diff
    change J t q = max (J (u-v) q-0) 0 at eq
    simpa only [map_sub, sub_zero, diff, Pi.sub_apply] using eq
  · apply ge_of_tendsto' (((F u - F v).continuous.tendsto t).comp conv)
    intro i
    exact smooth_difference_monotone data hc n hn Z hz _ (SmoothPositivePartApproximation.approximation_contDiff _ _)
      (SmoothPositivePartApproximation.approximation_zero (le_refl 0) (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds _ _) u v
  · apply ge_of_tendsto' (((dirichletForm data hc (u-v)).continuous.tendsto t).comp conv)
    intro i
    exact (profile_flux_dirichlet_smoothComposition_nonnegative data hc n hn Z hz _
      (SmoothPositivePartApproximation.approximation_contDiff _ _)
      (SmoothPositivePartApproximation.approximation_zero (le_refl 0) (by positivity))
      (SmoothPositivePartApproximation.approximation_deriv_bounds _ _) (u-v)).2

theorem cut_weak_comparison (ν τ : ℝ) (hν : 0 ≤ ν) (hτ : 0 < τ) (u v : IntrinsicH1 data Ω hc) :
    let J := valueMap data hc
    let F := profileFluxFunctional data hc n hn Z hz
    let D := dirichletForm data hc
    (∀ t, (∀ᵐ q ∂data.volume, 0 ≤ J t q) →
      F u t + ν*D u t + τ*inner ℝ (J u) (J t) ≤ F v t + ν*D v t + τ*inner ℝ (J v) (J t)) →
      ∀ᵐ q ∂data.volume, J u q ≤ J v q := by
  intro J F D tested
  obtain ⟨t, rep, monotone, grad⟩ := cut_positive_difference_test data hc n hn Z hz u v
  change (J t : M → ℝ) =ᵐ[data.volume] (fun q => max (J u q-J v q) 0) at rep
  have nonneg : ∀ᵐ q ∂data.volume, 0 ≤ J t q := rep.mono (fun q eq => eq.symm ▸ le_max_right _ _)
  have pair : inner ℝ (J u-J v) (J t) = ‖J t‖^2 := by
    rw [←real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep, Lp.coeFn_sub (J u) (J v)] with q eq sub
    rw [Real.inner_apply, Real.inner_apply, eq, sub, Pi.sub_apply]
    rcases le_total 0 (J u q-J v q) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      ring
  have hi := tested t nonneg
  rw [inner_sub_left] at pair
  change 0 ≤ F u t - F v t at monotone
  change 0 ≤ D (u-v) t at grad
  rw [map_sub, sub_apply] at grad
  have z : ‖J t‖ = 0 := by
    by_contra ne
    have bad := mul_pos hτ (sq_pos_of_ne_zero ne)
    have weight := congrArg (fun x : ℝ => τ*x) pair
    linarith only [hi, weight, monotone, mul_nonneg hν grad, bad]
  have off := Lp.eq_zero_iff_ae_eq_zero.mp (norm_eq_zero.mp z)
  filter_upwards [rep, off] with q eq h
  change J t q = 0 at h
  apply sub_nonpos.mp
  exact (le_max_left (J u q-J v q) 0).trans ((eq.symm.trans h).le)

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_positive_difference_test
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_weak_comparison
