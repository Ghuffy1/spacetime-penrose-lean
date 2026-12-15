module

public import JSPPenrose.SphereRegularity
public import JSPPenrose.ConformalEnergyFlux
public import JSPPenrose.EllipticCoordinateOperator
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A positive inverse-radius lower bound forces every finite radial-flux limit
to be strictly negative. Differentiation on the fixed unit sphere gives the
radial derivative of its integral. A one-dimensional monotonicity argument
then compares that derivative with the derivative of an inverse radius.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

local instance : IsFiniteMeasure unitSphereAreaInSpace := by
  unfold unitSphereAreaInSpace
  infer_instance

def unitSphereIntegral (function : SpatialPoint → ℝ) (radius : ℝ) : ℝ :=
  ∫ direction : SpatialUnitSphere,
    function (radius • (direction : SpatialPoint)) ∂unitSphereArea

private theorem radialDerivative_smul_eq_fderiv
    (function : SpatialPoint → ℝ) {radius : ℝ} (hradius : 0 < radius)
    (direction : SpatialUnitSphere) :
    radialDerivative function (radius • (direction : SpatialPoint)) =
      fderiv ℝ function (radius • (direction : SpatialPoint))
        (direction : SpatialPoint) := by
  rw [Elliptic.fderiv_eq_sum_partial]
  unfold radialDerivative
  apply Finset.sum_congr rfl
  intro index _
  rw [norm_coordinateSpherePoint hradius.le]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp [hradius.ne']
  <;> ring

theorem hasDerivAt_unitSphereIntegral {function : SpatialPoint → ℝ}
    {innerRadius radius : ℝ} (hinnerRadius : 0 ≤ innerRadius)
    (hsmooth : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      ContDiffAt ℝ ∞ function point)
    (hradius : innerRadius < radius) :
    HasDerivAt (unitSphereIntegral function)
      (coordinateSphereIntegral radius (radialDerivative function) / radius ^ 2) radius := by
  have hradiusPositive : 0 < radius := hinnerRadius.trans_lt hradius
  have hproduct : ContDiffOn ℝ 1
      (fun point : ℝ × SpatialPoint => function (point.1 • point.2))
      (Ioi innerRadius ×ˢ Metric.sphere (0 : SpatialPoint) 1) := by
    intro point hpoint
    have hpositive : 0 ≤ point.1 := hinnerRadius.trans hpoint.1.le
    have hunit : ‖point.2‖ = 1 := mem_sphere_zero_iff_norm.mp hpoint.2
    have houtside : innerRadius < ‖point.1 • point.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hpositive, hunit, mul_one]
      exact hpoint.1
    exact (((hsmooth _ houtside).comp point
      (contDiffAt_fst.smul contDiffAt_snd)).of_le (by simp)).contDiffWithinAt
  have hderivative := hasFDerivAt_integral_of_contDiffOn
    (𝕜 := ℝ) (μ := unitSphereAreaInSpace)
    (f := fun radius point => function (radius • point))
    (u := Ioi innerRadius) (k := Metric.sphere (0 : SpatialPoint) 1)
    (s := Metric.sphere (0 : SpatialPoint) 1)
    (isOpen_Ioi.mem_nhds hradius) (isCompact_sphere (0 : SpatialPoint) 1)
    (measure_ne_top _ _) (Subset.refl _) hproduct
  have hpartialContinuous : ContinuousOn
      (fun point : ℝ × SpatialPoint =>
        fderiv ℝ (fun value : ℝ => function (value • point.2)) point.1)
      (Ioi innerRadius ×ˢ Metric.sphere (0 : SpatialPoint) 1) := by
    have hpartial := ContDiffOn.fderiv_left
      (f := Function.curry (fun point : ℝ × SpatialPoint => function (point.1 • point.2)))
      (u := Ioi innerRadius) (s := Metric.sphere (0 : SpatialPoint) 1)
      (n := 0) isOpen_Ioi (by
        rw [Function.uncurry_curry]
        exact hproduct)
    simpa only [Function.curry_apply] using hpartial.continuousOn
  have hderivativeContinuous : ContinuousOn
      (fun point : SpatialPoint =>
        fderiv ℝ (fun value : ℝ => function (value • point)) radius)
      (Metric.sphere (0 : SpatialPoint) 1) := by
    exact hpartialContinuous.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (by
        intro point hpoint
        show (radius, point) ∈ Ioi innerRadius ×ˢ Metric.sphere (0 : SpatialPoint) 1
        exact ⟨hradius, hpoint⟩)
  have hderivativeIntegrable : IntegrableOn
      (fun point : SpatialPoint =>
        fderiv ℝ (fun value : ℝ => function (value • point)) radius)
      (Metric.sphere (0 : SpatialPoint) 1) unitSphereAreaInSpace :=
    hderivativeContinuous.integrableOn_compact (isCompact_sphere (0 : SpatialPoint) 1)
  have hcoefficient :
      (∫ point in Metric.sphere (0 : SpatialPoint) 1,
        fderiv ℝ (fun value : ℝ => function (value • point)) radius
          ∂unitSphereAreaInSpace) 1 =
      ∫ direction : SpatialUnitSphere,
        radialDerivative function (radius • (direction : SpatialPoint)) ∂unitSphereArea := by
    rw [ContinuousLinearMap.integral_apply hderivativeIntegrable]
    calc
      _ = ∫ point in Metric.sphere (0 : SpatialPoint) 1,
          radialDerivative function (radius • point) ∂unitSphereAreaInSpace := by
        apply setIntegral_congr_fun (Metric.isClosed_sphere (x := (0 : SpatialPoint))
          (ε := 1)).measurableSet
        intro point hpoint
        have hnorm : ‖radius • point‖ = radius :=
          norm_coordinateSpherePoint hradiusPositive.le ⟨point, hpoint⟩
        have hchain := ((hsmooth (radius • point) (by rwa [hnorm])).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt radius
            ((hasDerivAt_id radius).smul_const point)
        calc
          _ = deriv (fun value : ℝ => function (value • point)) radius := rfl
          _ = fderiv ℝ function (radius • point) point := by
            simpa only [Function.comp_def, id_eq, one_smul] using hchain.deriv
          _ = radialDerivative function (radius • point) :=
            (radialDerivative_smul_eq_fderiv function hradiusPositive ⟨point, hpoint⟩).symm
      _ = _ := integral_unitSphereAreaInSpace _
  have hprofile :
      (fun value : ℝ => ∫ point in Metric.sphere (0 : SpatialPoint) 1,
        function (value • point) ∂unitSphereAreaInSpace) =
      unitSphereIntegral function := by
    funext value
    exact integral_unitSphereAreaInSpace _
  have hscalar := hderivative.hasDerivAt
  rw [hprofile, hcoefficient] at hscalar
  convert hscalar using 1
  unfold coordinateSphereIntegral
  field_simp [hradiusPositive.ne']
  <;> ring

theorem unitSphereIntegral_tendsto_zero {function : SpatialPoint → ℝ}
    (hlimit : Tendsto function (cocompact SpatialPoint) (𝓝 0)) :
    Tendsto (unitSphereIntegral function) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro epsilon hepsilon
  have hsmall : 0 < epsilon / (2 * (4 * Real.pi)) := by positivity
  have hbound : ∀ᶠ point in cocompact SpatialPoint,
      ‖function point‖ < epsilon / (2 * (4 * Real.pi)) := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hlimit) _ hsmall
  obtain ⟨boundRadius, hboundRadius⟩ :=
    Metric.closedBall_compl_subset_of_mem_cocompact hbound (0 : SpatialPoint)
  refine ⟨max 1 boundRadius + 1, ?_⟩
  intro radius hradius
  have hradiusPositive : 0 < radius := by
    have := le_max_left (1 : ℝ) boundRadius
    linarith
  have hsphereBound : ∀ direction : SpatialUnitSphere,
      ‖function (radius • (direction : SpatialPoint))‖ ≤
        epsilon / (2 * (4 * Real.pi)) := by
    intro direction
    apply le_of_lt
    apply hboundRadius
    change ¬ dist (radius • (direction : SpatialPoint)) 0 ≤ boundRadius
    rw [dist_zero_right, norm_coordinateSpherePoint hradiusPositive.le]
    have := le_max_right (1 : ℝ) boundRadius
    linarith
  have hintegral := norm_integral_le_of_norm_le_const (μ := unitSphereArea)
    (Filter.Eventually.of_forall hsphereBound)
  rw [unitSphereArea_total_real] at hintegral
  rw [dist_zero_right]
  change ‖∫ direction : SpatialUnitSphere,
    function (radius • (direction : SpatialPoint)) ∂unitSphereArea‖ < epsilon
  apply hintegral.trans_lt
  have hcancel : epsilon / (2 * (4 * Real.pi)) * (4 * Real.pi) = epsilon / 2 := by
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hcancel]
  linarith

theorem inverse_radius_le_unitSphereIntegral {function : SpatialPoint → ℝ}
    {innerRadius radius constant : ℝ} (hinnerRadius : 0 < innerRadius)
    (hsmooth : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      ContDiffAt ℝ ∞ function point)
    (hlower : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      constant / ‖point‖ ≤ function point)
    (hradius : innerRadius < radius) :
    4 * Real.pi * constant / radius ≤ unitSphereIntegral function radius := by
  have hradiusPositive : 0 < radius := hinnerRadius.trans hradius
  have hcontinuous : ContinuousOn function {point : SpatialPoint | innerRadius < ‖point‖} :=
    fun point hpoint => (hsmooth point hpoint).continuousAt.continuousWithinAt
  have hintegrable := integrable_on_coordinateSphere hcontinuous hradiusPositive hradius
  have hintegral := integral_mono_ae (μ := unitSphereArea)
    (integrable_const (constant / radius)) hintegrable
    (Filter.Eventually.of_forall fun direction : SpatialUnitSphere => by
      simpa only [norm_coordinateSpherePoint hradiusPositive.le] using
        hlower (radius • (direction : SpatialPoint)) (by
          rwa [norm_coordinateSpherePoint hradiusPositive.le]))
  rw [integral_const, unitSphereArea_total_real, smul_eq_mul] at hintegral
  change 4 * Real.pi * constant / radius ≤
    ∫ direction : SpatialUnitSphere,
      function (radius • (direction : SpatialPoint)) ∂unitSphereArea
  calc
    _ = (4 * Real.pi) * (constant / radius) := by ring
    _ ≤ _ := hintegral

private theorem radialFluxLimit_le_of_profile {profile flux : ℝ → ℝ}
    {innerRadius bound limit : ℝ} (hinnerRadius : 0 < innerRadius)
    (hderivative : ∀ radius : ℝ, innerRadius < radius →
      HasDerivAt profile (flux radius / radius ^ 2) radius)
    (hprofileLimit : Tendsto profile atTop (𝓝 0))
    (hlower : ∀ radius : ℝ, innerRadius < radius → bound / radius ≤ profile radius)
    (hfluxLimit : Tendsto flux atTop (𝓝 limit)) :
    limit ≤ -bound := by
  by_contra hnot
  have hlarge : -bound < limit := lt_of_not_ge hnot
  let comparison := (-bound + limit) / 2
  have hcomparisonLimit : comparison < limit := by dsimp [comparison]; linarith
  have hcomparisonBound : -bound < comparison := by dsimp [comparison]; linarith
  have hfluxEventually : ∀ᶠ radius in atTop, comparison ≤ flux radius :=
    (hfluxLimit.eventually (lt_mem_nhds hcomparisonLimit)).mono fun _ h => h.le
  obtain ⟨fluxRadius, hfluxRadius⟩ := eventually_atTop.mp hfluxEventually
  let threshold := max innerRadius fluxRadius
  have hthresholdPositive : 0 < threshold :=
    hinnerRadius.trans_le (le_max_left _ _)
  have hcomparisonDerivative (radius : ℝ) (hradius : threshold < radius) :
      HasDerivAt (fun value : ℝ => profile value + comparison / value)
        ((flux radius - comparison) / radius ^ 2) radius := by
    have hradiusPositive : 0 < radius := hthresholdPositive.trans hradius
    have h := (hderivative radius ((le_max_left _ _).trans_lt hradius)).add
      ((hasDerivAt_inv hradiusPositive.ne').const_mul comparison)
    convert h using 1
    · funext value
      simp only [div_eq_mul_inv, Pi.add_apply]
    · ring
  have hmonotone : MonotoneOn (fun value : ℝ => profile value + comparison / value)
      (Ioi threshold) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi threshold)
      (f' := fun radius => (flux radius - comparison) / radius ^ 2)
    · intro radius hradius
      exact (hcomparisonDerivative radius hradius).continuousAt.continuousWithinAt
    · intro radius hradius
      exact (hcomparisonDerivative radius (by simpa using hradius)).hasDerivWithinAt
    · intro radius hradius
      have hradius' : threshold < radius := by simpa using hradius
      exact div_nonneg (sub_nonneg.mpr (hfluxRadius radius
        ((le_max_right _ _).trans hradius'.le))) (sq_nonneg radius)
  have hcomparisonZero :
      Tendsto (fun value : ℝ => profile value + comparison / value) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_add] using
      hprofileLimit.add (tendsto_inv_atTop_zero.const_mul comparison)
  let radius := threshold + 1
  have hradius : threshold < radius := by dsimp [radius]; linarith
  have hradiusPositive : 0 < radius := hthresholdPositive.trans hradius
  have hcomparisonNonpositive : profile radius + comparison / radius ≤ 0 := by
    apply ge_of_tendsto hcomparisonZero
    filter_upwards [eventually_ge_atTop radius] with value hvalue
    exact hmonotone hradius (hradius.trans_le hvalue) hvalue
  have hlowerRadius := hlower radius ((le_max_left _ _).trans_lt hradius)
  have hcombined : (bound + comparison) / radius ≤ 0 := by
    rw [add_div]
    exact (add_le_add_left hlowerRadius (comparison / radius)).trans hcomparisonNonpositive
  have hboundComparison : bound + comparison ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hradiusPositive).mp hcombined
  linarith

theorem radialFluxLimit_le_of_inverse_radius_lower_bound
    {function : SpatialPoint → ℝ} {innerRadius constant limit : ℝ}
    (hinnerRadius : 0 < innerRadius)
    (hsmooth : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      ContDiffAt ℝ ∞ function point)
    (hlimit : Tendsto function (cocompact SpatialPoint) (𝓝 0))
    (hlower : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      constant / ‖point‖ ≤ function point)
    (hfluxLimit : Tendsto
      (fun radius => coordinateSphereIntegral radius (radialDerivative function))
      atTop (𝓝 limit)) :
    limit ≤ -(4 * Real.pi * constant) := by
  apply radialFluxLimit_le_of_profile hinnerRadius
    (profile := unitSphereIntegral function)
    (flux := fun radius => coordinateSphereIntegral radius (radialDerivative function))
  · exact fun radius hradius => hasDerivAt_unitSphereIntegral hinnerRadius.le hsmooth hradius
  · exact unitSphereIntegral_tendsto_zero hlimit
  · exact fun radius hradius =>
      inverse_radius_le_unitSphereIntegral hinnerRadius hsmooth hlower hradius
  · exact hfluxLimit

theorem radialFluxLimit_neg_of_inverse_radius_lower_bound
    {function : SpatialPoint → ℝ} {innerRadius constant limit : ℝ}
    (hinnerRadius : 0 < innerRadius) (hconstant : 0 < constant)
    (hsmooth : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      ContDiffAt ℝ ∞ function point)
    (hlimit : Tendsto function (cocompact SpatialPoint) (𝓝 0))
    (hlower : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      constant / ‖point‖ ≤ function point)
    (hfluxLimit : Tendsto
      (fun radius => coordinateSphereIntegral radius (radialDerivative function))
      atTop (𝓝 limit)) :
    limit ≤ -(4 * Real.pi * constant) ∧ limit < 0 := by
  have hbound := radialFluxLimit_le_of_inverse_radius_lower_bound
    hinnerRadius hsmooth hlimit hlower hfluxLimit
  exact ⟨hbound, hbound.trans_lt
    (neg_lt_zero.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hconstant))⟩

theorem radialFluxLimit_neg_of_inverse_radius_rpow_lower_bound
    {function : SpatialPoint → ℝ} {innerRadius constant limit : ℝ}
    (hinnerRadius : 0 < innerRadius) (hconstant : 0 < constant)
    (hsmooth : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      ContDiffAt ℝ ∞ function point)
    (hlimit : Tendsto function (cocompact SpatialPoint) (𝓝 0))
    (hlower : ∀ point : SpatialPoint, innerRadius < ‖point‖ →
      constant * ‖point‖ ^ (-1 : ℝ) ≤ function point)
    (hfluxLimit : Tendsto
      (fun radius => coordinateSphereIntegral radius (radialDerivative function))
      atTop (𝓝 limit)) :
    limit ≤ -(4 * Real.pi * constant) ∧ limit < 0 := by
  apply radialFluxLimit_neg_of_inverse_radius_lower_bound
    hinnerRadius hconstant hsmooth hlimit _ hfluxLimit
  intro point hpoint
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hlower point hpoint

end

end JSPPenrose
