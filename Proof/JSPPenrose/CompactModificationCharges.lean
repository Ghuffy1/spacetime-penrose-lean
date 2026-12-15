module

public import JSPPenrose.ADMFlux
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
Exact agreement outside a coordinate ball preserves differentiated decay
and the actual ADM energy and momentum limits.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem coordinate_tail_germ {F : Type*} {first second : SpatialPoint → F}
    (radius : ℝ) (hequal : ∀ point, radius < ‖point‖ → first point = second point)
    {point : SpatialPoint} (hpoint : radius < ‖point‖) :
    first =ᶠ[𝓝 point] second := by
  have hopen : IsOpen {other : SpatialPoint | radius < ‖other‖} :=
    isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hpoint] with other hother
  exact hequal other hother

theorem tensorDecay_of_coordinate_tail_eq {first second : TensorField}
    {order : ℕ} {rate radius : ℝ}
    (hequal : ∀ point, radius < ‖point‖ → first point = second point)
    (hdecay : TensorDecay order rate second) : TensorDecay order rate first := by
  obtain ⟨constant, hconstant, oldRadius, holdRadius, hbound⟩ := hdecay
  refine ⟨constant, hconstant, max oldRadius radius,
    lt_of_lt_of_le holdRadius (le_max_left _ _), ?_⟩
  intro derivativeOrder horder point hpoint
  have htail : radius < ‖point‖ := lt_of_le_of_lt (le_max_right _ _) hpoint
  have hgerm := coordinate_tail_germ radius hequal htail
  have hderivative := (hgerm.iteratedFDeriv ℝ derivativeOrder).self_of_nhds
  rw [hderivative]
  exact hbound derivativeOrder horder point (lt_of_le_of_lt (le_max_left _ _) hpoint)

theorem energyFluxIntegrand_eq_of_germ {first second : TensorField}
    {point : SpatialPoint} (hgerm : first =ᶠ[𝓝 point] second) :
    energyFluxIntegrand first point = energyFluxIntegrand second point := by
  unfold energyFluxIntegrand
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  have hentry (firstIndex secondIndex : SpatialIndex) :
      (fun other => first other firstIndex secondIndex) =ᶠ[𝓝 point]
        (fun other => second other firstIndex secondIndex) :=
    hgerm.mono (fun _ h => congrArg (fun matrix : CovariantTensor => matrix firstIndex secondIndex) h)
  have hfirst := (hentry row column).fderiv_eq (𝕜 := ℝ)
  have hsecond := (hentry column column).fderiv_eq (𝕜 := ℝ)
  simp only [partialDerivative, hfirst, hsecond]

theorem momentumFluxIntegrand_eq_of_values
    {firstMetric secondMetric firstTensor secondTensor : TensorField}
    {point : SpatialPoint} (hmetric : firstMetric point = secondMetric point)
    (htensor : firstTensor point = secondTensor point) (index : SpatialIndex) :
    momentumFluxIntegrand firstMetric firstTensor index point =
      momentumFluxIntegrand secondMetric secondTensor index point := by
  simp only [momentumFluxIntegrand, tensorTrace, hmetric, htensor]

theorem admFluxes_eq_on_coordinate_tail
    {firstMetric secondMetric firstTensor secondTensor : TensorField}
    (radius : ℝ)
    (hmetric : ∀ point, radius < ‖point‖ → firstMetric point = secondMetric point)
    (htensor : ∀ point, radius < ‖point‖ → firstTensor point = secondTensor point)
    {sphereRadius : ℝ} (hpositive : 0 < sphereRadius) (hlarge : radius < sphereRadius) :
    admEnergyFlux firstMetric sphereRadius = admEnergyFlux secondMetric sphereRadius ∧
      ∀ index, admMomentumFlux firstMetric firstTensor index sphereRadius =
        admMomentumFlux secondMetric secondTensor index sphereRadius := by
  have hnorm (direction : SpatialUnitSphere) :
      ‖sphereRadius • (direction : SpatialPoint)‖ = sphereRadius := by
    have hdirection : ‖(direction : SpatialPoint)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using direction.property
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpositive, hdirection, mul_one]
  have henergy :
      (fun direction : SpatialUnitSphere => energyFluxIntegrand firstMetric
        (sphereRadius • (direction : SpatialPoint))) =
      (fun direction : SpatialUnitSphere => energyFluxIntegrand secondMetric
        (sphereRadius • (direction : SpatialPoint))) := by
    funext direction
    apply energyFluxIntegrand_eq_of_germ
    apply coordinate_tail_germ radius hmetric
    rwa [hnorm]
  constructor
  · simp only [admEnergyFlux, coordinateSphereIntegral, henergy]
  · intro index
    have hmomentum :
        (fun direction : SpatialUnitSphere => momentumFluxIntegrand firstMetric firstTensor index
          (sphereRadius • (direction : SpatialPoint))) =
        (fun direction : SpatialUnitSphere => momentumFluxIntegrand secondMetric secondTensor index
          (sphereRadius • (direction : SpatialPoint))) := by
      funext direction
      apply momentumFluxIntegrand_eq_of_values
      · exact hmetric _ (by rwa [hnorm])
      · exact htensor _ (by rwa [hnorm])
    simp only [admMomentumFlux, coordinateSphereIntegral, hmomentum]

namespace ADMCharges

def ofCoordinateTailEq {firstMetric secondMetric firstTensor secondTensor : TensorField}
    (original : ADMCharges secondMetric secondTensor) (radius : ℝ)
    (hmetric : ∀ point, radius < ‖point‖ → firstMetric point = secondMetric point)
    (htensor : ∀ point, radius < ‖point‖ → firstTensor point = secondTensor point) :
    ADMCharges firstMetric firstTensor where
  energy := original.energy
  momentum := original.momentum
  energy_limit := by
    apply original.energy_limit.congr'
    filter_upwards [eventually_gt_atTop (max radius 0)] with sphereRadius hlarge
    exact (admFluxes_eq_on_coordinate_tail radius hmetric htensor
      (lt_of_le_of_lt (le_max_right _ _) hlarge)
      (lt_of_le_of_lt (le_max_left _ _) hlarge)).1.symm
  momentum_limit index := by
    apply (original.momentum_limit index).congr'
    filter_upwards [eventually_gt_atTop (max radius 0)] with sphereRadius hlarge
    exact ((admFluxes_eq_on_coordinate_tail radius hmetric htensor
      (lt_of_le_of_lt (le_max_right _ _) hlarge)
      (lt_of_le_of_lt (le_max_left _ _) hlarge)).2 index).symm

theorem ofCoordinateTailEq_mass {firstMetric secondMetric firstTensor secondTensor : TensorField}
    (original : ADMCharges secondMetric secondTensor) (radius : ℝ)
    (hmetric : ∀ point, radius < ‖point‖ → firstMetric point = secondMetric point)
    (htensor : ∀ point, radius < ‖point‖ → firstTensor point = secondTensor point) :
    (original.ofCoordinateTailEq radius hmetric htensor).mass = original.mass := rfl

end ADMCharges

end

end JSPPenrose
