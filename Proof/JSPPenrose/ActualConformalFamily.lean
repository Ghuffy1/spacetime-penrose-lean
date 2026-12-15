module

public import JSPPenrose.ActualScalarSecondDerivativeDecay
public import JSPPenrose.ScalarNegativeFlux
public import JSPPenrose.ConformalFirstOrderCharges
public import JSPPenrose.ConformalPerturbationBoundary
public import JSPPenrose.ConformalPerturbationArea
public import JSPPenrose.ConformalConstraintIntegrability

/-!
One actual scalar supplies second-order asymptotic decay, a negative
radial flux, and the complete affine conformal family. The family uses
one componentwise boundary sign assignment and one ADM energy slope.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_second_order_scalar_with_negative_flux
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      ∃ direction : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction ∧
        (∀ point, 0 < direction point) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) direction point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto direction (cocompact M) (𝓝 0) ∧
        LocalScalarWeakEquations data direction coefficients.drift
          coefficients.regularizer coefficients.forcing ∧
        (∀ point, data.laplacian direction point + data.regularizedLaplacianSource direction
          coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
        DerivativeDecay 2 1 (direction ∘ endChart.chart.symm) ∧
        ∃ radialFlux < (0 : ℝ),
          Tendsto (endChart.laplacianFlux data direction) atTop (𝓝 radialFlux) ∧
          Tendsto (fun radius => coordinateSphereIntegral radius
            (radialDerivative (direction ∘ endChart.chart.symm))) atTop (𝓝 radialFlux) := by
  obtain ⟨coefficients, direction, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hsecond⟩ :=
      endChart.exists_positive_smooth_scalar_with_second_derivative_decay data hdecay hcore
  have hfirst : DerivativeDecay 1 1 (direction ∘ endChart.chart.symm) :=
    hsecond.mono_order (by norm_num)
  obtain ⟨radialFlux, hnegative, hweighted, hradial⟩ :=
    coefficients.exists_negative_flux_limits_of_positive_solution hdecay hcore
      direction hsmooth hpositive hfirst hequation
  exact ⟨coefficients, direction, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hsecond, radialFlux, hnegative, hweighted, hradial⟩

theorem exists_actual_conformal_family
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hconstraints : data.HasIntegrableConstraints)
    (hdominant : data.SatisfiesDominantEnergyCondition)
    (hmarginal : data.HasMarginalBoundary) (hcomplete : data.IsComplete) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      ∃ direction : M → ℝ,
        ∃ hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction,
          ∃ hnonnegative : ∀ point, 0 ≤ direction point,
            (∀ point, 0 < direction point) ∧
            (∀ point : BoundaryPoint M,
              mvfderiv (I := 𝓡∂ 3) direction point.val
                (data.boundaryUnitNormal.value point) = -1) ∧
            Tendsto direction (cocompact M) (𝓝 0) ∧
            LocalScalarWeakEquations data direction coefficients.drift
              coefficients.regularizer coefficients.forcing ∧
            (∀ point, data.laplacian direction point + data.regularizedLaplacianSource direction
              coefficients.drift coefficients.regularizer coefficients.forcing point = 0) ∧
            DerivativeDecay 2 1 (direction ∘ endChart.chart.symm) ∧
            ∃ radialFlux < (0 : ℝ),
              Tendsto (endChart.laplacianFlux data direction) atTop (𝓝 radialFlux) ∧
              Tendsto (fun radius => coordinateSphereIntegral radius
                (radialDerivative (direction ∘ endChart.chart.symm))) atTop (𝓝 radialFlux) ∧
              ∃ slope > (0 : ℝ), slope = -radialFlux / (2 * Real.pi) ∧
                ∃ signs : ConnectedComponents (BoundaryPoint M) → HorizonSign,
                  (∀ point : BoundaryPoint M,
                    data.boundaryUnitNormal.nullExpansion
                      (signs (ConnectedComponents.mk point)) point = 0) ∧
                  ∃ bound > (0 : ℝ), (∀ point, direction point ≤ bound) ∧
                    let family := fun parameter : ℝ≥0 =>
                      data.conformalPerturbation direction hsmooth hnonnegative
                        parameter parameter.property
                    (∀ parameter : ℝ≥0,
                      (family parameter).IsComplete ∧
                      endChart.HasRequiredDecay (family parameter) ∧
                      (family parameter).HasIntegrableConstraints) ∧
                    (∀ parameter : ℝ≥0, 0 < (parameter : ℝ) →
                      (∀ point,
                        Real.sqrt ((family parameter).intrinsicMomentumNormSq point) <
                          (family parameter).intrinsicEnergyDensity point) ∧
                      (∀ point : BoundaryPoint M,
                        (family parameter).boundaryUnitNormal.nullExpansion
                          (signs (ConnectedComponents.mk point)) point < 0)) ∧
                    (∀ parameter : ℝ≥0,
                      data.minimumSmoothEnclosingArea ≤ (family parameter).minimumSmoothEnclosingArea ∧
                      (family parameter).minimumSmoothEnclosingArea ≤
                        (1 + (parameter : ℝ) * bound) ^ 4 * data.minimumSmoothEnclosingArea) ∧
                    Tendsto (fun parameter : ℝ≥0 => (family parameter).minimumSmoothEnclosingArea)
                      (𝓝 0) (𝓝 data.minimumSmoothEnclosingArea) ∧
                    ∃ original : ADMCharges (endChart.metricInCoordinates data)
                        (endChart.tensorInCoordinates data),
                      ∃ charges : ∀ parameter : ℝ≥0,
                        ADMCharges (endChart.metricInCoordinates (family parameter))
                          (endChart.tensorInCoordinates (family parameter)),
                        (∀ parameter : ℝ≥0,
                          (charges parameter).energy = original.energy + (parameter : ℝ) * slope ∧
                          (charges parameter).momentum = original.momentum) ∧
                        (∀ parameter : ℝ≥0, 0 < (parameter : ℝ) →
                          original.energy < (charges parameter).energy) ∧
                        Tendsto (fun parameter : ℝ≥0 => (charges parameter).energy)
                          (𝓝 0) (𝓝 original.energy) := by
  classical
  obtain ⟨coefficients, direction, hsmooth, hpositive, hneumann, hlimit,
    hweak, hequation, hsecond, radialFlux, hnegative, hweighted, hradial⟩ :=
      endChart.exists_second_order_scalar_with_negative_flux data hdecay hcore
  have hnonnegative : ∀ point, 0 ≤ direction point := fun point => (hpositive point).le
  have hfirst : DerivativeDecay 1 1 (direction ∘ endChart.chart.symm) :=
    hsecond.mono_order (by norm_num)
  let slope := -radialFlux / (2 * Real.pi)
  have hslope : 0 < slope := div_pos (neg_pos.mpr hnegative) (by positivity)
  obtain ⟨signs, hsigns⟩ := (data.hasMarginalBoundary_iff_exists_signs).mp hmarginal
  obtain ⟨bound, hbound, hupper⟩ :=
    exists_positive_upperBound_of_tendsto_zero direction hsmooth.continuous hlimit
  let family := fun parameter : ℝ≥0 =>
    data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property
  have hgeometry (parameter : ℝ≥0) :
      (family parameter).IsComplete ∧ endChart.HasRequiredDecay (family parameter) ∧
        (family parameter).HasIntegrableConstraints := by
    refine ⟨data.isComplete_conformalPerturbation direction hsmooth hnonnegative
      parameter parameter.property hcomplete, ?_, ?_⟩
    · exact endChart.hasRequiredDecay_conformalPerturbation data direction hsmooth hnonnegative
        parameter parameter.property hdecay 1 (by norm_num) hsecond
    · exact coefficients.conformalPerturbation_hasIntegrableConstraints hdecay hcore
        hconstraints hdominant direction hsmooth hnonnegative hsecond hequation
        parameter parameter.property
  have hstrict (parameter : ℝ≥0) (hparameter : 0 < (parameter : ℝ)) :
      (∀ point, Real.sqrt ((family parameter).intrinsicMomentumNormSq point) <
        (family parameter).intrinsicEnergyDensity point) ∧
      (∀ point : BoundaryPoint M, (family parameter).boundaryUnitNormal.nullExpansion
        (signs (ConnectedComponents.mk point)) point < 0) := by
    constructor
    · exact coefficients.strictDominantEnergy direction hsmooth hnonnegative hequation
        hdominant parameter hparameter
    · intro point
      exact data.conformalPerturbation_boundaryExpansion_neg direction hsmooth hnonnegative
        parameter hparameter (signs (ConnectedComponents.mk point)) point
        (le_of_eq (hsigns point)) (by rw [hneumann point]; norm_num)
  have hareabounds (parameter : ℝ≥0) :
      data.minimumSmoothEnclosingArea ≤ (family parameter).minimumSmoothEnclosingArea ∧
        (family parameter).minimumSmoothEnclosingArea ≤
          (1 + (parameter : ℝ) * bound) ^ 4 * data.minimumSmoothEnclosingArea :=
    data.conformalPerturbation_minimumArea_bounds direction hsmooth hnonnegative
      bound hbound.le hupper parameter parameter.property
  have harealimit :
      Tendsto (fun parameter : ℝ≥0 => (family parameter).minimumSmoothEnclosingArea)
        (𝓝 0) (𝓝 data.minimumSmoothEnclosingArea) :=
    data.conformalPerturbation_minimumArea_tendsto direction hsmooth hnonnegative
      bound hbound.le hupper
  obtain ⟨original⟩ := endChart.nonempty_admCharges data hdecay hconstraints
  have hcharges (parameter : ℝ≥0) :
      ∃ transformed : ADMCharges (endChart.metricInCoordinates (family parameter))
          (endChart.tensorInCoordinates (family parameter)),
        transformed.energy = original.energy + (parameter : ℝ) * slope ∧
          transformed.momentum = original.momentum := by
    obtain ⟨transformed, henergy, hmomentum⟩ :=
      endChart.exists_conformalPerturbation_admCharges_of_first_order_decay data direction
        hsmooth hnonnegative parameter parameter.property hdecay 1 (by norm_num)
        hfirst original radialFlux hradial
    refine ⟨transformed, ?_, hmomentum⟩
    rw [henergy]
    dsimp only [slope]
    ring
  choose charges hchargeEnergy hchargeMomentum using hcharges
  have henergyStrict (parameter : ℝ≥0) (hparameter : 0 < (parameter : ℝ)) :
      original.energy < (charges parameter).energy := by
    rw [hchargeEnergy parameter]
    exact lt_add_of_pos_right _ (mul_pos hparameter hslope)
  have henergyLimit : Tendsto (fun parameter : ℝ≥0 => (charges parameter).energy)
      (𝓝 0) (𝓝 original.energy) := by
    have hcontinuous : Continuous (fun parameter : ℝ≥0 => original.energy + (parameter : ℝ) * slope) := by
      fun_prop
    have hlimit' := hcontinuous.tendsto 0
    simp only [NNReal.coe_zero, zero_mul, add_zero] at hlimit'
    apply hlimit'.congr
    intro parameter
    exact (hchargeEnergy parameter).symm
  refine ⟨coefficients, direction, hsmooth, hnonnegative, hpositive, hneumann, hlimit,
    hweak, hequation, hsecond, radialFlux, hnegative, hweighted, hradial,
    slope, hslope, rfl, signs, hsigns, bound, hbound, hupper, ?_⟩
  exact ⟨hgeometry, hstrict, hareabounds, harealimit, original, charges,
    fun parameter => ⟨hchargeEnergy parameter, hchargeMomentum parameter⟩,
    henergyStrict, henergyLimit⟩

end

end JSPPenrose.AsymptoticEnd
