module

public import JSPPenrose.PointwiseFluxExistence

/-!
A positive lower energy bound suffices for the viscous principal map.
The same operator then has a Lipschitz inverse and a weak solution with
a bounded continuous source paired through the compact value map.
-/

@[expose] public section

namespace JSPPenrose.HilbertFlux

noncomputable section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

variable {X V H : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {measure : Measure X}

theorem principal_strongly_monotone_of_coercive_energy
    (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (energyConstant : ℝ)
    (henergy : ∀ function : H,
      energyConstant * ‖function‖ ^ 2 ≤ ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (viscosity capillarity : ℝ) (hviscosity : 0 ≤ viscosity) (hcapillarity : 0 ≤ capillarity)
    (first second : H) :
    (energyConstant * min viscosity capillarity) * ‖first - second‖ ^ 2 ≤
      inner ℝ (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
        principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second)
          (first - second) := by
  have hflux := SpatialL2Flux.lift_monotone flux hcontinuous constant hlipschitz hzero
    hmonotone (gradient first) (gradient second)
  rw [← map_sub] at hflux
  have hgradient := mul_le_mul_of_nonneg_right (min_le_left viscosity capillarity)
    (sq_nonneg ‖gradient (first - second)‖)
  have hvalue := mul_le_mul_of_nonneg_right (min_le_right viscosity capillarity)
    (sq_nonneg ‖value (first - second)‖)
  have hgradientPair : inner ℝ (gradient first) (gradient (first - second)) -
      inner ℝ (gradient second) (gradient (first - second)) = ‖gradient (first - second)‖ ^ 2 := by
    rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
  have hvaluePair : inner ℝ (value first) (value (first - second)) -
      inner ℝ (value second) (value (first - second)) = ‖value (first - second)‖ ^ 2 := by
    rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
  have hfluxPair :
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first))
          (gradient (first - second)) -
        inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) =
        inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first) -
          SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) := by rw [inner_sub_left]
  have hpair :
      inner ℝ (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
        principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second)
          (first - second) =
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first) -
        SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) + viscosity * ‖gradient (first - second)‖ ^ 2 +
            capillarity * ‖value (first - second)‖ ^ 2 := by
    rw [inner_sub_left, principal_pairing, principal_pairing]
    calc
      _ = (inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first))
              (gradient (first - second)) -
            inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
              (gradient (first - second))) +
          viscosity * (inner ℝ (gradient first) (gradient (first - second)) -
            inner ℝ (gradient second) (gradient (first - second))) +
          capillarity * (inner ℝ (value first) (value (first - second)) -
            inner ℝ (value second) (value (first - second))) := by ring
      _ = _ := by rw [hfluxPair, hgradientPair, hvaluePair]
  have henergyScaled := mul_le_mul_of_nonneg_left (henergy (first - second))
    (le_min hviscosity hcapillarity)
  rw [hpair]
  calc
    (energyConstant * min viscosity capillarity) * ‖first - second‖ ^ 2 =
        min viscosity capillarity * (energyConstant * ‖first - second‖ ^ 2) := by ring
    _ ≤ min viscosity capillarity * (‖gradient (first - second)‖ ^ 2 + ‖value (first - second)‖ ^ 2) :=
      henergyScaled
    _ ≤ viscosity * ‖gradient (first - second)‖ ^ 2 + capillarity * ‖value (first - second)‖ ^ 2 := by
      nlinarith only [hgradient, hvalue]
    _ ≤ _ := by linarith only [hflux]

theorem exists_principal_inverse_of_coercive_energy
    (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (energyConstant : ℝ) (henergyConstant : 0 < energyConstant)
    (henergy : ∀ function : H,
      energyConstant * ‖function‖ ^ 2 ≤ ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ inverse : H → H,
      (∀ source, principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity
        (inverse source) = source) ∧
      (∀ function, inverse (principal flux hcontinuous constant hlipschitz hzero gradient value
        viscosity capillarity function) = function) ∧
      LipschitzWith (NNReal.mk (energyConstant * min viscosity capillarity)⁻¹
        (inv_pos.mpr (mul_pos henergyConstant (lt_min hviscosity hcapillarity))).le) inverse := by
  exact exists_lipschitz_inverse_of_stronglyMonotone
    (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)
    (energyConstant * min viscosity capillarity)
    ((constant + |viscosity|) * ‖gradient.adjoint‖ * ‖gradient‖ +
      |capillarity| * ‖value.adjoint‖ * ‖value‖)
    (mul_pos henergyConstant (lt_min hviscosity hcapillarity)) (by positivity)
    (principal_strongly_monotone_of_coercive_energy flux hcontinuous constant hlipschitz hzero hmonotone
      gradient value energyConstant henergy viscosity capillarity hviscosity.le hcapillarity.le)
    (principal_lipschitz_bound flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)

theorem exists_weak_solution_of_coercive_energy
    (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (energyConstant : ℝ) (henergyConstant : 0 < energyConstant)
    (henergy : ∀ function : H,
      energyConstant * ‖function‖ ^ 2 ≤ ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (hcompact : IsCompactOperator value)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity)
    (source : H → Lp ℝ 2 measure) (hsource : Continuous source)
    (bound : ℝ) (hbound : 0 ≤ bound) (hsourceBound : ∀ function, ‖source function‖ ≤ bound) :
    ∃ function : H, ∀ test : H,
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient function)) (gradient test) +
        viscosity * inner ℝ (gradient function) (gradient test) +
        capillarity * inner ℝ (value function) (value test) = inner ℝ (source function) (value test) := by
  obtain ⟨function, hfunction⟩ := exists_monotone_principal_with_compact_source
    (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)
    (energyConstant * min viscosity capillarity)
    ((constant + |viscosity|) * ‖gradient.adjoint‖ * ‖gradient‖ +
      |capillarity| * ‖value.adjoint‖ * ‖value‖)
    (mul_pos henergyConstant (lt_min hviscosity hcapillarity)) (by positivity)
    (principal_strongly_monotone_of_coercive_energy flux hcontinuous constant hlipschitz hzero hmonotone
      gradient value energyConstant henergy viscosity capillarity hviscosity.le hcapillarity.le)
    (principal_lipschitz_bound flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity)
    value hcompact source hsource bound hbound hsourceBound
  exact ⟨function, fun test => by simpa only [principal_pairing] using hfunction test⟩

theorem exists_pointwise_source_solution_of_coercive_energy [IsFiniteMeasure measure]
    (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (energyConstant : ℝ) (henergyConstant : 0 < energyConstant)
    (henergy : ∀ function : H,
      energyConstant * ‖function‖ ^ 2 ≤ ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (hcompact : IsCompactOperator value)
    (sourceArgument : H →L[ℝ] Lp V 2 measure)
    (source : X → V → ℝ) (hsource : Continuous (fun pair : X × V => source pair.1 pair.2))
    (bound : ℝ) (hbound : 0 ≤ bound) (hsourceBound : ∀ point vector, |source point vector| ≤ bound)
    (viscosity capillarity : ℝ) (hviscosity : 0 < viscosity) (hcapillarity : 0 < capillarity) :
    ∃ function : H, ∀ test : H,
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient function)) (gradient test) +
        viscosity * inner ℝ (gradient function) (gradient test) +
        capillarity * inner ℝ (value function) (value test) =
      inner ℝ (BoundedL2Superposition.lift source hsource bound hsourceBound (sourceArgument function))
        (value test) := by
  let sourceMap : H → Lp ℝ 2 measure := fun function =>
    BoundedL2Superposition.lift source hsource bound hsourceBound (sourceArgument function)
  have hsourceMap : Continuous sourceMap :=
    (BoundedL2Superposition.lift_continuous source hsource bound hbound hsourceBound).comp
      sourceArgument.continuous
  obtain ⟨normBound, hnormBound, hnorm⟩ :=
    BoundedL2Superposition.exists_lift_norm_bound (measure := measure) source hsource bound hbound hsourceBound
  exact exists_weak_solution_of_coercive_energy flux hcontinuous constant hlipschitz hzero hmonotone
    gradient value energyConstant henergyConstant henergy hcompact viscosity capillarity
    hviscosity hcapillarity sourceMap hsourceMap normBound hnormBound
    (fun function => hnorm (sourceArgument function))

end

end JSPPenrose.HilbertFlux
