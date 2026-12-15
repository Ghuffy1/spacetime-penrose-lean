module

public import JSPPenrose.IntrinsicScalarComposition
public import JSPPenrose.MetricDivergenceProduct
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

/-!
The exponential transform of the actual divergence equation. The same
identity applies to both signs of the exponential parameter and retains
the drift cross term needed for natural-growth absorption.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def exponentialScalar (rate : ℝ) (function : M → ℝ) : M → ℝ :=
  fun point => Real.exp (rate * function point)

theorem exponentialScalar_smooth (rate : ℝ) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (exponentialScalar rate function) :=
  Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hfunction)

theorem exponentialScalar_derivative (rate : ℝ) (function : M → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (exponentialScalar rate function) point direction =
      rate * exponentialScalar rate function point *
        mvfderiv (I := 𝓡∂ 3) function point direction := by
  let outer : ℝ → ℝ := fun value => Real.exp (rate * value)
  have houter : HasDerivAt outer (rate * Real.exp (rate * function point)) (function point) := by
    simpa only [outer, id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id (function point)).const_mul rate).exp)
  change mvfderiv (I := 𝓡∂ 3) (outer ∘ function) point direction = _
  rw [mvfderiv_comp_apply point houter.differentiableAt.mdifferentiableAt hfunction direction,
    mvfderiv_eq_fderiv]
  change fderiv ℝ outer (function point)
    (mvfderiv (I := 𝓡∂ 3) function point direction) = _
  rw [fderiv_eq_deriv_mul, houter.deriv]
  rfl

theorem gradient_exponentialScalar (data : SmoothInitialData M) (rate : ℝ)
    (function : M → ℝ) {point : M}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.gradient (exponentialScalar rate function) point =
      (rate * exponentialScalar rate function point) • data.gradient function point := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro direction
  change data.metric.inner point (data.gradient (exponentialScalar rate function) point) direction =
    data.metric.inner point
      ((rate * exponentialScalar rate function point) • data.gradient function point) direction
  simp only [data.gradient_pairing, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact exponentialScalar_derivative rate function hfunction direction

theorem exponentialFlux_divergence (data : SmoothInitialData M) (rate : ℝ)
    (function : M → ℝ) (field : SpatialVectorField M) {point : M}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hfield : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point) :
    data.vectorDivergence ((fun other => rate * exponentialScalar rate function other) • field) point =
      rate * exponentialScalar rate function point * data.vectorDivergence field point +
        rate ^ 2 * exponentialScalar rate function point *
          data.metric.inner point (data.gradient function point) (field point) := by
  have hexponential := exponentialScalar_smooth rate function hfunction
  have hfactor : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => rate * exponentialScalar rate function other) point :=
    (contMDiffAt_const.mul (hexponential point)).mdifferentiableAt (by simp)
  have hexponentialDerivative := (hexponential point).mdifferentiableAt (by simp)
  rw [data.vectorDivergence_smul hfactor hfield,
    mvfderiv_fun_mul mdifferentiableAt_const hexponentialDerivative]
  simp only [mvfderiv_const, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.zero_apply, zero_mul, add_zero]
  rw [exponentialScalar_derivative rate function ((hfunction point).mdifferentiableAt (by simp)),
    ← data.gradient_pairing]
  ring

theorem negative_exponential_principal_divergence (data : SmoothInitialData M)
    (rate : ℝ) (function source : M → ℝ) (principal drift : SpatialVectorField M)
    {point : M} (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hprincipal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (principal other)) point)
    (hdrift : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun other => TotalSpace.mk' SpatialPoint other (drift other)) point)
    (hequation : data.vectorDivergence (principal + drift) point = source point) :
    -data.vectorDivergence ((fun other => rate * exponentialScalar rate function other) • principal) point =
      data.vectorDivergence ((fun other => rate * exponentialScalar rate function other) • drift) point -
        rate * exponentialScalar rate function point * source point -
          rate ^ 2 * exponentialScalar rate function point *
            (data.metric.inner point (data.gradient function point) (principal point) +
              data.metric.inner point (data.gradient function point) (drift point)) := by
  have hfirst := data.exponentialFlux_divergence rate function principal hfunction hprincipal
  have hsecond := data.exponentialFlux_divergence rate function drift hfunction hdrift
  have hsum := data.vectorDivergence_add hprincipal hdrift
  rw [hsum] at hequation
  have hscaled := congrArg (fun value : ℝ => rate * exponentialScalar rate function point * value)
    hequation
  nlinarith only [hfirst, hsecond, hscaled]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose

theorem natural_growth_exponential_remainder_bound
    {rate size weight source principalPair driftPair ellipticity driftBound
      sourceBound measureDensity : ℝ}
    (hweight : 0 ≤ weight) (hellipticity : 0 < ellipticity)
    (hsource : |source| ≤ sourceBound * (1 + size ^ 2) + measureDensity)
    (hprincipal : ellipticity * size ^ 2 ≤ principalPair)
    (hdrift : -driftBound * size ≤ driftPair)
    (hrate : 2 * sourceBound ≤ |rate| * ellipticity) :
    -rate * weight * source - rate ^ 2 * weight * (principalPair + driftPair) ≤
      weight * (|rate| * (sourceBound + measureDensity) +
        rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) := by
  have hsourceTerm : -rate * source ≤
      |rate| * (sourceBound * (1 + size ^ 2) + measureDensity) := by
    calc
      -rate * source = -(rate * source) := by ring
      _ ≤ |rate * source| := neg_le_abs _
      _ = |rate| * |source| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsource (abs_nonneg _)
  have hpair : ellipticity * size ^ 2 - driftBound * size ≤ principalPair + driftPair := by
    linarith only [hprincipal, hdrift]
  have hpairScaled := mul_le_mul_of_nonneg_left hpair (sq_nonneg rate)
  have hyoung : driftBound * size ≤ ellipticity / 2 * size ^ 2 +
      driftBound ^ 2 / (2 * ellipticity) := by
    have hdenominator : 0 < 2 * ellipticity := by positivity
    apply (mul_le_mul_iff_right₀ hdenominator).mp
    have hidentity : (2 * ellipticity) *
        (ellipticity / 2 * size ^ 2 + driftBound ^ 2 / (2 * ellipticity)) =
        ellipticity ^ 2 * size ^ 2 + driftBound ^ 2 := by
      field_simp [hellipticity.ne']
      <;> ring
    rw [hidentity]
    nlinarith only [sq_nonneg (ellipticity * size - driftBound)]
  have hyoungScaled := mul_le_mul_of_nonneg_left hyoung (sq_nonneg rate)
  have hrateScaled : 2 * (|rate| * sourceBound * size ^ 2) ≤
      rate ^ 2 * ellipticity * size ^ 2 := by
    calc
      _ = (|rate| * size ^ 2) * (2 * sourceBound) := by ring
      _ ≤ (|rate| * size ^ 2) * (|rate| * ellipticity) :=
        mul_le_mul_of_nonneg_left hrate (mul_nonneg (abs_nonneg rate) (sq_nonneg size))
      _ = |rate| ^ 2 * ellipticity * size ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have hrateBound : |rate| * sourceBound * size ^ 2 ≤
      rate ^ 2 * ellipticity / 2 * size ^ 2 := by
    nlinarith only [hrateScaled]
  have hremainder : -rate * source - rate ^ 2 * (principalPair + driftPair) ≤
      |rate| * (sourceBound + measureDensity) +
        rate ^ 2 * driftBound ^ 2 / (2 * ellipticity) := by
    linear_combination hsourceTerm + hpairScaled + hyoungScaled + hrateBound
  have hweighted := mul_le_mul_of_nonneg_left hremainder hweight
  nlinarith only [hweighted]

end JSPPenrose
