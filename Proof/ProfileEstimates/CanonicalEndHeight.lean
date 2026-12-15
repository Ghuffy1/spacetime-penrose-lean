module

public import ProfileEstimates.EndBarrierGeometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp Matrix Filter Set
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

def tracePrincipal (g : CovariantTensor) (scale : ℝ) (hscale : 0 < scale) (j : Input) : CovariantTensor :=
  g - correction g scale hscale j • vecMulVec (gradient g j) (gradient g j)

/-- The first-equation principal is positive definite in every metric
frame, even when the slope is large. -/
theorem tracePrincipal_posDef (g : CovariantTensor) (hg : g.PosDef) (scale : ℝ)
    (hscale : 0 < scale) (j : Input) : (tracePrincipal g scale hscale j).PosDef := by
  let df := j.2.2.1
  let q := slopeNormSq g j
  let D := denominator g scale hscale j
  let t := height g scale hscale j
  let l := profileLapse scale t
  let p := profileSlope scale t
  let T := response g scale hscale j
  let k := correction g scale hscale j
  let d := D⁻¹
  have hq : 0 ≤ df ⬝ᵥ g *ᵥ df := by simpa only [star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg df
  have hqs : q = df ⬝ᵥ g *ᵥ df := max_eq_right hq
  have hD : 0 < D := denominator_pos g scale hscale j
  have hT : 0 < T := response_pos g scale hscale j
  have hp : 0 ≤ p := (profileSlope_bounds hscale.le t).1
  have hk : 0 ≤ k := mul_nonneg (div_nonneg (by linarith only [hp] : 0 ≤ p + 4) hT.le) (sq_nonneg _)
  have hden : D = 1 + l ^ 2 * q := rfl
  have hr : T = 4 + p * (1 - d) := by
    unfold T response normSquareResponse
    rw [logarithmicSlope_profileLapse]
    rfl
  have hflux : fluxWeight g scale hscale j ^ 2 * q = 1 - d := by
    change (l / Real.sqrt D) ^ 2 * q = 1 - D⁻¹
    rw [div_pow, Real.sq_sqrt hD.le]
    field_simp [hD.ne']
    linarith only [hden]
  have hstrict : k * q < 1 := by
    change ((p + 4) / T * fluxWeight g scale hscale j ^ 2) * q < 1
    rw [mul_assoc, hflux, div_mul_eq_mul_div, div_lt_one hT]
    have hh := inv_pos.mpr hD
    change 0 < d at hh
    linarith only [hr, hh]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i m
    have hsym : g m i = g i m := by simpa only [star_trivial] using hg.isHermitian.apply i m
    change g m i - k * (_ * _) = g i m - k * (_ * _)
    rw [hsym]
    ring
  · intro v hv
    let grad := gradient g j
    have hpos : 0 < v ⬝ᵥ g *ᵥ v := by simpa only [star_trivial] using hg.dotProduct_mulVec_pos hv
    have hcs : (v ⬝ᵥ grad) ^ 2 ≤ (v ⬝ᵥ g *ᵥ v) * q := by
      rw [hqs]
      simpa only [grad, gradient, df, star_trivial, pow_two] using hg.star_dotProduct_mulVec_mul_le v df
    have hprod : v ⬝ᵥ (vecMulVec grad grad *ᵥ v) = (v ⬝ᵥ grad) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm grad, pow_two]
    change 0 < v ⬝ᵥ ((g - k • vecMulVec grad grad) *ᵥ v)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hprod]
    nlinarith only [mul_le_mul_of_nonneg_left hcs hk, mul_lt_mul_of_pos_right hstrict hpos]

/-- On the tensor-free end, the finite-jet trace equals the positive flux
weight times the projected covariant Hessian. -/
theorem traceValue_zeroTensor_contraction (g : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (j : Input) : traceValue g 0 scale hscale j = fluxWeight g scale hscale j *
      ∑ i, ∑ k, tracePrincipal g scale hscale j i k * j.2.2.2 i k := by
  unfold traceValue sumTensor tensorTrace tensorPairing tracePrincipal
  simp only [zero_add, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Strict outer height for the canonical homogeneous first trace equation
on the tensor-free part of an asymptotically flat end. -/
theorem eventually_canonical_outer_height
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (chart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : chart.HasRequiredDecay data) (scale epsilon B τ : ℝ) (hscale : 0 < scale)
    (hepsilon : 0 < epsilon) (hB : 0 ≤ B) (hτ : 0 < τ) :
    let g := chart.metricInCoordinates data
    ∀ᶠ R : ℝ in atTop, ∀ (f : SpatialPoint → ℝ) (j : SpatialPoint → Input),
      ContinuousOn f (outerShell R) → (∀ y, ‖y‖ = R / 2 → |f y| ≤ B) →
      (∀ y, ‖y‖ = R → f y = 0) →
      (∀ y, R / 2 < ‖y‖ → ‖y‖ < R →
        ContDiffAt ℝ 2 f y ∧ (j y).2.2.2 = coordinateHessian g f y ∧
          traceValue (g y)⁻¹ 0 scale hscale (j y) = τ * f y) →
      ∀ (x : SpatialPoint) (L : SpatialPoint →L[ℝ] ℝ), ‖x‖ = R →
        HasFDerivWithinAt f L (outerShell R) x →
        (∀ i, (j x).2.2.1 i = L (spatialDirection i)) → (j x).1 = 0 →
        Real.sqrt (slopeNormSq (g x)⁻¹ (j x)) ≤ 20 * B / R ∧
          -epsilon / 2 < height (g x)⁻¹ scale hscale (j x) ∧ height (g x)⁻¹ scale hscale (j x) ≤ 0 := by
  intro g
  filter_upwards [eventually_AF_outer_height chart data hdecay scale epsilon B hscale hepsilon hB,
    eventually_gt_atTop (2 * chart.radius)] with R hbarrier hR
  intro f j hf hi ho htrace x L hx hL hj hz
  let S := fun y => tracePrincipal (g y)⁻¹ scale hscale (j y)
  let w := fun y => fluxWeight (g y)⁻¹ scale hscale (j y)
  apply hbarrier S (fun y => τ / w y) f hf hi ho _ x (j x) L hx hL hj hz
  intro y hinner houter
  have hcoord : y ∈ chart.chart.target := by
    rw [chart.chart_target]
    change chart.radius < ‖y‖
    linarith only [hR, hinner]
  have hg := (chart.metricInCoordinates_posDef data hcoord).inv
  have hw : 0 < w y := div_pos (profileLapse_pos _ _) (Real.sqrt_pos.mpr (denominator_pos _ _ _ _))
  obtain ⟨hf₂, hH, heq⟩ := htrace y hinner houter
  refine ⟨(tracePrincipal_posDef _ hg scale hscale (j y)).posSemidef, div_pos hτ hw, hf₂, ?_⟩
  rw [traceValue_zeroTensor_contraction, hH] at heq
  change w y * (∑ i, ∑ k, S y i k * coordinateHessian g f y i k) = τ * f y at heq
  rw [div_mul_eq_mul_div, eq_div_iff hw.ne']
  simpa only [mul_comm (w y)] using heq

end JSPPenrose.FixedProfileJet
