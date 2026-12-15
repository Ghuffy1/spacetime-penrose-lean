module

public import ProfileEstimates.LateScalarRange

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Filter Matrix MeasureTheory Metric Set
open scoped ContDiff Topology

/-- A single band for the penalty, chosen before the domain, data or solution. -/
theorem exists_uniform_penalty_band (scale epsilon ratio : ℝ) (hepsilon : 0 < epsilon)
    (hratio : ratio < 1) (penalty : ℝ → ℝ) (hcontinuous : Continuous penalty)
    (hunit : penalty 0 = 1) :
    ∃ lower ∈ Ioo (-epsilon) 0, ∀ z ∈ Icc (-epsilon) lower,
      ratio < penalty (scale * (z + epsilon)) := by
  have hc : Continuous (fun z : ℝ => penalty (scale * (z + epsilon))) :=
    hcontinuous.comp (continuous_const.mul (continuous_id.add continuous_const))
  have hcenter : ratio < penalty (scale * (-epsilon + epsilon)) := by simpa [hunit]
  have hnear := hc.continuousAt (x := -epsilon) |>.tendsto |>.eventually (eventually_gt_nhds hcenter)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let step := min (r / 2) (epsilon / 2)
  have hstep : 0 < step := lt_min (half_pos hr) (half_pos hepsilon)
  have hstepR : step < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hstepE : step < epsilon := (min_le_right _ _).trans_lt (half_lt_self hepsilon)
  refine ⟨-epsilon + step, ⟨by linarith only [hstep], by linarith only [hstepE]⟩, ?_⟩
  intro z hz
  apply hball
  rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
  linarith only [hz.2, hstepR]

/-- The pointwise weak integrand before reducing the scalar equation.
The two gradient vectors contract the original weighted covariant tensor. -/
def zeroFirstTestDensity
    (metric inverseMetric : CovariantTensor) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne : ℝ)
    (penalty test : ℝ → ℝ) (z : ℝ) (dz : CartesianPoint) : ℝ :=
  let jet : Input := (z, dz, 0, 0)
  let g := inverseMetric *ᵥ dz
  deriv test z * (g ⬝ᵥ (weightedTensor metric inverseMetric scale hscale jet *ᵥ g) +
    dz ⬝ᵥ vectorLoad inverseMetric 0 scale hscale homotopy jet) +
    scalarLoad inverseMetric 0 scale hscale homotopy delta capillarity epsilon penaltySize
      sourceWeight penaltyZero penaltyOne penalty jet * test z

theorem zeroFirstTestDensity_eq
    (metric inverseMetric : CovariantTensor) (hinverse : metric * inverseMetric = 1)
    (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne : ℝ)
    (penalty test : ℝ → ℝ) (z : ℝ) (dz : CartesianPoint) :
    let η := min 1 (4 - homotopy)
    let G := dz ⬝ᵥ (inverseMetric *ᵥ dz)
    zeroFirstTestDensity metric inverseMetric scale hscale homotopy delta capillarity epsilon
      penaltySize sourceWeight penaltyZero penaltyOne penalty test z dz =
        (Real.exp (2 * z) * profileLapse scale z) *
          (4 * deriv test z * G + (4 * (η * delta) * (profileSlope scale z + 1) * G +
            η * (sourceWeight - penalty (scale * (z + epsilon)) * penaltySize * penaltyZero)) * test z) := by
  obtain ⟨_, hv, ha, hs⟩ := zero_first_jet_scalar_equation inverseMetric scale hscale z dz
    homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty
  unfold zeroFirstTestDensity
  dsimp only
  rw [ha metric, hv, hs, dotProduct_zero, add_zero, smul_mulVec, mulVec_mulVec, hinverse,
    one_mulVec, dotProduct_smul, dotProduct_comm (inverseMetric *ᵥ dz) dz, smul_eq_mul]
  ring

/-- Uniform height range throughout the zero-first-profile branch, for
solutions of the canonical mixed weak equation tested by smooth functions
of the scalar which vanish near the outer Dirichlet value. -/
theorem uniform_zero_first_scalar_range
    (scale epsilon ratio : ℝ) (hscale : 0 < scale) (hepsilon : 0 < epsilon)
    (hwidth : 1 ≤ scale * epsilon) (hratio : ratio < 1)
    (penalty : ℝ → ℝ) (hcontinuous : Continuous penalty) (hunit : penalty 0 = 1)
    (hoff : ∀ a, 1 ≤ a → penalty a = 0)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] :
    ∃ lower ∈ Ioo (-epsilon) 0, ∀ (region : Set X) (_ : IsOpen region)
      (z : X → ℝ) (dz : X → CartesianPoint) (metric inverseMetric : X → CovariantTensor)
      (homotopy delta capillarity penaltySize : ℝ) (sourceWeight penaltyZero penaltyOne : X → ℝ),
      homotopy < 4 → ContinuousOn z (closure region) →
      (∀ᵐ x ∂μ.restrict region, -epsilon ≤ z x ∧ metric x * inverseMetric x = 1 ∧
        (inverseMetric x).PosSemidef ∧ 0 < sourceWeight x ∧ 0 < penaltySize * penaltyZero x ∧
        sourceWeight x ≤ ratio * (penaltySize * penaltyZero x)) →
      (∀ test : ℝ → ℝ, ContDiff ℝ ∞ test → test =ᶠ[𝓝 0] (fun _ => 0) →
        let I := fun x => zeroFirstTestDensity (metric x) (inverseMetric x) scale hscale
          homotopy delta capillarity epsilon penaltySize (sourceWeight x) (penaltyZero x) (penaltyOne x)
          penalty test (z x) (dz x)
        Integrable I (μ.restrict region) ∧ (∫ x in region, I x ∂μ) = 0) →
      ∀ x ∈ closure region, lower ≤ z x ∧ z x ≤ 0 := by
  obtain ⟨lower, hlower, hband⟩ :=
    exists_uniform_penalty_band scale epsilon ratio hepsilon hratio penalty hcontinuous hunit
  refine ⟨lower, hlower, ?_⟩
  intro region hopen z dz metric inverseMetric s δ τ size ρ P₀ P₁ hs hz hdata htests
  let η := min 1 (4 - s)
  let u := fun x => Real.exp (2 * z x) * profileLapse scale (z x)
  let G := fun x => dz x ⬝ᵥ (inverseMetric x *ᵥ dz x)
  let reaction := fun x => η * (ρ x - penalty (scale * (z x + epsilon)) * size * P₀ x)
  have hη : 0 < η := lt_min (by norm_num) (sub_pos.mpr hs)
  have hU : ∀ᵐ x ∂μ.restrict region, 0 < u x :=
    Eventually.of_forall fun x => mul_pos (Real.exp_pos _) (profileLapse_pos _ _)
  have hG : ∀ᵐ x ∂μ.restrict region, 0 ≤ G x := by
    filter_upwards [hdata] with x hx
    simpa [G] using hx.2.2.1.dotProduct_mulVec_nonneg (dz x)
  have hinterval (b : ℝ) (hb : 0 < b) : ∀ x ∈ closure region, lower ≤ z x ∧ z x ≤ b := by
    apply zero_first_value_range_of_weak_equation μ hopen z u G reaction scale (η * δ) lower b
      hlower.2 hb hz hU hG
    · filter_upwards [hdata] with x hx
      obtain ⟨hfloor, _, _, hρ, hP, hratioX⟩ := hx
      refine ⟨?_, ?_⟩
      · intro hbelow
        have h := hratioX.trans_lt (mul_lt_mul_of_pos_right (hband _ ⟨hfloor, hbelow.le⟩) hP)
        exact mul_neg_of_pos_of_neg hη (sub_neg.mpr (by simpa only [mul_assoc] using h))
      · intro habove
        have ha : 1 ≤ scale * (z x + epsilon) :=
          hwidth.trans (mul_le_mul_of_nonneg_left (by linarith only [hb, habove]) hscale.le)
        change 0 < η * (ρ x - _)
        rw [hoff _ ha]
        simpa only [zero_mul, sub_zero] using mul_pos hη hρ
    · intro test htest hgerm
      obtain ⟨hInt, hzero⟩ := htests test htest hgerm
      have heq : (fun x => zeroFirstTestDensity (metric x) (inverseMetric x) scale hscale
          s δ τ epsilon size (ρ x) (P₀ x) (P₁ x) penalty test (z x) (dz x)) =ᵐ[μ.restrict region]
          (fun x => u x * (4 * deriv test (z x) * G x +
            (4 * (η * δ) * (profileSlope scale (z x) + 1) * G x + reaction x) * test (z x))) := by
        filter_upwards [hdata] with x hx
        exact zeroFirstTestDensity_eq _ _ hx.2.1 _ hscale _ _ _ _ _ _ _ _ _ _ _ _
      exact ⟨hInt.congr heq, (integral_congr_ae heq.symm).trans hzero⟩
  intro x hx
  refine ⟨(hinterval 1 (by norm_num) x hx).1, ?_⟩
  by_contra! hpositive
  exact (not_lt_of_ge (hinterval (z x / 2) (half_pos hpositive) x hx).2) (half_lt_self hpositive)

end JSPPenrose.FixedProfileJet
