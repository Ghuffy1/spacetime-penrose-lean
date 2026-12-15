module

public import ProfileEstimates.ZeroFirstJet
public import WeakPenrose.UniformHeightAbsorption

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open CoupledWarp Filter MeasureTheory Set
open scoped ContDiff Topology

/-- The integrating factor cancels the gradient-square reaction in the
scalar equation after the first profile has vanished. -/
def zeroFirstIntegratingFactor (scale damping z : ℝ) : ℝ :=
  Real.exp (-damping * (profilePrimitive scale z + z))

theorem zeroFirstIntegratingFactor_hasDerivAt (scale damping z : ℝ) :
    HasDerivAt (zeroFirstIntegratingFactor scale damping)
      (-damping * (profileSlope scale z + 1) * zeroFirstIntegratingFactor scale damping z) z := by
  have h := (((profilePrimitive_hasDerivAt scale z).add (hasDerivAt_id z)).const_mul (-damping)).exp
  change HasDerivAt (zeroFirstIntegratingFactor scale damping)
    (zeroFirstIntegratingFactor scale damping z * (-damping * (profileSlope scale z + 1))) z at h
  rwa [mul_comm (zeroFirstIntegratingFactor scale damping z)] at h

private def rangeCutoff (lower upper z : ℝ) : ℝ :=
  Real.smoothTransition (z - upper) - Real.smoothTransition (lower - z)

private theorem rangeCutoff_monotone {lower upper : ℝ} : Monotone (rangeCutoff lower upper) := by
  intro a b hab
  exact sub_le_sub (Real.smoothTransition.monotone (sub_le_sub_right hab upper))
    (Real.smoothTransition.monotone (sub_le_sub_left hab lower))

/-- A smooth test of the value gives both bounds on the full closure.
The hypotheses are the normalized scalar weak equation, nonnegative
squared gradient, and the signs of the reaction outside the stated interval. -/
theorem zero_first_value_range_of_weak_equation
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {region : Set X} (hregion : IsOpen region)
    (value weight gradSq reaction : X → ℝ) (scale damping lower upper : ℝ)
    (hlower : lower < 0) (hupper : 0 < upper)
    (hvalue : ContinuousOn value (closure region))
    (hweight : ∀ᵐ x ∂μ.restrict region, 0 < weight x)
    (hgrad : ∀ᵐ x ∂μ.restrict region, 0 ≤ gradSq x)
    (hsign : ∀ᵐ x ∂μ.restrict region,
      (value x < lower → reaction x < 0) ∧ (upper < value x → 0 < reaction x))
    (hweak : ∀ test : ℝ → ℝ, ContDiff ℝ ∞ test → test =ᶠ[𝓝 0] (fun _ => 0) →
      let integrand := fun x => weight x * (4 * deriv test (value x) * gradSq x +
        (4 * damping * (profileSlope scale (value x) + 1) * gradSq x + reaction x) * test (value x))
      Integrable integrand (μ.restrict region) ∧ (∫ x in region, integrand x ∂μ) = 0) :
    ∀ x ∈ closure region, lower ≤ value x ∧ value x ≤ upper := by
  let ψ := rangeCutoff lower upper
  let W := zeroFirstIntegratingFactor scale damping
  let test := fun z => W z * ψ z
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hW : ContDiff ℝ ∞ W := (contDiff_const.mul ((profilePrimitive_contDiff scale).add contDiff_id)).exp
  have htest : ContDiff ℝ ∞ test := hW.mul hψ
  have hgerm : test =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hlower hupper] with z hz
    change W z * (Real.smoothTransition (z - upper) - Real.smoothTransition (lower - z)) = 0
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.2.le),
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.1.le), sub_zero, mul_zero]
  have hderiv (z : ℝ) : deriv test z = W z * deriv ψ z -
      damping * (profileSlope scale z + 1) * W z * ψ z := by
    have hprod := ((zeroFirstIntegratingFactor_hasDerivAt scale damping z).mul
      ((hψ.differentiable (by simp) z).hasDerivAt)).deriv
    change deriv test z = _ at hprod
    rw [hprod]
    change -damping * (profileSlope scale z + 1) * W z * ψ z + W z * deriv ψ z = _
    ring
  let I := fun x => weight x * (4 * deriv test (value x) * gradSq x +
    (4 * damping * (profileSlope scale (value x) + 1) * gradSq x + reaction x) * test (value x))
  have hI (x : X) : I x = weight x * W (value x) *
      (4 * deriv ψ (value x) * gradSq x + reaction x * ψ (value x)) := by
    unfold I
    rw [hderiv]
    change _ * (_ + _ * (W (value x) * ψ (value x))) = _
    ring
  have hpoint (x : X) (hw : 0 < weight x) (hg : 0 ≤ gradSq x)
      (hs : (value x < lower → reaction x < 0) ∧ (upper < value x → 0 < reaction x)) :
      0 ≤ I x ∧ (I x = 0 → lower ≤ value x ∧ value x ≤ upper) := by
    have hψ' : 0 ≤ deriv ψ (value x) := rangeCutoff_monotone.deriv_nonneg
    have hpos : 0 < weight x * W (value x) := mul_pos hw (Real.exp_pos _)
    have hG : 0 ≤ 4 * deriv ψ (value x) * gradSq x := mul_nonneg (mul_nonneg (by norm_num) hψ') hg
    have hlu : lower < upper := hlower.trans hupper
    by_cases hlo : value x < lower
    · have hneg : ψ (value x) < 0 := by
        change Real.smoothTransition _ - Real.smoothTransition _ < 0
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hlo.trans hlu).le)]
        exact sub_neg.mpr (Real.smoothTransition.pos_of_pos (sub_pos.mpr hlo))
      have hi : 0 < I x := by
        rw [hI]
        exact mul_pos hpos (add_pos_of_nonneg_of_pos hG (mul_pos_of_neg_of_neg (hs.1 hlo) hneg))
      exact ⟨hi.le, fun hz => (hi.ne' hz).elim⟩
    by_cases hhi : upper < value x
    · have hplus : 0 < ψ (value x) := by
        change 0 < Real.smoothTransition _ - Real.smoothTransition _
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hlu.trans hhi).le), sub_zero]
        exact Real.smoothTransition.pos_of_pos (sub_pos.mpr hhi)
      have hi : 0 < I x := by
        rw [hI]
        exact mul_pos hpos (add_pos_of_nonneg_of_pos hG (mul_pos (hs.2 hhi) hplus))
      exact ⟨hi.le, fun hz => (hi.ne' hz).elim⟩
    have hinside := And.intro (le_of_not_gt hlo) (le_of_not_gt hhi)
    have hz : ψ (value x) = 0 := by
      change Real.smoothTransition _ - Real.smoothTransition _ = 0
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hinside.2),
        Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hinside.1), sub_zero]
    refine ⟨?_, fun _ => hinside⟩
    rw [hI, hz, mul_zero, add_zero]
    exact mul_nonneg hpos.le hG
  have hall : ∀ᵐ x ∂μ.restrict region, 0 ≤ I x ∧
      (I x = 0 → lower ≤ value x ∧ value x ≤ upper) := by
    filter_upwards [hweight, hgrad, hsign] with x hw hg hs using hpoint x hw hg hs
  obtain ⟨hInt, hzero⟩ := hweak test htest hgerm
  have hae : I =ᵐ[μ.restrict region] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hall.mono fun x hx => hx.1) hInt).mp hzero
  have hrange : ∀ᵐ x ∂μ.restrict region, lower ≤ value x ∧ value x ≤ upper := by
    filter_upwards [hall, hae] with x hx hz using hx.2 hz
  have hlow := continuous_le_on_closure_of_ae_le (measure := μ) hregion le_rfl hvalue.neg
    (hrange.mono fun x hx => neg_le_neg hx.1)
  have hhigh := continuous_le_on_closure_of_ae_le (measure := μ) hregion le_rfl hvalue
    (hrange.mono fun x hx => hx.2)
  exact fun x hx => ⟨le_of_neg_le_neg (hlow x hx), hhigh x hx⟩

end JSPPenrose.ClosedFloorEstimates
