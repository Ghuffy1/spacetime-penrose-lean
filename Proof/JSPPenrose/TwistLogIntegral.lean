import JSPPenrose.TwistAbsorption
import JSPPenrose.TwistGradientControl

/-! Uniform integral bounds for the regularized projected energy on compact interior supports. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

variable {η : X → ℝ} {a : ℝ}

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma off_deriv {f : X → ℝ} (hz : x ∉ tsupport f) :
    mvfderiv (I := 𝓡∂ 3) f x = 0 := by
  rw [mvfderiv_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz),mvfderiv_zero]

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] [ChartedSpace (EuclideanHalfSpace 3) X] in
lemma support_of_zero {f g : X → ℝ} (hz : ∀ x, f x = 0 → g x = 0) :
    tsupport g ⊆ tsupport f :=
  closure_mono fun x hx hf => hx (hz x hf)

lemma budget_reg (R : Potentials d) (C : ℝ)
    (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (hc : HasCompactSupport η) :
    Integrable (budget R η C) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have hm := mult_reg R h
  have he : Continuous (budget R η C) :=
    (continuous_const.mul (h.continuous.pow 2)).add
      ((pair_reg d hm hm).continuous.div_const _)
  apply he.integrable_of_hasCompactSupport
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have h0 := image_eq_zero_of_notMem_tsupport hn
  have hg := (d.gradient_eq_zero_iff η z).mpr (off_deriv hn)
  have hv : multiplier R η z = 0 := by
    change (4 * η z) • electric R z + η z • d.gradient R.u z +
      (2 * R.u z) • d.gradient η z = 0
    simp [h0,hg]
  exact hz (by simp [budget,hv,h0])

omit [T2Space X] in
lemma continuous_dissipation (R : Potentials d) : Continuous (dissipation R) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((R.regular x).mvfderiv (projected_reg R x) (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousAt

namespace Equations
variable (H : Equations R)
include H

lemma cost_reg (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (hc : HasCompactSupport η)
    (ha : 0 < a) : Integrable (cost R η a) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  have he : Continuous (cost R η a) :=
    (((h.continuous.pow 2).mul R.lapse.continuous).mul (continuous_dissipation R)).div
      ((R.regular.continuous.add continuous_const).pow 2)
      (fun z => pow_ne_zero 2 (add_pos_of_nonneg_of_pos (H.active z).2.1 ha).ne')
  exact he.integrable_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport _)
    (support_of_zero fun z hz => by simp [cost,hz]))

theorem bound (e : AsymptoticEnd X)
    (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    ∃ B : ℝ, ∀ a : ℝ, 0 < a → (∫ x, cost R η a x ∂d.volume) ≤ B := by
  obtain ⟨C,hC,hg⟩ := compact_gradient d R.regular (fun x => (H.active x).2.1) hc hi
  refine ⟨∫ x, budget R η C x ∂d.volume,?_⟩
  intro a ha
  have ht : tsupport (test R η a) ⊆ tsupport η :=
    support_of_zero fun z hz => by simp [test,hz]
  have hb : ∀ z ∈ (𝓡∂ 3).boundary X, test R η a z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport fun he =>
      ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).mp hz (hi (ht he))
  obtain ⟨hI,he⟩ := compact_green d e (projected_reg R) (H.test_reg h ha)
    (hc.of_isClosed_subset (isClosed_tsupport _) ht) hb
  have hi' := H.cost_reg h hc ha
  have hh (x : X) : cost R η a x + 2 * d.vectorGreenIntegrand (projected R) (test R η a) x ≤
      budget R η C x := by
    by_cases hx : x ∈ tsupport η
    · exact H.estimate h ha (hu _ (hi hx)) hC (hg _ hx)
    have hx' : x ∉ tsupport (test R η a) := fun hy => hx (ht hy)
    simp only [cost,vectorGreenIntegrand,budget,off_deriv hx',zero_apply,
      image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport hx',
      zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,zero_div,add_zero,zero_add]
    exact div_nonneg (inner_nonneg _ _ _) (by norm_num)
  have hle := integral_mono (hi'.add (hI.const_mul 2)) (budget_reg R C h hc) hh
  simp only [Pi.add_apply] at hle
  rwa [integral_add hi' (hI.const_mul 2),integral_const_mul,he,mul_zero,add_zero] at hle

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
