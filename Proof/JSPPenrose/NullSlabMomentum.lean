import JSPPenrose.NullSlabTheorem
import JSPPenrose.NullSlabCharge
import JSPPenrose.AMOuterTransverseDecay

/-! Transverse Codazzi on the initial data forces zero ADM momentum in the limiting direction of the null shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

variable {ρ σ : ℝ} {j : E → ℝ}

open Robinson Robinson.EndJet ContinuousLinearMap
open scoped Matrix.Norms.Elementwise
local notation "𝕂" => E → (E →L[ℝ] E →L[ℝ] ℝ)
variable {K : 𝕂} {H : Field}

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2300000

open Twist Twist.Transverse SmoothInitialData AsymptoticEnd
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {R : Potentials d} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
local notation "𝐶" => e.toSmoothCoordinateChart

theorem momentum (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hy : Falloff (𝐶.vectorInCoordinates R.Y) w) (hw : ‖w‖ = 1)
    (ht : ∀ x a b, d.metric.inner x (R.Y x) a = 0 → d.metric.inner x (R.Y x) b = 0 →
      ∀ c, d.secondFundamentalDerivative x a b c = d.secondFundamentalDerivative x b a c) :
    ⟪w,q.momentum⟫ = 0 := by
  obtain ⟨B,rfl⟩ := choose_frame hw
  let H := extend e.radius (e.tensorInCoordinates d)
  let K := field H
  have hq := original_charges q hd hi
  have hK : ContDiff ℝ ∞ K := field_reg hq.flat.choose_spec.tensor
  have he : ∀ᶠ x : E in 𝓕, tensorForm 𝐶 d =ᶠ[𝓝 x] K := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3*e.radius)] with x hx
    filter_upwards [continuous_norm.continuousAt (x:=x) |>.eventually (lt_mem_nhds hx)] with y hy'
    exact congrArg matrixForm (extend_equal e.radius_pos (e.tensorInCoordinates d) y hy').symm
  obtain ⟨ρ,hr,hg,hk⟩ := hd
  obtain ⟨h₁,h₂⟩ := Transverse.tensor_rate hk
  have hd' : D (tensorForm 𝐶 d) =ᶠ[𝓕] D K := he.mono fun _ h => h.fderiv_eq
  have hc : CurlBound K ρ (B 0) := by
    intro a b c ha hb
    apply (transverse_decay hr hg hk hy hw ht a b c ha hb).congr' _ EventuallyEq.rfl
    filter_upwards [hd'] with y hy'
    rw [hy']
  obtain ⟨hint,heq⟩ := charged_integral hq (B 0)
  have hz := vanishing hK hr (h₁.congr' (he.mono fun _ h => h.self_of_nhds) EventuallyEq.rfl)
    (h₂.congr' hd' EventuallyEq.rfl) B hc hint
  exact (mul_eq_zero.mp (heq.symm.trans hz)).resolve_right (by positivity)

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
