import JSPPenrose.BrayNullBalance

/-! A positive maximum of the electric strength is impossible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

variable [T2Space X]
include H

lemma no_critical (hi : (𝓡∂ 3).IsInteriorPoint x)
    (h : IsLocalMin (-(strength R)) x) (hp : 0 < strength R x) : False := by
  have hz := mvfderiv_eq_zero_at_interior_minimum _ (H.smooth.mdifferentiable (by simp) x).neg hi h
  rw [mvfderiv_neg,neg_eq_zero] at hz
  have hn : 𝑊 ≠ 0 := by
    intro he
    rw [strength,pair,he,map_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨c,v,hc,hv,hu⟩ := scale_nonzero d hn
  have ho := H.transverse x
  rw [hv,map_smul,smul_apply,smul_eq_mul,mul_eq_zero] at ho
  obtain ⟨b,F⟩ := complete (H.unit x) hu ((d.metric.symm x _ _).trans (ho.resolve_left hc.ne'))
  have ht := derivative_pair (d:=d) H.wreg H.wreg v
  rw [show pair d (drift R) (drift R) = strength R from rfl,hz,zero_apply,d.metric.symm x 𝑊,
    hv,map_smul,smul_eq_mul] at ht
  have hh : 𝑔 (𝑫 v) v = 0 := by
    apply mul_left_cancel₀ hc.ne'
    linarith only [ht]
  have he := H.negative F
  rw [screen,hh,zero_add] at he
  linarith only [he,hp,sq_nonneg (𝑔 𝑊 v)]

theorem of_limit (hi : ∀ x : X, (𝓡∂ 3).IsInteriorPoint x)
    (ht : Tendsto (strength R) (cocompact X) (𝓝 0)) (x : X) : electric R x = 0 := by
  rw [H.field]
  suffices hz : drift R x = 0 by rw [hz,smul_zero]
  by_contra hn
  have hp : 0 < strength R x := d.metric.pos _ _ hn
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (ht.eventually_lt_const hp)
  have hx : x ∈ K := by_contra fun he => lt_irrefl (strength R x) (h he)
  obtain ⟨y,_,hh⟩ := hK.exists_isMaxOn ⟨x,hx⟩ H.smooth.continuous.continuousOn
  apply H.no_critical (hi y) _ (hp.trans_le (hh hx))
  filter_upwards with z
  apply neg_le_neg
  by_cases hz : z ∈ K
  · exact hh hz
  exact le_trans (le_of_lt (h hz)) (hh hx)

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

