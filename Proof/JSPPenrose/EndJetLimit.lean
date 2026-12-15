import JSPPenrose.EndJetBound

/-! The derivative estimate gives a single limit over the full exterior with both weighted errors tending to zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


structure System (F : E → P) : Prop where
  windows : ∀ ε : ℝ, 0 < ε → ∃ r, Window F r ε

namespace System
variable (H : System F)
include H

lemma bounds (he : 0 < ε) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ x, r ≤ ‖x‖ →
      DifferentiableAt ℝ F x ∧ ‖D F x‖ ≤ ε / scale ‖x‖ := by
  obtain ⟨a,ha⟩ := H.windows (1 / 16384) (by norm_num)
  obtain ⟨C,hC,hc⟩ := ha.bounded le_rfl
  let δ := min (ε / (704*C)) (1 / 16384)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb⟩ := H.windows δ hp
  refine ⟨max a b,ha.radius.trans (le_max_left _ _),fun x hx => ?_⟩
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  refine ⟨ha.diff hx, (hb.scaled hx' (min_le_right _ _) (fun z hz => hc z
    (hx.trans_eq hz.symm))).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (scale_pos (ha.positive hx)).le
  have hh : δ * (704*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  linarith only [hh]

lemma oscillation (he : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r, R ≤ r → ∀ x y : E, r ≤ ‖x‖ → r ≤ ‖y‖ →
      ‖F x - F y‖ ≤ 32 * ε / Real.sqrt r := by
  obtain ⟨R,hR,ha⟩ := H.bounds he
  refine ⟨R,hR,?_⟩
  intro r hr x y hx hy
  have hp := zero_lt_one.trans_le (hR.trans hr)
  rw [show 32 * ε / Real.sqrt r = 4 * (8 * ε / Real.sqrt r) by ring]
  apply turns (S := {z : E | r ≤ ‖z‖}) hp (fun _ h => h.ge) _ hx hy
    (hp.trans_le hx) (hp.trans_le hy)
  intro z hz v L t ht
  have hz' (s : ℝ) (hs : s ∈ Icc 0 t) := ha _ (hr.trans (le_trans hz (L.beyond hs.1)))
  refine (L.controlled (hp.trans_le hz) ht he.le (fun s hs => (hz' s hs).1)
    (fun s hs => (hz' s hs).2)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hz)

lemma cauchy : Cauchy (Filter.map F (cocompact E)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨r,hr,h⟩ := H.oscillation (show 0 < ε/64 by positivity)
  have hh : ∀ᶠ x : E in cocompact E, r ≤ ‖x‖ := tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop r)
  refine ⟨F '' {x | r ≤ ‖x‖},image_mem_map hh,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm]
  exact (h r le_rfl x y hx hy).trans_lt
    ((div_le_self (by positivity) (Real.one_le_sqrt.mpr hr)).trans_lt (by linarith))

theorem limit : ∃ p, Twist.Falloff F p := by
  obtain ⟨p,hp⟩ := cauchy_iff_exists_le_nhds.mp H.cauchy
  change Tendsto F (cocompact E) (𝓝 p) at hp
  refine ⟨p,?_,?_,?_⟩
  · obtain ⟨r,_,h⟩ := H.bounds one_pos
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop r)] with x hx
    exact (h x hx).1
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨r,hr,h⟩ := H.oscillation (show 0 < ε/64 by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop r)] with x hx
    have hh : ‖F x - p‖ ≤ 32 * (ε/64) / Real.sqrt ‖x‖ := by
      apply le_of_tendsto (hp.const_sub (F x)).norm
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop ‖x‖)] with y hy
      exact h _ hx x y le_rfl hy
    have h₀ := Real.sqrt_pos.mpr (zero_lt_one.trans_le (hr.trans hx))
    rw [Twist.rootRadius,dist_zero_right,Real.norm_of_nonneg (by positivity)]
    linarith only [(le_div_iff₀ h₀).mp hh,he]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,h⟩ := H.bounds (show 0 < ε/2 by positivity)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop r)] with x hx
  have hh := (le_div_iff₀ (scale_pos (zero_lt_one.trans_le (hr.trans hx)))).mp (h x hx).2
  change dist (scale ‖x‖ * ‖D F x‖) 0 < ε
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold scale; positivity)]
  linarith only [hh,he]

end System
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
