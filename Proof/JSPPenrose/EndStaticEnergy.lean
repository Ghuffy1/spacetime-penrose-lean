import JSPPenrose.EndStaticGradient

/-! First-order static end data give the energy limit and the radial scale at infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



namespace Static
open ContinuousLinearMap Develop

structure EndData (P : Static M) (m : ℝ) (l : Filter M) where
  c : SmoothCoordinateChart M
  covers : ∀ᶠ x in l, x ∈ c.chart.source
  radius : Tendsto (lengthAt c) l atTop
  coeff : Tendsto (fun x => lengthAt c x * (1-P.L x)) l (𝓝 m)
  gradient : Tendsto (fun x => (lengthAt c x)^2 * ‖fderiv ℝ (P.L ∘ c.chart.symm) (c.chart x)‖)
    l (𝓝 m)
  metric : Tendsto (fun x => form c P.h (c.chart x)) l (𝓝 (euclidean SpatialPoint))
  first : Tendsto (fun x => lengthAt c x • fderiv ℝ (form c P.h) (c.chart x)) l (𝓝 0)

variable {l : Filter M} (E : EndData P m l)
namespace EndData

lemma positive : ∀ᶠ x in l, 0 < lengthAt E.c x := E.radius.eventually (eventually_gt_atTop _)

include E in
lemma lapse : Tendsto P.L l (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub (E.coeff.div_atTop E.radius)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [E.positive] with x hx
  rw [mul_div_cancel_left₀ _ hx.ne',sub_sub_cancel]

lemma deficit : Tendsto (fun x => lengthAt E.c x * P.d x) l (𝓝 (2*m)) := by
  have ht := E.coeff.mul ((tendsto_const_nhds (x := (1:ℝ))).add E.lapse)
  rw [show m * (1+1) = 2*m by ring] at ht
  apply ht.congr'
  filter_upwards with x
  rw [d,s]
  ring

include E in
theorem energy (hm : 0 < m) : Tendsto P.Z l (𝓝 ((1 / (4*m))^2)) := by
  have hv := weighted_energy E.covers E.metric E.gradient
  have ht := hv.div (E.deficit.pow 4) (by positivity)
  rw [show m^2 / (2*m)^4 = (1/(4*m))^2 by field_simp; ring] at ht
  apply ht.congr'
  filter_upwards [E.positive] with x hx
  rw [Pi.div_apply,mul_pow,Z,mul_div_mul_left _ _ (pow_ne_zero 4 hx.ne')]

lemma ratio (hm : 0 < m) :
    Tendsto (fun x => lengthAt E.c x / P.radius m x) l (𝓝 1) := by
  have hv := ((tendsto_const_nhds (x := m/2)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add E.lapse))
  rw [show m/2 * (1+1) = m by ring] at hv
  have ht := E.coeff.div hv hm.ne'
  rw [div_self hm.ne'] at ht
  apply ht.congr'
  filter_upwards with x
  change _ = _ / (m/2 * (1+P.L x) / (1-P.L x))
  rw [Pi.div_apply,div_div_eq_mul_div]

end EndData
end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
