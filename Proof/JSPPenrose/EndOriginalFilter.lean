import JSPPenrose.HorizonCalibrated

/-! Large static radii leave every compact subset of the original manifold. -/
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



variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}
namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

lemma norm_at_radius :
    Tendsto (R.N ∘ i) (comap (P.radius m) atTop) (𝓝 1) := by
  have hr : Tendsto (P.radius m) (comap (P.radius m) atTop) atTop := tendsto_comap
  have ht := (tendsto_const_nhds (x := m/2)).div_atTop hr
  have he := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).div
    ((tendsto_const_nhds (x := (1:ℝ))).add ht) (by norm_num)
  norm_num at he
  have hs := he.pow 2
  rw [one_pow] at hs
  apply hs.congr'
  filter_upwards with x
  rw [Function.comp_apply,B.toRestriction.norm,Static.s,P.isotropic_lapse B.mass]
  simp only [Pi.div_apply]
  ring_nf

lemma escape : comap (P.radius m) atTop ≤ comap i (cocompact X) := by
  suffices Tendsto i (comap (P.radius m) atTop) (cocompact X) from map_le_iff_le_comap.mp this
  intro U hU
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp hU
  rcases K.eq_empty_or_nonempty with h|h
  · apply Eventually.of_forall
    intro y
    apply hsub
    simp [h]
  obtain ⟨x,_,hx⟩ := hK.exists_isMaxOn h R.regular.continuous.continuousOn
  filter_upwards [B.norm_at_radius.eventually_const_lt (B.below x)] with y hy
  exact hsub fun hi => hy.not_ge (hx hi)

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
