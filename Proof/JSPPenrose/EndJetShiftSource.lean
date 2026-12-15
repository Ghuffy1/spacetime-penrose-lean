import JSPPenrose.EndJetKilling

/-! Control the differentiated metric equation relative to the full jet size before dividing by the background metric. -/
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


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

local notation "B" => Develop.Form SpatialPoint
variable {g k : E → B}


structure Coefficients (F : E → P) (g k : E → B) : Prop where
  regular : ∀ᶠ z in 𝓕, ContDiffAt ℝ 2 F z
  metric : ∀ᶠ z in 𝓕, ContDiffAt ℝ 2 g z
  tensor : ∀ᶠ z in 𝓕, DifferentiableAt ℝ k z
  dg : D g =o[𝓕] low
  ddg : D (D g) =o[𝓕] high
  k0 : k =o[𝓕] low
  dk : D k =o[𝓕] high

namespace Coefficients
variable (H : Coefficients F g k)
include H

lemma source_small (u v w : E) : (fun z => source F g k z u v w) =o[𝓕] target F := by
  have ds := shift_slope H.regular
  have h₁ : (fun z => D (D g) z u (shift F z) v w) =o[𝓕] target F := by
    rw [← weight_cancel]
    exact apply_small (apply_small
      (little_big (apply_small H.ddg u) (shift_bound F)) v) w
  have h₂ := apply_small (apply_small (little_big H.dg (fixed_big ds u)) v) w
  have h₃ := apply_small (little_big (apply_small H.dg u) (fixed_big ds v)) w
  have h₄ := apply_small (little_big (apply_small H.dg u) (fixed_big ds w)) v
  have h₅ := mul_low F (apply_small (apply_small H.k0 v) w)
    (fixed_big (time_slope H.regular) u)
  have h₆ := mul_high F (apply_small (apply_small (apply_small H.dk u) v) w) (time_bound F)
  have he := (((h₁.add h₂).add h₃).add h₄).add ((h₅.add h₆).const_mul_left 2)
  refine he.congr_left fun z => ?_
  simp only [source]
  ring

lemma lower_small (L : ∀ᶠ z in 𝓕, First F g k z) (u v w : E) :
    (fun z => lower F g z u v w) =o[𝓕] target F := by
  have he := (((H.source_small w u v).sub (H.source_small u v w)).sub
    (H.source_small v u w)).const_mul_left (1/2)
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp L
  apply he.congr' _ EventuallyEq.rfl
  filter_upwards [H.regular,H.metric,H.tensor,hK.compl_mem_cocompact] with z hz hg hk hnot
  have hl : ∀ᶠ y in 𝓝 z, First F g k y := mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hnot) h
  rw [permutation hl ((hz.fst).differentiableAt (by simp)) hz.snd hg hk]
  ring

end Coefficients
end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
