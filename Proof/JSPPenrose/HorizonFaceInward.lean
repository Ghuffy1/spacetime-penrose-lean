import JSPPenrose.HorizonFaceSimple

/-! The sign of a defining function fixes the image of an inward vector and a positive neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch.Chart

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}
local notation "C" => extChartAt (𝓡∂ 3) o
open BoundaryPoint


variable {f : X → ℝ}

lemma frequent (ho : o ∈ (𝓡∂ 3).boundary X) : ∃ᶠ y in 𝓝 o, 0 < A.t (C y) := by
  intro he
  apply A.approach (center ho)
  have ht := eventually_nhdsWithin_iff.mp ((out o).eventually he)
  have hg := eventually_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin
    (I := 𝓡∂ 3) o)
  filter_upwards [ht,hg] with z hz hh
  intro hp
  have hu : z ∈ U := by rw [← half]; exact hp.le
  have h := hz hu
  rw [(C).right_inv (hh hu)] at h
  exact h hp

lemma positive_factor (ho : o ∈ (𝓡∂ 3).boundary X)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ᶠ y in 𝓝 o, y ∈ (𝓡∂ 3).boundary X → f y = 0)
    (hn : ∀ y, 0 ≤ f y)
    (v : SpatialTangent o) (hd : 0 < δ f o v) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ 0 < a (C o) ∧
      ∀ᶠ y in 𝓝 o, f y = A.t (C y) * a (C y) := by
  obtain ⟨a,ha,he⟩ := simple ho hf hz
  refine ⟨a,ha,?_,he⟩
  have hh := on_derivative ha (valid o).self_of_nhds (center ho) he v
  rw [hh] at hd
  by_contra! h
  have ht : a (C o) < 0 := h.lt_of_ne (right_ne_zero_of_mul hd.ne')
  have hc : ContinuousAt (a ∘ C) o :=
    ha.continuous.continuousAt.comp (continuousAt_extChartAt o)
  apply frequent ho
  filter_upwards [he,hc.eventually_lt_const ht] with y hy h'
  intro hp
  exact (hn y).not_gt (hy.trans_lt (mul_neg_of_pos_of_neg hp h'))

theorem orientation (ho : o ∈ (𝓡∂ 3).boundary X)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ᶠ y in 𝓝 o, y ∈ (𝓡∂ 3).boundary X → f y = 0)
    (hn : ∀ y, 0 ≤ f y)
    (v : SpatialTangent o) (hd : 0 < δ f o v) :
    ∀ᶠ y in 𝓝 o, (0 < A.t (C y) → 0 < f y) ∧
      (A.t (C y) = 0 → ∀ w : SpatialTangent y, 0 < δ f y w → 0 < A.t (diff C y w)) := by
  obtain ⟨a,ha,hp,he⟩ := positive_factor ho hf hz hn v hd
  have hc : ContinuousAt (a ∘ C) o :=
    ha.continuous.continuousAt.comp (continuousAt_extChartAt o)
  filter_upwards [he,eventually_eventually_nhds.mpr he,valid o,hc.eventually_const_lt hp]
    with y hy he' hv h
  refine ⟨fun ht => (mul_pos ht h).trans_eq hy.symm,fun ht w hw => ?_⟩
  rw [on_derivative ha hv ht he' w] at hw
  exact pos_of_mul_pos_left hw h.le

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
