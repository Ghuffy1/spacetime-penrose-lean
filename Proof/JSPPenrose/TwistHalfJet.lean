import JSPPenrose.TwistPhysicalRigidity
import JSPPenrose.BoundaryScalarDerivative

/-! Within-half-space calculus for a transverse scalar and functions with zero first jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


namespace Robinson.Twist.Half
open ContinuousLinearMap

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
variable {p v : E} {f g : E → ℝ}

lemma unique : UniqueDiffOn ℝ U := (𝓡∂ 3).uniqueDiffOn

lemma transverse {D : E →L[ℝ] ℝ} (h : D ≠ 0) : ∃ v : E, v 0 = 1 ∧ D v ≠ 0 := by
  let e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : e 0 = 1 := by simp [e]
  by_cases h0 : D e = 0
  · obtain ⟨w,hw⟩ : ∃ w, D w ≠ 0 := by
      by_contra! hh
      exact h (ContinuousLinearMap.ext hh)
    refine ⟨w + (1 - w 0) • e,?_,?_⟩
    · simp [he]
    rw [map_add,map_smul,h0,smul_zero,add_zero]
    exact hw
  exact ⟨e,he,h0⟩

def foot (v z : E) := z - z 0 • v

lemma foot_diff (v z : E) : z - foot v z = z 0 • v := sub_sub_cancel _ _

lemma flat (hv : v 0 = 1) (z : E) : foot v z 0 = 0 := by
  simp [foot,hv]

lemma face_mem (h : p 0 = 0) : p ∈ U := by
  exact ⟨⟨p,h.ge⟩,rfl⟩

lemma approach (h : p 0 = 0) (hv : v 0 = 1) :
    Tendsto (foot v) (𝓝[U] p) (𝓝[U] p) := by
  have hc : Continuous (foot v) :=
    continuous_id.sub ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).smul continuous_const)
  have he : foot v p = p := by simp [foot,h]
  apply tendsto_nhdsWithin_iff.mpr
  have ht := hc.tendsto p
  rw [he] at ht
  exact ⟨ht.mono_left nhdsWithin_le_nhds,Eventually.of_forall fun z => face_mem (flat hv z)⟩

lemma convex_small {P : E → Prop} (h : ∀ᶠ z in 𝓝[U] p, P z) :
    ∃ S : Set E, S ∈ 𝓝[U] p ∧ S ⊆ U ∧ Convex ℝ S ∧ ∀ z ∈ S, P z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)) self_mem_nhdsWithin,inter_subset_right,
    (convex_ball _ _).inter (𝓡∂ 3).convex_range,fun _ h => hs h⟩

lemma derivative {n : ℕ∞ω} (hf : ContDiffWithinAt ℝ n f U p) (hn : n ≠ 0) :
    ∀ᶠ z in 𝓝[U] p, HasFDerivWithinAt f (fderivWithin ℝ f U z) U z := by
  have h1 : ContDiffWithinAt ℝ 1 f U p := hf.of_le (by simpa [ENat.one_le_iff_ne_zero_withTop])
  filter_upwards [(h1.eventually (by simp)).filter_mono
    (nhdsWithin_mono _ (subset_insert _ _))] with z hz
  exact (hz.differentiableWithinAt one_ne_zero).hasFDerivWithinAt

end Robinson.Twist.Half

end JSPPenrose.FixedProfileJet.ExhaustionData
