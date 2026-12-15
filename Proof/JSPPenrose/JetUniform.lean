import JSPPenrose.VariationIntegrability

/-! Uniform differentiability for continuous families indexed by a compact space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


def switch : C(K, E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K,F) :=
    { toFun := fun f =>
        { toFun := fun x => (ContinuousLinearMap.apply ℝ F x).compLeftContinuous ℝ K f
          map_add' := by intros;ext;simp [map_add]
          map_smul' := by intros;ext;simp [map_smul] }
      map_add' := by intros;ext;rfl
      map_smul' := by intros;ext;rfl }
  refine LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := E) (G := C(K,F))
    (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ) L 1 fun f x => ?_
  rw [one_mul]
  apply ((L f x).norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg x))).2
  exact fun t => ((f t).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg x))

lemma switch_apply (f : C(K, E →L[ℝ] F)) (x : E) (t : K) :
    switch f x t = f t x := rfl

omit [NormedSpace ℝ E] in
lemma near {H : Type*} [NormedAddCommGroup H] {g : E → H}
    (hg : Continuous g) (x : E) {ε : ℝ} (hε : 0 < ε) :
    {y : E | ‖g y - g x‖ < ε} ∈ 𝓝 x :=
  (isOpen_lt (hg.sub continuous_const).norm continuous_const).mem_nhds
    (show ‖g x - g x‖ < ε by simpa using hε)

lemma uniform_derivative {f : E → C(K,F)} {g : E → C(K,E →L[ℝ] F)}
    (hg : Continuous g) (hf : ∀ x t, HasFDerivAt (fun y => f y t) (g x t) x) (x : E) :
    HasFDerivAt f (switch (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hs := near (H := C(K,E →L[ℝ] F)) (g := g) hg x hε
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply ((f y - f x - switch (g x) (y-x)).norm_le (mul_nonneg hε.le (norm_nonneg (y-x)))).2
  intro t
  have hb (z : E) (hz : z ∈ ball x r) : ‖g z t - g x t‖ ≤ ε := by
    have ht : ‖g z - g x‖ < ε := ha hz
    exact ((g z - g x).norm_coe_le_norm t).trans ht.le
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fun z => g z t) (fun z _ => (hf z t).hasFDerivWithinAt) hb (mem_ball_self hr) hy

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
