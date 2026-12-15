import JSPPenrose.EndOrbitDensity

/-! Every positive multiple of an actual coordinate metric admits an orthonormal linear frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist
open SmoothFlow ContinuousLinearMap
open scoped Develop.Instances
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Develop
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

def Framed (g : G) := ∃ J : E ≃L[ℝ] E, ∀ a b, g (J a) (J b) = inner ℝ a b

lemma framed_of_linear (g : G) (J : E →L[ℝ] E) (h : ∀ a b, g (J a) (J b) = inner ℝ a b) :
    Framed g := by
  have hi : Function.Injective J.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hh := h v v
    change J v = 0 at hv
    rw [hv,map_zero,real_inner_self_eq_norm_sq] at hh
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh.symm)
  exact ⟨ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)),h⟩

lemma Framed.scale {g : G} (h : Framed g) {r : ℝ} (hr : 0 < r) : Framed (r • g) := by
  obtain ⟨J,hJ⟩ := h
  apply framed_of_linear _ ((Real.sqrt r)⁻¹ • J.toContinuousLinearMap)
  intro a b
  simp only [smul_apply,ContinuousLinearEquiv.coe_coe,map_smul,hJ,smul_eq_mul]
  have ht := Real.sqrt_pos.mpr hr
  field_simp
  rw [Real.sq_sqrt hr.le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] (c : SmoothCoordinateChart M) (d : SmoothInitialData M)

lemma frame_source {p : M} (hp : p ∈ c.chart.source) : Framed (form c d (c.chart p)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have hr : Module.finrank ℝ (SpatialTangent p) = 3 :=
    (show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin)
  let B := (stdOrthonormalBasis ℝ (SpatialTangent p)).reindex (finCongr hr)
  let L := B.repr.symm.toContinuousLinearEquiv
  let J := (mfderiv (𝓡∂ 3) 𝓘(ℝ, E) c.chart p).comp L.toContinuousLinearMap
  apply framed_of_linear _ J
  intro a b
  change form c d (c.chart p) (push c p (L a)) (push c p (L b)) = inner ℝ a b
  rw [push_metric c d hp]
  exact B.repr.symm.inner_map_map a b

lemma frame_target {z : E} (hz : z ∈ c.chart.target) : Framed (form c d z) := by
  have h := frame_source c d (c.chart.map_target hz)
  rwa [c.chart.right_inv hz] at h

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
