import JSPPenrose.MixedPath

/-! Uniform control of all plane coefficients by the trace of the squared variation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {A : Operator X} {v u : SpatialTangent x}
local notation "g₀" => d.metric.inner x

omit [T2Space X]
lemma nonneg (d : SmoothInitialData X) (v : SpatialTangent x) : 0 ≤ d.metric.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (d.metric.pos _ _ hv).le

lemma projection (hv : g₀ v v = 1) (u : SpatialTangent x) : g₀ u v ^ 2 ≤ g₀ u u := by
  have h := nonneg d (u - g₀ u v • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hv,d.metric.symm x v u] at h
  linarith

lemma pair_bound {M : ℝ} (hv : g₀ v v ≤ M) (hu : g₀ u u ≤ M) : |g₀ v u| ≤ M := by
  have h := nonneg d (v - u)
  have k := nonneg d (v + u)
  simp only [map_sub,map_add,sub_apply,add_apply,d.metric.symm x u v] at h k
  rw [abs_le]
  constructor <;> linarith

lemma square_bound (h : Dust.Symmetric d A) (hv : g₀ v v = 1) :
    g₀ (A x v) (A x v) ≤ Dust.trace (Polynomial.product A) x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (SpatialTangent x)
  have he : ∑ i, g₀ (A x v) (b i) * g₀ (b i) (A x v) = g₀ (A x v) (A x v) :=
    b.sum_inner_mul_inner _ _
  rw [← he,Dust.trace,trace_sum d x b]
  apply Finset.sum_le_sum
  intro i _
  rw [Polynomial.product,comp_apply,d.metric.symm x (b i),h x v,h x (A x (b i)),
    ← pow_two]
  exact projection hv _

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
