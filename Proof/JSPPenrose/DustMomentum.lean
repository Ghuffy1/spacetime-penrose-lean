import JSPPenrose.VariationActiveMove
import JSPPenrose.VariationThrough

/-! The smooth metric dual of momentum and its first derivative on the active directions. -/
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

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

def current (d : SmoothInitialData X) : SpatialVectorField X := fun x =>
  letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  letI : CompleteSpace (SpatialTangent x) := FiniteDimensional.completeSpace ℝ (SpatialTangent x)
  (InnerProductSpace.toDual ℝ (SpatialTangent x)).symm (d.momentumCovector x)

omit [T2Space X] in
lemma current_pair (w : SpatialTangent x) : d.metric.inner x (current d x) w = J x w := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : CompleteSpace (SpatialTangent x) := FiniteDimensional.completeSpace ℝ (SpatialTangent x)
  exact InnerProductSpace.toDual_symm_apply (x := w) (y := J x)

omit [T2Space X] in
lemma current_reg (d : SmoothInitialData X) : Regular (current d) := by
  intro point
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨d.metric.inner, d.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ X)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply d.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  simp only [current_pair]
  exact d.momentumCovector_smoothAt (hframe.contMDiffAt trivialization.open_baseSet hpoint index)

omit [T2Space X] in
lemma current_derivative (h : Regular V) (u : SpatialTangent x) :
    d.metric.inner x (d.connection (current d) x u) (V x) =
      δ (fun y => J y (V y)) x u - J x (d.connection V x u) := by
  have hh := derivative_pair (d := d) (x := x) (current_reg d) h u
  rw [show pair d (current d) V = fun y => J y (V y) from funext fun _ => current_pair _,
    current_pair] at hh
  linarith only [hh]

lemma current_active (hd : d.SatisfiesDominantEnergyCondition)
    (z : Ray d) : current d z.base = (-μ z.base) • z.v := by
  obtain ⟨V,h,he⟩ := through_vector z.v
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change d.metric.inner z.base _ w = d.metric.inner z.base ((-μ z.base) • z.v) w
  rw [current_pair,map_smul,smul_apply,smul_eq_mul]
  linarith only [z.contraction hd h he w]

lemma current_active_derivative (hd : d.SatisfiesDominantEnergyCondition)
    (z : Ray d) (hi : z.base ∈ (𝓡∂ 3).interior X) (u : SpatialTangent z.base) :
    d.metric.inner z.base (d.connection (current d) z.base u) z.v = - δ μ z.base u := by
  obtain ⟨V,h,he⟩ := through_vector z.v
  have hh := z.moved_zero hd hi h he u
  rw [moved] at hh
  rw [← he,current_derivative h]
  linarith only [hh]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
