import JSPPenrose.BrayNullFrame
import JSPPenrose.BrayNullCurvature

/-! The two orthogonal transverse directions have equal screened derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

variable {a : SpatialTangent x}

lemma Frame.trace (F : Frame d a v b) : tau d x = 𝑘 a a + 𝑘 v v + 𝑘 b b := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  rw [tau,d.intrinsicTrace_eq_sum _ x e,Fin.sum_univ_three,h₀,h₁,h₂]

lemma Frame.quadratic (F : Frame d a v b) :
    𝑘 (shape d x v) v = 𝑘 a v ^ 2 + 𝑘 v v ^ 2 + 𝑘 v b ^ 2 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  rw [d.tensor_symmetric,← shape_pair,← sum_pair d x e,Fin.sum_univ_three,h₀,h₁,h₂,
    d.metric.symm x a,d.metric.symm x v,d.metric.symm x b]
  simp only [shape_pair,d.tensor_symmetric x v a,sq]

variable [T2Space X]
lemma section_swap (d : SmoothInitialData X) (v b : SpatialTangent x) :
    d.metric.inner x (d.riemannTensor x b v v) b =
      d.metric.inner x (d.riemannTensor x v b b) v := by
  rw [d.riemannTensor_swap x v b,map_neg,neg_apply,Moments.Parallel.skew,neg_neg]

lemma Frame.ricci (F : Frame d a v b) :
    d.ricciValue x v v = 𝑔 (d.riemannTensor x v a a) v +
      𝑔 (d.riemannTensor x v b b) v := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  rw [d.ricciValue_eq_sum x e,Fin.sum_univ_three,h₀,h₁,h₂,
    d.riemannTensor_self,map_zero,add_zero,d.metric.symm x a,d.metric.symm x b,
    section_swap d v a,section_swap d v b]

include H

lemma twice (F : Frame d 𝑛 v b) :
    2 * screen R x v = 𝑔 (d.riemannTensor x v b b) v + 𝑘 b b * 𝑘 v v - 𝑘 v b ^ 2 := by
  rw [H.tangential F.av,F.ricci,F.trace,F.quadratic]
  ring

lemma same (F : Frame d 𝑛 v b) : screen R x v = screen R x b := by
  have h := H.twice F.swap
  rw [section_swap d v b,d.tensor_symmetric x b v] at h
  linarith only [h,H.twice F]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

