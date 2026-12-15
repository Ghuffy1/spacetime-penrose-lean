import JSPPenrose.BrayNullTrace

/-! The transverse trace of the normalized electric derivative is negative
twice its squared norm. -/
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

include H

lemma balance (x : X) :
    d.vectorDivergence (drift R) x + strength R x -
      d.secondFundamentalForm x (normal R x) (drift R x) = 0 := by
  have h := H.equations.balance x
  rw [show electric R = R.u • drift R from funext H.field,
    d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp))
      ((H.wreg x).mdifferentiableAt (by simp)),H.lapse] at h
  apply mul_left_cancel₀ (H.positive x).ne'
  rw [strength,pair]
  linarith only [h]

lemma normal_rate (x : X) :
    d.metric.inner x (d.connection (drift R) x (normal R x)) (normal R x) =
      strength R x + d.secondFundamentalForm x (normal R x) (drift R x) := by
  have he : pair d (drift R) (normal R) = fun _ => 0 := funext H.transverse
  have hz := derivative_pair (d:=d) H.wreg H.nreg (normal R x)
  rw [he,mvfderiv_const,zero_apply,d.metric.symm x (drift R x),
    H.acceleration ((d.metric.symm x _ _).trans (H.transverse x))] at hz
  rw [strength,pair]
  linarith only [hz]

lemma transverse_trace (F : Frame d 𝑛 v b) :
    𝑔 (𝑫 v) v + 𝑔 (𝑫 b) b = -(2 * strength R x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  have h := H.balance x
  rw [divergence_sum d x e,Fin.sum_univ_three,h₀,h₁,h₂,H.normal_rate] at h
  linarith only [h]

lemma transverse_norm (F : Frame d 𝑛 v b) :
    𝑔 𝑊 v ^ 2 + 𝑔 𝑊 b ^ 2 = strength R x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨e,h₀,h₁,h₂⟩ := F.basis
  rw [strength,pair,← sum_pair d x e 𝑊 𝑊,Fin.sum_univ_three,h₀,h₁,h₂,H.transverse,
    zero_mul,zero_add,d.metric.symm x v,d.metric.symm x b,sq,sq]

lemma negative [T2Space X] (F : Frame d 𝑛 v b) :
    2 * screen R x v = -strength R x := by
  rw [two_mul,show screen R x v + screen R x v = screen R x v + screen R x b
    from congrArg (screen R x v + ·) (H.same F),screen,screen]
  linarith only [H.transverse_trace F,H.transverse_norm F]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

