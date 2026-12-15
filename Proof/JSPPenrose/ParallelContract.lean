import JSPPenrose.ParallelRiemann

/-! Contracted second Bianchi identity for the intrinsic Ricci tensor. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

omit [T2Space X] in
lemma split_term (h : Flat d x V) (k : Flat d x W) (l : Flat d x U) :
    δ (rm d W U U W) x (V x) = δ (rm d U V W U) x (W x) + δ (rm d W V U W) x (U x) := by
  have hh := bianchi h k l l k
  rw [back_swap d l.reg h.reg l.reg k.reg,front_swap d V W U W,mvfderiv_neg,mvfderiv_neg,
    neg_apply,neg_apply] at hh
  linarith only [hh]

include H in
lemma contracted (h : Flat d x V) :
    (∑ i, δ (ric d (B i) V) x (B i x)) = δ d.scalarCurvature x (V x) / 2 := by
  rw [d_scalar H]
  have he (i k) := split_term h (H.flat k) (H.flat i)
  let a (i k : ι) := δ (rm d (B k) V (B i) (B k)) x (B i x)
  have hs (i) : δ (ric d (B i) V) x (B i x) = ∑ k, a i k :=
    ric_derivative H (H.flat i).reg h.reg _
  have hz (i k) : δ (rm d (B k) (B i) (B i) (B k)) x (V x) = a k i + a i k := he i k
  simp only [hs,hz,Finset.sum_add_distrib]
  rw [show (∑ i, ∑ k, a k i) = ∑ k, ∑ i, a k i from Finset.sum_comm]
  ring

lemma divergence_ricci (h : Flat d x V) :
    d.vectorDivergence (applyField (ricOp d) V) x = δ d.scalarCurvature x (V x) / 2 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  obtain ⟨B,H,hB⟩ := frame d x e
  rw [divergence_sum d x e,← contracted H h]
  apply Finset.sum_congr rfl
  intro i _
  have he : ric d (B i) V = pair d (applyField (ricOp d) V) (B i) := by
    funext y
    rw [ric,pair,applyField,ric_inner,ricci_swap]
  rw [he,derivative_pair (ric_smooth d V h.reg) (H.flat i).reg,(H.flat i).jet,zero_apply,
    map_zero,add_zero,hB]

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
