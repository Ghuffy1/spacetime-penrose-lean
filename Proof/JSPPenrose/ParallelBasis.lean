import JSPPenrose.ParallelField

/-! Parallel extensions of an orthonormal basis and contraction with a dual frame. -/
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

structure Frame (d : SmoothInitialData X) (x : X) (B : ι → SpatialVectorField X) : Prop where
  flat : ∀ i, Flat d x (B i)
  resolve : ∀ v : SpatialTangent x, ∑ i, d.metric.inner x (B i x) v • B i x = v

theorem frame (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (SpatialTangent x), ∃ B : ι → SpatialVectorField X,
      Frame d x B ∧ ∀ i, B i x = e i := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e
  choose B hB hx using fun i => extend d (e i)
  refine ⟨B,⟨hB,fun v => ?_⟩,hx⟩
  simp only [hx]
  exact e.sum_repr' v

omit [T2Space X] in
lemma trace_dual (d : SmoothInitialData X) (P Q : ι → SpatialTangent x)
    (h : ∀ v, ∑ i, d.metric.inner x (Q i) v • P i = v)
    (A : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr A = ∑ i, d.metric.inner x (A (P i)) (Q i) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [trace_sum d x e]
  have hl (v : SpatialTangent x) :
      d.metric.inner x (A v) v = ∑ i, d.metric.inner x (Q i) v * d.metric.inner x (A (P i)) v := by
    have hh := congrArg (fun z => d.metric.inner x (A z) v) (h v).symm
    simpa only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] using hh
  conv_lhs => arg 2; ext k; rw [hl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [d.metric.symm x (A (P i)),← sum_pair d x e (Q i) (A (P i))]
  exact Finset.sum_congr rfl fun k _ => by rw [d.metric.symm x (A (P i))]

omit [T2Space X] in
lemma trace_window {o : X} {P : Local.Window o} (h : P.Flat x)
    (A : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr A = ∑ i, d.metric.inner x (A (P.field i x)) (d.gradient (P.slot i) x) := by
  exact trace_dual d (fun i => P.field i x) (fun i => d.gradient (P.slot i) x)
    (fun v => by simp only [d.gradient_pairing,h.frame]) A

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
