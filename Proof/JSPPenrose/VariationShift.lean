import JSPPenrose.VariationStress
import JSPPenrose.VariationThrough
import JSPPenrose.StationaryMomentum

/-! Recovering the complete shift equation from the dyadic constraint tests. -/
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

open ContinuousLinearMap
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 105000

def StressLaw (M : Separation.State (Slots d)) (w : X → ℝ) : Prop :=
  ∀ (f : X → ℝ) (_ : InteriorTest f) (V W : SpatialVectorField X),
    Regular V → Regular W →
    M.L (sample d w (stressTime d f V W) (stressSpace d f V W)) = 0

theorem Interior.shift (H : Interior w M R) (e : AsymptoticEnd X)
    (h : StressLaw M w) (x : X) (v z : SpatialTangent x) : shiftCoeff R x v z = 0 := by
  obtain ⟨V,hv,rfl⟩ := through_vector v
  obtain ⟨W,hw,rfl⟩ := through_vector z
  refine divergence_coefficient d e (shift_smooth R hv hw).continuous ?_ x
  intro f hf
  have hr : Regular (f • atom R V W) :=
    fun y => (hf.1 y).smul_section (atom_regular R hv hw y)
  refine ⟨f • atom R V W, pairing R (stressTime d f V W) (stressSpace d f V W),
    hr,?_,stress_identity R hf.1 hv hw,?_⟩
  · intro y hy
    change f y • atom R V W y = 0
    rw [(test_vanishes (d := d) hy).1,zero_smul]
  exact (H.compact e (stress_compact d hf hv hw)).2.2.symm.trans (h f hf V W hv hw)

omit [T2Space X] in
lemma shift_trace (hs : ∀ x v z, shiftCoeff R x v z = 0) (x : X) :
    d.vectorDivergence R.Y x = -(R.u x * tau d x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [divergence_sum d x e,tau,d.intrinsicTrace_eq_sum _ _ e,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := hs x (e i) (e i)
  unfold shiftCoeff at h
  rw [d.metric.symm x (e i)] at h
  linarith only [h]

theorem Interior.momentum (H : Interior w M R) (e : AsymptoticEnd X)
    (h : StressLaw M w) : MomentumTest R := by
  constructor
  intro x v z
  have ht := shift_trace (H.shift e h) x
  have hs := H.shift e h x v z
  unfold shiftCoeff at hs
  rw [Momentum,ht]
  linarith only [hs]

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
