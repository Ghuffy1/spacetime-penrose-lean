import JSPPenrose.VariationMetricIdentity

/-! Stationarity from the smooth active moments and the three compact constraint tests. -/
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

def MetricLaw (M : Separation.State (Slots d)) (w : X → ℝ) : Prop :=
  ∀ (f : X → ℝ) (_ : InteriorTest f) (V W : SpatialVectorField X),
    Regular V → Regular W →
    M.L (sample d w (MetricTest.time d f V W) (MetricTest.space d f V W)) = 0

structure LocalTests (M : Separation.State (Slots d)) (w : X → ℝ) : Prop where
  conformal : ∀ f, InteriorTest f → M.L (sample d w (confTime d f) (confSpace d f)) = 0
  stress : StressLaw M w
  metric : MetricLaw M w

theorem Interior.metric_coeff (H : Interior w M R) (e : AsymptoticEnd X) (h : MetricLaw M w)
    (x : X) (v z : SpatialTangent x) : MetricCoefficient R x v z = 0 := by
  obtain ⟨V,hv,rfl⟩ := through_vector v
  obtain ⟨W,hw,rfl⟩ := through_vector z
  suffices -2 * MetricCoefficient R x (V x) (W x) = 0 by linarith only [this]
  refine divergence_coefficient d e (MetricTest.coefficient_continuous R hv hw) ?_ x
  intro f hf
  refine ⟨MetricTest.current R f V W,
    pairing R (MetricTest.time d f V W) (MetricTest.space d f V W),
    MetricTest.current_reg R hf.1 hv hw,fun _ hy => MetricTest.current_zero R V W hy,
    MetricTest.div_current R hf.1 hv hw,?_⟩
  exact (H.compact e (MetricTest.onCompact d hf hv hw)).2.2.symm.trans (h f hf V W hv hw)

theorem Interior.adjoint (H : Interior w M R) (e : AsymptoticEnd X)
    (hd : d.SatisfiesDominantEnergyCondition) (L : LocalTests M w) : Adjoint R where
  toMomentumTest := H.momentum e L.stress
  nonnegative := H.lapse
  active := H.active hd
  conformal := H.balance e L.conformal
  metric := H.metric_coeff e L.metric

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
