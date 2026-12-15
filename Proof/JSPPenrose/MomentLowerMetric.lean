import JSPPenrose.MomentMetricSample

/-! All nonprincipal metric terms remaining after the conformal cancellation have distributional order at most one. -/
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

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


open MetricTest


omit [T2Space X] in
lemma first_component (M : Separation.State (Slots d)) (w : X → ℝ)
    (ha : C∞ a) (hp : smoothCovector p) (i : J) :
    P.First M w (fun u => eval M w a p (dir (P.field i) (P.cut u))) := by
  apply ((P.basic M w ha hp).differentiate basis i).congr
  filter_upwards [P.dir_cut] with r hr
  intro u hu
  rw [hr u hu i]

lemma metric_first (M : Separation.State (Slots d)) (w : X → ℝ)
    (h : Regular V) (k : Regular W) :
    P.First M w (fun u => eval M w (time₀ d V W) (space₀ d V W) (P.cut u) +
      ∑ i, eval M w (time₁ d V W (P.slot i)) (space₁ d V W (P.slot i))
        (dir (P.field i) (P.cut u))) := by
  apply JetRegularity.Lower.add
  · exact P.promote (P.basic M w (time₀_reg d h k) (space₀_reg d h k))
  · exact Lower.sum Finset.univ (fun i _ => P.first_component M w
      (time₁_reg d h k (P.slot_reg i)) (space₁_reg d h k (P.slot_reg i)) i)

lemma principal_first (H : LocalTests M w) (h : Regular V) (k : Regular W) :
    P.First M w (fun u => eval M w (fun _ => 1) 0 (principal V W (P.cut u))) := by
  apply ((P.metric_first M w h k).scale (-1)).congr
  filter_upwards [P.flat_cuts] with r hr
  intro u hu
  have hf := P.cut_test hu
  have ht : InteriorTest (traceG d (P.cut u) V W) :=
    ⟨traceG_reg d hf.1 h k,hf.2.1.of_isClosed_subset (isClosed_tsupport _) (traceG_support d V W),
      (traceG_support d V W).trans hf.2.2⟩
  have he := H.metric _ hf V W h k
  rw [P.metric_sample d w hf.1 h k (hr u hu),map_add,map_add,map_add,map_sum,H.conformal _ ht,
    zero_add] at he
  rw [neg_one_mul]
  exact neg_eq_of_add_eq_zero_right he

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
