import JSPPenrose.MomentJet

/-! Exact decomposition of the sampled metric variation into the conformal, zeroth, first and principal terms. -/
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
lemma first_decomposition (d : SmoothInitialData X) (V W : SpatialVectorField X)
    (hs : ∀ y ∈ tsupport f, P.Flat y) (x : X) (v : SpatialTangent x) :
    (∑ i, dir (P.field i) f x *
      (time₁ d V W (P.slot i) x + space₁ d V W (P.slot i) x v)) =
        time₁ d V W f x + space₁ d V W f x v := by
  by_cases hx : x ∈ tsupport f
  · simp only [mul_add,Finset.sum_add_distrib,(hs x hx).first_time,(hs x hx).first_space]
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  simp [dir_zero hx,time₁,space₁,mvfderiv_eq_of_eventuallyEq he,mvfderiv_const]

def principal (V W : SpatialVectorField X) (f : X → ℝ) (x : X) :=
  dir V (dir W f) x + dir W (dir V f) x

lemma metric_sample (d : SmoothInitialData X) (w : X → ℝ)
    (hf : C∞ f) (h : Regular V) (k : Regular W) (hs : ∀ y ∈ tsupport f, P.Flat y) :
    sample d w (time d f V W) (MetricTest.space d f V W) =
      sample d w (confTime d (traceG d f V W)) (confSpace d (traceG d f V W)) +
      test w (time₀ d V W) (space₀ d V W) f +
      (∑ i, test w (time₁ d V W (P.slot i)) (space₁ d V W (P.slot i)) (dir (P.field i) f)) +
      test w (fun _ => 1) 0 (principal V W f) := by
  funext z
  rcases z with _|z
  · simp [sample,test,Finset.sum_apply]
  simp only [sample,test,Pi.add_apply,Finset.sum_apply,← Finset.sum_div,
    P.first_decomposition d V W hs,time_split d hf h k,space_split d hf h k,principal,
    Pi.zero_apply,zero_apply]
  ring

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
