import JSPPenrose.MomentSpatial

/-! Expression of the first derivative terms of the metric variation in the cutoff coframe. -/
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


variable {P}

omit [T2Space X] in
lemma Flat.expand_deriv (h : P.Flat x) (f : X → ℝ) (v : SpatialTangent x) :
    ∑ i, dir (P.field i) f x * δ (P.slot i) x v = δ f x v := by
  have he := congrArg (δ f x) (h.frame v)
  simpa only [map_sum,map_smul,smul_eq_mul,dir,mul_comm] using he

omit [T2Space X] in
lemma Flat.first_time (h : P.Flat x) (d : SmoothInitialData X) (V W : SpatialVectorField X)
    (f : X → ℝ) :
    ∑ i, dir (P.field i) f x * time₁ d V W (P.slot i) x = time₁ d V W f x := by
  simp only [time₁,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  unfold dir
  rw [show (∑ i, δ f x (P.field i x) * δ (P.slot i) x (drift d V W x)) = _ from
    h.expand_deriv f _,show (∑ i, δ f x (P.field i x) * δ (P.slot i) x (W x)) = _ from
    h.expand_deriv f _,show (∑ i, δ f x (P.field i x) * δ (P.slot i) x (V x)) = _ from
    h.expand_deriv f _]

omit [T2Space X] in
lemma Flat.first_space (h : P.Flat x) (d : SmoothInitialData X)
    (V W : SpatialVectorField X) (f : X → ℝ) (v : SpatialTangent x) :
    ∑ i, dir (P.field i) f x * space₁ d V W (P.slot i) x v = space₁ d V W f x v := by
  have ha (c : ℝ) (z : SpatialTangent x) :
      ∑ i, dir (P.field i) f x * (c * δ (P.slot i) x z) = c * δ f x z := by
    simp_rw [mul_left_comm (dir _ _ _) c]
    rw [← Finset.mul_sum,h.expand_deriv]
  have hb (c : ℝ) (z : SpatialTangent x) :
      ∑ i, dir (P.field i) f x * (2 * (δ (P.slot i) x z * c)) = 2 * (δ f x z * c) := by
    simp_rw [← mul_assoc (2:ℝ),← mul_assoc (dir _ _ _) _ c]
    rw [← Finset.sum_mul,ha]
  simp only [space₁,sub_apply,smul_apply,smul_eq_mul,add_apply,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,ha]
  exact congrArg (fun b => _ - b) (congrArg₂ (· + ·) (hb _ (W x)) (hb _ (V x)))

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
