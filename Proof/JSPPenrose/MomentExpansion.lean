import JSPPenrose.MomentSystem

/-! Pointwise expansion of scalar and covector samples in the dual frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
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


def sp (P : Window o) (d : SmoothInitialData X) (i : J) (x : X) :=
  d.metric.inner x (P.field i x)

def coefficient (P : Window o) (d : SmoothInitialData X)
    (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) (i : J) (x : X) := p x (P.dual d i x)

lemma coefficient_reg (d : SmoothInitialData X) (hp : smoothCovector p) (i : J) :
    C∞ (P.coefficient d p i) := hp _ (P.dual_reg d i)

lemma expand (d : SmoothInitialData X) (w a f : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ)
    (hf : ∀ y ∈ tsupport f, P.Flat y) :
    test (d := d) w a p f =
      test w (fun _ => 1) 0 (fun y => f y * a y) +
      ∑ i, test w (fun _ => 0) (P.sp d i) (fun y => f y * P.coefficient d p i y) := by
  funext z
  rcases z with _|z
  · simp [test,Finset.sum_apply]
  by_cases h : z.base ∈ tsupport f
  · have he := (hf _ h).covector d z.v (p z.base)
    simp only [Pi.add_apply,Finset.sum_apply,test,Pi.zero_apply,zero_apply,add_zero,mul_one,
      zero_add,coefficient,sp,← Finset.sum_div,mul_assoc,← Finset.mul_sum,he]
    ring
  · simp [test,Finset.sum_apply,image_eq_zero_of_notMem_tsupport h]

lemma flat_cuts :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u, Test (ball (C o) r ∩ Ω) u →
      ∀ y ∈ tsupport (P.cut u), P.Flat y := by
  filter_upwards [P.restrict_to_cut P.near] with r hr
  intro u hu y hy
  have ht := P.cut_support u hy
  exact hr y ht.1 (hu.supp ht.2).1

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
