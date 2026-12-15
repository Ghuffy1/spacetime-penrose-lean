import JSPPenrose.MomentRepresentatives
import JSPPenrose.MomentLocalBound

/-! Reading the localized four component identities as integrals against smooth physical fields. -/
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


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)

variable {r : ℝ} {P}

variable {b : Option J → E → ℝ}

structure Readout (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ)
    (r : ℝ) (b : Option J → E → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (b i)
  value : ∀ i : Option J, ∀ g : E → ℝ, Test (ball (C o) r ∩ Ω) g →
    P.response M w i g = ∫ z, g z * b i z

namespace Readout
variable (B : P.Readout M w r b) (hf : InteriorTest f) (hu : ∀ y ∈ tsupport f, P.Room r y)
include B hf hu

lemma scalar_value :
    M.L (test w (fun _ => 1) 0 f) = ∫ y, f y * P.restore d (b none) y ∂d.volume := by
  have ht := B.value none _ (push_test hf hu)
  rw [P.scalar,cut_push hf hu,← physical_integral d (B.smooth none) hf hu] at ht
  exact ht

lemma vector_value (i : J) :
    M.L (test w (fun _ => 0) (P.sp d i) f) =
      ∫ y, f y * P.restore d (b (some i)) y ∂d.volume := by
  have ht := B.value (some i) _ (push_test hf hu)
  rw [P.spatial,cut_push hf hu,← physical_integral d (B.smooth (some i)) hf hu] at ht
  exact ht

lemma coefficient_value (hp : smoothCovector p) (i : J) :
    M.L (test w (fun _ => 0) (P.sp d i) (fun x => f x * P.coefficient d p i x)) =
      ∫ y, (f y * P.coefficient d p i y) * P.restore d (b (some i)) y ∂d.volume := by
  obtain ⟨hg,hg'⟩ := multiply_test hf (P.coefficient_reg d hp i)
  exact B.vector_value hg (fun y hy => hu y (hg' hy)) i

end Readout
end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
