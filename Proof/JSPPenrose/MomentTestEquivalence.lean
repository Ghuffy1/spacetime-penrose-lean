import JSPPenrose.MomentPush

/-! Testing a physical component through its coordinate representative uses exactly the original function. -/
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


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)

variable {r : ℝ} {P}

lemma push_test (hf : InteriorTest f) (hu : ∀ y ∈ tsupport f, P.Room r y) :
    Test (ball (C o) r ∩ Ω) (push o f) := by
  have hs := source hf hu
  have hp := push_support hf hs
  refine ⟨push_reg hf hs, (hf.2.1.isCompact.image_of_continuousOn
    ((U₀).continuousOn.mono hs)).of_isClosed_subset (isClosed_tsupport _) hp,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hp hz
  exact ⟨(hu y hy).2,interior_mono (extChartAt_target_subset_range o) (hs hy).2⟩

lemma cut_push (hf : InteriorTest f) (hu : ∀ y ∈ tsupport f, P.Room r y) :
    P.cut (push o f) = f := by
  have hs := source hf hu
  funext y
  by_cases hy : y ∈ tsupport f
  · have he : push o f (C y) = f y := by
      change push o f ((U₀) y) = f y
      rw [push_eq ((U₀).map_source (hs hy)),(U₀).left_inv (hs hy)]
    rw [cut,he,(hu y hy).1.2.self_of_nhds,one_mul]
  rw [cut,image_eq_zero_of_notMem_tsupport hy]
  by_cases ht : y ∈ tsupport P.χ
  · have hz : C y ∉ tsupport (push o f) := by
      intro hn
      obtain ⟨z,hz,he⟩ := push_support hf hs hn
      have he' : z = y := (C).injOn (hu z hz).1.1 (P.inside ht) he
      exact hy (he' ▸ hz)
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport ht,zero_mul]

lemma push_source (hx : x ∈ (U₀).source) :
    push o f ((U₀) x) = f x := by
  rw [push_eq ((U₀).map_source hx),(U₀).left_inv hx]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
