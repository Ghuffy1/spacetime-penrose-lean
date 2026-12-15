import JSPPenrose.MomentFactor
import JSPPenrose.MomentTestEquivalence

/-! The scalar coordinate density is converted to a genuine physical integral with no mass lost at the boundary. -/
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

lemma physical_integral (d : SmoothInitialData X) (hv : ContDiff ℝ ∞ v)
    (hf : InteriorTest f) (hu : ∀ y ∈ tsupport f, P.Room r y) :
    (∫ x, f x * P.restore d v x ∂d.volume) = ∫ z, push o f z * v z := by
  have hs := source hf hu
  let G := fun z => push o f z * (v z / (I₀).volumeDensity d z)
  have hg : ContinuousOn G (U₀).target := (push_reg hf hs).continuous.continuousOn.mul
    (hv.continuous.continuousOn.div ((I₀).volumeDensity_continuousOn d)
      fun _ hz => ((I₀).volumeDensity_pos d hz).ne')
  have hi : ∀ x ∈ (U₀).source, (𝓡∂ 3).IsInteriorPoint x :=
    fun _ h => interiorEuclideanChart_source_subset_interior o h
  have he := (I₀).integral_volumeDensity d hi G
    ((I₀).aestronglyMeasurable_coordinateVolume_of_continuousOn d hi hg)
  calc
    _ = ∫ x in (U₀).source, f x * P.restore d v x ∂d.volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)),zero_mul]
    _ = ∫ x in (U₀).source, G ((U₀) x) ∂d.volume := by
      apply setIntegral_congr_fun (U₀).open_source.measurableSet
      intro y hy
      change f y * P.restore d v y = G ((U₀) y)
      rw [show G ((U₀) y) = f y * (v ((U₀) y) / (I₀).volumeDensity d ((U₀) y)) by
        unfold G; rw [push_source hy]]
      by_cases h : y ∈ tsupport f
      · have h₁ : P.Flat ((U₀).symm ((U₀) y)) := by rw [(U₀).left_inv hy]; exact (hu y h).1
        rw [h₁.factor ((U₀).map_source hy),(U₀).left_inv hy]
        rfl
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
    _ = _ := he
    _ = ∫ z in (U₀).target, push o f z * v z := by
      apply setIntegral_congr_fun (U₀).open_target.measurableSet
      intro z hz
      have h' := (I₀).volumeDensity_pos d hz
      unfold G
      field_simp
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have h : push o f z = 0 := indicator_of_notMem hz _
      rw [h,zero_mul]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
