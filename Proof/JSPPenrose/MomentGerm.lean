import JSPPenrose.MomentWindow

/-! Coordinate replacement for smooth coefficients on the full support of each sufficiently small test. -/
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


omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma restrict_to_cut {Q : X → Prop} (h : ∀ᶠ y in 𝓝 o, Q y) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y ∈ tsupport P.χ, C y ∈ ball (C o) r → Q y := by
  have hy := eventually_nhdsWithin_iff.mp ((Chart.out o).eventually h)
  obtain ⟨s,hs,ht⟩ := Metric.mem_nhds_iff.mp hy
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)] with r hr
  intro y hχ hx
  have he : C y ∈ Half := ⟨(chartAt (EuclideanHalfSpace 3) o) y,rfl⟩
  have hh : Q ((C).symm (C y)) := ht (ball_subset_ball (le_of_lt hr) hx) he
  rwa [(C).left_inv (P.inside hχ)] at hh

omit [T2Space X] in
lemma smooth_model (hf : C∞ f) (x : X) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ ∀ᶠ y in 𝓝 x, f y = h (extChartAt (𝓡∂ 3) x y) := by
  obtain ⟨h,hh,he⟩ := Chart.extend_local (o := x) (Eventually.of_forall hf)
  refine ⟨h,hh,?_⟩
  filter_upwards [(Chart.into x).eventually he,extChartAt_source_mem_nhds (I := 𝓡∂ 3) x] with y hy hy'
  rw [hy,Function.comp_apply,(extChartAt (𝓡∂ 3) x).left_inv hy']

omit [T2Space X] in
lemma multiply_cut (hf : C∞ f) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u, JetRegularity.Test (ball (C o) r ∩ Ω) u →
        (fun y => P.cut u y * f y) = P.cut (fun z => u z * h z) := by
  obtain ⟨h,hh,he⟩ := smooth_model hf o
  refine ⟨h,hh,?_⟩
  filter_upwards [P.restrict_to_cut he] with r hr
  intro u hu
  funext y
  by_cases hy : y ∈ tsupport (P.cut u)
  · have ht := P.cut_support u hy
    rw [hr _ ht.1 (hu.supp ht.2).1]
    exact mul_assoc _ _ _
  · unfold cut
    rw [← mul_assoc]
    have hz : P.χ y * u (C y) = 0 := by
      change P.cut u y = 0
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hz,zero_mul,zero_mul]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
