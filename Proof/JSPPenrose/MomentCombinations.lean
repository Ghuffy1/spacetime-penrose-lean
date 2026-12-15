import JSPPenrose.MomentExpansion

/-! All smooth time and space coefficients have order zero against the multiplier. -/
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


def eval (M : Separation.State (Slots d)) (w a : X → ℝ)
    (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) (f : X → ℝ) := M.L (test w a p f)

abbrev Basic (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ)
    (L : (E → ℝ) → ℝ) := Lower (P.response M w) (C o) Ω L

abbrev First (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ)
    (L : (E → ℝ) → ℝ) := Lower (JetRegularity.lift basis (P.response M w)) (C o) Ω L

lemma zero_time (M : Separation.State (Slots d)) (w : X → ℝ) (ha : C∞ a) :
    P.Basic M w (fun u => eval M w (fun _ => 1) 0 (fun y => P.cut u y * a y)) := by
  obtain ⟨h,hh,he⟩ := P.multiply_cut ha
  apply ((Lower.entry (P.response M w) (C o) Ω none).multiply hh).congr
  filter_upwards [he] with r hr
  intro u hu
  rw [hr _ hu,P.scalar]
  rfl

lemma zero_space (M : Separation.State (Slots d)) (w : X → ℝ) (ha : C∞ a) (i : J) :
    P.Basic M w (fun u => eval M w (fun _ => 0) (P.sp d i) (fun y => P.cut u y * a y)) := by
  obtain ⟨h,hh,he⟩ := P.multiply_cut ha
  apply ((Lower.entry (P.response M w) (C o) Ω (some i)).multiply hh).congr
  filter_upwards [he] with r hr
  intro u hu
  rw [hr _ hu,P.spatial]
  rfl

lemma basic (M : Separation.State (Slots d)) (w : X → ℝ) (ha : C∞ a) (hp : smoothCovector p) :
    P.Basic M w (fun u => eval M w a p (P.cut u)) := by
  have h := Lower.sum Finset.univ (fun i _ => P.zero_space M w (P.coefficient_reg d hp i) i)
  apply ((P.zero_time M w ha).add h).congr
  filter_upwards [P.flat_cuts] with r hr
  intro u hu
  unfold eval
  rw [P.expand d w a (P.cut u) p (hr _ hu),map_add,map_sum]

lemma promote {U : (E → ℝ) → ℝ} (h : P.Basic M w U) : P.First M w U := by
  obtain ⟨s,⟨c,hc,he⟩,hs⟩ := (Filter.Eventually.and h
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  have hh := Lower.sum Finset.univ (fun i _ =>
    (Lower.entry (JetRegularity.lift basis (P.response M w)) (C o) Ω (i,none)).multiply (hc i))
  apply hh.congr
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)] with r hr
  intro g hg
  exact (he _ ⟨hg.reg,hg.compact,fun y hy =>
    ⟨ball_subset_ball (le_of_lt hr) (hg.supp hy).1,(hg.supp hy).2⟩⟩).symm

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
