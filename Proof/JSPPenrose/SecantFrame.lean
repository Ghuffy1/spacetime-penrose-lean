import JSPPenrose.SecantInverse
import JSPPenrose.DustExterior

/-! Testing a first variation along a vector whose base point and coordinate components both move. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

open Patch Parallel
variable {o : X} {P : Local.Window o} {u : E} {D : ℝ → SmoothInitialData X}
  {A : Operator X} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
local notation "𝑐" => extChartAt (𝓡∂ 3) o
local notation "𝑔" => d.metric.inner
local notation "𝑚" => d.intrinsicEnergyDensity
local notation "𝐽" => d.momentumCovector

variable {S : Type*} [TopologicalSpace S] {z : S} {b : S → X}

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma change_section {ι : Type*} [Fintype ι] (L : ℝ → ∀ y, SpatialTangent (b y) →L[ℝ] ℝ)
    (l : SpatialTangent (b z) →L[ℝ] ℝ) (B : ι → ∀ y, SpatialTangent (b y))
    (r : ι → S → ℝ) (hr : ∀ i, ContinuousAt (r i) z)
    (h : ∀ i, Change (fun s y => L s y (B i y)) z (l (B i z))) :
    Change (fun s y => L s y (∑ i, r i y • B i y)) z (l (∑ i, r i z • B i z)) := by
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Change.sum
  intro i
  exact ((Change.fixed (hr i)).mul (h i)).congr (by ring)

omit [T2Space X] in
lemma chart_reconstruct (h : P.Flat x) (r : ℝ) (u : E) :
    (∑ i, (r * Local.coord i u) • P.field i x) = r • axes 𝑐 u x := by
  apply (Chart.coord h.1).invertible.injective
  simp only [map_sum,map_smul,h.axis,(Chart.coord h.1).axes_right,mul_smul,
    ← Finset.smul_sum]
  exact congrArg (fun v : E => r • v) (Local.decompose u)

omit [T2Space X] in
lemma change_axes (P : Local.Window o) (r : ℝ)
    (L : ℝ → ∀ y : X × E, SpatialTangent y.1 →L[ℝ] ℝ)
    (l : SpatialTangent o →L[ℝ] ℝ)
    (h : ∀ i, Change (fun s (y : X × E) => L s y (P.field i y.1)) (o,u) (l (P.field i o))) :
    Change (fun s (y : X × E) => L s y (r • axes 𝑐 y.2 y.1)) (o,u) (l (r • axes 𝑐 u o)) := by
  have hh := change_section (b:=Prod.fst) (z := (o,u)) L l (fun i y => P.field i y.1)
    (fun i y => r * Local.coord i y.2)
    (fun i => continuousAt_const.mul ((Local.coord i).continuous.comp continuous_snd).continuousAt) h
  dsimp only at hh
  rw [chart_reconstruct P.near.self_of_nhds] at hh
  apply hh.local_eq
  · filter_upwards [continuousAt_fst.eventually P.near] with y hy
    rw [chart_reconstruct hy]
  filter_upwards [tendsto_snd.eventually (continuousAt_fst.eventually P.near)] with q hq
  rw [chart_reconstruct hq]

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
