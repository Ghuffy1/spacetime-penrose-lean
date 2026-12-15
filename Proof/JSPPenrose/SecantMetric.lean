import JSPPenrose.SecantFrame

/-! Intrinsic first variations determine the metric and momentum changes along moving chart vectors. -/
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

structure First (d : SmoothInitialData X) (D : ℝ → SmoothInitialData X) (A : Operator X)
    (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) : Prop where
  initial : D 0 = d
  metric : ∀ x (V W : SpatialVectorField X), Regular V → Regular W →
    Change (fun s y => (D s).metric.inner y (V y) (W y)) x
      (2 * d.metric.inner x (A x (V x)) (W x))
  energy : ∀ x, Change (fun s => (D s).intrinsicEnergyDensity) x (a x)
  momentum : ∀ x (V : SpatialVectorField X), Regular V →
    Change (fun s y => (D s).momentumCovector y (V y)) x (p x (V x))

namespace First
variable (H : First d D A a p)
include H
omit [T2Space X]

lemma covector (P : Local.Window o) (r : ℝ) (u : E) :
    Change (fun s (y : X × E) => (D s).momentumCovector y.1 (r • axes 𝑐 y.2 y.1))
      (o,u) (p o (r • axes 𝑐 u o)) := by
  apply change_axes P r (fun s y => (D s).momentumCovector y.1) (p o)
  intro i
  exact (H.momentum o _ (P.field_reg i)).precomp (x:=(o,u)) (j:=Prod.fst) continuousAt_fst

lemma mixed (P : Local.Window o) (r : ℝ) (u : E) (h : Regular V) :
    Change (fun s (y : X × E) => (D s).metric.inner y.1 (V y.1) (r • axes 𝑐 y.2 y.1))
      (o,u) (2 * 𝑔 o (A o (V o)) (r • axes 𝑐 u o)) := by
  apply change_axes P r (fun s y => (D s).metric.inner y.1 (V y.1))
    ((2:ℝ) • 𝑔 o (A o (V o)))
  intro i
  exact (H.metric o _ _ h (P.field_reg i)).precomp (x:=(o,u)) (j:=Prod.fst) continuousAt_fst

lemma square (P : Local.Window o) (r : ℝ) (u : E) :
    Change (fun s (y : X × E) => (D s).metric.inner y.1 (r • axes 𝑐 y.2 y.1) (r • axes 𝑐 y.2 y.1))
      (o,u) (2 * 𝑔 o (A o (r • axes 𝑐 u o)) (r • axes 𝑐 u o)) := by
  have h := change_axes (u:=u) P r
    (fun s y => (D s).metric.inner y.1 (r • axes 𝑐 y.2 y.1))
    ((2:ℝ) • (𝑔 o (r • axes 𝑐 u o)).comp (A o))
  simp only [_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul] at h
  rw [d.metric.symm o (A o _) _]
  apply h
  intro i
  rw [d.metric.symm o _ (A o _)]
  have e : (fun s (y : X × E) => (D s).metric.inner y.1 (r • axes 𝑐 y.2 y.1) (P.field i y.1)) =
      fun s (y : X × E) => (D s).metric.inner y.1 (P.field i y.1) (r • axes 𝑐 y.2 y.1) := by
    funext s y
    exact (D s).metric.symm y.1 _ _
  rw [e]
  exact H.mixed P r u (P.field_reg i)

end First

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
