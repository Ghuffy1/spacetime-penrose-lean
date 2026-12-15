import JSPPenrose.SecantMetric
import JSPPenrose.SecantScore

/-! The radial normalization term and the moving-frame term agree on the dominant energy equality rays. -/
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

def read (d : SmoothInitialData X) (A : Operator X) (a : X → ℝ)
    (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) (x : X) (v : SpatialTangent x) :=
  2 * (a x + p x v - d.momentumCovector x (A x v))

def rate (d : SmoothInitialData X) (A : Operator X) (a : X → ℝ)
    (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) (x : X) (v : SpatialTangent x) :=
  2 * (a x + p x v - d.metric.inner x (A x v) v * d.momentumCovector x v)

lemma active_rate (hd : d.SatisfiesDominantEnergyCondition)
    (A : Operator X) (a : X → ℝ) (p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ) (z : Ray d) :
    rate d A a p z.base z.v = read d A a p z.base z.v := by
  obtain ⟨V,h,hv⟩ := through_vector z.v
  have ht := z.contraction hd h hv (A z.base z.v)
  rw [rate,read,d.metric.symm z.base (A z.base z.v) z.v]
  rw [show d.momentumCovector z.base z.v = -d.intrinsicEnergyDensity z.base by
    linarith only [z.active]]
  linarith only [ht]

namespace First
variable (H : First d D A a p)
include H

omit [T2Space X] in
lemma chart (P : Local.Window o) (hu : u ≠ 0) :
    Change (chartScore D 𝑐) (o,u) (rate d A a p o (unitAt d o (axes 𝑐 u o))) := by
  have hn := axes_ne_zero (Chart.coord (mem_extChartAt_source (I := 𝓡∂ 3) o)) hu
  let r := (lengthAt d o (axes 𝑐 u o))⁻¹
  have hr : 0 < r := inv_pos.mpr (length_pos d hn)
  have h₁ : (D 0).metric.inner o (r • axes 𝑐 u o) (r • axes 𝑐 u o) = 1 := by
    rw [H.initial]
    exact unit_sq d hn
  have he : Change (fun s (y : X × E) => (D s).intrinsicEnergyDensity y.1) (o,u) (a o) :=
    (H.energy o).precomp (x:=(o,u)) (j:=Prod.fst) continuousAt_fst
  have hk := he.normalized (H.covector P r u) (H.square P r u) h₁
  rw [H.initial] at hk
  have e : chartScore D 𝑐 =
      fun t (y : X × E) => score (D t) y.1 (r • axes 𝑐 y.2 y.1) := by
    funext t y
    exact (score_smul (D t) hr _).symm
  rw [e]
  have eh (s : ℝ) (x : X) (v : SpatialTangent x) :
      score (D s) x v = 2 * ((D s).intrinsicEnergyDensity x +
        (Real.sqrt ((D s).metric.inner x v v))⁻¹ * (D s).momentumCovector x v) := by
    rw [score,unitAt,map_smul,smul_eq_mul,lengthAt]
  simp_rw [eh]
  exact hk

theorem constraint {b : Slots d → ℝ} (hd : d.SatisfiesDominantEnergyCondition)
    (hb : ∀ z : Ray d, read d A a p z.base z.v = w z.base * b (some z)) :
    ConstraintChange D w b := by
  refine ⟨H.initial,?_⟩
  intro y u hu
  obtain ⟨P⟩ := Local.window y
  refine ⟨_,H.chart P hu,?_⟩
  intro z hz he
  subst y
  rw [← eq_of_heq he,active_rate hd,hb]

end First

end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
