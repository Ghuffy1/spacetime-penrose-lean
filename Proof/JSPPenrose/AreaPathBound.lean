import JSPPenrose.AreaIntegral
import JSPPenrose.MixedSlots

/-! Global bounds for the trace of the polynomial variation and the conformal factor. -/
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

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {A : Operator X} {L : Operator X} {r : ℝ}
local notation "𝕏" => Y.map p
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑉" => vec Y d p

open Directions.Conformal Mixed
variable {e : AsymptoticEnd X} {P : Feasible.Potential e d} {u : X → ℝ}
    (B : Bulk e d P.forcing) (F : ScalarPart P u)

open Separation Feasible

def Bound (d : SmoothInitialData X) (A : Operator X) (f : X → ℝ) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∀ y, Dust.trace (Polynomial.product A) y ≤ r ∧ |f y| ≤ r

lemma exists_bound : ∃ r, Bound d B.metric F.value r := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp B.vanishes
  have hr : SmoothOp (Polynomial.product B.metric) :=
    fun V hv => B.good.metric_reg _ (B.good.metric_reg V hv)
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (trace_reg d hr).continuous.continuousOn
  obtain ⟨b,hb⟩ := F.bounded
  refine ⟨max 1 (max a b),le_max_left _ _,?_⟩
  intro y
  have hr₀ := le_max_right (1:ℝ) (max a b)
  refine ⟨?_,(hb y).trans ((le_max_right a b).trans hr₀)⟩
  by_cases hy : y ∈ K
  · exact (le_abs_self _).trans ((ha y hy).trans ((le_max_left a b).trans hr₀))
  rw [Dust.trace,Polynomial.product,h hy,zero_comp,Dust.tr_nil]
  exact zero_le_one.trans (le_max_left _ _)

lemma trace_delta (h : Bound d B.metric F.value r) :
    |tangent Y d p (delta B F)| ≤ 6 * r := by
  have hc := coeff_bound Y d p B.good.metric_symm h.1 (h.2 𝕏).1 (h.2 𝕏).2
  rw [delta,← rate_eq,rate]
  obtain ⟨hl,hu⟩ := abs_le.mp (hc 0)
  obtain ⟨hl',hu'⟩ := abs_le.mp (hc 1)
  obtain ⟨hf,hf'⟩ := abs_le.mp (hc 6)
  rw [abs_le]
  constructor <;> linarith

lemma delta_symm : Dust.Symmetric d (delta B F) :=
  Directions.add_symmetric B.good.metric_symm (good d F.smooth).metric_symm

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
