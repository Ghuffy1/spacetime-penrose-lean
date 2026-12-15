import JSPPenrose.AreaUniformCuts
import JSPPenrose.AreaInfimum

/-! Reduction of first variations to tangent integrals along minimizing sequences in the original metric. -/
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

variable {I : Type*} {J₀ : Operator X →ₗ[ℝ] I → ℝ}

def Minimizing (d : SmoothInitialData X) (C : ℕ → ClosedSurface X) : Prop :=
  (∀ n, C n ∈ d.enclosingSurfaces) ∧
    Tendsto (fun n => (C n).realArea d) atTop (𝓝 d.minimumSmoothEnclosingArea)

def FirstLimits (d : SmoothInitialData X) (J₀ : Operator X →ₗ[ℝ] I → ℝ) : Prop :=
  ∀ (C : ℕ → ClosedSurface X), Minimizing d C →
    ∀ (A : Operator X) (f : X → ℝ), SmoothOp A → Dust.Symmetric d A →
    (∀ᶠ x in cocompact X, A x = 0) → C∞ f → Tendsto f (cocompact X) (𝓝 0) →
    ∃ (t : I) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => cutFirst d (A + Directions.Conformal.metric f) (C (φ n)))
        atTop (𝓝 (J₀ (A + Directions.Conformal.metric f) t))

lemma near_lower (H : FirstLimits d J₀) (ha : SmoothOp A) (hs : Dust.Symmetric d A)
    (hz : ∀ᶠ x in cocompact X, A x = 0) (hf : C∞ f) (ht : Tendsto f (cocompact X) (𝓝 0))
    (r : ℝ) (hr : ∀ i, r < J₀ (A + Directions.Conformal.metric f) i) :
    ∃ ρ > 0, ∀ c ∈ d.enclosingSurfaces, c.realArea d ≤ d.minimumSmoothEnclosingArea + ρ →
      r ≤ cutFirst d (A + Directions.Conformal.metric f) c := by
  by_contra! h
  let e₀ := fun n : ℕ => 1 / ((n:ℝ) + 1)
  choose C hC hm hk using fun n => h (e₀ n) (by unfold e₀; positivity)
  have he : Tendsto e₀ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hmin : Minimizing d C := by
    refine ⟨hC,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => d.minimumSmoothEnclosingArea + e₀ n) atTop
        (𝓝 d.minimumSmoothEnclosingArea) by simpa using he.const_add d.minimumSmoothEnclosingArea)
      ?_ hm⟩
    intro n
    rw [d.minimumSmoothEnclosingArea_eq_previous]
    exact d.minimumEnclosingArea_le _ (hC n)
  obtain ⟨t,φ,_,hφ⟩ := H C hmin A f ha hs hz hf ht
  exact (hr t).not_ge (le_of_tendsto hφ (Eventually.of_forall fun n => (hk (φ n)).le))

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
