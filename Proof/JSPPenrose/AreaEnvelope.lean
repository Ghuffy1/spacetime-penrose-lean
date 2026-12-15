import JSPPenrose.AreaLimits
import JSPPenrose.MixedTrials
import JSPPenrose.MixedDirection

/-! A lower area envelope from first integrals on almost minimizing cuts in the fixed metric. -/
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

open Normalization FarField RestCorrection
variable [ConnectedSpace X] [TopologicalSpace I] [CompactSpace I] [Nonempty I]

lemma scalar_limit (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (hu : Scalar e u coulomb) :
    Tendsto F.value (cocompact X) (𝓝 0) := by
  apply Tendsto.congr' F.model.symm
  exact (e.tendsto_cocompact_iff_coordinates d hd hc _ 0).mpr
    ((blend_decay P hu F.weight F.pole).tendsto_zero one_pos)

theorem envelope (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty)
    (P : Potential e d) (u : X → ℝ) (hu : Scalar e u coulomb)
    (h : RegularArea J₀) (H : FirstLimits d J₀) :
    AreaEnvelope P u J₀ := by
  intro B F
  obtain ⟨r,hr⟩ := exists_bound d B F
  have h₀ : Mixed.path B F 0 = d :=
    Directions.Conformal.initial (Polynomial.initial B.good.toFields) F.smooth
  have he : (fun s => (Mixed.path B F s).minimumSmoothEnclosingArea) =
      (fun s => JSPPenrose.minimumEnclosingArea d.enclosingSurfaces
        (fun C => C.realArea (Mixed.path B F s))) := by
    funext s
    rw [(Mixed.path B F s).minimumSmoothEnclosingArea_eq_previous]
    rfl
  rw [he]
  apply reduce (l:=cutFirst d (delta B F)) d.enclosingSurfaces_nonempty
    (fun C _ => C.realArea_nonneg _) (h _ (delta_reg B F))
  · intro ε hε
    filter_upwards [uniform_area d B F hr hε] with s hs C _
    rw [h₀]
    exact hs C
  · refine ⟨6*r,?_⟩
    intro C _
    rw [h₀]
    exact (abs_le.mp (first_bound d B F hr C)).1
  intro a ha
  rw [h₀]
  have hl := near_lower d H B.good.metric_reg B.good.metric_symm B.vanishes
    F.smooth (scalar_limit d F hd hc hu) a ha
  rw [d.minimumSmoothEnclosingArea_eq_previous] at hl
  exact hl

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
