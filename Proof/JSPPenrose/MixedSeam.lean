import JSPPenrose.MixedFaces
import JSPPenrose.MixedInterior
import JSPPenrose.DustInterior

/-! Boundary tests in the variation space, including the boundary conformal area term. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

open SchwarzschildGraph
variable {I : Type*} (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
  (β : Boost) (J₀ : Operator X →ₗ[ℝ] I → ℝ) (m : ℝ)

variable [TopologicalSpace I] [CompactSpace I] [CompactSpace (BoundaryPoint X)] {t : I}

def AtSeam (d : SmoothInitialData X) (t : I) (J₀ : Operator X →ₗ[ℝ] I → ℝ) : Prop :=
  ∀ f : X → ℝ, C∞ f → HasCompactSupport f → J₀ (Conformal.metric f) t =
    4 * ∫ p, f p.val ∂d.boundarySurface.embedded.inducedAreaMeasure d

lemma pure_bounded (P : Potential e d) (hf : C∞ f) (hc : HasCompactSupport f) :
    Bdd ((2:ℝ) • pureSample d P.forcing f) := by
  have hr : Dust.Matches d P.forcing 0 (isotropic (-f)) 0 ((2:ℝ) • pureSample d P.forcing f) :=
    ⟨mul_zero _,pure_response d P.forcing hf⟩
  refine bounded_response (pure d hf) hr P.forcing_smooth P.forcing_pos
    (small_response (pure d hf) hr ?_)
  filter_upwards [eventual_zero (d:=d) hc] with y hy
  simp [isotropic,hy.1]

lemma conf_bounded (P : Potential e d) (hf : C∞ f) (hc : HasCompactSupport f) :
    Bdd ((8:ℝ) • confSample d P.forcing f) := by
  have hr : Dust.Matches d P.forcing (Conformal.metric f) (stressField d f)
      (Conformal.flux d f) ((8:ℝ) • confSample d P.forcing f) :=
    ⟨mul_zero _,Conformal.relates hf d P.forcing⟩
  refine bounded_response (good d hf) hr P.forcing_smooth P.forcing_pos
    (small_response (good d hf) hr ?_)
  filter_upwards [eventual_zero (d:=d) hc] with y hy
  simp [Conformal.metric,isotropic,stressField,Conformal.flux,hy.1,hy.2]

theorem seam (P : Potential e d) (u : X → ℝ) (hd : e.HasRequiredDecay d)
    (h : RegularArea J₀) (ht : AtSeam d t J₀) :
    Dust.SeamDirections (space P u σ β J₀ m) t d.boundaryUnitNormal (signs σ) m P.forcing := by
  refine ⟨signs_local σ,?_,?_⟩
  · intro f hf hc
    refine ⟨_,h _ (good d hf).metric_reg,ht f hf hc,?_⟩
    simpa only [confPart,zero_mul,zero_add] using!
      only_scalar (confPart P u hf hc) σ β J₀ m h (conf_bounded P hf hc)
  intro f hf hc
  refine ⟨0,continuous_const,rfl,?_⟩
  simpa only [purePart,signed_face,smul_zero,inner_zero_right,map_zero] using!
    only_bulk (P:=P) (purePart hd P.forcing hf hc) σ β J₀ m h (pure_bounded P hf hc) u

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
