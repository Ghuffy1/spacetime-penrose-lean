import JSPPenrose.FacesPolynomial

/-! The signed expansion response to a polynomial tensor variation with fixed metric at the seam. -/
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

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

namespace Face

open RestCorrection
variable {d' : SmoothInitialData X} {z : BoundaryPoint X}
  {r : ℝ} {s : HorizonSign}

open Directions
variable {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}
  {θ : BoundaryPoint X → ℝ}

def signed (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (g : X → ℝ) (z : BoundaryPoint X) : ℝ := g z.val * (σ (ConnectedComponents.mk z)).factor

omit [T2Space X] in
lemma locally (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (z : BoundaryPoint X) :
    ∀ᶠ y in 𝓝 z, σ (ConnectedComponents.mk y) = σ (ConnectedComponents.mk z) := by
  let : LocallyConnectedSpace (BoundaryPoint X) :=
    ChartedSpace.locallyConnectedSpace SurfacePoint _
  filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x:=z))] with y hy
  exact congrArg σ (ConnectedComponents.coe_eq_coe'.2 hy)

omit [T2Space X] in
lemma signed_cont (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign) (hg : C∞ g) :
    Continuous (signed σ g) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous (fun y : BoundaryPoint X => g y.val * (σ (ConnectedComponents.mk z)).factor) :=
    (hg.continuous.comp continuous_subtype_val).mul continuous_const
  apply hc.continuousAt.congr
  filter_upwards [locally σ z] with y hy
  rw [signed,hy]

variable {L : Operator X}

theorem fixed (h : Polynomial.Fields d A L)
    (hz : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0)
    (hm : ∀ p : BoundaryPoint X, ∀ᶠ y in 𝓝 p.val, A y = 0)
    (hk : ∀ p : BoundaryPoint X, L p.val = (-g p.val) • ContinuousLinearMap.id ℝ _)
    (hg : C∞ g) :
    FaceChange (Polynomial.data h) id σ (-signed σ g) := by
  have he : faceScore (Polynomial.data h) id σ = fun t p => t * (-signed σ g) p := by
    funext t p
    rw [faceScore,id_eq,polynomial h (hm p) (hk p),hz,Pi.neg_apply,signed]
    ring
  refine ⟨Function.surjective_id,?_,?_⟩
  · rw [he]
    simp
  intro p
  rw [he]
  exact (Change.param.mul (Change.fixed (signed_cont σ hg).neg.continuousAt)).congr (by simp)

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
