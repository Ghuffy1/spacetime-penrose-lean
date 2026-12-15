import JSPPenrose.FacesFixed
import JSPPenrose.FacesConformal

/-! The joint face derivative for arbitrary smooth conformal and pure trace perturbations. -/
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

open Directions.Conformal

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma parameter_change (hb : Bdd f) :
    Change (fun t _ => parameter f t) z 1 := by
  apply Change.param.local_eq
  · simp only [param_zero,EventuallyEq.rfl]
  exact (tendsto_fst.eventually ((small hb).filter_mono nhdsWithin_le_nhds)).mono
    fun _ h => h.1.symm

omit [T2Space X] in
lemma source_fixed (hf : C∞ f) (hb : Bdd f)
    (hn : ∀ (p : BoundaryPoint X) t,
      (D t).boundaryUnitNormal.value p = d.boundaryUnitNormal.value p)
    (z : BoundaryPoint X) : Change (source D f) z (-4 * slope d.boundaryUnitNormal f z) := by
  have he : source D f = fun t p => -4 * (parameter f t * slope d.boundaryUnitNormal f p) := by
    funext t p
    rw [factor_source hf,slope,slope,hn]
    rfl
  have hs := (slope_regular d.boundaryUnitNormal hf).continuous
  rw [he]
  exact ((Change.const (-4)).mul ((parameter_change hb).mul
    (Change.fixed hs.continuousAt))).congr (by simp)

theorem combined {L : Operator X} (h : Polynomial.Fields d A L)
    (hz : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0)
    (hm : ∀ p : BoundaryPoint X, ∀ᶠ y in 𝓝 p.val, A y = 0)
    (hk : ∀ p : BoundaryPoint X, L p.val = (-g p.val) • ContinuousLinearMap.id ℝ _)
    (hg : C∞ g) (hf : C∞ f) (hb : Bdd f) :
    FaceChange (path (Polynomial.data h) hf) id σ
      (-signed σ g - (4:ℝ) • slopeAt d f) :=
  transform hf hb (fixed h hz hm hk hg)
    (source_fixed hf hb fun p => polynomial_normal h (hm p))

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
