import JSPPenrose.ConformalJetCombined
import JSPPenrose.FacesWeighted

/-! The exact conformal boundary law along a varying base family. -/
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

def slopeAt (d : SmoothInitialData X) (f : X → ℝ) : BoundaryPoint X → ℝ :=
  slope d.boundaryUnitNormal f

def source (D : ℝ → SmoothInitialData X) (f : X → ℝ) (t : ℝ) (p : BoundaryPoint X) :=
  -4 * δ (factor f t) p.val ((D t).boundaryUnitNormal.value p)

omit [T2Space X] in
lemma factor_source (hf : C∞ f) (t : ℝ) (p : BoundaryPoint X) :
    source D f t p = -4 * (parameter f t * slope (D t).boundaryUnitNormal f p) := by
  have he : factor f t = (fun _ => 1) + parameter f t • f := rfl
  have hs : C∞ (parameter f t • f) := contMDiff_const.mul hf
  rw [source,he,diff_add contMDiff_const hs,mvfderiv_const,zero_apply,zero_add,diff_scale _ hf]
  rfl

omit [T2Space X] in
theorem transform (hf : C∞ f) (hb : Bdd f) (h : FaceChange D id σ θ)
    (hu : ∀ p : BoundaryPoint X, Change (source D f) p (-4 * slope d.boundaryUnitNormal f p)) :
    FaceChange (path D hf) id σ (θ - (4:ℝ) • slopeAt d f) := by
  refine ⟨h.cover,?_,?_⟩
  · intro p
    rw [faceScore,initial (d:=D 0) rfl hf]
    exact h.initial p
  intro p
  have hq := ((factor_rate hf hb).rate p.val).precomp
    (show ContinuousAt (fun p : BoundaryPoint X => p.val) p from continuousAt_subtype_val)
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,← neg_mul]
  apply (h.expansion p).weighted hq (hu p) (h.initial p) _ (fun y => factor_zero f y.val)
  · intro t y
    rw [faceScore,faceScore,id_eq,path,mul_neg,conformal_boundaryNullExpansion_weighted,source]
    ring
  rw [factor_source hf,param_zero,zero_mul,mul_zero]

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
