import JSPPenrose.FacesAffine
import JSPPenrose.DirectionsPure

/-! Exact expansion and unchanged normal near a pure trace polynomial perturbation. -/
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

open Directions Velocity.Polynomial
variable {L : Operator X} (h : Fields d A L) {t : ℝ}

include h

lemma tensor_shift (hz : L x = (-r) • ContinuousLinearMap.id ℝ _) (t : ℝ) :
    (data h t).secondFundamentalForm x =
      (d.affineSecondFundamental 1 (t * r / 2)).secondFundamentalForm x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  change tensor d L t x v u = _
  rw [tensor_value,affineSecondFundamental_apply,Dust.trace,hz,Dust.tr_scale,id_trace]
  simp only [smul_apply,id_apply,map_smul,smul_eq_mul]
  ring

lemma polynomial (hg : ∀ᶠ y in 𝓝 z.val, A y = 0)
    (hk : L z.val = (-r) • ContinuousLinearMap.id ℝ _) (s : HorizonSign) (t : ℝ) :
    (data h t).boundaryUnitNormal.nullExpansion s z =
      d.boundaryUnitNormal.nullExpansion s z + t * (r * s.factor) := by
  have hm : ∀ᶠ y in 𝓝 z.val, (data h t).metric.inner y =
      (d.affineSecondFundamental 1 (t*r/2)).metric.inner y :=
    hg.mono fun _ hy => fixed_metric h t hy
  rw [fixed_expansion hm (tensor_shift h hk t) s,affine]
  ring

lemma polynomial_normal (hg : ∀ᶠ y in 𝓝 z.val, A y = 0) (t : ℝ) :
    (data h t).boundaryUnitNormal.value z = d.boundaryUnitNormal.value z :=
  fixed_normal (hg.mono fun _ hy => fixed_metric h t hy)

end Face

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
