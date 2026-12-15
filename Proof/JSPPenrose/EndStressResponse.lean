import JSPPenrose.DirectionsSum

/-! A finite sum of dyadic stress tests realizes the momentum variation. -/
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

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

variable {M₁ : ℝ → Operator X} {r : SpatialVectorField X → SpatialVectorField X}

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "τ" => tau d
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "𝒟" => d.secondFundamentalDerivative
local notation "𝑡" => Dust.trace L

local notation "𝑅" => shapeRate d A L
local notation "𝑠" => Dust.traceShape d A
variable (G₁ : TensorJet d D A L)

local notation "𝑗" => d.momentumCovector

namespace Directions
variable {A' L' : Operator X} {T' : SpatialVectorField X}
  {p p' : Slots d → ℝ} {c₁ : ℝ}

namespace EndStress
variable (Z₀ : Dyads X)

def deformation (d : SmoothInitialData X) : Operator X :=
  ∑ i, Dust.dyad d (fun _ => 1) (Z₀.left i) (Z₀.right i)

def part (d : SmoothInitialData X) (w : X → ℝ) (i : J) :=
  (2:ℝ) • sample d w (stressTime d (fun _ => 1) (Z₀.left i) (Z₀.right i))
    (stressSpace d (fun _ => 1) (Z₀.left i) (Z₀.right i))

omit [T2Space X] in
lemma part_sum (d : SmoothInitialData X) (w : X → ℝ) :
    (∑ i, part Z₀ d w i) = (2:ℝ) • dyadSample d w Z₀ := by
  funext z
  rcases z with _|z
  · simp [part,dyadSample,sample,test]
  simp only [part,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dyadSample,sample,test,
    stressTime,stressSpace,dyadTime,dyadSpace,pair,d.gradient_pairing,mvfderiv_const,
    zero_apply,zero_smul,one_smul,one_mul,mul_one,add_zero,sum_apply,← Finset.sum_add_distrib,
    Finset.sum_div,Finset.mul_sum]

lemma response (d : SmoothInitialData X) (w : X → ℝ) :
    Good d 0 (deformation Z₀ d) 0 ∧
    Relates d w 0 (deformation Z₀ d) 0 ((2:ℝ) • dyadSample d w Z₀) := by
  have h (i : J) : Good d 0 (Dust.dyad d (fun _ => 1) (Z₀.left i) (Z₀.right i)) 0 :=
    stress (Dust.dyad_reg d contMDiff_const (Z₀.smooth₁ i) (Z₀.smooth₂ i))
      (Dust.dyad_symmetric d _ _ _)
  have r (i : J) : Relates d w 0 (Dust.dyad d (fun _ => 1) (Z₀.left i) (Z₀.right i)) 0
      (part Z₀ d w i) := from_matches
    (Dust.stress_matches d w contMDiff_const (Z₀.smooth₁ i) (Z₀.smooth₂ i))
  simpa only [Finset.sum_const_zero,part_sum,deformation] using summed h r Finset.univ

end EndStress

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
