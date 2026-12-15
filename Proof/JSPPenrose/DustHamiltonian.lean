import JSPPenrose.DustOperator
import JSPPenrose.DustSpatial

/-! Reduction of the time component of the linearized constraints in a normal variation. -/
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

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

open Parallel
variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}

local notation "S" => shape d
local notation "D" => d.secondFundamentalDerivative
local notation "τ" => tau d

/- F is the divergence of the trace reversal of A. -/
variable (d) in
def hamiltonian (A P : Operator X) (F : SpatialVectorField X) (x : X) :=
  d.vectorDivergence F x + tr (((lower d x) - τ x • S x).comp (A x)) -
    tr ((P x).comp (S x))

omit [T2Space X]

lemma first_comp (f : X → ℝ) (x : X) :
    (lower d x - τ x • S x).comp (halfMetric d f x) =
      f x • ((lower d x).comp (S x) - τ x • squared d x) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [halfMetric,squared,comp_apply,sub_apply,smul_apply,map_smul,smul_sub]

lemma second_comp (f : X → ℝ) (ε : ℝ) (x : X) :
    (deformation d f ε x).comp (S x) =
    ((d.connection (d.gradient f) x).comp (S x) - d.laplacian f x • S x) +
      f x • ((lower d x).comp (S x) + (matter d ε x).comp (S x) + (μ x - N x) • S x) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [deformation,comp_apply,sub_apply,add_apply,smul_apply,id_apply]

lemma time_eq (d : SmoothInitialData X) (ε : ℝ) (hf : C∞ f) (x : X) :
    hamiltonian d (halfMetric d f) (deformation d f ε) (flux d f) x = time d f ε x := by
  have hs : tr (shape d x) = tau d x := rfl
  rw [hamiltonian,(flux_div d hf x).value,first_comp,second_comp]
  simp only [tr_scale,tr_plus,tr_minus,matter_trace,hs,norm_trace]
  rw [commute_trace (d.connection (d.gradient f) x) (shape d x),time]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
