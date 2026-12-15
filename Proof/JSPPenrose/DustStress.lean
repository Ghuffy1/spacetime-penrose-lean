import JSPPenrose.DustAtoms

/-! The trace-reversed dyad has precisely the stress response used in the shift equation. -/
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

variable {Y Z : SpatialVectorField X}
local notation "𝑔" => d.metric.inner

omit [T2Space X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_nil (x : X) : tr (0 : SpatialTangent x →L[ℝ] SpatialTangent x) = 0 :=
  map_zero (LinearMap.trace ℝ (SpatialTangent x))

lemma nil (x : X) (v u : SpatialTangent x) : D x 0 u v = 0 := by
  have he :=
    congrArg (fun t : SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ => t u v)
      (d.secondFundamentalDerivative_smul_direction x 0 u)
  simp only [zero_smul,smul_apply] at he
  exact he

lemma stress_energy (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) (x : X) :
    hamiltonian d 0 (dyad d f V W) 0 x = stressTime d f V W x := by
  rw [hamiltonian,(zero_div d x).value,Pi.zero_apply,comp_zero,tr_nil,
    commute_trace,dyad_comp,shape_pair,shape_pair,d.tensor_symmetric x (W x),stressTime]
  ring

lemma stress_momentum (hf : C∞ f) (h : Regular V) (k : Regular W) (r : Flat d x Y)
    (B : ι → SpatialVectorField X) :
    spatial d 0 0 (trace 0) (traceShape d 0) B x Y (applyField (dyad d f V W) Y) =
      stressSpace d f V W x (Y x) := by
  rw [spatial,(dyad_div hf h k r).value,MetricTest.pair_A,trace_zero,ts_zero]
  simp only [mvfderiv_const,Pi.zero_apply,zero_apply,map_zero,nil,Finset.sum_const_zero,
    add_zero,sub_zero,mul_zero]

lemma stress_matches (d : SmoothInitialData X) (w : X → ℝ)
    (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Matches d w 0 (dyad d f V W) 0 ((2:ℝ) • sample d w (stressTime d f V W) (stressSpace d f V W)) := by
  refine ⟨by simp [sample,test],?_⟩
  intro z _ B _ Y r hy
  rw [response,stress_energy,stress_momentum hf h k r,hy,Pi.smul_apply,smul_eq_mul,
    sample,test,Pi.zero_apply,zero_apply,map_zero,sub_zero,one_mul,mul_div_assoc]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
