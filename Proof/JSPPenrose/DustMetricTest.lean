import JSPPenrose.DustContractions
import JSPPenrose.DustStress

/-! The density terms cancel on active rays in the pure metric variation. -/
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

lemma atom_energy (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W)
    (x : X) :
    hamiltonian d (dyad d f V W) 0 (atomFlux d f V W) x =
      MetricTest.time d f V W x - MetricTest.traceG d f V W x * d.intrinsicEnergyDensity x := by
  rw [hamiltonian,(atom_flux_div d hf h k x).value,dyad_comp,Pi.zero_apply,zero_comp,tr_nil,
    MetricTest.time,MetricTest.traceG,MetricTest.algebraic,pair]
  simp only [lower,squared,smul_apply,sub_apply,comp_apply,map_sub,map_smul,smul_eq_mul,
    shape_pair,ric_inner]
  rw [d.tensor_symmetric x (shape d x (W x)) (V x),Orbit.K_square,
    d.tensor_symmetric x (W x) (V x),ricci_swap d (W x) (V x)]
  ring

omit [T2Space X] in
lemma metric_inner (v u : SpatialTangent x) : 𝑔 x v (S x u) = K x v u := by
  rw [← Parallel.self,shape_pair]

omit [T2Space X] in
lemma atom_space (H : Frame d x B) (f : X → ℝ) (h : Regular V) (k : Regular W)
    (Y : SpatialVectorField X) :
    spatial d (dyad d f V W) (atomFlux d f V W) (trace (dyad d f V W))
      (traceShape d (dyad d f V W)) B x Y (applyField 0 Y) - J x (dyad d f V W x (Y x)) =
      MetricTest.space d f V W x (Y x) - MetricTest.traceG d f V W x * J x (Y x) := by
  rw [spatial,show applyField 0 Y = 0 from rfl,(zero_div d x).value,sum_last H,sum_first H,
    dyad_trace,dyad_shape,atomFlux,Pi.sub_apply,map_sub,sub_apply,d.gradient_pairing,
    metric_inner,← d.gradient_pairing (MetricTest.traceG d f V W) x (S x (Y x)),
    metric_inner,MetricTest.space,MetricTest.transport,MetricTest.frame]
  simp only [smul_apply,sub_apply,add_apply,smul_eq_mul,dyad,smulRight_apply,map_smul,
    map_add,MetricTest.symDeriv_apply d h k]
  ring

lemma metric_matches (d : SmoothInitialData X) (w : X → ℝ)
    (hf : C∞ f) (h : Regular V) (k : Regular W) :
    Matches d w (dyad d f V W) 0 (atomFlux d f V W)
      ((2:ℝ) • sample d w (MetricTest.time d f V W) (MetricTest.space d f V W)) := by
  refine ⟨by simp [sample,test],?_⟩
  intro z _ B H Y _ hy
  rw [response,atom_energy d hf h k,add_sub_assoc,atom_space H f h k,hy,Pi.smul_apply,
    smul_eq_mul,sample,test,one_mul,show d.intrinsicEnergyDensity z.base =
      -d.momentumCovector z.base z.v by linarith only [z.active]]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
