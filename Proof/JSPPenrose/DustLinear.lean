import JSPPenrose.DustHamiltonian

/-! The explicit normal response equals the intrinsic linearized constraint contraction for every frame and test field. -/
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

def trace (A : Operator X) (x : X) := tr (A x)

variable (d) in
def traceShape (A : Operator X) (x : X) := tr ((S x).comp (A x))

variable (d) in
def response (A P : Operator X) (F : SpatialVectorField X)
    (B : ι → SpatialVectorField X) (x : X) (V : SpatialVectorField X) :=
  2 * (hamiltonian d A P F x +
    spatial d A F (trace A) (traceShape d A) B x V (applyField P V) -
    J x (A x (V x)))

omit [T2Space X] in
lemma trace_half (d : SmoothInitialData X) (f : X → ℝ) :
    trace (halfMetric d f) = f * tau d := by
  funext y
  rw [trace,halfMetric,tr_scale]
  rfl

omit [T2Space X] in
lemma trace_square (d : SmoothInitialData X) (f : X → ℝ) :
    traceShape d (halfMetric d f) = f * d.intrinsicTensorNormSq d.secondFundamentalForm := by
  funext y
  have he : (shape d y).comp (halfMetric d f y) = f y • squared d y := by
    ext v
    simp only [comp_apply,halfMetric,smul_apply,map_smul,squared]
  rw [traceShape,he,tr_scale,norm_trace]
  rfl

include hd

lemma response_eq (he : 0 < ε) (hf : C∞ f) (z : Ray d)
    (H : Frame d z.base B) (h : Flat d z.base V) (hv : V z.base = z.v) :
    response d (halfMetric d f) (deformation d f ε) (flux d f) B z.base V =
      2 * linear d f ε z := by
  rw [response,time_eq d ε hf,trace_half,trace_square,apply_deformation,spatial_eq hd H h he hf,
    hv,linear,halfMetric,smul_apply,map_smul,smul_eq_mul]

theorem response_uniform (hf : InteriorTest f) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (z : Ray d) (C : ι → SpatialVectorField X), Frame d z.base C →
      ∀ V : SpatialVectorField X, Flat d z.base V → V z.base = z.v →
      |response d (halfMetric d f) (deformation d f t) (flux d f) C z.base V / w z.base| ≤ a := by
  filter_upwards [small hd hf hw hw' ha,self_mem_nhdsWithin] with t ht he z C hC V hV hv
  rw [response_eq hd he hf.1 z hC hV hv]
  exact ht (some z)

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
