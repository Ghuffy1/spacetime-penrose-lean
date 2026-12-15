import JSPPenrose.DustDyad

/-! Pure metric and pure tensor variations as compact interior tests. -/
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

def atomFlux (d : SmoothInitialData X) (f : X → ℝ) (V W : SpatialVectorField X) :=
  MetricTest.A d f V W - d.gradient (MetricTest.traceG d f V W)

omit [T2Space X] in
lemma zero_div (d : SmoothInitialData X) (x : X) :
    HasDiv d x 0 0 := by
  have hr : Regular (0 : SpatialVectorField X) := Bundle.contMDiff_zeroSection ℝ (SpatialTangent : X → Type _)
  exact ⟨hr,MetricTest.div_local_zero d hr (Eventually.of_forall (fun _ => rfl))⟩

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma trace_zero : trace (0 : Operator X) = fun _ => 0 := by
  funext x
  exact (map_zero (LinearMap.trace ℝ (SpatialTangent x)))

omit [T2Space X] in
lemma ts_zero (d : SmoothInitialData X) : traceShape d 0 = fun _ => 0 := by
  funext x
  rw [traceShape,Pi.zero_apply,comp_zero]
  exact congrFun (trace_zero (X:=X)) x

omit [T2Space X] in
lemma sym_zero (d : SmoothInitialData X) : Symmetric d 0 := by
  intro y v w
  simp

omit [T2Space X] in
lemma reg_zero : SmoothOp (0 : Operator X) :=
  fun _ _ => Bundle.contMDiff_zeroSection ℝ (SpatialTangent : X → Type _)

omit [T2Space X] in
lemma stress_test (d : SmoothInitialData X) (hf : InteriorTest f) (h : Regular V) (k : Regular W) :
    CompactTest d 0 (dyad d f V W) 0 := by
  refine ⟨reg_zero,dyad_reg d hf.1 h k,fun y => (zero_div d y).reg y,sym_zero d,
    dyad_symmetric d f V W,?_,tsupport f,hf.2.1,hf.2.2,?_⟩
  · intro y U _
    rw [trace_zero,mvfderiv_const,zero_apply,Pi.zero_apply,map_zero,zero_apply,add_zero]
    exact zero_div d y
  intro y hy
  exact ⟨rfl,by rw [dyad,(test_vanishes (d:=d) hy).1,zero_smul],rfl⟩

lemma atom_flux_div (d : SmoothInitialData X) (hf : C∞ f) (h : Regular V) (k : Regular W) (x : X) :
    HasDiv d x (atomFlux d f V W)
      (d.vectorDivergence (MetricTest.A d f V W) x - d.laplacian (MetricTest.traceG d f V W) x) := by
  have ha := MetricTest.reg_A d hf h k
  have ht := MetricTest.traceG_reg d hf h k
  exact (HasDiv.mk (x := x) (d := d) ha rfl).sub
    ⟨fun y => d.gradient_smooth (ht y),congrFun (div_grad d _) x⟩

lemma metric_test (d : SmoothInitialData X) (hf : InteriorTest f) (h : Regular V) (k : Regular W) :
    CompactTest d (dyad d f V W) 0 (atomFlux d f V W) := by
  refine ⟨dyad_reg d hf.1 h k,reg_zero,fun y => (atom_flux_div d hf.1 h k y).reg y,
    dyad_symmetric d f V W,sym_zero d,?_,tsupport f,hf.2.1,hf.2.2,?_⟩
  · intro y U r
    apply (dyad_div hf.1 h k r).congr
    rw [atomFlux,Pi.sub_apply,map_sub,sub_apply,dyad_trace,d.gradient_pairing,sub_add_cancel]
  intro y hy
  have hn : y ∉ tsupport (MetricTest.traceG d f V W) :=
    fun hh => hy (MetricTest.traceG_support d V W hh)
  exact ⟨by rw [dyad,(test_vanishes (d:=d) hy).1,zero_smul],rfl,
    by rw [atomFlux,Pi.sub_apply,MetricTest.A_zero d V W hy,(test_vanishes (d:=d) hn).2.1,sub_zero]⟩

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
