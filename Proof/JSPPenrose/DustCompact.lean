import JSPPenrose.DustLinear
import JSPPenrose.DustSmooth

/-! Compactly supported symmetric tensor tests and the normal variation. -/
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

structure CompactTest (d : SmoothInitialData X) (A P : Operator X)
    (F : SpatialVectorField X) : Prop where
  metric : SmoothOp A
  curvature : SmoothOp P
  reg : Regular F
  symm : Symmetric d A
  dual : Symmetric d P
  div : ∀ (x : X) (V : SpatialVectorField X), Flat d x V →
    HasDiv d x (applyField A V) (d.metric.inner x (F x) (V x) + δ (trace A) x (V x))
  support : ∃ C : Set X, IsCompact C ∧ C ⊆ (𝓡∂ 3).interior X ∧
    ∀ x ∉ C, A x = 0 ∧ P x = 0 ∧ F x = 0

omit [T2Space X] in
lemma zero_jet (d : SmoothInitialData X) (h : Regular V) (hz : ∀ᶠ y in 𝓝 x, V y = 0) :
    d.connection V x = 0 := by
  have he : V =ᶠ[𝓝 x] V - V := by
    filter_upwards [hz] with y hy
    rw [sub_self]
    exact hy
  have hv := (h x).mdifferentiableAt (by simp)
  have hs := ((h x).sub_section (h x)).mdifferentiableAt (by simp)
  rw [d.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hv hs (by simp) he,
    d.connection_sub hv hv,sub_self]

include hd
theorem compact_normal (hf : InteriorTest f) (he : 0 < ε) :
    CompactTest d (halfMetric d f) (deformation d f ε) (flux d f) := by
  refine ⟨?_,deformation_reg hd hf.1 he,fun x => (flux_div d hf.1 x).reg x,?_,
    deformation_symmetric d hf.1 ε,?_,tsupport f,hf.2.1,hf.2.2,?_⟩
  · intro V h y
    exact (hf.1 y).smul_section (raised_regular d h y)
  · intro y v w
    simp only [halfMetric,smul_apply,map_smul,smul_eq_mul,shape_pair]
    rw [d.tensor_symmetric]
  · intro y V h
    rw [trace_half]
    exact metric_flux h hf.1
  intro y hy
  obtain ⟨h0,hg,hl⟩ := test_vanishes (d := d) hy
  have hn : ∀ᶠ z in 𝓝 y, d.gradient f z = 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
    exact (test_vanishes (d := d) hz).2.1
  have hz := zero_jet d (V := d.gradient f) (fun z => d.gradient_smooth (hf.1 z)) hn
  refine ⟨by rw [halfMetric,h0,zero_smul],?_,?_⟩
  · rw [deformation,hz,hl,h0,zero_smul,zero_smul,sub_zero,add_zero]
  change shape d y (d.gradient f y) + f y • current d y - tau d y • d.gradient f y = _
  rw [hg,h0,map_zero,zero_smul,smul_zero,add_zero,sub_zero]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
