import JSPPenrose.ParallelKinetic

/-! Divergence of the metric half-variation after trace reversal in a normal variation. -/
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

variable (d) in
def flux (f : X → ℝ) : SpatialVectorField X :=
  Twist.raised d (d.gradient f) + f • current d - τ • d.gradient f

omit [T2Space X]

lemma flux_pair (f : X → ℝ) (v : SpatialTangent x) :
    d.metric.inner x (flux d f x) v =
      K x (d.gradient f x) v + f x * J x v - τ x * δ f x v := by
  change d.metric.inner x (S x (d.gradient f x) + f x • j x - τ x • d.gradient f x) v = _
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,
    shape_pair,current_pair,d.gradient_pairing]

lemma metric_flux (h : Flat d x V) (hf : C∞ f) :
    HasDiv d x (f • Twist.raised d V)
      (d.metric.inner x (flux d f x) (V x) + δ (f * τ) x (V x)) := by
  apply (h.shape_div.scale hf).congr
  rw [flux_pair,mvfderiv_mul ((hf x).mdifferentiableAt (by simp))
    ((trace_density d x).mdifferentiableAt (by simp)),momentumCovector_apply,
    ← d.gradient_pairing f x (Twist.raised d V x),d.metric.symm x (d.gradient f x),
    raised_pair,d.tensor_symmetric]
  simp only [tau,add_apply,smul_apply,smul_eq_mul]
  ring

lemma flux_div (d : SmoothInitialData X) (hf : C∞ f) (x : X) :
    HasDiv d x (flux d f) (f x * d.vectorDivergence (current d) x +
      2 * d.momentumCovector x (d.gradient f x) +
      tr ((shape d x).comp (d.connection (d.gradient f) x)) - tau d x * d.laplacian f x) := by
  have hg : Regular (d.gradient f) := fun y => d.gradient_smooth (hf y)
  have hg' : HasDiv d x (d.gradient f) (d.laplacian f x) := ⟨hg,congrFun (div_grad d f) x⟩
  have hj : HasDiv d x (current d) (d.vectorDivergence (current d) x) := ⟨current_reg d,rfl⟩
  have hs := HasDiv.mk (d := d) (x := x) (raised_regular d hg) (divergence_raised hg x)
  apply ((hs.add (hj.scale hf)).sub (hg'.scale (trace_density d))).congr
  rw [← d.gradient_pairing f x (current d x),d.metric.symm x (d.gradient f x),current_pair,
    momentumCovector_apply,tau]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
