import JSPPenrose.DustOperator

/-! Smoothness and metric symmetry of the trace-reversed tensor in the normal direction. -/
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

def Symmetric (d : SmoothInitialData X) (A : Operator X) :=
  ∀ (x : X) (v w : SpatialTangent x), d.metric.inner x (A x v) w = d.metric.inner x (A x w) v

omit [T2Space X] in
lemma deformation_pair (f : X → ℝ) (ε : ℝ) (v w : SpatialTangent x) :
    d.metric.inner x (deformation d f ε x v) w =
      d.hessianTensor f x v w - d.laplacian f x * d.metric.inner x v w +
        f x * (2 * d.metric.inner x (S x v) (S x w) - d.ricciValue x v w -
          τ x * K x v w + (μ x + ε)⁻¹ * (J x v * J x w) + (μ x - N x) * d.metric.inner x v w) := by
  simp only [deformation,lower,matter,squared,comp_apply,add_apply,sub_apply,smul_apply,
    smulRight_apply,id_apply,map_add,map_smul,map_sub,smul_eq_mul,current_pair,ric_inner]
  rw [hessianTensor_apply,Parallel.self (S x v) w,shape_pair (d:=d) v w]

lemma deformation_symmetric (d : SmoothInitialData X) (hf : C∞ f) (ε : ℝ) :
    Symmetric d (deformation d f ε) := by
  intro y v w
  obtain ⟨V,h,rfl⟩ := through_vector v
  obtain ⟨W,k,rfl⟩ := through_vector w
  rw [deformation_pair,deformation_pair,MetricTest.hess_symmetric d hf h k,
    d.metric.symm y (V y) (W y),d.metric.symm y (shape d y (V y)) (shape d y (W y)),
    ricci_swap,d.tensor_symmetric,mul_comm (d.momentumCovector y (V y)) (d.momentumCovector y (W y))]

include hd
lemma deformation_reg (hf : C∞ f) (he : 0 < ε) : SmoothOp (deformation d f ε) := by
  intro V h
  rw [apply_deformation,pressure]
  have hg : Regular (d.gradient f) := fun y => d.gradient_smooth (hf y)
  have hs := raised_regular d h
  have h1 := raised_regular d hs
  have h2 := ric_smooth d V h
  have h3 := stress_reg hd he h
  have ht : C∞ (μ - N) := d.intrinsicEnergyDensity_smooth.sub (norm_density d)
  have ha : Regular (gravity d ε V) := by
    intro y
    exact (((((contMDiffAt_const (c := (2:ℝ))).smul_section (h1 y)).sub_section (h2 y)).sub_section
      ((trace_density d y).smul_section (hs y))).add_section (h3 y)).add_section
      ((ht y).smul_section (h y))
  exact fun y => ((d.connection_apply_smooth (h y) (hg y)).sub_section
    ((d.laplacian_smoothAt (hf y)).smul_section (h y))).add_section ((hf y).smul_section (ha y))

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
