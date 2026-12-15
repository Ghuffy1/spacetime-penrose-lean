import JSPPenrose.ParallelDivergence
import JSPPenrose.ParallelContract

/-! Divergence of the shape operator and its square in a field parallel at a point. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "D" => d.secondFundamentalDerivative

variable {a b : ℝ}

omit [T2Space X]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma commute_trace (A B : SpatialTangent x →L[ℝ] SpatialTangent x) :
    tr (A.comp B) = tr (B.comp A) :=
  LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

lemma Flat.shape_div (h : Flat d x V) :
    HasDiv d x (raised d V) (d.intrinsicDivergence x (V x)) := by
  refine ⟨raised_regular d h.reg,?_⟩
  rw [divergence_raised h.reg,h.jet,comp_zero,tr]
  simp

include H in
lemma mix (h : Flat d x V) :
    tr ((shape d x).comp (d.connection (raised d V) x)) =
      ∑ i, D x (S x (B i x)) (B i x) (V x) := by
  rw [commute_trace,trace_dual d _ _ H.resolve]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,raised_deriv h.reg,h.jet,zero_apply,map_zero,zero_apply,add_zero,
    d.secondFundamentalDerivative_symmetric]

include H in
lemma shape_squared (h : Flat d x V) :
    HasDiv d x (raised d (raised d V)) (d.intrinsicDivergence x (S x (V x)) +
      ∑ i, D x (S x (B i x)) (B i x) (V x)) :=
  ⟨raised_regular d (raised_regular d h.reg),by
    rw [divergence_raised (raised_regular d h.reg),mix H h];rfl⟩

lemma trace_density (d : SmoothInitialData X) : C∞ (tau d) :=
  fun _ => d.intrinsicTrace_smoothAt d.tensor_smooth.contMDiffAt

lemma norm_density (d : SmoothInitialData X) :
    C∞ (d.intrinsicTensorNormSq d.secondFundamentalForm) :=
  fun _ => d.intrinsicTensorNormSq_smoothAt d.tensor_smooth.contMDiffAt

lemma moving_density (v : SpatialTangent x) :
    δ d.intrinsicEnergyDensity x v =
      (δ d.scalarCurvature x v + 2 * tau d x * δ (tau d) x v - δ N x v) / 2 := by
  have hr : C∞ d.scalarCurvature := d.scalarCurvature_smooth
  have ht := trace_density d
  have hk := norm_density d
  have ht₂ : C∞ (tau d * tau d) := ht.mul ht
  have hr' : C∞ (d.scalarCurvature + tau d * tau d) := hr.add ht₂
  have hs : C∞ (d.scalarCurvature + tau d * tau d - N) := hr'.sub hk
  have hμ : d.intrinsicEnergyDensity =
      (fun _ => (1/2 : ℝ)) * (d.scalarCurvature + tau d * tau d - N) := by
    funext y
    simp only [intrinsicEnergyDensity,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,tau]
    ring
  rw [hμ,mvfderiv_mul mdifferentiableAt_const
    ((hs x).mdifferentiableAt (by simp)),
    mvfderiv_sub ((hr' x).mdifferentiableAt (by simp))
      ((hk x).mdifferentiableAt (by simp)),mvfderiv_add ((hr x).mdifferentiableAt (by simp))
      ((ht₂ x).mdifferentiableAt (by simp)),
    mvfderiv_mul ((ht x).mdifferentiableAt (by simp)) ((ht x).mdifferentiableAt (by simp))]
  simp only [mvfderiv_const,add_apply,smul_apply,sub_apply,zero_apply,smul_eq_mul]
  ring

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
