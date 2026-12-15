import JSPPenrose.ParallelNorm

/-! Divergence rules for smooth vector fields, including the trace-reversed Hessian on a parallel field. -/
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

structure HasDiv (d : SmoothInitialData X) (x : X) (V : SpatialVectorField X) (a : ℝ) : Prop where
  reg : Regular V
  value : d.vectorDivergence V x = a

omit [T2Space X]

namespace HasDiv

lemma add (h : HasDiv d x V a) (k : HasDiv d x W b) : HasDiv d x (V + W) (a + b) := by
  refine ⟨fun y => (h.reg y).add_section (k.reg y),?_⟩
  rw [d.vectorDivergence_add ((h.reg x).mdifferentiableAt (by simp))
    ((k.reg x).mdifferentiableAt (by simp)),h.value,k.value]

lemma sub (h : HasDiv d x V a) (k : HasDiv d x W b) : HasDiv d x (V - W) (a - b) := by
  refine ⟨fun y => (h.reg y).sub_section (k.reg y),?_⟩
  rw [d.vectorDivergence_sub ((h.reg x).mdifferentiableAt (by simp))
    ((k.reg x).mdifferentiableAt (by simp)),h.value,k.value]

lemma scale (h : HasDiv d x V a) (hf : C∞ f) :
    HasDiv d x (f • V) (f x * a + δ f x (V x)) := by
  refine ⟨fun y => (hf y).smul_section (h.reg y),?_⟩
  rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
    ((h.reg x).mdifferentiableAt (by simp)),h.value]

lemma const (h : HasDiv d x V a) (b : ℝ) : HasDiv d x (b • V) (b * a) := by
  have ha := h.scale (f := fun _ => b) contMDiff_const
  rw [mvfderiv_const,zero_apply,add_zero] at ha
  exact ha

lemma congr (h : HasDiv d x V a) (he : a = b) : HasDiv d x V b := he ▸ h

end HasDiv

lemma Flat.zero (h : Flat d x V) : HasDiv d x V 0 := by
  refine ⟨h.reg,?_⟩
  rw [vectorDivergence,h.jet]
  exact map_zero _

lemma div_grad (d : SmoothInitialData X) (f : X → ℝ) :
    d.vectorDivergence (d.gradient f) = d.laplacian f := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  funext y
  let e := stdOrthonormalBasis ℝ (SpatialTangent y)
  rw [divergence_sum d y e,d.laplacian_eq_sum _ y e]
  rfl

lemma Flat.hessian (h : Flat d x V) (hf : C∞ f) :
    HasDiv d x (d.covariantDerivative V (d.gradient f) - d.laplacian f • V)
      (d.ricciValue x (d.gradient f x) (V x)) := by
  have hg : Regular (d.gradient f) := fun y => d.gradient_smooth (hf y)
  have hl : C∞ (d.laplacian f) := fun y => d.laplacian_smoothAt (hf y)
  have hh := HasDiv.mk (d := d) (x := x) (fun y => d.connection_apply_smooth (h.reg y) (hg y))
    (divergence_transport h.reg hg x)
  apply (hh.sub (h.zero.scale hl)).congr
  rw [div_grad,h.jet,comp_zero,tr]
  simp

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
