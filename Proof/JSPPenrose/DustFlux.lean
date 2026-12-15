import JSPPenrose.ParallelDivergence
import JSPPenrose.DustChange

/-! Divergence of the regularized momentum dyad in a field parallel at the point. -/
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

variable (d) in
def density (ε : ℝ) (V : SpatialVectorField X) (x : X) := J x (V x) / (μ x + ε)

variable (d) in
def stress (ε : ℝ) (V : SpatialVectorField X) : SpatialVectorField X :=
  density d ε V • j

include hd
omit [T2Space X] in
lemma density_reg (he : 0 < ε) (h : Regular V) : C∞ (density d ε V) :=
  (show C∞ (fun y => J y (V y)) from fun y => d.momentumCovector_smoothAt (h y)).div₀
    (d.intrinsicEnergyDensity_smooth.add contMDiff_const) fun y => (weighted hd he y).ne'

omit [T2Space X] in
lemma stress_reg (he : 0 < ε) (h : Regular V) : Regular (stress d ε V) :=
  fun y => (density_reg hd he h y).smul_section (current_reg d y)

omit [T2Space X] in
lemma stress_div (he : 0 < ε) (h : Flat d x V) :
    HasDiv d x (stress d ε V) (divergence d ε x (V x)) := by
  have hh := density_reg hd he h.reg
  have hq := d.intrinsicEnergyDensity_smooth
  have hm : C∞ (fun y => μ y + ε) := hq.add contMDiff_const
  have h1 : (fun y => μ y + ε) * density d ε V = fun y => J y (V y) := by
    funext y
    rw [Pi.mul_apply,density,mul_div_cancel₀ _ (weighted hd he y).ne']
  have h2 := current_derivative (d := d) h.reg (j x)
  rw [h.jet,zero_apply,map_zero,sub_zero,← h1,
    mvfderiv_mul ((hm x).mdifferentiableAt (by simp)) ((hh x).mdifferentiableAt (by simp))] at h2
  have ht : δ (fun y => μ y + ε) x = δ μ x := by
    change δ (μ + fun _ => ε) x = _
    rw [mvfderiv_add ((hq x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,add_zero]
  simp only [ht,add_apply,smul_apply,smul_eq_mul] at h2
  have hdv : HasDiv d x j (d.vectorDivergence j x) := ⟨current_reg d,rfl⟩
  apply (hdv.scale hh).congr
  rw [divergence,h2]
  rw [show density d ε V x = J x (V x) / (μ x + ε) from rfl]
  have hp := weighted hd he x
  field_simp
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
