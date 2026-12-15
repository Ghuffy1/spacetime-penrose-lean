import JSPPenrose.DustBounds
import JSPPenrose.DustUniform

/-! The regularized normal variation has a continuous dominating coefficient, zero at all interior vacuum points. -/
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

def control (d : SmoothInitialData X) (f : X → ℝ) (x : X) :=
  |f x| * (|d.vectorDivergence (current d) x| + d.tangentNorm x (d.gradient d.intrinsicEnergyDensity x)
    + d.intrinsicEnergyDensity x * Real.sqrt (d.intrinsicTensorNormSq d.secondFundamentalForm x)) +
  d.intrinsicEnergyDensity x * d.tangentNorm x (d.gradient f x)

lemma control_cont (d : SmoothInitialData X) (h : C∞ f) : Continuous (control d f) := by
  have hc : C∞ (d.vectorDivergence (current d)) :=
    fun x => d.vectorDivergence_smoothAt (current_reg d x)
  have ht : Continuous (d.intrinsicTensorNormSq d.secondFundamentalForm) := continuous_iff_continuousAt.mpr fun _ =>
    (d.intrinsicTensorNormSq_smoothAt d.tensor_smooth.contMDiffAt).continuousAt
  have hm := d.intrinsicEnergyDensity_smooth
  exact (h.continuous.abs.mul ((hc.continuous.abs.add (d.gradientNorm_continuous _ hm)).add
    (hm.continuous.mul ht.sqrt))).add (hm.continuous.mul (d.gradientNorm_continuous _ h))

include hd

lemma control_zero (f : X → ℝ) (hi : x ∈ (𝓡∂ 3).interior X)
    (h0 : μ x = 0) : control d f x = 0 := by
  have he := (d.gradient_eq_zero_iff μ x).mpr (density_zero hd hi h0)
  simp [control,divergence_zero hd hi h0,he,h0]

lemma control_uniform (hf : InteriorTest f) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ tsupport f,
      t / (μ x + t) * (2 * control d f x / w x) < a := by
  apply uniform d.intrinsicEnergyDensity_smooth.continuous (density_nonneg hd)
    ((continuous_const.mul (control_cont d hf.1)).div hw fun y => (hw' y).ne') hf.2.1 _ ha
  intro y hy h0
  change 2 * control d f y / w y = 0
  rw [control_zero hd f (hf.2.2 hy) h0,mul_zero,zero_div]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
