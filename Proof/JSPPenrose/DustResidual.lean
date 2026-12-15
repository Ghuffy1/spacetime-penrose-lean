import JSPPenrose.DustControl

/-! An explicit scalar remainder for a compact normal variation, uniformly small on the whole active set. -/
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

def remainder (d : SmoothInitialData X) (f : X → ℝ) (ε : ℝ) (z : Ray d) :=
  let x := z.base
  f x * (d.vectorDivergence (current d) x -
    δ d.intrinsicEnergyDensity x (current d x) / (d.intrinsicEnergyDensity x + ε) -
    d.momentumCovector x (shape d x z.v)) + d.momentumCovector x (d.gradient f x)

def errorSlot (d : SmoothInitialData X) (w f : X → ℝ) (ε : ℝ) : Slots d → ℝ
  | none => 0
  | some z => ε / (d.intrinsicEnergyDensity z.base + ε) * (2 * remainder d f ε z / w z.base)

omit [T2Space X] in
lemma remainder_zero (z : Ray d) (hz : z.base ∉ tsupport f) : remainder d f ε z = 0 := by
  obtain ⟨he,hg,_⟩ := test_vanishes (d := d) hz
  simp [remainder,he,hg]

include hd
lemma remainder_le (f : X → ℝ) (he : 0 < ε) (z : Ray d) :
    |remainder d f ε z| ≤ control d f z.base := by
  unfold remainder control
  dsimp only
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (bound_momentum hd _)
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add le_rfl (transport_bound hd he z.base))) (shape_bound hd z))

lemma error_uniform (hf : InteriorTest f) (hw : Continuous w) (hw' : ∀ x, 0 < w x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s, |errorSlot d w f ε s| ≤ a := by
  filter_upwards [control_uniform hd hf hw hw' ha,self_mem_nhdsWithin] with t ht ht' s
  have he : 0 < t := ht'
  cases s with
  | none => simpa [errorSlot] using ha.le
  | some z =>
    by_cases hz : z.base ∈ tsupport f
    · have hp := div_pos he (weighted hd he z.base)
      rw [errorSlot,abs_mul,abs_of_pos hp,abs_div,abs_mul,abs_of_pos (hw' _),
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact le_trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (remainder_le hd f he z) (by norm_num)) (hw' _).le) hp.le) (ht _ hz).le
    simpa [errorSlot,remainder_zero z hz] using ha.le

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
