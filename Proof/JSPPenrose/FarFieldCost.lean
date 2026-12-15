import JSPPenrose.FarFieldEnergy
import JSPPenrose.PotentialFeasible

/-! Gradient contraction estimate with the decay of the second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

def cost (d : SmoothInitialData X) (f : X → ℝ) (x : X) :=
  d.covectorNorm x (d.secondFundamentalForm x (d.gradient f x))

lemma norm_rate (hd : e.HasRequiredDecay d) :
    Rate (3/2) (fun z =>
      Real.sqrt (d.intrinsicTensorNormSq d.secondFundamentalForm (e.chart.symm z))) := by
  apply Rate.square_root _ (fun _ => d.intrinsicTensorNormSq_nonneg _ _)
  apply (cross_rate hd (tensor_rate hd) (tensor_rate hd)).congr
  filter_upwards [far_target e] with z hz
  rw [e.intrinsicTensorNormSq_eq_coordinates _ _ hz,e.tensorComponents_secondFundamentalForm]
  rfl

lemma gradient_rate (hd : e.HasRequiredDecay d) (hf : C∞ f)
    (hf' : DerivativeDecay 1 1 (f ∘ e.chart.symm)) :
    Rate 2 (fun z => d.tangentNorm (e.chart.symm z) (d.gradient f (e.chart.symm z))) := by
  obtain ⟨C,_,R,_,_,h⟩ := e.exists_radius_gradientNorm_bound d f hf hd hf'
  apply Rate.bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  rw [Real.norm_of_nonneg (d.tangentNorm_nonneg _ _)]
  exact h z hz

lemma gradient_cost_decay (hd : e.HasRequiredDecay d) (hf : C∞ f)
    (hf' : DerivativeDecay 1 1 (f ∘ e.chart.symm)) :
    Rate (7/2) (cost d f ∘ e.chart.symm) := by
  apply ((norm_rate hd).times (gradient_rate hd hf hf') (s:=7/2) (by norm_num)).dominated
  filter_upwards with z
  rw [Function.comp_apply,cost,Real.norm_of_nonneg (d.covectorNorm_nonneg _ _)]
  exact (d.covectorNorm_tensor_gradient_le _ _ _).trans (Real.le_norm_self _)

lemma interpolate (Z : Dyads X) (d : SmoothInitialData X) (s : ℝ) (y : X)
    (v : SpatialTangent y) :
    (Z.family d s).secondFundamentalForm y v =
    (1-s) • d.secondFundamentalForm y v + s • (Z.family d 1).secondFundamentalForm y v := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [smul_apply,add_apply,smul_eq_mul]
  change d.secondFundamentalForm y v w + s * Z.changeForm d y v w =
    (1-s) * d.secondFundamentalForm y v w +
      s * (d.secondFundamentalForm y v w + 1 * Z.changeForm d y v w)
  ring

lemma cost_le (Z : Dyads X) (d : SmoothInitialData X) (f : X → ℝ) (y : X)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    cost (Z.family d s) f y ≤ cost d f y + cost (Z.family d 1) f y := by
  let V := d.gradient f y
  let L := d.secondFundamentalForm y V
  let M := (Z.family d 1).secondFundamentalForm y V
  change d.covectorNorm y ((Z.family d s).secondFundamentalForm y V) ≤
    d.covectorNorm y L + d.covectorNorm y M
  rw [interpolate]
  refine (d.covectorNorm_add_le _ _ _).trans ?_
  rw [d.covectorNorm_smul,d.covectorNorm_smul,abs_of_nonneg (sub_nonneg.mpr hs'),abs_of_nonneg hs]
  exact add_le_add (mul_le_of_le_one_left (d.covectorNorm_nonneg _ _) (by linarith))
    (mul_le_of_le_one_left (d.covectorNorm_nonneg _ _) hs')

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
