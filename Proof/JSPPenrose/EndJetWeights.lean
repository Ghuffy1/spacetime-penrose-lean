import JSPPenrose.EndJetRay

/-! Rates and operator estimates used for the asymptotic Killing equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

def low (z : E) := (scale ‖z‖)⁻¹
def high (z : E) := low z / ‖z‖
def dataSize (F : E → P) (z : E) := ‖z‖ * size F z
def target (F : E → P) (z : E) := low z * size F z

lemma large : ∀ᶠ z : E in 𝓕, 1 ≤ ‖z‖ :=
  tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1)

lemma low_le : low =O[𝓕] fun z : E => ‖z‖⁻¹ := by
  apply IsBigO.of_bound'
  filter_upwards [large] with z hz
  have hp := zero_lt_one.trans_le hz
  simp only [low,scale,Real.norm_of_nonneg (show 0 ≤ (‖z‖ * Real.sqrt ‖z‖)⁻¹ by positivity),
    Real.norm_of_nonneg (show 0 ≤ ‖z‖⁻¹ by positivity)]
  exact inv_anti₀ hp (le_mul_of_one_le_right hp.le (Real.one_le_sqrt.mpr hz))

lemma low_twice : (fun z => low z * low z) =O[𝓕] high := by
  change _ =O[𝓕] fun z => low z / ‖z‖
  simp only [div_eq_mul_inv]
  exact (isBigO_refl low _).mul low_le

lemma weight_cancel (F : E → P) : (fun z => high z * dataSize F z) = target F := by
  funext z
  by_cases h : z = 0
  · simp [h,high,low,scale,target]
  have hp := norm_ne_zero_iff.mpr h
  unfold high dataSize target
  field_simp

lemma data_value (F : E → P) : F =O[𝓕] dataSize F := by
  apply IsBigO.of_bound'
  filter_upwards [large] with z hz
  refine le_trans ?_ (le_abs_self _)
  rw [dataSize,size,mul_add,mul_div_cancel₀ _ (zero_lt_one.trans_le hz).ne']
  exact le_add_of_nonneg_right (by positivity)

lemma data_derivative (F : E → P) : D F =O[𝓕] size F :=
  IsBigO.of_norm_le fun _ => le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (norm_nonneg _))

omit [NormedSpace ℝ G] in
lemma little_weight {u : E → ℝ} (hp : ∀ᶠ z : E in 𝓕, 0 < u z)
    (h : Tendsto (fun z => u z * ‖f z‖) 𝓕 (𝓝 0)) :
    f =o[𝓕] fun z => (u z)⁻¹ := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hp,h.eventually_lt_const hc] with z hz ht
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hz.le),← div_eq_mul_inv,le_div_iff₀ hz,mul_comm]
  exact ht.le

lemma apply_big {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {g : E → G →L[ℝ] J} (u : G) : (fun z => g z u) =O[𝓕] g := by
  apply IsBigO.of_bound ‖u‖
  exact Eventually.of_forall fun z => (g z).le_opNorm u |>.trans_eq (mul_comm _ _)

lemma bilinear_big {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (g : E → G →L[ℝ] J) (f : E → G) :
    (fun z => g z (f z)) =O[𝓕] fun z => ‖g z‖ * ‖f z‖ :=
  IsBigO.of_norm_le fun z => (g z).le_opNorm (f z)

lemma apply_small {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {g : E → G →L[ℝ] J} (hg : g =o[𝓕] a) (u : G) :
    (fun z => g z u) =o[𝓕] a :=
  (apply_big (g := g) u).trans_isLittleO hg

lemma little_big {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {g : E → G →L[ℝ] J} (hg : g =o[𝓕] a) (hf : f =O[𝓕] b) :
    (fun z => g z (f z)) =o[𝓕] fun z => a z * b z :=
  (bilinear_big g f).trans_isLittleO (hg.norm_left.mul_isBigO hf.norm_left)

lemma big_little {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {g : E → G →L[ℝ] J} (hg : g =O[𝓕] a) (hf : f =o[𝓕] b) :
    (fun z => g z (f z)) =o[𝓕] fun z => a z * b z :=
  (bilinear_big g f).trans_isLittleO (hg.norm_left.mul_isLittleO hf.norm_left)

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
