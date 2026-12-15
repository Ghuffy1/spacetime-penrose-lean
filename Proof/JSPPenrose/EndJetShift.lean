import JSPPenrose.EndJetShiftSource
import JSPPenrose.DevelopLinearBounds
import JSPPenrose.EndJetLimit

/-! Recovery of the shift Hessian and reduction to the single lapse estimate. -/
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

local notation "B" => Develop.Form SpatialPoint
variable {g k : E → B}


lemma coercive (hg : Tendsto g 𝓕 (𝓝 (euclidean E))) :
    ∀ᶠ z in 𝓕, ∀ v, ‖v‖^2 ≤ 2 * g z v v := by
  filter_upwards [Metric.tendsto_nhds.mp hg (1/2) (by norm_num)] with z hz
  exact form_lower (by rw [norm_sub_rev,← dist_eq_norm]; exact hz.le)

lemma raise_big (hg : Tendsto g 𝓕 (𝓝 (euclidean E))) (V : E → E) :
    V =O[𝓕] fun z => g z (V z) := by
  apply IsBigO.of_bound 2
  filter_upwards [coercive hg] with z hz
  have h := (Real.le_norm_self _).trans ((g z (V z)).le_opNorm (V z))
  rcases (norm_nonneg (V z)).eq_or_lt with he|he
  · rw [← he]; positivity
  apply le_of_mul_le_mul_right _ he
  linarith only [hz (V z),h]

lemma Coefficients.second_shift (H : Coefficients F g k)
    (hg : Tendsto g 𝓕 (𝓝 (euclidean E))) (L : ∀ᶠ z in 𝓕, First F g k z) :
    D (D (shift F)) =o[𝓕] target F := by
  apply operator_small
  intro v
  apply operator_small
  intro w
  apply (raise_big hg _).trans_isLittleO
  exact operator_small fun u => H.lower_small L v w u

lemma assemble (hs : ∀ᶠ z in 𝓕, ContDiffAt ℝ 2 F z)
    (hf : ∀ᶠ z in 𝓕, ‖F z‖ ≤ 2 * (F z).1)
    (hh : D (D F) =o[𝓕] target F) : System F := by
  constructor
  intro ε he
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp ((hs.and hf).and (hh.bound he))
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  let r := max 1 (M+1)
  have hl (z : E) (hz : r ≤ ‖z‖) := h (show z ∈ Kᶜ from by
    intro h'
    linarith only [hM z h',le_trans (le_max_right _ _) hz])
  have hr : 1 ≤ r := le_max_left _ _
  refine ⟨r,hr,he,fun z hz => (hl z hz).1.1,fun z hz => (hl z hz).1.2,?_⟩
  intro z hz
  have h₀ : 0 ≤ target F z := mul_nonneg
    (inv_nonneg.mpr (scale_pos (zero_lt_one.trans_le (hr.trans hz))).le) (size_nonneg F z)
  refine (hl z hz).2.trans_eq ?_
  rw [Real.norm_of_nonneg h₀,target,low]
  ring

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
