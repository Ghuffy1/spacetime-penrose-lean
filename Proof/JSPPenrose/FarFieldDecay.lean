import JSPPenrose.FarFieldDyads

/-! Preservation of the required decay along the family carrying a momentum increment. -/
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

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

lemma tensor_reg (e : AsymptoticEnd X) (d : SmoothInitialData X) :
    ∀ᶠ y in 𝓕, ContDiffAt ℝ ∞ (e.tensorInCoordinates d) y :=
  (far_target e).mono fun _ hz => e.tensorInCoordinates_contDiffAt d hz

lemma tensor_rate (hd : e.HasRequiredDecay d) : Rate (3/2) 𝒌 := by
  obtain ⟨q,hq,_,hk⟩ := hd
  exact (Rate.value ((tensorDecay_iff_derivativeDecay _ _ _).mp hk)).le (by linarith)

include h in
theorem decay (hd : e.HasRequiredDecay d) (s : ℝ) :
    e.HasRequiredDecay (𝑫 s) := by
  have ht := fall_change hd p
  obtain ⟨q,hq,hg,hk⟩ := hd
  let a : ℝ := min q 1
  have ha : a ≤ q := min_le_left _ _
  have ha' : a ≤ 1 := min_le_right _ _
  have h₁ : Fall (q+1) 𝒌 := ⟨tensor_reg e d,hk⟩
  have hu := (h₁.le (t:=a+1) (by linarith)).add ((ht.scale s).le (by linarith))
  refine ⟨a,lt_min hq (by norm_num),?_,?_⟩
  · exact ((tensorDecay_iff_derivativeDecay _ _ _).mp hg).mono_rate ha
  obtain ⟨R,hR⟩ := (far _ (tensor_change h s)).exists
  exact hu.bound.congr_tail R fun z hz => (hR z hz.le).symm

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
