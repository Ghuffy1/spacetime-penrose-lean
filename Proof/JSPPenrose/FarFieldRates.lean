import JSPPenrose.FarFieldPolarDecay

/-! Powers of the radius for finite sums and products of exterior errors. -/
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

variable {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
  {g : E → G} {h : E → H} {a b : E → ℝ} {α : Type*}

def speed (r : ℝ) (z : E) := ‖z‖ ^ (-r)

def Rate (r : ℝ) (g : E → G) := g =O[𝓕] speed r

namespace Rate

lemma bound {C : ℝ} (hg : ∀ᶠ z in 𝓕, ‖g z‖ ≤ C * ‖z‖ ^ (-r)) : Rate r g := by
  apply IsBigO.of_bound C
  filter_upwards [hg] with z hz
  rw [speed,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact hz

lemma le (hg : Rate r g) (ht : t ≤ r) : Rate t g := by
  apply IsBigO.trans hg
  apply IsBigO.of_bound'
  filter_upwards [large] with z hz
  simp only [speed,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg ht)

lemma dominated (hg : Rate r g) (hu : ∀ᶠ z in 𝓕, ‖h z‖ ≤ ‖g z‖) : Rate r h :=
  (IsBigO.of_bound' hu).trans hg

lemma congr (hg : Rate r g) {k : E → G} (he : g =ᶠ[𝓕] k) : Rate r k :=
  IsBigO.congr' hg he EventuallyEq.rfl

lemma constant (c : G) : Rate 0 (fun _ => c) :=
  bound (C:=‖c‖) (by simp)

lemma add (ha : Rate r a) (hb : Rate r b) : Rate r (fun z => a z + b z) :=
  IsBigO.add ha hb

lemma sub (ha : Rate r a) (hb : Rate r b) : Rate r (fun z => a z - b z) :=
  IsBigO.sub ha hb

lemma mul (ha : Rate r a) (hb : Rate t b) : Rate (r+t) (fun z => a z * b z) := by
  apply (IsBigO.mul ha hb).congr' EventuallyEq.rfl
  filter_upwards [large] with z hz
  rw [speed,speed,speed,neg_add,Real.rpow_add (zero_lt_one.trans_le hz)]

lemma times (ha : Rate r a) (hb : Rate t b) {s : ℝ} (hs : r+t = s) :
    Rate s (fun z => a z * b z) := hs ▸ ha.mul hb

lemma sum {f : α → E → ℝ} (S : Finset α) (h : ∀ i, Rate r (f i)) :
    Rate r (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isBigO_zero _ _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Rate

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
