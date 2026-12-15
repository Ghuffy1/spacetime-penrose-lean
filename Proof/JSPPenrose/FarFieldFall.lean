import JSPPenrose.FarFieldLaplacian

/-! Products and sums of smooth exterior fields retaining first derivative decay. -/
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

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g h : E → G} {a b : E → ℝ}
variable {Q : TensorField} {α : Type*}

structure Fall (r : ℝ) (g : E → G) : Prop where
  reg : ∀ᶠ y in 𝓕, ContDiffAt ℝ ∞ g y
  bound : DerivativeDecay 1 r g

namespace Fall

lemma le (h : Fall r g) (he : t ≤ r) : Fall t g := ⟨h.reg,h.bound.mono_rate he⟩

lemma zero (r : ℝ) : Fall r (0 : E → G) :=
  ⟨Eventually.of_forall fun _ => contDiffAt_const,derivativeDecay_zero _ _⟩

lemma add (hg : Fall r g) (hh : Fall r h) : Fall r (g+h) := by
  obtain ⟨R,hr⟩ := (far _ (hg.reg.and hh.reg)).exists
  exact ⟨(hg.reg.and hh.reg).mono fun _ h => h.1.add h.2,hg.bound.add hh.bound R
    (fun _ hz => (hr _ hz.le).1.of_le (by simp)) (fun _ hz => (hr _ hz.le).2.of_le (by simp))⟩

lemma scale (hg : Fall r g) (t : ℝ) : Fall r (t • g) := by
  obtain ⟨R,hr⟩ := (far _ hg.reg).exists
  exact ⟨hg.reg.mono fun _ h => contDiffAt_const.smul h,hg.bound.const_smul t R
    (fun _ hz => (hr _ hz.le).of_le (by simp))⟩

lemma smul (ha : Fall r a) (hg : Fall t g) : Fall (r+t) (fun z => a z • g z) := by
  obtain ⟨R,hr⟩ := (far _ (ha.reg.and hg.reg)).exists
  exact ⟨(ha.reg.and hg.reg).mono fun _ h => h.1.smul h.2,ha.bound.smul hg.bound R
    (fun _ hz => (hr _ hz.le).1.of_le (by simp)) (fun _ hz => (hr _ hz.le).2.of_le (by simp))⟩

lemma entry (h : Fall r Q) (i j : I₃) : Fall r (fun z => Q z i j) :=
  ⟨h.reg.mono fun z hz => (tensorEntryMap i j).contDiff.contDiffAt.comp z hz,
    linear_decay (tensorEntryMap i j) (h.reg.mono fun _ hz =>
      hz.differentiableAt (by simp)) h.bound⟩

lemma sum {f : α → E → G} (S : Finset α) (h : ∀ i, Fall r (f i)) :
    Fall r (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero r
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Fall

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
