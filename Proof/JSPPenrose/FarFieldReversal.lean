import JSPPenrose.FarFieldFall

/-! Decay of trace reversal with respect to the actual asymptotic metric. -/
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

variable {M Q : TensorField}

lemma fall_inverse (hd : e.HasRequiredDecay d) : Fall 0 (fun z => (𝒈 z)⁻¹) := by
  refine ⟨?_,(inverse hd).one ((deriv_inverse hd).le (by norm_num))⟩
  filter_upwards [far_target e] with z hz
  exact contDiffAt_tensor_inverse (e.metricInCoordinates_contDiffAt d hz)
    (e.metricInCoordinates_posDef d hz).det_pos.ne'

lemma fall_metric (hd : e.HasRequiredDecay d) : Fall 0 𝒈 := by
  have h (z : E) (hz : e.radius < ‖z‖) : ContDiffAt ℝ ∞ 𝒈 z :=
    e.metricInCoordinates_contDiffAt d (by rw [e.chart_target]; exact hz)
  obtain ⟨q,hq,hg,_⟩ := hd
  refine ⟨(far_target e).mono fun _ hz => e.metricInCoordinates_contDiffAt d hz,?_⟩
  have h₁ : DerivativeDecay 1 q (fun z => 𝒈 z - 1) :=
    ((tensorDecay_iff_derivativeDecay _ _ _).mp hg).mono_order (by norm_num)
  simpa only [sub_add_cancel] using h₁.add_const_of_nonneg (by linarith) 1 e.radius
    (fun z hz => ((h z hz).sub contDiffAt_const).of_le (by simp))

lemma fall_trace (hm : Fall 0 (fun z => (M z)⁻¹)) (h : Fall r Q) :
    Fall r (JSPPenrose.tensorTrace M Q) := by
  have ht (i j : I₃) : Fall r (fun z => (M z)⁻¹ i j * Q z i j) := by
    simpa only [zero_add,smul_eq_mul] using (hm.entry i j).smul (h.entry i j)
  exact Fall.sum Finset.univ fun i => Fall.sum Finset.univ (ht i)

def shiftTensor (M : TensorField) (p : E) : TensorField := fun z =>
  polar p z + (-1/2:ℝ) • (JSPPenrose.tensorTrace M (polar p) z • M z)

lemma fall_change (hd : e.HasRequiredDecay d) (p : E) : Fall 2 (shiftTensor 𝒈 p) := by
  have h : Fall 2 (polar p) := ⟨Eventually.of_forall fun _ => (polar_reg p).contDiffAt,polar_decay p⟩
  have hu := (fall_trace (fall_inverse hd) h).smul (fall_metric hd)
  rw [add_zero] at hu
  exact h.add (hu.scale (-1/2))

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
