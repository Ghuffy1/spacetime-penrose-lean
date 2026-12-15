import JSPPenrose.BrayHalfRollScaled
import JSPPenrose.BrayHalfRollScalar

/-! At each rescaled time a finite multiple of the normal acceleration
suffices to compensate the regular curvature defect. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0

def capped (G : TensorField) (K : ℝ) (x : SpatialPoint) (t : ℝ) :=
  regularScalar G x (velocity t) - K * acceleration t * trace G x

theorem cap_exists (ht : 0 ≤ t) (hn : trace G x < 0) :
    ∃ K : ℝ, regularScalar G x 1 ≤ capped G K x t := by
  rcases le_or_gt 1 t with h|h
  · exact ⟨0,by simp [capped,vel_late h]⟩
  have ha := acc_pos ((abs_of_nonneg ht).trans_lt h)
  refine ⟨(regularScalar G x (velocity t) - regularScalar G x 1) /
    (acceleration t * trace G x),le_of_eq ?_⟩
  unfold capped
  field_simp [ha.ne',hn.ne]
  ring

theorem cap_valid {K : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hn : trace G (retime (roll s) x) < 0)
    (hk : K * s ≤ 1) (he : x 0 = s*t)
    (hG : ContDiffAt ℝ ∞ G (retime (roll s) x))
    (hsym : (G (retime (roll s) x)).IsSymm) (hd : (G (retime (roll s) x)).det ≠ 0)
    (hA : A =ᶠ[𝓝 x] G ∘ retime (roll s)) :
    capped G K (retime (roll s) x) t ≤ coordinateScalarCurvature A x := by
  obtain ⟨_,h₁,h₂⟩ := roll_jet hs ht
  rw [scalar_exact (roll_smooth s) hG hsym hd hA,he,h₁,h₂,capped]
  refine sub_le_sub_left (mul_le_mul_of_nonpos_right ?_ hn.le) _
  rw [le_div_iff₀ hs,mul_right_comm]
  exact mul_le_of_le_one_left (acc_nn _) hk

theorem cap_cont {X : Type*} [TopologicalSpace X] {Y : X → SpatialPoint} {T : X → ℝ}
    {p : X} (h : ContDiffAt ℝ ∞ G (Y p)) (hd : (G (Y p)).det ≠ 0)
    (hy : ContinuousAt Y p) (ht : ContinuousAt T p) (K : ℝ) :
    ContinuousAt (fun q => capped G K (Y q) (T q)) p :=
  (regular_cont h hd hy (vel_smooth.continuous.continuousAt.comp ht)).sub
    ((continuousAt_const.mul (acc_smooth.continuous.continuousAt.comp ht)).mul
      (trace_cont h hd hy))
end JSPPenrose.BrayHalf.Rounding
