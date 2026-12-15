import JSPPenrose.ADMEnergyExistence
import JSPPenrose.LaplacianEuclideanComparison
import JSPPenrose.DecayProduct

/-! Pointwise estimates for the coordinate connection and its derivatives. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


theorem partial_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : SpatialIndex) :
    partialDerivative i (fun y => f y + g y) x =
      partialDerivative i f x + partialDerivative i g x := by
  unfold partialDerivative
  rw [fderiv_fun_add hf hg]
  rfl

theorem partial_half (hf : DifferentiableAt ℝ f x) (i : SpatialIndex) :
    partialDerivative i (fun y => f y / 2) x = partialDerivative i f x / 2 := by
  simp only [div_eq_mul_inv]
  rw [partialDerivative_mul hf (differentiableAt_const _) i]
  simp [partialDerivative]

theorem second_entry (hG : ContDiffAt ℝ ∞ G x)
    (i j k l : SpatialIndex) :
    ‖partialDerivative i (partialDerivative j (fun z => G z k l)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 G x‖ := by
  have h := tensorDerivative_entry_le_norm 2 (iteratedFDeriv ℝ 2 G x) ![i,j] k l
  rw [← coordinatePartial_tensorEntry (hG.of_le (by simp)) (by decide : 2 ≤ 2)] at h
  exact h

theorem inverse_partial (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) (i : SpatialIndex) :
    ‖tensorPartialDerivative i (fun y => (G y)⁻¹) x‖ ≤ 36 * ‖fderiv ℝ G x‖ := by
  refine (norm_tensorPartialDerivative_inverse_le hG hd i).trans ?_
  calc
    _ ≤ 9 * 2^2 * ‖fderiv ℝ G x‖ := by
      gcongr
      exact tensorPartialDerivative_norm_le (hG.differentiableAt (by simp)) _
    _ = _ := by ring

theorem inverse_entry_partial (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) (i j k : SpatialIndex) :
    ‖partialDerivative i (fun y => (G y)⁻¹ j k) x‖ ≤ 36 * ‖fderiv ℝ G x‖ :=
  (Matrix.norm_apply_le_norm (tensorPartialDerivative i (fun y => (G y)⁻¹) x)).trans
    (inverse_partial hG hd hi i)

def bracket (G : TensorField) (i j l : SpatialIndex) (x : SpatialPoint) :=
  partialDerivative i (fun y => G y l j) x +
    partialDerivative j (fun y => G y i l) x - partialDerivative l (fun y => G y i j) x

theorem smooth_entry (hG : ContDiffAt ℝ ∞ G x) (i j : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => G y i j) x :=
  (tensorEntryMap i j).contDiff.contDiffAt.comp x hG

theorem dpartial (hG : ContDiffAt ℝ ∞ G x) (i j k : SpatialIndex) :
    DifferentiableAt ℝ (partialDerivative i (fun y => G y j k)) x :=
  ((((smooth_entry hG j k).fderiv_right (m:=∞) (by simp)).clm_apply
    contDiffAt_const).differentiableAt (by simp))

theorem dbracket (hG : ContDiffAt ℝ ∞ G x) (i j l : SpatialIndex) :
    DifferentiableAt ℝ (bracket G i j l) x :=
  ((dpartial hG i l j).add (dpartial hG j i l)).sub (dpartial hG l i j)

theorem norm_three {a b c : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hc : ‖c‖ ≤ A) :
    ‖a+b-c‖ ≤ 3*A := by linarith [norm_sub_le (a+b) c,norm_add_le a b]

theorem bracket_bound (hG : ContDiffAt ℝ ∞ G x) (i j l : SpatialIndex) :
    ‖bracket G i j l x‖ ≤ 3 * ‖fderiv ℝ G x‖ := by
  apply norm_three <;> exact norm_partialDerivative_tensorEntry_le
    (hG.differentiableAt (by simp)) _ _ _

theorem bracket_partial (hG : ContDiffAt ℝ ∞ G x) (i j l k : SpatialIndex) :
    ‖partialDerivative k (bracket G i j l) x‖ ≤ 3 * ‖iteratedFDeriv ℝ 2 G x‖ := by
  unfold bracket
  rw [partialDerivative_sub ((dpartial hG i l j).fun_add (dpartial hG j i l)) (dpartial hG l i j),
    partial_add (dpartial hG i l j) (dpartial hG j i l)]
  apply norm_three <;> exact second_entry hG _ _ _ _

end JSPPenrose.BrayHalf.Shell
