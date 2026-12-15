import JSPPenrose.BrayHalfRollNormal
import JSPPenrose.SeamJetEntries

/-! The scalar energy as a quadratic form in a local function value and its differential. -/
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
open FixedProfileJet.Exterior

abbrev State := ℝ × CartesianPoint

def form (G : CovariantTensor) (R : ℝ) (v : State) : ℝ :=
  Real.sqrt G.det * (covSquare G⁻¹ v.2 + R * v.1 ^ 2 / 8)

def weighted (w v : State) : State :=
  (w.1 * v.1,v.1 • w.2 + w.1 • v.2)

theorem form_scale (g : CovariantTensor) (R c : ℝ) (v : State) :
    form g R (c • v) = c^2 * form g R v := by
  change Real.sqrt g.det * (covSquare g⁻¹ (c • v.2) + R * (c*v.1)^2 / 8) = _
  rw [covSquare_scale,form]
  ring

theorem weighted_scale (c : ℝ) (w v : State) :
    weighted w (c • v) = c • weighted w v := by
  apply Prod.ext
  · change w.1 * (c*v.1) = c * (w.1*v.1)
    ring
  change (c*v.1) • w.2 + w.1 • c • v.2 = c • (v.1 • w.2 + w.1 • v.2)
  rw [mul_smul,smul_add,smul_comm w.1 c]

theorem form_pos {g : CovariantTensor} (hg : g.PosDef) {R : ℝ} (hR : 0 < R) {v : State}
    (hv : v ≠ 0) : 0 < form g R v := by
  refine mul_pos (Real.sqrt_pos.mpr hg.det_pos) ?_
  by_cases hx : v.1 = 0
  · have hne : v.2 ≠ 0 := fun he => hv (Prod.ext hx he)
    simpa only [hx,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero]
      using covSquare_pos hg.inv hne
  exact add_pos_of_nonneg_of_pos (covSquare_nonneg hg.inv _) (by positivity)

theorem weighted_ne {w v : State} (hw : 0 < w.1) (hv : v ≠ 0) : weighted w v ≠ 0 := by
  intro hz
  have he : w.1*v.1 = 0 := congrArg Prod.fst hz
  have hx := (mul_eq_zero.mp he).resolve_left hw.ne'
  have h₂ : v.1 • w.2 + w.1 • v.2 = 0 := congrArg Prod.snd hz
  rw [hx,zero_smul,zero_add] at h₂
  exact hv (Prod.ext hx ((smul_eq_zero.mp h₂).resolve_left hw.ne'))

theorem form_mono (g : CovariantTensor) (v : State) {R S : ℝ} (h : R ≤ S) :
    form g R v ≤ form g S v := by
  unfold form
  gcongr

variable {X : Type*} [TopologicalSpace X] {M : X → CovariantTensor}
  {Q : X → ℝ} {F H : X → State} {p : X}

theorem weighted_cont (hf : ContinuousAt F p) (hh : ContinuousAt H p) :
    ContinuousAt (fun y => weighted (F y) (H y)) p :=
  (hf.fst.mul hh.fst).prodMk ((hh.fst.smul hf.snd).add (hf.fst.smul hh.snd))

set_option maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency true

theorem det_cont (hm : ContinuousAt M p) : ContinuousAt (fun y => (M y).det) p :=
  (continuous_id.matrix_det : Continuous fun m : CovariantTensor => m.det).continuousAt.comp hm

theorem inv_cont (hm : ContinuousAt M p) (hd : (M p).det ≠ 0) :
    ContinuousAt (fun y => (M y)⁻¹) p := by
  apply (continuousAt_matrix_inv _ ?_).comp hm
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd

theorem kinetic_cont (hm : ContinuousAt M p) (hf : ContinuousAt F p) :
    ContinuousAt (fun y => covSquare (M y) (F y).2) p := by
  have hv (i : SpatialIndex) : ContinuousAt (fun y => (F y).2 i) p :=
    (continuous_apply i).continuousAt.comp hf.snd
  unfold covSquare Matrix.mulVec dotProduct
  refine seamJetSum fun i => (hv i).mul ?_
  exact seamJetSum fun j => (seamEntry hm i j).mul (hv j)

theorem form_cont (hm : ContinuousAt M p) (hd : (M p).det ≠ 0) (hq : ContinuousAt Q p)
    (hf : ContinuousAt F p) : ContinuousAt (fun y => form (M y) (Q y) (F y)) p := by
  have hc := kinetic_cont (inv_cont hm hd) hf
  have hd' := det_cont hm
  have hr : ContinuousAt (fun y => Q y * (F y).1 ^ 2 / 8) p :=
    (hq.mul (hf.fst.pow 2)).div_const 8
  exact hd'.sqrt.mul (hc.add hr)
end JSPPenrose.BrayHalf.Rounding
