import JSPPenrose.RadialTerms

/-! Continuity of the Laplace and second-form coefficients on the positive metric cone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {B C t m R ε r : ℝ} {x : E}

abbrev RadialParameters := FirstData × E × ℝ
variable {p : RadialParameters}

theorem radial_inv (h : p.1.1.PosDef) (i j : I) :
    ContinuousAt (fun w : RadialParameters => w.1.1⁻¹ i j) p := by
  have hi : ContinuousAt (fun A : CovariantTensor => A⁻¹) p.1.1 := by
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ h.det_pos.ne'
  have hd : ContinuousAt (fun w : RadialParameters => w.1.1⁻¹) p :=
    hi.comp (f := fun w : RadialParameters => w.1.1) (continuous_fst.fst.continuousAt)
  exact (tensorEntryMap i j).continuous.continuousAt.comp hd

theorem radial_n (p : RadialParameters) (i : I) :
    ContinuousAt (fun w : RadialParameters => w.2.1 i) p :=
  ((PiLp.continuous_apply 2 _ i).comp continuous_snd.fst).continuousAt

theorem radial_k (p : RadialParameters) (i j : I) :
    ContinuousAt (fun w : RadialParameters => w.1.2.1 i j) p :=
  ((tensorEntryMap i j).continuous.comp continuous_fst.snd.fst).continuousAt

theorem radial_g (p : RadialParameters) (a i j : I) :
    ContinuousAt (fun w : RadialParameters => w.1.2.2 a i j) p :=
  ((tensorEntryMap i j).continuous.comp
    ((continuous_apply a).comp continuous_fst.snd.snd)).continuousAt

theorem radial_cont_sum {f : I → RadialParameters → ℝ}
    (h : ∀ i : I, ContinuousAt (f i) p) :
    ContinuousAt (fun w => ∑ i, f i w) p :=
  tendsto_finsetSum _ fun i _ => h i

theorem radial_connection (h : p.1.1.PosDef) (a i j : I) :
    ContinuousAt (fun w : RadialParameters => connectionOf w.1 a i j) p := by
  unfold connectionOf
  apply ContinuousAt.div_const
  apply radial_cont_sum
  intro l
  exact (radial_inv h a l).mul (((radial_g p i l j).add (radial_g p j i l)).sub (radial_g p l i j))

theorem radial_weight (h : p.1.1.PosDef) :
    ContinuousAt (fun w : RadialParameters => radialWeight w.1 w.2.1) p := by
  unfold radialWeight normForm
  apply radial_cont_sum
  intro i
  apply radial_cont_sum
  intro j
  exact ((radial_inv h i j).mul (radial_n p i)).mul (radial_n p j)

theorem radial_drift (h : p.1.1.PosDef) (ht : p.2.2 ≠ 0) :
    ContinuousAt (fun w : RadialParameters => radialDrift w.1 w.2.1 w.2.2) p := by
  unfold radialDrift
  apply radial_cont_sum
  intro i
  apply radial_cont_sum
  intro j
  have ha : ContinuousAt (fun w : RadialParameters =>
      ((1:CovariantTensor) i j - w.2.1 i * w.2.1 j)/w.2.2) p :=
    (continuousAt_const.sub ((radial_n p i).mul (radial_n p j))).div
      (continuous_snd.snd.continuousAt) ht
  have hb : ContinuousAt (fun w : RadialParameters =>
      ∑ a, connectionOf w.1 a i j * w.2.1 a) p :=
    radial_cont_sum (f := fun a w => connectionOf w.1 a i j * w.2.1 a)
      fun a => (radial_connection h a i j).mul (radial_n p a)
  exact (radial_inv h i j).mul (ha.sub hb)

end JSPPenrose.RestCorrection
