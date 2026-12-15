import JSPPenrose.ExteriorScaledInputs

/-! Exact scaling of the full quadratic term, including mixed products of the two differentiated fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (g K : CovariantTensor) (n : ℝ) (hn : 0<n) (a : ℝ) (j : Input)

theorem stretch_trace :
    traceValue g (a • K) n hn (stretch a j) = a * traceValue g K n hn j := by
  unfold traceValue
  rw [stretch_sum,scale_trace,scale_pair,
    show correction g n hn (stretch a j) = correction g n hn j from rfl,
    show gradient g (stretch a j) = gradient g j from rfl]
  ring

theorem stretch_quadratic :
    quadratic g (a • K) n hn (stretch a j) = a^2 * quadratic g K n hn j := by
  unfold quadratic
  dsimp only
  simp only [stretch_trace,stretch_difference,stretch_sum,stretch_height,
    show height g n hn (stretch a j) = height g n hn j from rfl,
    show fluxWeight g n hn (stretch a j) = fluxWeight g n hn j from rfl,
    show response g n hn (stretch a j) = response g n hn j from rfl,
    show slopeVector g n hn (stretch a j) = slopeVector g n hn j from rfl,
    show (stretch a j).2.2.1 = j.2.2.1 from rfl,
    scale_trace,scale_square,scale_pair,pair_scale,Matrix.mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

end JSPPenrose.FixedProfileJet.Exterior
