import JSPPenrose.ExteriorState

/-! Exact homogeneity of the slope-corrected height covector and the graph tensors when the differentiated inputs are scaled together. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

def stretch (a : ℝ) (j : Input) : Input := (j.1,a • j.2.1,j.2.2.1,a • j.2.2.2)

variable (g K : CovariantTensor) (n : ℝ) (hn : 0<n) (a : ℝ) (j : Input)

theorem stretch_height :
    heightCovector g n hn (stretch a j) = a • heightCovector g n hn j := by
  change (response g n hn j)⁻¹ • ((4:ℝ) • (a • j.2.1) -
    fluxWeight g n hn j ^ 2 • ((a • j.2.2.2) *ᵥ gradient g j)) = _
  rw [Matrix.smul_mulVec,smul_comm (4:ℝ) a,smul_comm (fluxWeight g n hn j ^ 2) a,
    ← smul_sub,smul_comm _ a]
  rfl

theorem stretch_sum :
    sumTensor g (a • K) n hn (stretch a j) = a • sumTensor g K n hn j := by
  change a • K + fluxWeight g n hn j • (a • j.2.2.2) = _
  rw [smul_comm (fluxWeight g n hn j) a,← smul_add]
  rfl

theorem stretch_difference :
    differenceTensor g (a • K) n hn (stretch a j) = a • differenceTensor g K n hn j := by
  unfold differenceTensor
  rw [stretch_sum,stretch_height,show height g n hn (stretch a j) = height g n hn j from rfl,
    show fluxWeight g n hn (stretch a j) = fluxWeight g n hn j from rfl,
    show (stretch a j).2.2.1 = j.2.2.1 from rfl]
  ext i k
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring


theorem scale_trace : tensorTrace g (a • K) = a * tensorTrace g K := by
  simp only [tensorTrace,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scale_square : tensorNormSq g (a • K) = a^2 * tensorNormSq g K := by
  simp only [tensorNormSq,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scale_pair (v w : CartesianPoint) :
    tensorPairing (a • K) v w = a * tensorPairing K v w := by
  simp only [tensorPairing,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_scale (v w : CartesianPoint) :
    tensorPairing K v (a • w) = a * tensorPairing K v w := by
  simp only [tensorPairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end JSPPenrose.FixedProfileJet.Exterior
