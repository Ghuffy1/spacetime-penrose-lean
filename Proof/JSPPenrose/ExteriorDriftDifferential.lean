import JSPPenrose.ExteriorDriftScale

/-! Differentiate the common operator. Each commutator contains one small coefficient derivative and one normalized field derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {ι : Type} [Fintype ι] {V : ι → SpatialPoint → ℝ} {A : TensorField}

def jetVector (W : ι → SpatialPoint → ℝ) (i : SpatialIndex × ι) := partialD i.1 (W i.2)

theorem L_derivative {f : SpatialPoint → ℝ} {x : SpatialPoint}
    (ha : ContDiffAt ℝ 1 A x) (hf : ContDiffAt ℝ 3 f x) (k : SpatialIndex) :
    L A (partialD k f) x = partialD k (L A f) x -
      ∑ i, ∑ j, partialD k (fun y => A y i j) x * partialD i (partialD j f) x := by
  have hv : principalValue A f = -(L A f) := by
    funext y
    rw [Pi.neg_apply,L_eq,neg_neg]
  have hp : partialD k (principalValue A f) x = -partialD k (L A f) x := by
    unfold partialD
    rw [hv,fderiv_neg]
    rfl
  rw [principalValue_derivative _ _ ha hf] at hp
  rw [L_eq]
  linarith only [hp]

theorem scaled_L_derivative {W : ι → SpatialPoint → ℝ} {B : CovariantTensor}
    (ha : CoefficientRate (driftScale (jetVector W)) A B)
    (hc : ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 1 A x)
    (hw : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 3 (W i) x)
    (he : ∀ i, SlowRate (driftScale (jetVector W)) 3 (L A (W i)))
    (k : SpatialIndex × ι) :
    EndSmall 3 (fun x => driftScale (jetVector W) x • L A (jetVector W k) x) := by
  have ht := small_sum fun i => small_sum fun j =>
    (((ha.entry i j).scalar k.1).value.mul (drift_size (jetVector W) (j,k.2) i))
  rw [show (3:ℝ)/2+3/2 = 3 by norm_num] at ht
  apply (((he k.2).slope (he k.2).diff k.1).sub ht).congr
  filter_upwards [hc,hw] with x hx h₁
  rw [jetVector,L_derivative hx (h₁ k.2),smul_sub]
  apply congrArg₂ (·-·) rfl
  simp only [Finset.mul_sum,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

end JSPPenrose.FixedProfileJet.Exterior
