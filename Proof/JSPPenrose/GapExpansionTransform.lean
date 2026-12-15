import JSPPenrose.GapExpansionParts

/-! Only lower order terms survive in the defect from a scaled pullback of the expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


def transferValue (g K : TensorField) (s k : ℝ) (x y n : SpatialPoint) (B : CovariantTensor)
    (a d : ℝ) (v : CartesianPoint) :=
  lowerTerm g K s x (Bᵀ *ᵥ v) (2*d*(n.ofLp ⬝ᵥ v)) +
    a * (k - lowerTerm g K s y v 0)

theorem pull_expansion (K : TensorField) (s : ℝ) (n : SpatialPoint) (d : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (ha : 0 < a)
    (hB : B * (g x)⁻¹ * Bᵀ = a^2 • (g y)⁻¹) :
    levelTest g K s (f ∘ comparisonMap x y n B d) x =
      transferValue g K s (levelTest g K s f y) x y n B a d (grad f y) := by
  rw [split_test g K s _ x _ _ _ (pull_grad x n B d hf) (pull_hess x n B d hf),
    principal_transform hB ha,transferValue,
    split_test g K s f y (grad f y) 0 (hess f y) rfl (by simp)]
  ring

theorem pull_test (hY : (g y).PosDef) (hf : ContDiffAt ℝ 2 f y)
    (hv : grad f y ≠ 0) (hk : k ≤ levelTest g K s f y) (ha : 0 < a)
    (hB : B * (g x)⁻¹ * Bᵀ = a^2 • (g y)⁻¹)
    (hl : l < transferValue g K s k x y n B a d (grad f y)) :
    let u := f ∘ comparisonMap x y n B d
    ContDiffAt ℝ 2 u x ∧ grad u x ≠ 0 ∧ l < levelTest g K s u x := by
  intro u
  refine ⟨comparisonMap_comp x n B d hf,?_,?_⟩
  · have ht := transform_square hB (grad f y)
    rw [← pull_grad x n B d hf] at ht
    intro h0
    have hz : covSquare (g x)⁻¹ (grad u x) = 0 := by simp [h0,covSquare]
    exact (mul_pos (sq_pos_of_pos ha) (covSquare_pos hY.inv hv)).ne' (ht.symm.trans hz)
  rw [pull_expansion K s n d hf ha hB]
  exact hl.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hk le_rfl) ha.le))

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
