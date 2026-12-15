import JSPPenrose.ExteriorLinearCalculus
import JSPPenrose.EndShellBarrier

/-! A two-function maximum principle for the coordinate principal operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {x : SpatialPoint} {f g : SpatialPoint → ℝ}

theorem L_max (ha : (A x).PosDef) (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hm : IsLocalMax (fun y => f y - g y) x) :
    L A f x ≤ L A g x := by
  let B := fun y => matrixCLM (A y)
  let b := fun _ : SpatialPoint => (0:SpatialPoint)
  let c := fun _ : SpatialPoint => (0:ℝ)
  have symm : (B x).toLinearMap.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr ha.isHermitian
  have pos (v : SpatialPoint) : 0 ≤ ⟪B x v,v⟫ := by
    rw [real_inner_comm]
    unfold B matrixCLM
    rw [Matrix.inner_toEuclideanCLM]
    exact ha.posSemidef.dotProduct_mulVec_nonneg _
  have hle := le_nondivOperator_of_isLocalMax (A:=B) (b:=b) (c:=c) symm pos (hf.sub hg) hm
  have eq (u : SpatialPoint → ℝ) (hu : ContDiffAt ℝ 2 u x) :
      nondivOperator B b c u x = -L A u x := by
    rw [L_eq,neg_neg]
    have q := principalValue_eq_source_sub_drift A b u (nondivOperator B b c u) hu rfl
    simpa only [b,map_zero,sub_zero] using q.symm
  rw [nondivOperator_sub B b c hf hg,eq _ hf,eq _ hg] at hle
  change 0 * _ ≤ _ at hle
  linarith only [hle]

theorem L_offset (A : TensorField) (hf : ContDiffAt ℝ 2 f x) (c k : ℝ) :
    L A (fun y => c + k * f y) x = k * L A f x := by
  have h : ContDiffAt ℝ 2 (fun y => k * f y) x := contDiffAt_const.mul hf
  have hc : L A (fun _ => c) x = 0 := by
    have hz (j : SpatialIndex) : partialD j (fun _ => c) = (fun _ => 0) := by
      funext y
      simp [partialD]
    simp only [L,hess,hz]
    simp [partialD]
  rw [L_add A contDiffAt_const h,hc,zero_add,L_const_mul A hf]

end JSPPenrose.FixedProfileJet.Exterior
