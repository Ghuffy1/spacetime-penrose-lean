import JSPPenrose.DeformationSourceIdentity

/-! The normalized slope lies in the unit ball. Completing a square bounds its momentum pairing by the physical dual norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem unit_pairing {G : CovariantTensor} (hg : G.PosDef) (v w j : CartesianPoint)
    (hw : G⁻¹ *ᵥ v = w) (h : v ⬝ᵥ w ≤ 1) :
    |j ⬝ᵥ w| ≤ Real.sqrt (j ⬝ᵥ (G⁻¹ *ᵥ j)) := by
  let a := j ⬝ᵥ w
  let q := j - a • v
  have pos : 0 ≤ q ⬝ᵥ (G⁻¹ *ᵥ q) := by
    simpa only [star_trivial] using hg.inv.posSemidef.dotProduct_mulVec_nonneg q
  have cross : v ⬝ᵥ (G⁻¹ *ᵥ j) = a := by
    rw [pull_gradient hg,hw,dotProduct_comm]
  have e : q ⬝ᵥ (G⁻¹ *ᵥ q) = j ⬝ᵥ (G⁻¹ *ᵥ j) - 2*a^2 + a^2 * (v ⬝ᵥ w) := by
    unfold q
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hw,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_smul,cross]
    simp only [smul_eq_mul]
    change _ - a * a - a * (a - a * (v ⬝ᵥ w)) = _
    ring
  have ha : a ^ 2 ≤ j ⬝ᵥ (G⁻¹ *ᵥ j) := by
    linarith only [e,pos,mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg a).trans ha)).mpr (by rw [sq_abs]; exact ha)

theorem momentum_sq (g K : TensorField) (x : SpatialPoint) :
    momentumNormSq g K x =
      momentumDensity g K x ⬝ᵥ ((g x)⁻¹ *ᵥ momentumDensity g K x) := by
  unfold momentumNormSq
  rw [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {S : System} {x : SpatialPoint}

theorem System.Matches.momentum_le (h : S.Matches x) :
    |momentum S.g S.K S.s x| ≤ Real.sqrt (momentumNormSq S.g S.K x) := by
  have u : S.v x ⬝ᵥ S.s x ≤ 1 := by
    rw [h.norm]
    exact sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans h.D_one))
  rw [momentum_sq]
  exact unit_pairing h.patch.positive _ _ _ h.raised u

end JSPPenrose.Deformation
