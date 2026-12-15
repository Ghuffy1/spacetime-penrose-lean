import Mathlib.Analysis.Matrix.Order
import JSPPenrose.TraceProjection

/-! Factorization of the tangential projection as a sum of squares of tangent vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {g : CovariantTensor} {v w : CartesianPoint} {a s b : ℝ}

open scoped MatrixOrder

theorem gram_factor (hg : g.PosDef) : ∃ B : CovariantTensor, Bᵀ * B = g := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.posSemidef.nonneg
  exact ⟨B,by simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using hB.symm⟩

theorem tangent_gram (hg : g.PosDef) (hv : v ≠ 0) :
    ∃ W : CovariantTensor, (∀ i, W i ⬝ᵥ v = 0) ∧
      ∀ i j, tangentMatrix g v 0 i j = ∑ k, W k i * W k j := by
  obtain ⟨B,hB⟩ := gram_factor hg
  let u := B *ᵥ v
  let n := g *ᵥ v
  let S := covSquare g v
  have hp : 0 < S := covSquare_pos hg hv
  have hen : Bᵀ *ᵥ u = n := by rw [show u = B *ᵥ v from rfl,mulVec_mulVec,hB]
  have hn (i : SpatialIndex) : (fun k => B k i) ⬝ᵥ u = n i := congrFun hen i
  have hu : u ⬝ᵥ u = S := by
    change (B *ᵥ v) ⬝ᵥ u = _
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hen,dotProduct_comm]
    rfl
  have he : n ⬝ᵥ v = S := dotProduct_comm _ _
  let W : CovariantTensor := fun k i => B k i - (u k / S) * n i
  refine ⟨W,?_,?_⟩
  · intro i
    change (B i - (u i / S) • n) ⬝ᵥ v = 0
    rw [sub_dotProduct,smul_dotProduct,he,smul_eq_mul,div_mul_cancel₀ _ hp.ne']
    exact sub_self _
  intro i j
  have hw (i : SpatialIndex) : (fun k => W k i) = (fun k => B k i) - (n i / S) • u := by
    funext k
    simp only [W,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have ht : (fun k => B k i) ⬝ᵥ (fun k => B k j) = g i j := congrFun (congrFun hB i) j
  change _ = (fun k => W k i) ⬝ᵥ (fun k => W k j)
  rw [hw,hw,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,ht,hu,hn,dotProduct_comm u,hn]
  simp only [smul_eq_mul,tangentMatrix,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,add_zero]
  change g i j - S⁻¹ * (n i*n j) = _
  field_simp
  ring

end JSPPenrose.FixedProfileJet.Exterior
