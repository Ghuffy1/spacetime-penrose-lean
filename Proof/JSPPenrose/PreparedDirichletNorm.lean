import JSPPenrose.PreparedDirichletField

/-! The intrinsic C¹ norm of a Dirichlet field is the larger of the two
suprema of absolute value and gradient norm. Off the cut, its extension
by zero is used only for values. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

namespace Field
variable {A : PreparedHolderProblem data}

local instance compactCut {d : SmoothInitialData M} (B : PreparedHolderProblem d) :
    CompactSpace B.cut := isCompact_iff_compactSpace.mp B.compact

def magnitude (f : A.Field) : C(A.cut,ℝ) where
  toFun p := max |f.val p.val| (data.tangentNorm p.val (f.grad p.val))
  continuous_toFun := (f.regular.continuousOn.domRestrict).abs.max
    (data.gradientWithin_norm_continuousOn A.uniqueMDiff f.regular).domRestrict

theorem magnitude_abs (f : A.Field) (p : A.cut) :
    ‖f.magnitude p‖ = max |f.val p.val| (data.tangentNorm p.val (f.grad p.val)) := by
  rw [Real.norm_eq_abs,abs_of_nonneg]
  · rfl
  · exact (abs_nonneg _).trans (le_max_left _ _)

theorem magnitude_bound (f : A.Field) {C : ℝ} (hC : 0 ≤ C) :
    ‖f.magnitude‖ ≤ C ↔ ∀ p ∈ A.cut, |f.val p| ≤ C ∧ data.tangentNorm p (f.grad p) ≤ C := by
  rw [ContinuousMap.norm_le _ hC]
  simp only [magnitude_abs,max_le_iff,Subtype.forall]

private theorem magnitude_smul (c : ℝ) (f : A.Field) :
    ‖(c • f).magnitude‖ = ‖c‖ * ‖f.magnitude‖ := by
  have eq : (c • f).magnitude = ‖c‖ • f.magnitude := by
    ext p
    change max |(c • f).val p.val| (data.tangentNorm p.val ((c • f).grad p.val)) =
      ‖c‖ * max |f.val p.val| (data.tangentNorm p.val (f.grad p.val))
    rw [smul_val,Pi.smul_apply,smul_eq_mul,abs_mul,grad_smul c f p.property,
      data.tangentNorm_smul,Real.norm_eq_abs,mul_max_of_nonneg _ _ (abs_nonneg c)]
  rw [eq,norm_smul,norm_norm]

private def intrinsicAddNorm (A : PreparedHolderProblem data) : AddGroupNorm A.Field where
  toFun f := ‖f.magnitude‖
  map_zero' := by simpa using magnitude_smul 0 (0 : A.Field)
  neg' := by
    intro f
    simpa using magnitude_smul (-1) f
  add_le' := by
    intro f g
    apply ((f+g).magnitude_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro p hp
    have hf := (f.magnitude_bound (norm_nonneg _)).mp le_rfl p hp
    have hg := (g.magnitude_bound (norm_nonneg _)).mp le_rfl p hp
    constructor
    · rw [add_val,Pi.add_apply]
      exact (abs_add_le _ _).trans (add_le_add hf.1 hg.1)
    · let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [grad_add f g hp,data.tangentNorm_eq_bundle_norm]
      apply (norm_add_le _ _).trans
      rw [← data.tangentNorm_eq_bundle_norm,← data.tangentNorm_eq_bundle_norm]
      exact add_le_add hf.2 hg.2
  eq_zero_of_map_eq_zero' := by
    intro f hf
    apply Field.ext
    intro p hp
    exact abs_nonpos_iff.mp (((f.magnitude_bound le_rfl).mp (le_of_eq hf) p hp).1)

instance : NormedAddCommGroup A.Field := (intrinsicAddNorm A).toNormedAddCommGroup

instance : NormedSpace ℝ A.Field where
  norm_smul_le c f := le_of_eq (magnitude_smul c f)

theorem norm_le_iff (f : A.Field) {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ p ∈ A.cut, |f.val p| ≤ C ∧ data.tangentNorm p (f.grad p) ≤ C :=
  f.magnitude_bound hC

theorem bounds (f : A.Field) {p : M} (hp : p ∈ A.cut) :
    |f.val p| ≤ ‖f‖ ∧ data.tangentNorm p (f.grad p) ≤ ‖f‖ :=
  (f.norm_le_iff (norm_nonneg _)).mp le_rfl p hp

theorem dist_bound (f g : A.Field) {p : M} (hp : p ∈ A.cut) :
    |f.val p - g.val p| ≤ dist f g ∧ data.tangentNorm p (f.grad p - g.grad p) ≤ dist f g := by
  rw [dist_eq_norm,← grad_sub f g hp]
  exact (f-g).bounds hp

end Field
end JSPPenrose.FixedProfileJet.PreparedHolderProblem
