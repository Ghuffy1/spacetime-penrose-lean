import JSPPenrose.PreparedHolderProblem

/-! A common linear space for the two fields. Its norm will measure the
one-sided differential relative to the carrier at both boundary spheres. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

theorem uniqueMDiff (A : PreparedHolderProblem data) : UniqueMDiffOn (𝓡∂ 3) A.cut :=
  uniqueMDiffOn_twoEndTruncation A.c A.b A.geom.disjoint A.R A.T A.hR A.hT
    (A.geom.core.trans (interior_mono (twoEndTruncation_mono A.c A.b A.largeR A.largeT)))

theorem denseInterior (A : PreparedHolderProblem data) : closure (interior A.cut) = A.cut :=
  two_end_closure_interior A.c A.b A.geom.disjoint A.R A.T A.hR A.hT
    (A.geom.core.trans (interior_mono (twoEndTruncation_mono A.c A.b A.largeR A.largeT)))

def dirichletSubmodule (D : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f D ∧ ∀ p ∉ interior D, f p = 0}
  zero_mem' := ⟨contMDiffOn_const,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1,fun p hp => by simp only [Pi.add_apply,hf.2 p hp,hg.2 p hp,add_zero]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨(contMDiffOn_const (c := c)).mul hf.1,fun p hp => by simp only [Pi.smul_apply,hf.2 p hp,smul_zero]⟩

def Field (A : PreparedHolderProblem data) := ↥(dirichletSubmodule A.cut)

namespace Field
variable {A : PreparedHolderProblem data}

instance : AddCommGroup A.Field := inferInstanceAs (AddCommGroup ↥(dirichletSubmodule A.cut))
instance : Module ℝ A.Field := inferInstanceAs (Module ℝ ↥(dirichletSubmodule A.cut))

def val (f : A.Field) : M → ℝ := Subtype.val (α := M → ℝ) (p := (· ∈ dirichletSubmodule A.cut)) f

omit [T2Space M] in
theorem regular (f : A.Field) : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f.val A.cut :=
  (show f.val ∈ dirichletSubmodule A.cut from Subtype.property (α := M → ℝ)
    (p := (· ∈ dirichletSubmodule A.cut)) f).1

omit [T2Space M] in
theorem off (f : A.Field) (p : M) (hp : p ∉ interior A.cut) : f.val p = 0 :=
  (show f.val ∈ dirichletSubmodule A.cut from Subtype.property (α := M → ℝ)
    (p := (· ∈ dirichletSubmodule A.cut)) f).2 p hp

omit [T2Space M] in
@[ext] theorem ext {f g : A.Field} (h : ∀ p ∈ A.cut, f.val p = g.val p) : f = g := by
  apply Subtype.ext
  change f.val = g.val
  funext p
  by_cases hp : p ∈ interior A.cut
  · exact h p (interior_subset hp)
  · rw [f.off p hp,g.off p hp]

omit [T2Space M] in
@[simp] theorem zero_val : (0 : A.Field).val = 0 := rfl
omit [T2Space M] in
@[simp] theorem add_val (f g : A.Field) : (f + g).val = f.val + g.val := rfl
omit [T2Space M] in
@[simp] theorem sub_val (f g : A.Field) : (f - g).val = f.val - g.val := rfl
omit [T2Space M] in
@[simp] theorem smul_val (c : ℝ) (f : A.Field) : (c • f).val = c • f.val := rfl

def grad (f : A.Field) (p : M) := data.gradientWithin A.cut f.val p

theorem grad_add (f g : A.Field) {p : M} (hp : p ∈ A.cut) :
    (f + g).grad p = f.grad p + g.grad p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold grad SmoothInitialData.gradientWithin
  rw [add_val,mvfderivWithin_add ((f.regular p hp).mdifferentiableWithinAt (by simp))
    ((g.regular p hp).mdifferentiableWithinAt (by simp)) (A.uniqueMDiff p hp),map_add]

theorem grad_sub (f g : A.Field) {p : M} (hp : p ∈ A.cut) :
    (f - g).grad p = f.grad p - g.grad p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold grad SmoothInitialData.gradientWithin
  rw [sub_val,mvfderivWithin_sub ((f.regular p hp).mdifferentiableWithinAt (by simp))
    ((g.regular p hp).mdifferentiableWithinAt (by simp)) (A.uniqueMDiff p hp),map_sub]

theorem grad_smul (c : ℝ) (f : A.Field) {p : M} (hp : p ∈ A.cut) :
    (c • f).grad p = c • f.grad p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have h : mvfderivWithin (I := 𝓡∂ 3) (fun _ : M => c) A.cut p = 0 := by
    unfold mvfderivWithin
    rw [mfderivWithin_const]
    simp
  have formula : mvfderivWithin (I := 𝓡∂ 3) (c • f.val) A.cut p =
      c • mvfderivWithin (I := 𝓡∂ 3) f.val A.cut p := by
    change mvfderivWithin (I := 𝓡∂ 3) ((fun _ : M => c) • f.val) A.cut p = _
    rw [mvfderivWithin_smul mdifferentiableWithinAt_const
      ((f.regular p hp).mdifferentiableWithinAt (by simp)) (A.uniqueMDiff p hp),h]
    simp
  unfold grad SmoothInitialData.gradientWithin
  rw [smul_val,formula,map_smul]

end Field
end JSPPenrose.FixedProfileJet.PreparedHolderProblem
