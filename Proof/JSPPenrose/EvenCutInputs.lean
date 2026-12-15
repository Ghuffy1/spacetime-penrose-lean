import JSPPenrose.PreparedCoupledExistence

/-! Closedness of the even input space and restriction of the solution operator to invariant data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance EvenCutInputsMeas : MeasurableSpace M := borel M
local instance EvenCutInputsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem input_evaluation (x : M) : Continuous (fun Z : A.Input => Z.val.val x) := by
  apply Metric.continuous_iff.mpr
  intro Z ε he
  refine ⟨ε,he,?_⟩
  intro Y h
  rw [Real.dist_eq]
  rw [dist_eq_norm] at h
  by_cases hx : x ∈ A.cut
  · let f := Y.val-Z.val
    exact (((f.norm_le_iff (norm_nonneg f)).mp le_rfl x hx).1).trans_lt h
  have hn : x ∉ interior A.cut := fun hi => hx (interior_subset hi)
  rwa [Y.val.off x hn,Z.val.off x hn,sub_zero,abs_zero]

def evenInputs (R : M → M) : Submodule ℝ A.Input where
  carrier := {Z | ∀ x, Z.val.val (R x) = Z.val.val x}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro Z Y hZ hY x
    exact congrArg₂ (·+·) (hZ x) (hY x)
  smul_mem' := by
    intro c Z hZ x
    exact congrArg (fun a => c*a) (hZ x)

theorem even_inputs_closed (R : M → M) : IsClosed (A.evenInputs R : Set A.Input) := by
  change IsClosed {Z : A.Input | ∀ x, Z.val.val (R x) = Z.val.val x}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun x => isClosed_eq (A.input_evaluation (R x)) (A.input_evaluation x))

variable [ConnectedSpace M]

def PreservesInputs (S : Submodule ℝ A.Input) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 4, ∀ Z ∈ S, A.nextField s Z ∈ S

def includeInputs (S : Submodule ℝ A.Input) (x : ℝ × S) : ℝ × A.Input :=
  (x.1,x.2.val)

def clampInputs (S : Submodule ℝ A.Input) (x : ℝ × S) : ℝ × A.Input :=
  (max 0 (min 1 x.1),x.2.val)

omit [ConnectedSpace M] in
theorem clamped_time (S : Submodule ℝ A.Input) (x : ℝ × S) :
    (A.clampInputs S x).1 ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

def subspaceUpdate (S : Submodule ℝ A.Input) (h : A.PreservesInputs S) (x : ℝ × S) : S :=
  ⟨A.returnPath (A.clampInputs S x),h _ (timeParameter_mem (A.clamped_time S x)) _ x.2.property⟩

theorem subspaceUpdate_eq (S : Submodule ℝ A.Input) (h : A.PreservesInputs S)
    {x : ℝ × S} (hx : x.1 ∈ Icc (0:ℝ) 1) :
    (A.subspaceUpdate S h x).val = A.returnPath (A.includeInputs S x) := by
  simp only [subspaceUpdate,clampInputs,includeInputs,min_eq_right hx.2,max_eq_right hx.1]

theorem subspaceUpdate_continuous (S : Submodule ℝ A.Input) (h : A.PreservesInputs S) :
    Continuous (A.subspaceUpdate S h) := by
  have hc : Continuous (A.clampInputs S) := by unfold clampInputs; fun_prop
  have ho := A.continuousOn_return.comp_continuous hc (fun x =>
    ⟨A.clamped_time S x,mem_univ _⟩)
  exact ho.subtype_mk (fun x => h _ (timeParameter_mem (A.clamped_time S x)) _ x.2.property)

theorem subspaceUpdate_compact (S : Submodule ℝ A.Input) (hs : IsClosed (S : Set A.Input))
    (h : A.PreservesInputs S) (B : ℝ) (hb : 0 ≤ B) :
    IsCompact (closure (A.subspaceUpdate S h '' (Icc (0:ℝ) 1 ×ˢ closedBall (0 : S) B))) := by
  have hc := hs.isClosedEmbedding_subtypeVal.isCompact_preimage (A.compact_return B hb)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨x,hx,rfl⟩
  apply subset_closure
  exact ⟨A.includeInputs S x,⟨hx.1,mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp hx.2)⟩,
    (A.subspaceUpdate_eq S h hx.1).symm⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
