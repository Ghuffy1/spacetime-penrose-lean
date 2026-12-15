import JSPPenrose.PairedEnds
import JSPPenrose.ReflectedClassicalFirst
import JSPPenrose.SubspaceContinuation

/-! Oddness follows from scalar comparison, without imposing symmetry on the scalar solver. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance OddFirstFieldMeas : MeasurableSpace M := borel M
local instance OddFirstFieldBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

def Paired (R : SheetReflection data) : Prop :=
  R.Exchanges A.c A.b ∧ A.R = A.T

omit [T2Space M] in
theorem paired_cut (R : SheetReflection data) (h : A.Paired R) : R.map ⁻¹' A.cut = A.cut := by
  unfold cut
  rw [h.2]
  exact R.cut_invariant h.1 _

omit [T2Space M] in
theorem paired_interior (R : SheetReflection data) (h : A.Paired R) :
    R.map ⁻¹' interior A.cut = interior A.cut :=
  R.interior_invariant (A.paired_cut R h)

omit [T2Space M] in
theorem paired_weights (R : SheetReflection data) (h : A.Paired R) (q : ℝ) (x : M) :
    twoEndWeight A.c A.b (max 1 (max A.r₁ A.r₂)) q (R.map x) =
      twoEndWeight A.c A.b (max 1 (max A.r₁ A.r₂)) q x :=
  R.weight_invariant h.1 A.geom.disjoint _ _ _

variable [ConnectedSpace M]

theorem odd_scalar (R : SheetReflection data) (h : A.Paired R) (s : ℝ)
    (Z : A.Input) (hz : Z ∈ A.evenInputs R.map) (x : M) :
    (A.scalar s Z).val (R.map x) = -(A.scalar s Z).val x := by
  let F := (A.scalar s Z).val
  let G (p : M) := -F (R.map p)
  have sol := A.solve_spec s (A.decode Z)
  have c : Continuous F := sol.continuous
  have d : Continuous G := (c.comp R.map.continuous).neg
  have e : ClassicalCapillaryFirstOn (dataAt data s) A.cut Z.val.val F A.n 0 A.τ := sol.classicalFirst
  have f : ClassicalCapillaryFirstOn (dataAt data s) A.cut Z.val.val G A.n 0 A.τ :=
    R.classical_first (A.paired_cut R h) hz e
  have edge (q : M) (hn : q ∉ interior A.cut) : F q = G q := by
    have away : R.map q ∉ interior A.cut := by
      change q ∉ R.map ⁻¹' interior A.cut
      rwa [A.paired_interior R h]
    have off (p : M) (hp : p ∉ interior A.cut) : F p = 0 := sol.off _ hp
    unfold G
    rw [off q hn,off _ away,neg_zero]
  have cmp (u v : M → ℝ) := classical_capillary_first_comparison (dataAt data s) A.compact
    (fun p _ => A.geom.interior p) (Z := Z.val.val) (F := u) (H := v) A.positive (le_refl (0:ℝ)) A.hτ
  have eq : F x = G x := by
    by_cases hx : x ∈ interior A.cut
    · exact le_antisymm
        (cmp F G c.continuousOn d.continuousOn (fun q _ hn => (edge q hn).le) e f _ (interior_subset hx))
        (cmp G F d.continuousOn c.continuousOn (fun q _ hn => (edge q hn).ge) f e _ (interior_subset hx))
    exact edge _ hx
  change F (R.map x) = -F x
  rw [eq]
  exact (neg_neg (F (R.map x))).symm

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
