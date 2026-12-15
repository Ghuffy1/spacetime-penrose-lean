import JSPPenrose.ReflectedLoadEnergy
import JSPPenrose.ReflectedPairings

/-! Evenness of the actual frozen solution follows from uniqueness, then holds pointwise on the entire manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance EvenSecondFieldMeas : MeasurableSpace M := borel M
local instance EvenSecondFieldBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem load_invariant (R : SheetReflection data) (h : A.Paired R) (i : ℝ × A.Input)
    (hz : i.2 ∈ A.evenInputs R.map) (e : A.ResponseEstimates i.1 i.2) :
    R.InvariantLoad (A.cutLoad i e) := by
  refine ⟨?_,fun x hx v => (A.matrix_drift_invariant R h i hz e x hx v 0).2⟩
  intro x
  let U := interior A.cut
  have mem : R.map x ∈ U ↔ x ∈ U := by
    change x ∈ R.map ⁻¹' interior A.cut ↔ x ∈ interior A.cut
    rw [A.paired_interior R h]
  let S := A.responseSource i.1 i.2
  change U.indicator (fun y => -S y) (R.map x) = U.indicator (fun y => -S y) x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem (mem.mpr hx),indicator_of_mem hx]
    exact congrArg Neg.neg (A.response_source_even R h i.1 i.2 hz x hx)
  rw [indicator_of_notMem (mt mem.mp hx),indicator_of_notMem hx]

theorem even_response (R : SheetReflection data) (h : A.Paired R)
    (s : ℝ) (Z : A.Input) (hz : Z ∈ A.evenInputs R.map) :
    A.nextField s Z ∈ A.evenInputs R.map := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  let i := (s,Z)
  let a := A.response_witness i
  let Y := (A.nextField s Z).val
  let U := interior A.cut
  have hu := A.paired_interior R h
  have hm := R.measure_preserving A.geom.interior
  have mat : R.InvariantForm (A.cutMatrix i a.e) :=
    fun x hx v w => (A.matrix_drift_invariant R h i hz a.e x hx v w).1
  have load := A.load_invariant R h i hz a.e
  obtain ⟨c,hc,pos⟩ := A.response_coercivity ‖Z‖ (norm_nonneg _)
  have fix := R.solution_fixed A.compactInterior hu hm _ mat _ load c hc
    (pos s Z le_rfl a.e) a.u a.weak
  have rep := R.pullEnergy_rep A.compactInterior hu hm isOpen_interior a.u Y.val a.rep
  rw [fix] at rep
  have ae : Y.val ∘ R.map =ᵐ[data.volume.restrict U] Y.val := rep.symm.trans a.rep
  have mem (x : M) : R.map x ∈ U ↔ x ∈ U := by
    change x ∈ R.map ⁻¹' interior A.cut ↔ x ∈ interior A.cut
    rw [hu]
  have cy : ContinuousOn Y.val U := Y.regular.continuousOn.mono interior_subset
  have inside := Measure.eqOn_open_of_ae_eq ae isOpen_interior
    (cy.comp R.map.continuous.continuousOn (fun x hx => (mem x).mpr hx)) cy
  intro x
  by_cases hx : x ∈ U
  · exact inside hx
  change Y.val (R.map x) = Y.val x
  rw [Y.off _ (mt (mem x).mp hx),Y.off _ hx]

theorem preserves_even (R : SheetReflection data) (h : A.Paired R) :
    A.PreservesInputs (A.evenInputs R.map) :=
  fun s _ Z => A.even_response R h s Z

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
