import JSPPenrose.SecondFrameSource

/-! At a fixed physical point the scalar source is a continuous function of the homotopy and a finite coordinate jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponsePointFormulaMeas : MeasurableSpace M := borel M
local instance ResponsePointFormulaBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap
open scoped Matrix.Norms.Elementwise

def loadOnJet (e : SmoothCoordinateChart M) (p : M) (z : ℝ × FixedProfileJet.Input) : ℝ :=
  let P := A.input 0 0 0
  FixedProfileJet.scalarLoad (data.frameGram e.coordinateVector p)⁻¹
    (tensorFactor z.1 • tensorFrame e.coordinateVector data.secondFundamentalForm p +
      (0:ℝ) • data.frameGram e.coordinateVector p) A.n A.positive z.1 A.δ A.τ A.ε A.size
    (P.sourceWeight p) (P.penaltyZero p) (P.penaltyOne p) A.penalty z.2

omit [T2Space M] in
theorem continuous_loadOnJet (e : SmoothCoordinateChart M) (p : M) :
    Continuous (A.loadOnJet e p) := by
  let P := A.input 0 0 0
  let G := data.frameGram e.coordinateVector p
  let K := tensorFrame e.coordinateVector data.secondFundamentalForm p
  let T (z : ℝ × FixedProfileJet.Input) := tensorFactor z.1 • K + (0:ℝ) • G
  have ht : Continuous T :=
    ((tensorFactor_continuous.comp continuous_fst).smul continuous_const).add continuous_const
  exact (FixedProfileJet.continuous_loads (fun _ => G⁻¹) T Prod.snd A.n A.positive
    Prod.fst A.δ A.τ A.ε A.size (fun _ => P.sourceWeight p) (fun _ => P.penaltyZero p)
    (fun _ => P.penaltyOne p) A.penalty (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) continuous_const ht continuous_snd continuous_fst
    continuous_const continuous_const continuous_const A.pen
    continuous_const continuous_const continuous_const continuous_const continuous_const).1

variable [ConnectedSpace M]

def scalarState (e : SmoothCoordinateChart M) (i : ℝ × A.Input) (p : M) : FixedProfileJet.Input :=
  frameJet (dataAt data i.1) e.coordinateVector i.2.val.val (A.scalar i.1 i.2).val p

theorem scalar_state_formula (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {p : M} (hs : p ∈ e.chart.source) (hi : p ∈ interior A.cut) :
    A.responseSource i.1 i.2 p = A.loadOnJet e p (i.1,A.scalarState e i p) := by
  let P := A.input i.1 (A.scalar i.1 i.2).val i.2.val.val
  have hm := mem_interior_iff_mem_nhds.mp hi
  have eq := frame_scalar_load (dataAt data i.1) e.coordinateVector_isLocalFrame hs
    i.2.val.val (A.scalar i.1 i.2).val A.n A.positive (i.2.val.regular.contMDiffAt hm)
    ((A.solve_spec i.1 (A.decode i.2)).regular.contMDiffAt hm)
    i.1 A.δ A.τ A.ε A.size P.sourceWeight P.penaltyZero P.penaltyOne A.penalty
  have ht : tensorFrame e.coordinateVector (dataAt data i.1).secondFundamentalForm p =
      tensorFactor i.1 • tensorFrame e.coordinateVector data.secondFundamentalForm p +
        (0:ℝ) • data.frameGram e.coordinateVector p := by
    funext k l
    rfl
  rw [ht] at eq
  exact eq.symm

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
