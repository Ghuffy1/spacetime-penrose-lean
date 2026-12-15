import JSPPenrose.ScalarBoundaryJet
import JSPPenrose.ScalarInteriorJet

/-! Local first-derivative regularity uniformly in the two input parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarFamilyJetMeas : MeasurableSpace M := borel M
local instance ScalarFamilyJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]
theorem scalar_family_jet (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    CommonJetAt A.cut (A.scalarFamily B) p := by
  by_cases inside : p ∈ interior A.cut
  · exact A.scalar_interior_jet B hb p inside
  · exact A.scalar_boundary_jet B hb p ⟨subset_closure hp,inside⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
