import JSPPenrose.ScalarPathContinuity
import JSPPenrose.PreparedHolderContinuation

/-! Only the return map still has topological hypotheses in this continuation criterion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarContinuationMeas : MeasurableSpace M := borel M
local instance ScalarContinuationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]
theorem fixed_at_zero_of_compact_return {lower G : ℝ}
    (he : 0 < A.ε) (hG : 0 ≤ G) (hl : -A.ε < lower)
    (est : A.PathEstimate lower G)
    (hc : Continuous A.returnPath)
    (compact : IsCompact (closure
      (A.returnPath '' (Icc (0:ℝ) 1 ×ˢ closedBall (0 : A.Input) (G+1))))) :
    ∃ Z : A.Input, A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
      RegularVariationalCut (ProfileHomotopy.dataAt data 0)
        (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
      ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G :=
  A.fixed_at_zero_of_compact_path he hG hl est A.continuous_scalarPath hc compact

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
