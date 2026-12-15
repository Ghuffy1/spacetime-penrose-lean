import JSPPenrose.CutInputCompact
import JSPPenrose.UnscaledResponseJet
import JSPPenrose.ScalarContinuation

/-! The return map takes the actual continuation cylinder to a relatively compact set in the intrinsic input norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CompactResponseMeas : MeasurableSpace M := borel M
local instance CompactResponseBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem compact_response_set (S : Set A.Input) (B : ℝ) (hb : 0 ≤ B)
    (solve : ∀ Y ∈ S, ∃ s ∈ Icc (0:ℝ) 4, ∃ Z : A.Input, ‖Z‖ ≤ B ∧ A.nextField s Z = Y) :
    IsCompact (closure S) := by
  choose s path Z bound eq using (fun Y : S => solve Y Y.2)
  obtain ⟨K,hK,estimate⟩ := A.response_uniform_C1 B hb
  apply A.compact_input_closure S hK.le
  · intro y hy
    have e : A.nextField (s ⟨y,hy⟩) (Z ⟨y,hy⟩) = y := eq ⟨y,hy⟩
    rw [← e]
    exact estimate _ (path _) _ (bound _)
  intro p hp
  have e : (fun y : S => y.val.val.val) = (fun y => (A.nextField (s y) (Z y)).val.val) := by
    funext y
    rw [eq y]
  rw [e]
  exact A.response_family_jet s Z path hb bound p hp

theorem compact_response (B : ℝ) (hb : 0 ≤ B) :
    IsCompact (closure ((fun x : ℝ × A.Input => A.nextField x.1 x.2) ''
      (Icc (0:ℝ) 4 ×ˢ closedBall (0 : A.Input) B))) := by
  apply A.compact_response_set _ B hb
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.1,hx.1,x.2,mem_closedBall_zero_iff.mp hx.2,rfl⟩

theorem compact_return (B : ℝ) (hb : 0 ≤ B) :
    IsCompact (closure (A.returnPath '' (Icc (0:ℝ) 1 ×ˢ closedBall (0 : A.Input) B))) := by
  apply A.compact_response_set _ B hb
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨timeParameter x.1,timeParameter_mem hx.1,x.2,mem_closedBall_zero_iff.mp hx.2,rfl⟩

theorem fixed_at_zero_of_continuous_return {lower G : ℝ}
    (he : 0 < A.ε) (hG : 0 ≤ G) (hl : -A.ε < lower)
    (est : A.PathEstimate lower G) (hc : Continuous A.returnPath) :
    ∃ Z : A.Input, A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
      RegularVariationalCut (ProfileHomotopy.dataAt data 0)
        (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
      ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G :=
  A.fixed_at_zero_of_compact_return he hG hl est hc (A.compact_return (G+1) (by positivity))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
