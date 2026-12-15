import JSPPenrose.ScalarJointContinuity
import JSPPenrose.ScalarPathGradient

/-! Bounds in the intrinsic norm of the ambient Dirichlet field.
The constants simultaneously control all tensor and lapse parameters. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open ProfileHomotopy ChartComparison Metric
variable (A : PreparedHolderProblem data) [ConnectedSpace M]


theorem scalar_uniform_C1 (B : ℝ) (hB : 0 ≤ B) :
    ∃ L > (0:ℝ), ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B → ‖A.scalar s Z‖ ≤ L := by
  obtain ⟨V,hV,value⟩ := A.scalar_value_uniform
  obtain ⟨G,_,est⟩ := path_holder_first_intrinsic_gradient data data
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT A.n A.τ B B
    A.hn A.hτ hB hB
  have pos := hV.trans_le (le_max_left V G)
  refine ⟨max V G, pos, ?_⟩
  intro s Z hz
  have bd := (Z.val.norm_le_iff hB).mp hz
  have sol := A.solve_spec s (A.decode Z)
  have slope := est s Z.val.val Z.val.regular Z.property (fun p hp => (bd p hp).1)
    (fun p hp => (bd p hp).2) (A.scalar s Z).val sol.continuous sol.off sol.classicalFirst
  refine ((A.scalar s Z).norm_le_iff pos.le).mpr ?_
  exact fun p hp => ⟨(value s Z p).trans (le_max_left _ _), (slope p hp).trans (le_max_right _ _)⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
