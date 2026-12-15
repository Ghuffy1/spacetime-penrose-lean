import JSPPenrose.ScalarFamilyJet
import JSPPenrose.CutJetNorm

/-! Joint continuity of the first solution in the full intrinsic norm,
including both boundary spheres. The parameter is allowed to vary freely. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarPathContinuityMeas : MeasurableSpace M := borel M
local instance ScalarPathContinuityBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem continuous_scalar : Continuous (fun x : ℝ × A.Input => A.scalar x.1 x.2) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  let B := ‖x.2‖+1
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  let F (i : A.BoundedInput B) := A.scalar i.val.1 i.val.2
  obtain ⟨δ,hd,interpolate⟩ := A.norm_of_common_jets F (A.scalar_family_jet B hb)
    (ε/2) (half_pos he)
  obtain ⟨r,hr,modulus⟩ := A.scalar_joint_value_modulus x.1 x.2 δ hd
  refine ⟨min r 1,lt_min hr one_pos,?_⟩
  intro y close
  rw [Prod.dist_eq,max_lt_iff] at close
  have by' : ‖y.2‖ ≤ B := by
    have h := norm_sub_norm_le y.2 x.2
    rw [← dist_eq_norm] at h
    dsimp only [B]
    linarith only [h,close.2.trans_le (min_le_right _ _)]
  have val := modulus y.1 y.2 (close.1.trans_le (min_le_left _ _)) (close.2.trans_le (min_le_left _ _))
  exact (interpolate ⟨y,by'⟩ ⟨x,(lt_add_one _).le⟩ (fun q _ => (val q).le)).trans_lt (half_lt_self he)

theorem continuous_scalarPath : Continuous A.scalarPath := by
  have h : Continuous (fun x : ℝ × A.Input => (timeParameter x.1,x.2)) := by
    unfold timeParameter
    fun_prop
  exact A.continuous_scalar.comp h

theorem continuous_path_height :
    Continuous (fun x : (ℝ × A.Input) × A.cut => A.heightPath x.1 x.2) :=
  A.continuous_heightPath A.continuous_scalarPath

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
