import JSPPenrose.PreparedHeightTopology
import JSPPenrose.AdmissibleHomotopyContinuation

/-! On an actual cut, the closed-floor a priori estimate and strict
margin keep fixed points in the open continuation set. This separates
the topological argument from the analytic continuity and compactness
requirements on the two specified solution maps. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open Filter Metric
variable {A : PreparedHolderProblem data} [ConnectedSpace M]

theorem fixed_in_closure {lower G radius : ℝ}
    (hG : 0 ≤ G) (hl : -A.ε < lower) (gap : G < radius) (est : A.PathEstimate lower G)
    (hs : Continuous A.scalarPath) {x : ℝ × A.Input}
    (hit : x ∈ closure (A.strictSet ∩ {y | ‖y.2‖ < radius}))
    (ht : x.1 ∈ Icc (0:ℝ) 1) (fixed : A.returnPath x = x.2) :
    x ∈ A.strictSet ∩ {y | ‖y.2‖ < radius} := by
  have floor := A.closure_strict_subset hs (closure_mono inter_subset_left hit)
  exact ⟨A.strict_of_closed hl est (timeParameter_mem ht)
    ((A.nextField_eq_self _ _).mp fixed) floor,
    ((A.fixed_norm_le hG est ht fixed floor).2).trans_lt gap⟩

theorem fixed_at_zero_of_compact_path {lower G : ℝ}
    (he : 0 < A.ε) (hG : 0 ≤ G) (hl : -A.ε < lower)
    (est : A.PathEstimate lower G)
    (hs : Continuous A.scalarPath) (hc : Continuous A.returnPath)
    (compact : IsCompact (closure
      (A.returnPath '' (Icc (0:ℝ) 1 ×ˢ closedBall (0 : A.Input) (G+1))))) :
    ∃ Z : A.Input, A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
      RegularVariationalCut (ProfileHomotopy.dataAt data 0)
        (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
      ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G := by
  let admissible := A.strictSet ∩ {y : ℝ × A.Input | ‖y.2‖ < G+1}
  have gap := lt_add_one G
  have pos := hG.trans_lt gap
  have zero (Z : A.Input) : A.returnPath (0,Z) = 0 := by
    change A.nextField (timeParameter 0) Z = 0
    rw [timeParameter_zero,A.nextField_four]
  have op : IsOpen admissible :=
    (A.isOpen_strictSet hs).inter (isOpen_lt continuous_snd.norm continuous_const)
  have start : ((0:ℝ),(0:A.Input)) ∈ admissible := by
    refine ⟨?_,by change ‖(0 : A.Input)‖ < G+1; rwa [norm_zero]⟩
    change A.StrictFloor (timeParameter 0) (A.decode 0)
    rw [timeParameter_zero,A.decode_zero]
    exact A.terminal_admissible he
  have bound (x : ℝ × A.Input) (hx : x ∈ admissible) (ht : x.1 ∈ Icc (0:ℝ) 1)
      (fixed : A.returnPath x = x.2) : ‖x.2‖ ≤ G :=
    (A.fixed_norm_le hG est ht fixed
      (A.closure_strict_subset hs (subset_closure hx.1))).2
  obtain ⟨Z,hit,fix⟩ := NormedFixedPoint.exists_admissible_homotopy_fixedPoint
    A.returnPath hc zero (G+1) pos compact admissible op start (fun _ h => h.2)
    G gap bound (fun _ h ht f => fixed_in_closure hG hl gap est hs h ht.1 f)
  have floor : A.StrictFloor (timeParameter 1) (A.decode Z) := hit.1
  change A.nextField (timeParameter 1) Z = Z at fix
  rw [timeParameter_one] at floor fix
  have bnd := est 0 ⟨le_rfl,by norm_num⟩ _ ((A.nextField_eq_self 0 Z).mp fix)
    (fun q hq => (floor q hq).le)
  refine ⟨Z,fix,floor,A.coupled_cut 0 Z fix,((A.scalar 0 Z).norm_le_iff hG).mpr ?_,
    (Z.val.norm_le_iff hG).mpr ?_⟩
  · intro q hq
    obtain ⟨_,hf,_,hg,_⟩ := bnd q hq
    exact ⟨hf,hg⟩
  · intro q hq
    obtain ⟨_,_,hz,_,hg⟩ := bnd q hq
    exact ⟨hz,hg⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
