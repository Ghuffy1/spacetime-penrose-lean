import JSPPenrose.ContinuousResponse

/-! Continuation on the parameter interval, using the proven compactness and continuity of the update. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance FixedPreparedCutMeas : MeasurableSpace M := borel M
local instance FixedPreparedCutBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem fixed_at_zero_of_path_estimate {lower G : ℝ}
    (he : 0 < A.ε) (hG : 0 ≤ G) (hl : -A.ε < lower)
    (est : A.PathEstimate lower G) :
    ∃ Z : A.Input, A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
      RegularVariationalCut (ProfileHomotopy.dataAt data 0)
        (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
      ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G := by
  let admissible := A.strictSet ∩ {y : ℝ × A.Input | ‖y.2‖ < G+1}
  have gap := lt_add_one G
  have pos := hG.trans_lt gap
  let T (x : ℝ × A.Input) := (max 0 (min 1 x.1),x.2)
  let F := A.returnPath ∘ T
  have hs := A.continuous_scalarPath
  have hc : Continuous F := by
    refine A.continuousOn_return.comp_continuous (show Continuous T by unfold T; fun_prop) ?_
    intro x
    exact ⟨⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,mem_univ _⟩
  have eq (x : ℝ × A.Input) (hx : x.1 ∈ Icc (0:ℝ) 1) : F x = A.returnPath x := by
    simp only [F,Function.comp_apply,T,min_eq_right hx.2,max_eq_right hx.1]
  have compact : IsCompact (closure (F '' (Icc (0:ℝ) 1 ×ˢ closedBall (0 : A.Input) (G+1)))) := by
    have same : EqOn F A.returnPath (Icc (0:ℝ) 1 ×ˢ closedBall (0 : A.Input) (G+1)) :=
      fun x hx => eq _ hx.1
    rw [same.image_eq]
    exact A.compact_return _ pos.le
  have zero (Z : A.Input) : F (0,Z) = 0 := by
    rw [eq _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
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
      (fixed : F x = x.2) : ‖x.2‖ ≤ G := by
    rw [eq _ ht] at fixed
    exact (A.fixed_norm_le hG est ht fixed
      (A.closure_strict_subset hs (subset_closure hx.1))).2
  obtain ⟨Z,hit,fix⟩ := NormedFixedPoint.exists_admissible_homotopy_fixedPoint
    F hc zero (G+1) pos compact admissible op start (fun _ h => h.2)
    G gap bound (fun x h ht f => fixed_in_closure hG hl gap est hs h ht.1 ((eq x ht.1).symm.trans f))
  rw [eq _ (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)] at fix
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
