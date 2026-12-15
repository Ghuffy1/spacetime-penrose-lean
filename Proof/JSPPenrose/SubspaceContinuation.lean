import JSPPenrose.EvenCutInputs

/-! Continuation on a closed invariant subspace of the admissible fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance SubspaceContinuationMeas : MeasurableSpace M := borel M
local instance SubspaceContinuationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem fixed_in_subspace {lower G : ℝ}
    (he : 0 < A.ε) (hG : 0 ≤ G) (hl : -A.ε < lower) (est : A.PathEstimate lower G)
    (S : Submodule ℝ A.Input) (hc : IsClosed (S : Set A.Input)) (hp : A.PreservesInputs S) :
    ∃ Z : A.Input, Z ∈ S ∧ A.nextField 0 Z = Z ∧ A.StrictFloor 0 (A.decode Z) ∧
      (∀ q ∈ A.cut, lower ≤ A.height 0 (A.decode Z) q) ∧
      RegularVariationalCut (dataAt data 0) (A.input 0 (A.scalar 0 Z).val Z.val.val) A.cut ∧
      ‖A.scalar 0 Z‖ ≤ G ∧ ‖Z‖ ≤ G := by
  let J := A.includeInputs S
  let F := A.subspaceUpdate S hp
  let W := A.strictSet ∩ {y : ℝ × A.Input | ‖y.2‖ < G+1}
  let D := J ⁻¹' W
  have hs := A.continuous_scalarPath
  have gap := lt_add_one G
  have pos := hG.trans_lt gap
  have hj : Continuous J := by unfold J includeInputs; fun_prop
  have op : IsOpen D := ((A.isOpen_strictSet hs).inter
    (isOpen_lt continuous_snd.norm continuous_const)).preimage hj
  have start : ((0:ℝ),(0:S)) ∈ D := by
    refine ⟨?_,by change ‖(0:A.Input)‖ < G+1; rwa [norm_zero]⟩
    change A.StrictFloor (timeParameter 0) (A.decode 0)
    rw [timeParameter_zero,A.decode_zero]
    exact A.terminal_admissible he
  have zero (Z : S) : F (0,Z) = 0 := by
    apply Subtype.ext
    rw [A.subspaceUpdate_eq S hp (x := (0,Z)) ⟨le_rfl,zero_le_one⟩]
    change A.nextField (timeParameter 0) Z.val = 0
    rw [timeParameter_zero,A.nextField_four]
  have lift (x : ℝ × S) (ht : x.1 ∈ Icc (0:ℝ) 1) (fixed : F x = x.2) :
      A.returnPath (J x) = (J x).2 :=
    (A.subspaceUpdate_eq S hp ht).symm.trans (congrArg Subtype.val fixed)
  have bound (x : ℝ × S) (hx : x ∈ D) (ht : x.1 ∈ Icc (0:ℝ) 1)
      (fixed : F x = x.2) : ‖x.2‖ ≤ G :=
    (A.fixed_norm_le hG est (x := J x) ht (lift x ht fixed)
      (A.closure_strict_subset hs (subset_closure hx.1))).2
  have stay (x : ℝ × S) (hx : x ∈ closure D)
      (ht : x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (0:S) (G+1)) (fixed : F x = x.2) : x ∈ D :=
    fixed_in_closure hG hl gap est hs (x := J x) (hj.closure_preimage_subset W hx)
      ht.1 (lift x ht.1 fixed)
  obtain ⟨Z,hit,fix⟩ := NormedFixedPoint.exists_admissible_homotopy_fixedPoint F
    (A.subspaceUpdate_continuous S hp) zero (G+1) pos (A.subspaceUpdate_compact S hc hp _ pos.le)
    D op start (fun _ h => h.2) G gap bound stay
  have floor : A.StrictFloor (timeParameter 1) (A.decode Z.val) := hit.1
  have next : A.nextField (timeParameter 1) Z.val = Z.val := lift (1,Z) ⟨zero_le_one,le_rfl⟩ fix
  rw [timeParameter_one] at floor next
  have time : (0:ℝ) ∈ Icc (0:ℝ) 4 := ⟨le_rfl,by norm_num⟩
  have bnd := est 0 time _ ((A.nextField_eq_self 0 Z.val).mp next) (fun q hq => (floor q hq).le)
  refine ⟨Z.val,Z.property,next,floor,fun q hq => (bnd q hq).1,A.coupled_cut 0 Z.val next,
    ((A.scalar 0 Z.val).norm_le_iff hG).mpr ?_,(Z.val.val.norm_le_iff hG).mpr ?_⟩
  · intro q hq
    exact ⟨(bnd q hq).2.1,(bnd q hq).2.2.2.1⟩
  · intro q hq
    exact ⟨(bnd q hq).2.2.1,(bnd q hq).2.2.2.2⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
