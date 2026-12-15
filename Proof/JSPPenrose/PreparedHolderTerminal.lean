import JSPPenrose.PreparedHolderMap

/-! At the zero-source end of the homotopy the map is constant, and the
unique fixed point has height zero on the full closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.FixedProfileJet
open Bundle Set Filter Metric Manifold MeasureTheory OuterAtlas ManifoldMixedGraph
open IntrinsicFixedProfileSecondMap ChartComparison IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance holderTerminalMeas : MeasurableSpace M := borel M
local instance holderTerminalBorel : BorelSpace M := ⟨rfl⟩

def zeroPrescription (D : Set M) : HolderPrescription D := by
  refine ⟨fun _ => 0,contMDiffOn_const,fun _ _ => rfl,?_⟩
  intro e x r _ _
  refine ⟨0,1,zero_lt_one,?_⟩
  intro y _ z _
  simp [Function.comp_def]

namespace PreparedHolderProblem
variable {data : SmoothInitialData M} (A : PreparedHolderProblem data) [ConnectedSpace M]

theorem first_of_tensor_zero (s : ℝ) (hs : ProfileHomotopy.tensorFactor s = 0)
    (Z : A.Space) : A.first s Z = 0 := by
  have sol := A.solve_spec s Z
  have h := solves_first_trace_of_prepared_intrinsic_equation A.cut data (A.first s Z) Z.val
    (ProfileHomotopy.tensorFactor s) A.n A.τ A.positive sol.regular sol.trace
  rw [hs] at h
  have van := classical_first_profile_eq_zero A.cut data (A.first s Z) Z.val
    A.n A.τ A.positive A.hτ A.compact sol.continuous.continuousOn
    (fun x _ hnx => sol.off x fun hi => hnx ⟨hi,A.geom.interior x⟩) h
  funext q
  by_cases hit : q ∈ interior A.cut
  · exact van (interior_subset hit)
  · exact sol.off q hit

theorem update_four (Z : A.Space) : A.update 4 Z = zeroPrescription A.cut := by
  let d := ProfileHomotopy.dataAt data 4
  let p := A.input 4 (A.first 4 Z) Z.val
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  have ht : {x : SpatialPoint | A.r₁ < ‖x‖} ⊆ A.c.chart.target :=
    fun x hx => A.geom.first_exterior (show A.r₁ ≤ ‖x‖ from (show A.r₁ < ‖x‖ from hx).le)
  obtain ⟨hc,e,u,hu,rep⟩ := (A.solve_spec 4 Z).second
  have zero : u = 0 := (two_end_terminal_variational_solution A.c A.b A.R A.T A.r₁ ht
    d p rfl A.compact (fun q _ => A.geom.interior q) e u).mp hu
  rw [zero,map_zero] at rep
  apply Subtype.ext
  refine HolderDirichletOn.ext_ae d (A.update 4 Z).property (zeroPrescription A.cut).property ?_
  exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm rep)
    (ae_mono Measure.restrict_le_self (Lp.coeFn_zero ℝ 2 d.volume))

theorem terminal_fixed :
    (∃! Z : A.Space, A.update 4 Z = Z) ∧
    ∀ Z : A.Space, A.update 4 Z = Z →
      A.first 4 Z = 0 ∧ Z.val = 0 ∧
      EqOn (truncationHeight data A.cut (A.first 4 Z) Z.val A.n A.positive) 0 A.cut := by
  constructor
  · exact ⟨zeroPrescription A.cut,A.update_four _,fun Z hZ => hZ.symm.trans (A.update_four Z)⟩
  intro Z hZ
  have hF := A.first_of_tensor_zero 4 ProfileHomotopy.tensorFactor_four Z
  have hz : Z.val = 0 := congrArg Subtype.val (hZ.symm.trans (A.update_four Z))
  refine ⟨hF,hz,?_⟩
  intro q _
  rw [hF,hz]
  have hg : truncationGradient data A.cut (0 : M → ℝ) q = 0 := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have zero : mvfderivWithin (I := 𝓡∂ 3) (fun _ : M => (0:ℝ)) A.cut q = 0 := by
      unfold mvfderivWithin
      rw [mfderivWithin_const]
      simp
    unfold truncationGradient
    simp only [Pi.zero_def,zero,map_zero]
  rw [truncationHeight,hg,data.tangentNorm_zero,CoupledWarp.profileHeight_zero_slope]

end PreparedHolderProblem
end JSPPenrose.FixedProfileJet
