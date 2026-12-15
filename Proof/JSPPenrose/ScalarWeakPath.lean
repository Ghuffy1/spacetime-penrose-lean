import JSPPenrose.ScalarUniformC1

/-! The classical path field represents the same weak solution used by the
coordinate estimates, with a single bound for the entire family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance familyMeas : MeasurableSpace M := borel M
local instance familyBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem compactInterior : IsCompact (closure (interior A.cut)) :=
  A.denseInterior.symm ▸ A.compact

variable [ConnectedSpace M]

theorem scalar_weak_path {B L : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L)
    (s : ℝ) (Z : A.Input) (inputBound : ‖Z‖ ≤ B) (outputBound : ‖A.scalar s Z‖ ≤ L) :
    ∃ (Y : M → ℝ) (reg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Y),
      EqOn Y Z.val.val A.cut ∧ (∀ p ∈ A.cut, |Y p| ≤ B) ∧
      (∀ p ∈ A.cut, data.tangentNorm p (data.gradientWithin A.cut Y p) ≤ B) ∧
      ∃ u : IntrinsicH1 data (interior A.cut) A.compactInterior,
        (A.scalar s Z).val =ᵐ[data.volume.restrict (interior A.cut)]
          valueMap data A.compactInterior u ∧
        (∀ test, profileFluxFunctional data A.compactInterior A.n A.positive Y reg.continuous u test +
          A.τ * inner ℝ (valueMap data A.compactInterior u) (valueMap data A.compactInterior test) =
          inner ℝ (profileSourceWithin (dataAt data s) A.compactInterior A.cut A.uniqueMDiff A.denseInterior.subset
            A.n A.positive Y reg.contMDiffOn u) (valueMap data A.compactInterior test)) ∧
        (∀ᵐ p ∂data.volume, |valueMap data A.compactInterior u p| ≤ L) ∧
        (∀ᵐ p ∂data.volume, gradientMagnitude data A.compactInterior u p ≤ L) := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  obtain ⟨Y,reg,same,matchGrad⟩ := exists_C1_extension_on_prepared_two_end_cut data data
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT Z.val.val Z.val.regular
  have bd := (Z.val.norm_le_iff hb).mp inputBound
  refine ⟨Y,reg,same,fun p hp => by rw [same hp]; exact (bd p hp).1,?_,?_⟩
  · intro p hp
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (A.uniqueMDiff p hp)
      (reg.mdifferentiableAt one_ne_zero),matchGrad p hp]
    exact (bd p hp).2
  obtain ⟨hc,hd,hi,solve⟩ := prepared_closed_holder_classical_first data (dataAt data s)
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT
  obtain ⟨F,_,_,_,_,only,u,rep,weak⟩ := solve Z.val.val Z.val.regular A.n A.τ A.hn A.hτ Z.property
  have sol := A.solve_spec s (A.decode Z)
  have idF : (A.scalar s Z).val = F := only _ sol.continuous sol.off sol.classicalFirst
  subst F
  have rep' : (A.scalar s Z).val =ᵐ[data.volume.restrict (interior A.cut)]
      valueMap data A.compactInterior u := rep
  have lim := ((A.scalar s Z).norm_le_iff hl).mp outputBound
  refine ⟨u,rep',?_,?_,?_⟩
  · intro test
    rw [profileSourceWithin_congr_prescribed (dataAt data s) A.compactInterior A.cut A.uniqueMDiff
      A.denseInterior.subset A.n A.positive Y reg.contMDiffOn Z.val.regular same u]
    exact weak Y reg.continuous same test
  · filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp rep',
      valueMap_zero_off_open_domain data isOpen_interior A.compactInterior u] with x hin hout
    by_cases hx : x ∈ interior A.cut
    · rw [← hin hx]
      exact (lim x (interior_subset hx)).1
    · rwa [hout hx,abs_zero]
  · apply gradientMagnitude_le_on_cut data isOpen_interior A.compactInterior u (A.scalar s Z).val
      ((A.scalar s Z).regular.mono interior_subset) rep' (fun p _ => A.geom.interior p) L hl
    intro p hp
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hp]
    exact (lim p (interior_subset hp)).2

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
