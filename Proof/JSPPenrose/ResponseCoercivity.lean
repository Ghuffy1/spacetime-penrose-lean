import JSPPenrose.ResponseChartVolume
import JSPPenrose.UniformProfilePrincipalBound

/-! The response bilinear form has a common coercivity constant for the given input bound on one fixed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseCoercivityMeas : MeasurableSpace M := borel M
local instance ResponseCoercivityBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap
variable [ConnectedSpace M]

theorem response_poincare :
    ∃ P > (0:ℝ), ∀ v : IntrinsicH1 data (interior A.cut) A.compactInterior,
      ‖valueMap data A.compactInterior v‖^2 ≤ P * dirichletForm data A.compactInterior v v := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  have ne : A.cutᶜ.Nonempty := by
    let x := EuclideanSpace.single (0:SpatialIndex) (A.R+1)
    have pos : 0 < A.R+1 := by linarith [A.hR]
    have size : ‖x‖ = A.R+1 := by simp [x,Real.norm_eq_abs,abs_of_pos pos]
    have ht := A.geom.first_exterior (show x ∈ {y : SpatialPoint | A.r₁ ≤ ‖y‖} by
      change A.r₁ ≤ ‖x‖; rw [size];linarith [A.largeR])
    refine ⟨A.c.chart.symm x,fun h => h (Or.inl ⟨A.c.chart.map_target ht,?_⟩)⟩
    change A.R < ‖A.c.chart (A.c.chart.symm x)‖
    rw [A.c.chart.right_inv ht,size]
    linarith
  exact compact_cut_poincare data (interior A.cut) A.cutᶜ A.compactInterior (fun q _ => A.geom.interior q)
    A.compact.isClosed.isOpen_compl ne (by rw [A.denseInterior])

abbrev ResponseEstimates (s : ℝ) (Z : A.Input) :=
  OriginalProfileEstimates (dataAt data s) (A.input s (A.scalar s Z).val Z.val.val) (interior A.cut)

theorem response_coercivity (B : ℝ) (hb : 0 ≤ B) :
    ∃ c > (0:ℝ), ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B → ∀ est : A.ResponseEstimates s Z,
      ∀ v : IntrinsicH1 (dataAt data s) (interior A.cut) A.compactInterior,
        c * ‖v‖^2 ≤ est.coefficient.form A.compactInterior v v := by
  obtain ⟨L,hL,grad⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨_,_,ell,he,mat⟩ := exists_uniform_weighted_principal_bounds (M := M) A.n A.positive B L
  obtain ⟨P,hP,poin⟩ := A.response_poincare
  refine ⟨ell/(P+1),by positivity,?_⟩
  intro s Z hZ est v
  let d := dataAt data s
  let F := (A.scalar s Z).val
  let E := est.coefficient
  have pos (q : M) (hq : q ∈ interior A.cut) (w : SpatialTangent q) :
      ell * d.tangentNorm q w ^ 2 ≤ 4 * E.weight q * E.tensor q w w := by
    have hz := ((Z.val.norm_le_iff hb).mp hZ q (interior_subset hq)).1
    have slope : data.tangentNorm q (data.gradient F q) ≤ L := by
      rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hq]
      exact (((A.scalar s Z).norm_le_iff hL.le).mp (grad s Z hZ) q (interior_subset hq)).2
    unfold E
    rw [est.weight_eq,est.tensor_eq]
    exact (mat d Z.val.val F q hz slope).2 w
  let E' : ContinuousIntrinsicWeightedCoefficient d (interior A.cut) :=
    { E with lower := ell, lower_pos := he, lower_bound := pos }
  have same := ContinuousIntrinsicWeightedCoefficient.form_eq_of_weighted_tensor_eq
    A.compactInterior E E' (fun _ _ _ _ => rfl)
  rw [same,pow_two,← mul_assoc]
  exact E'.form_coercive_bound A.compactInterior P hP.le poin v

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
