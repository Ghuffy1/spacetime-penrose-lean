import JSPPenrose.ResponseChartSource

/-! One chart bound on both gradients and the prescribed field on the physical side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CoordinateFirstGradientsMeas : MeasurableSpace M := borel M
local instance CoordinateFirstGradientsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open scoped Matrix.Norms.Elementwise
omit [T2Space M] in
theorem compact_coordinate_first (d : SmoothInitialData M) (e : SmoothCoordinateChart M)
    {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (L : ℝ) (hl : 0 ≤ L) :
    ∃ H ≥ (0:ℝ), ∀ F : M → ℝ, ∀ x ∈ D,
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (e.chart.symm x) →
      d.tangentNorm (e.chart.symm x) (d.gradient F (e.chart.symm x)) ≤ L →
      ‖_root_.gradient (F ∘ e.chart.symm) x‖ ≤ H := by
  have cont : ContinuousOn (e.metricInCoordinates d) D := fun x hx =>
    (e.metricInCoordinates_contDiffAt d (ht hx)).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn cont
  let t := max 0 b
  have h0 : 0 ≤ t := le_max_left _ _

  let G := 3*t*L^2
  refine ⟨Real.sqrt G, Real.sqrt_nonneg _,?_⟩
  intro F x hx reg bound
  have diag (i : SpatialIndex) : e.metricInCoordinates d x i i ≤ t := by
    have m := (Matrix.norm_le_iff h0).mp ((hb x hx).trans (le_max_right _ _)) i i
    rw [Real.norm_eq_abs] at m
    exact (le_abs_self _).trans m
  have grad := e.coordinate_gradient_norm_sq_le d F (ht hx) reg
    t h0 diag
  have sq := (sq_le_sq₀ (d.tangentNorm_nonneg _ _) hl).mpr bound
  have grad' : ‖_root_.gradient (F ∘ e.chart.symm) x‖^2 ≤ G :=
    grad.trans (mul_le_mul_of_nonneg_left sq (by positivity))

  exact Real.le_sqrt_of_sq_le grad'

variable [ConnectedSpace M]

theorem response_gradients (B : ℝ) (hb : 0 ≤ B)
    (e : SmoothCoordinateChart M) {D : Set SpatialPoint} (hc : IsCompact D) (ht : D ⊆ e.chart.target) :
    ∃ H > (0:ℝ), ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ x ∈ D, e.chart.symm x ∈ interior A.cut →
      |(Z.val.val ∘ e.chart.symm) x| ≤ H ∧
      ‖_root_.gradient ((A.scalar s Z).val ∘ e.chart.symm) x‖ ≤ H ∧
      ‖_root_.gradient (Z.val.val ∘ e.chart.symm) x‖ ≤ H := by
  obtain ⟨L,hl,bd⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨C,hC,Fbound⟩ := compact_coordinate_first data e hc ht L hl.le
  obtain ⟨K,hK,Zbound⟩ := compact_coordinate_first data e hc ht B hb
  refine ⟨1+B+C+K,by positivity,?_⟩
  intro s Z hZ x hx hp
  let F := (A.scalar s Z).val
  let z := Z.val.val
  let p := e.chart.symm x
  have bf := ((A.scalar s Z).norm_le_iff hl.le).mp (bd s Z hZ) p (interior_subset hp)
  have bz := (Z.val.norm_le_iff hb).mp hZ p (interior_subset hp)
  have gf : data.tangentNorm p (data.gradient F p) ≤ L := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut F hp]
    exact bf.2
  have gz : data.tangentNorm p (data.gradient z p) ≤ B := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut z hp]
    exact bz.2
  have rz : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 z p :=
    Z.val.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have rf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p :=
    (A.solve_spec s (A.decode Z)).regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hp)

  exact ⟨bz.1.trans (by linarith), (Fbound F x hx (rf.mdifferentiableAt (by norm_num)) gf).trans
    (by linarith), (Zbound z x hx (rz.mdifferentiableAt one_ne_zero) gz).trans (by linarith)⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
