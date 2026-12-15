import JSPPenrose.CutJetDifference

/-! Intrinsic gradients are controlled locally by small values and a common
modulus for the first derivatives in a single coordinate chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutJetInterpolationMeas : MeasurableSpace M := borel M
local instance CutJetInterpolationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CoupledWarp
open scoped Matrix.Norms.Elementwise

theorem local_gradient_of_small_values {ι : Type*} (F : ι → A.Field) (p : M) (hp : p ∈ A.cut)
    (common : CommonJetAt A.cut (fun i => (F i).val) p) (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ δ > (0:ℝ), ∀ i, (∀ q ∈ A.cut, |(F i).val q| ≤ δ) →
      ∀ q ∈ U ∩ interior A.cut, data.tangentNorm q (data.gradient (F i).val q) ≤ ε := by
  obtain ⟨e,src,R,hR,α,ha,K,hk,germs⟩ := common
  let x := e.chart p
  let S := e.chart.target ∩ e.chart.symm ⁻¹' interior A.cut
  have op : IsOpen S := e.chart.symm.isOpen_inter_preimage isOpen_interior
  have dense : x ∈ closure S := chart_mem_closure_interior A.cut e p src (A.denseInterior.symm.subset hp)
  obtain ⟨Q,hQ,V,vop,vhit,bound⟩ := local_chart_bound e x (e.chart.map_source src) data
  have qpos := Real.sqrt_pos.mpr hQ
  obtain ⟨r,hr,le,δ,hd,est⟩ := local_jet_interpolation x S op dense hR ha hk (div_pos he qpos)
  let U := e.representativeNeighborhood (V ∩ ball x r)
  refine ⟨U,e.isOpen_representativeNeighborhood (vop.inter isOpen_ball),
    ⟨src,vhit,mem_ball_self hr⟩,δ,hd,?_⟩
  intro i small q hq
  obtain ⟨w,reg,agree,osc⟩ := germs i
  have same : EqOn ((F i).val ∘ e.chart.symm) w (S ∩ ball x R) := by
    rintro y ⟨⟨target,inside⟩,hit⟩
    have b : e.chart (e.chart.symm y) ∈ ball x R := by rwa [e.chart.right_inv target]
    have eq := agree ⟨⟨e.chart.map_target target,b⟩,interior_subset (s := A.cut) inside⟩
    simpa only [Function.comp_apply,e.chart.right_inv target] using eq
  have wsmall (y : SpatialPoint) (hy : y ∈ S ∩ ball x R) : |w y| ≤ δ := by
    rw [← same hy]
    exact small _ (interior_subset (s := A.cut) hy.1.2)
  let y := e.chart q
  have target : y ∈ e.chart.target := e.chart.map_source hq.1.1
  have left : e.chart.symm y = q := e.chart.left_inv hq.1.1
  have inside : y ∈ S := ⟨target,by change e.chart.symm y ∈ interior A.cut; rw [left]; exact hq.2⟩
  have near : y ∈ ball x r := hq.1.2.2
  have event : (F i).val ∘ e.chart.symm =ᶠ[𝓝 y] w :=
    Filter.mem_of_superset ((op.inter isOpen_ball).mem_nhds ⟨inside,ball_subset_ball le near⟩) same
  have slope := est w reg osc wsmall y near
  rw [← event.fderiv_eq] at slope
  have diff := (((F i).regular q (interior_subset hq.2)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hq.2)).mdifferentiableAt one_ne_zero
  have actual := path_physical_slope_of_chart data e (F i).val y target (left.symm ▸ diff)
    hQ.le (div_pos he qpos).le (bound y hq.1.2.1) slope
  rw [left,mul_div_cancel₀ _ qpos.ne'] at actual
  exact actual

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
