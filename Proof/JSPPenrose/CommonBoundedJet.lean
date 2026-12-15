import JSPPenrose.ScaledBoundaryJet

/-! A uniform intrinsic norm and a common first derivative modulus imply uniform full-ball bounds on the chart representatives, including at boundary points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CommonBoundedJetMeas : MeasurableSpace M := borel M
local instance CommonBoundedJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian

def CommonBoundedJetAt {ι : Type*} (D : Set M) (F : ι → M → ℝ) (p : M) : Prop :=
  ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧
  ∃ r > (0:ℝ), ∃ α > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ L > (0:ℝ), ∀ i, ∃ w : SpatialPoint → ℝ,
    ContDiffOn ℝ 1 w (ball (e.chart p) r) ∧
    EqOn (F i) (w ∘ e.chart) (e.representativeNeighborhood (ball (e.chart p) r) ∩ D) ∧
    (∀ x ∈ ball (e.chart p) r, ∀ y ∈ ball (e.chart p) r,
      ‖fderiv ℝ w y - fderiv ℝ w x‖ ≤ K * dist y x ^ α) ∧
    (∀ x ∈ ball (e.chart p) r, ‖fderiv ℝ w x‖ ≤ L) ∧
    ∀ x ∈ ball (e.chart p) r, ∀ y ∈ ball (e.chart p) r, |w y - w x| ≤ L * dist y x

theorem bounded_jet_at {ι : Type*} (F : ι → A.Field) (p : M) (hp : p ∈ A.cut)
    (common : CommonJetAt A.cut (fun i => (F i).val) p)
    {B : ℝ} (hb : 0 ≤ B) (size : ∀ i, ‖F i‖ ≤ B) :
    CommonBoundedJetAt A.cut (fun i => (F i).val) p := by
  obtain ⟨e,src,R,hR,α,ha,K,hk,germs⟩ := common
  let x := e.chart p
  let S := e.chart.target ∩ e.chart.symm ⁻¹' interior A.cut
  have op : IsOpen S := e.chart.symm.isOpen_inter_preimage isOpen_interior
  have dense : x ∈ closure S := chart_mem_closure_interior A.cut e p src (A.denseInterior.symm.subset hp)
  obtain ⟨y,hy,hs⟩ := _root_.mem_closure_iff.mp dense (ball x R) isOpen_ball (mem_ball_self hR)
  have target : ({y}:Set SpatialPoint) ⊆ e.chart.target := singleton_subset_iff.mpr hs.1
  obtain ⟨H,hH,bd⟩ := compact_coordinate_first data e isCompact_singleton target B hb
  let L := 1 + K*(R+R)^α + H
  have hL : 0 < L := by unfold L;positivity
  refine ⟨e,src,R,hR,α,ha,K,hk,L,hL,?_⟩
  intro i
  obtain ⟨w,reg,agree,osc⟩ := germs i
  refine ⟨w,reg,agree,osc,?_⟩
  have same : EqOn ((F i).val ∘ e.chart.symm) w (S ∩ ball x R) := by
    rintro z ⟨⟨ht,inside⟩,hit⟩
    have b : e.chart (e.chart.symm z) ∈ ball x R := by rwa [e.chart.right_inv ht]
    have eq := agree ⟨⟨e.chart.map_target ht,b⟩,interior_subset (s := A.cut) inside⟩
    simpa only [Function.comp_apply,e.chart.right_inv ht] using eq
  have ev : ((F i).val ∘ e.chart.symm) =ᶠ[𝓝 y] w :=
    mem_of_superset ((op.inter isOpen_ball).mem_nhds ⟨hs,hy⟩) same
  have hmem : e.chart.symm y ∈ interior A.cut := hs.2
  have first : ‖fderiv ℝ w y‖ ≤ H := by
    rw [← ev.fderiv_eq,norm_fderiv_eq_norm_gradient]
    apply bd _ _ (mem_singleton _)
    · exact ((F i).regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hmem)).mdifferentiableAt one_ne_zero
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hmem]
    exact (((F i).norm_le_iff hb).mp (size i) _ (interior_subset hmem)).2
  have slope (z : SpatialPoint) (hz : z ∈ ball x R) : ‖fderiv ℝ w z‖ ≤ L := by
    have hdist : dist z y ≤ R+R := (dist_triangle z x y).trans
      (add_le_add (mem_ball.mp hz).le (by rw [dist_comm];exact (mem_ball.mp hy).le))
    have hosc := (osc y hy z hz).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist ha.le) hk)
    unfold L
    linarith [norm_le_norm_sub_add (fderiv ℝ w z) (fderiv ℝ w y)]
  refine ⟨slope,?_⟩
  intro z hz z' hz'
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (reg.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero) slope hz hz'

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
