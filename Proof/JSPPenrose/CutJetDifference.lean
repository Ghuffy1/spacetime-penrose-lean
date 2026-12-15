import JSPPenrose.CommonCutJet
import JSPPenrose.JetInteriorInterpolation

/-! Interpolation on interior sample balls for differences of two fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Matrix.Norms.Elementwise
open CoupledWarp ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutJetDifferenceMeas : MeasurableSpace M := borel M
local instance CutJetDifferenceBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

omit [T2Space M] in
theorem CommonJetAt.sub {ι : Type*} {D : Set M} {F : ι → M → ℝ} {p : M}
    (jet : CommonJetAt D F p) :
    CommonJetAt D (fun ij : ι × ι => F ij.1 - F ij.2) p := by
  obtain ⟨e,hp,r,hr,α,ha,K,hk,germs⟩ := jet
  refine ⟨e,hp,r,hr,α,ha,K+K,by positivity,?_⟩
  rintro ⟨i,j⟩
  obtain ⟨u,cu,eu,bu⟩ := germs i
  obtain ⟨v,cv,ev,bv⟩ := germs j
  refine ⟨u-v,cu.sub cv,?_,?_⟩
  · intro x hx
    exact congrArg₂ (· - ·) (eu hx) (ev hx)
  · intro x hx y hy
    have diff (z : SpatialPoint) (hz : z ∈ ball (e.chart p) r) :
        fderiv ℝ (u-v) z = fderiv ℝ u z - fderiv ℝ v z :=
      (((cu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.sub
        ((cv.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    rw [diff x hx,diff y hy,sub_sub_sub_comm,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (bu x hx y hy) (bv x hx y hy))

theorem chart_mem_closure_interior (D : Set M) (e : SmoothCoordinateChart M) (p : M)
    (src : p ∈ e.chart.source) (dense : p ∈ closure (interior D)) :
    e.chart p ∈ closure (e.chart.target ∩ e.chart.symm ⁻¹' interior D) := by
  rw [_root_.mem_closure_iff]
  intro V op member
  have hit : p ∈ e.representativeNeighborhood V := ⟨src,member⟩
  obtain ⟨q,⟨hs,hv⟩,hq⟩ := _root_.mem_closure_iff.mp dense _
    (e.isOpen_representativeNeighborhood op) hit
  exact ⟨e.chart q,hv,e.chart.map_source hs,by
    change e.chart.symm (e.chart q) ∈ interior D
    rwa [e.chart.left_inv hs]⟩

omit [T2Space M] in
theorem local_chart_bound (e : SmoothCoordinateChart M) (x : SpatialPoint) (hx : x ∈ e.chart.target)
    (data : SmoothInitialData M) :
    ∃ Q > (0:ℝ), ∃ U : Set SpatialPoint, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ‖coordinatePrincipal (e.metricInCoordinates data) y‖ ≤ Q := by
  let g := e.metricInCoordinates data
  let z := coordinatePrincipal g
  have inv : ContinuousAt (fun t => (g t)⁻¹) x :=
    (contDiffAt_tensor_inverse (e.metricInCoordinates_contDiffAt data hx)
      (e.metricInCoordinates_posDef data hx).det_pos.ne').continuousAt
  have reg : ContinuousAt z x := RegularizedNorm.matrixOperatorMap.continuous.continuousAt.comp inv
  obtain ⟨U,sub,op,hit⟩ := _root_.mem_nhds_iff.mp
    (reg.norm.preimage_mem_nhds (gt_mem_nhds (lt_add_one ‖z x‖)))
  exact ⟨‖z x‖+1,by positivity,U,op,hit,fun y hy => (show ‖z y‖ < ‖z x‖+1 from sub hy).le⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
