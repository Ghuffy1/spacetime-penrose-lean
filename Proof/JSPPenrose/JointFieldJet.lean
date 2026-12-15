import JSPPenrose.CoordinateFirstGradients
import JSPPenrose.ScalarPathContinuity

/-! Joint continuity of values and coordinate gradients of intrinsic fields on any compact interior chart patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance JointFieldJetMeas : MeasurableSpace M := borel M
local instance JointFieldJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open scoped Matrix.Norms.Elementwise

theorem continuousOn_of_uniform_sections {I X Y : Type*} [PseudoMetricSpace I]
    [TopologicalSpace X] [PseudoMetricSpace Y] {D : Set X}
    (f : I → X → Y) (K : ℝ) (hf : ∀ i, ContinuousOn (f i) D)
    (hl : ∀ i j, ∀ x ∈ D, dist (f i x) (f j x) ≤ K * dist i j) :
    ContinuousOn (Function.uncurry f) (univ ×ˢ D) := by
  rintro ⟨i,x⟩ hx
  have h : ContinuousOn (fun z : I × X => K * dist z.1 i + dist (f i z.2) (f i x))
      (univ ×ˢ D) :=
    (continuous_const.mul (continuous_fst.dist continuous_const)).continuousOn.add
      ((continuous_id.dist (continuous_const (y := f i x))).comp_continuousOn
        ((hf i).comp continuous_snd.continuousOn (fun z (hz : z ∈ (univ : Set I) ×ˢ D) => hz.2)))
  have limit := (h (i,x) hx).tendsto
  simp only [dist_self,mul_zero,zero_add] at limit
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ limit
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (dist_triangle _ (f i z.2) _).trans (add_le_add_left (hl z.1 i z.2 hz.2) _)

def chartFieldJet (e : SmoothCoordinateChart M) (U : A.Field) (x : SpatialPoint) :
    ℝ × SpatialPoint := (U.val (e.chart.symm x),_root_.gradient (U.val ∘ e.chart.symm) x)

theorem continuous_chartFieldJet (e : SmoothCoordinateChart M) {D : Set SpatialPoint}
    (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut) :
    ContinuousOn (Function.uncurry (A.chartFieldJet e)) (univ ×ˢ D) := by
  have cont : ContinuousOn (e.metricInCoordinates data) D := fun x hx =>
    (e.metricInCoordinates_contDiffAt data (ht hx)).continuousAt.continuousWithinAt
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn cont
  let t := max 0 b
  have h0 : 0 ≤ t := le_max_left _ _
  let K := Real.sqrt (3*t)
  have reg (U : A.Field) (x : SpatialPoint) (hx : x ∈ D) :
      ContDiffAt ℝ 1 (U.val ∘ e.chart.symm) x :=
    e.scalar_contDiffAt_of_contMDiffAt_one _ (ht hx)
      (U.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp (hi x hx)))
  apply continuousOn_of_uniform_sections _ (max 1 K)
  · intro U x hx
    have h := reg U x hx
    exact (h.continuousAt.prodMk ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (h.continuousAt_fderiv one_ne_zero))).continuousWithinAt
  intro U V x hx
  let W := U - V
  have hp := hi x hx
  have norm := (W.norm_le_iff (norm_nonneg W)).mp le_rfl _ (interior_subset hp)
  have bd : data.tangentNorm (e.chart.symm x) (data.gradient W.val (e.chart.symm x)) ≤ ‖W‖ := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut W.val hp]
    exact norm.2
  have diag (i : SpatialIndex) : e.metricInCoordinates data x i i ≤ t := by
    have m := (Matrix.norm_le_iff h0).mp ((hb x hx).trans (le_max_right _ _)) i i
    rw [Real.norm_eq_abs] at m
    exact (le_abs_self _).trans m
  have gr := e.coordinate_gradient_norm_sq_le data W.val (ht hx)
    ((W.regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hp)).mdifferentiableAt one_ne_zero) t h0 diag
  have bound : ‖_root_.gradient (W.val ∘ e.chart.symm) x‖ ≤ K * ‖W‖ := by
    have hK : 0 ≤ K := Real.sqrt_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,show K^2 = 3*t from Real.sq_sqrt (by positivity)]
    exact gr.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (data.tangentNorm_nonneg _ _) (norm_nonneg _)).mpr bd) (by positivity))
  have eq : _root_.gradient (W.val ∘ e.chart.symm) x =
      _root_.gradient (U.val ∘ e.chart.symm) x - _root_.gradient (V.val ∘ e.chart.symm) x := by
    change _root_.gradient ((U.val ∘ e.chart.symm) - (V.val ∘ e.chart.symm)) x = _
    unfold _root_.gradient
    rw [fderiv_sub ((reg U x hx).differentiableAt one_ne_zero)
      ((reg V x hx).differentiableAt one_ne_zero),map_sub]
  rw [eq] at bound
  rw [Prod.dist_eq,dist_eq_norm U V]
  apply max_le
  · rw [Real.dist_eq]
    exact norm.1.trans (le_mul_of_one_le_left (norm_nonneg W) (le_max_left _ _))
  · rw [dist_eq_norm]
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg W))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
