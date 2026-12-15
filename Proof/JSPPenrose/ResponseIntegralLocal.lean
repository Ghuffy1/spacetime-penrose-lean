import JSPPenrose.ResponseChartVolume

/-! The absolute scalar load has uniformly bounded physical integral near each point of the closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseIntegralLocalMeas : MeasurableSpace M := borel M
local instance ResponseIntegralLocalBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem response_integral_local (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ C ≥ (0:ℝ),
      ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
        (∫ x in W ∩ interior A.cut, |A.responseSource s Z x| ∂data.volume) ≤ C := by
  obtain ⟨e,hp',U,hu,a,ha,ha1,ht,hi,K,hK,mass⟩ := A.scalar_hessian_mass B hb p hp
  obtain ⟨C,hC,load⟩ := A.response_source_morrey B hb e hu ha ha1 hK ht
    (fun x hx => (hi x hx).mp) mass
  let R := a/4
  let D := ball (e.chart p) R
  let W := e.chart.symm '' D
  let V := D ∩ U
  have hr : 0 < R := by unfold R;positivity
  have sub : D ⊆ closedBall (e.chart p) (2*a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by unfold R;linarith))
  have target := sub.trans ht
  have inside (x : SpatialPoint) (hx : x ∈ V) := (hi x (sub hx.1)).mp hx.2
  have hw := e.chart.isOpen_image_symm_of_subset_target isOpen_ball target
  have image : W ∩ interior A.cut = e.chart.symm '' V := by
    ext q
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hh⟩
      exact ⟨x,⟨hx,(hi x (sub hx)).mpr hh⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_image_of_mem _ hx.1,inside x hx⟩
  refine ⟨W,hw,⟨e.chart p,mem_ball_self hr,e.chart.left_inv hp'⟩,
    C * R^(1+(3/2:ℝ)),by positivity,?_⟩
  intro s hs Z hZ
  have loaded := load s hs Z hZ
  let S := e.weightedSource data (A.responseSource s Z)
  have hv : IsOpen V := isOpen_ball.inter hu
  have vt : V ⊆ e.chart.target := inter_subset_left.trans target
  have H : ContinuousOn ((fun x => |A.responseSource s Z x|) ∘ e.chart.symm) V :=
    (A.response_source_continuous s Z).abs.comp (e.chart.continuousOn_symm.mono vt) (fun x hx => inside x hx)
  rw [image,response_chart_integral e data (fun q _ => A.geom.interior q) V hv vt _ H]
  apply le_trans _ (loaded.integral_bound hC.le (e.chart p) hr le_rfl)
  have identity : (fun x => |V.indicator S x|) =
      V.indicator (fun x => e.volumeDensity data x * |A.responseSource s Z (e.chart.symm x)|) := by
    funext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact (abs_mul _ _).trans (congrArg (fun z => z * _) (abs_of_nonneg (e.volumeDensity_nonneg data x)))
    rw [indicator_of_notMem hx,indicator_of_notMem hx,abs_zero]
  change _ ≤ ∫ x in closedBall (e.chart p) R, |V.indicator S x|
  rw [identity,setIntegral_indicator hv.measurableSet,
    inter_eq_right.mpr (show V ⊆ closedBall (e.chart p) R from inter_subset_left.trans ball_subset_closedBall)]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
