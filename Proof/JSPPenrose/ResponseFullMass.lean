import JSPPenrose.ResponseMorrey
import JSPPenrose.ResponseDriftGrowth

/-! After integrating the drift by parts, the complete signed source has local mass of order radius to the power 5/2. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFullMassMeas : MeasurableSpace M := borel M
local instance ResponseFullMassBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NonlinearEvans
variable [ConnectedSpace M]

def coordinateResponse (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input) (x : SpatialPoint) :=
  e.weightedSource data (A.responseSource s Z) x -
    interiorDriftDivergence (e.weightedDrift data (A.responseDrift s Z)) x

theorem coordinateResponse_continuous (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input)
    {V : Set SpatialPoint} (ht : V ⊆ e.chart.target)
    (hi : ∀ x ∈ V, e.chart.symm x ∈ interior A.cut) :
    ContinuousOn (A.coordinateResponse e s Z) V := by
  have h := ((e.volumeDensity_continuousOn data).mono ht).mul
    ((A.response_source_continuous s Z).comp (e.chart.continuousOn_symm.mono ht) (fun x hx => hi x hx))
  apply h.sub
  apply continuousOn_finsetSum Finset.univ
  intro k _ x hx
  have hr := A.response_drift_regular e s Z (ht hx) (hi x hx)
  have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp x hr
  exact ((hk.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt

theorem coordinate_response_morrey (B : ℝ) (hb : 0 ≤ B)
    (e : SmoothCoordinateChart M) {p : SpatialPoint} {U : Set SpatialPoint} (hu : IsOpen U)
    {a L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L)
    (ht : closedBall p (2*a) ⊆ e.chart.target)
    (hi : ∀ x ∈ closedBall p (2*a), x ∈ U → e.chart.symm x ∈ interior A.cut)
    (mass : ∀ i : A.BoundedInput B, ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) p U a L) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      LocalMassControl ((ball p (a/4) ∩ U).indicator (A.coordinateResponse e s Z))
        (a/4) C := by
  obtain ⟨W,hW,bd⟩ := A.response_chart_source_bound B hb e (isCompact_closedBall _ _) ht
  obtain ⟨T,hT,dr⟩ := A.response_divergence_growth B hb e (isCompact_closedBall _ _) ht
  have sub : ball p (a/4) ∩ U ⊆ closedBall p (2*a) :=
    inter_subset_left.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  refine ⟨growthConstant (W+T) L,by unfold growthConstant; positivity,?_⟩
  intro s hs Z hZ
  apply (mass ⟨(s,Z),hZ⟩).localize ha ha1 (add_nonneg hW.le hT.le) hu
  · exact A.coordinateResponse_continuous e s Z (sub.trans ht) fun x hx => hi x (sub hx) hx.2
  intro x hx
  have hc := hi x (sub hx) hx.2
  exact (abs_sub _ _).trans ((add_le_add (bd s hs Z hZ x (sub hx) hc)
    (dr s hs Z hZ x (sub hx) hc)).trans_eq (add_mul _ _ _).symm)

theorem response_mass_on_cut (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧
      ∃ U : Set SpatialPoint, IsOpen U ∧
      ∃ R > (0:ℝ), R ≤ 1 ∧ closedBall (e.chart p) R ⊆ e.chart.target ∧
      (∀ x ∈ closedBall (e.chart p) R, x ∈ U ↔ e.chart.symm x ∈ interior A.cut) ∧
      ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
        LocalMassControl ((ball (e.chart p) R ∩ U).indicator (A.coordinateResponse e s Z)) R C := by
  obtain ⟨e,src,U,hu,a,ha,ha1,ht,hi,K,hK,mass⟩ := A.scalar_hessian_mass B hb p hp
  have sub : closedBall (e.chart p) (a/4) ⊆ closedBall (e.chart p) (2*a) :=
    closedBall_subset_closedBall (by linarith)
  exact ⟨e,src,U,hu,a/4,by positivity,by linarith,sub.trans ht,fun x hx => hi x (sub hx),
    A.coordinate_response_morrey B hb e hu ha ha1 hK ht (fun x hx => (hi x hx).mp) mass⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
