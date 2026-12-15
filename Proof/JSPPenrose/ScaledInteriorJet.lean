import JSPPenrose.NormalizedResponse
import JSPPenrose.InteriorResponseEquation

/-! All normalized responses have a common first derivative modulus on a neighborhood of each interior point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScaledInteriorJetMeas : MeasurableSpace M := borel M
local instance ScaledInteriorJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

theorem scaled_interior_jet (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ interior A.cut) :
    CommonJetAt A.cut (fun i : A.ScaledInput B => i.val) p := by
  let e := interiorSmoothCoordinateChart p
  let c := e.chart p
  have src : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (A.geom.interior p)
  have hint : ∀ q ∈ e.chart.source, (𝓡∂ 3).IsInteriorPoint q :=
    fun q hq => interiorEuclideanChart_source_subset_interior p hq
  obtain ⟨a,ha,ha1,ht,hi,K,hK,mass⟩ := A.scalar_interior_mass B hb p hp
  obtain ⟨C,hC,load⟩ := A.coordinate_response_morrey B hb e isOpen_univ ha ha1 hK ht
    (fun _ hx _ => hi (mem_image_of_mem _ hx)) mass
  let R := a/4
  let V := ball c R
  have hr : 0 < R := by unfold R; positivity
  have hr1 : 2*R ≤ 1 := by unfold R; linarith
  have sub : closedBall c R ⊆ closedBall c (2*a) := closedBall_subset_closedBall (by unfold R; linarith)
  have target : closedBall c R ⊆ e.chart.target := sub.trans ht
  have inside : ∀ x ∈ closedBall c R, e.chart.symm x ∈ interior A.cut :=
    fun _ hx => hi (mem_image_of_mem _ (sub hx))
  have hV (x : SpatialPoint) (hx : x ∈ V) := inside x (ball_subset_closedBall hx)
  obtain ⟨ell,he,M₀,hm,J,α,hα,_,mat⟩ :=
    A.response_matrix_bounds B hb e hr hr1 target (convex_ball _ _) Subset.rfl hV
  obtain ⟨H,_,grad⟩ := A.scaled_coordinate_bound B e (isCompact_closedBall _ _) target
  let u (i : A.ScaledInput B) := i.val ∘ e.chart.symm
  let P (i : A.ScaledInput B) := A.responseMatrix e i.s i.Z
  let g (i : A.ScaledInput B) (x : SpatialPoint) := i.t * V.indicator (A.coordinateResponse e i.s i.Z) x
  have loaded (i : A.ScaledInput B) : LocalMassControl (g i) R C := by
    have h := (load i.s i.path i.Z i.bound).scale hC.le i.factor
    rw [inter_univ] at h
    exact h
  have solved (i : A.ScaledInput B) : Nonempty (WeakMassGraph V (u i) (P i) (g i) H) := by
    obtain ⟨eq⟩ := A.interior_response_equation e hint hr target inside i.s i.Z hα (mat i.s i.Z i.bound)
    have reg := i.chart_regular e (ball_subset_closedBall.trans target) hV
    have slope := eq.scaled_slope isOpen_ball isOpen_ball Subset.rfl i.t H (u i) reg
      (fun _ _ => rfl) (fun x hx => grad i x (ball_subset_closedBall hx) (hV x hx))
    obtain ⟨sol⟩ := eq.scaled isOpen_ball (mat i.s i.Z i.bound) hα i.t reg.continuousOn slope
    refine ⟨⟨sol.toBoundedWeakGraph,sol.flux,sol.repr,?_⟩⟩
    intro test
    apply (sol.eqn test).trans
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    change _ = (i.t * V.indicator (A.coordinateResponse e i.s i.Z) x) * _
    rw [indicator_of_mem (show x ∈ V from hx)]
  obtain ⟨r,hr',_,β,hβ,L,hL,h⟩ := WeakMassGraph.family hr (by linarith) he hm hα hC.le u P g
    (fun i => mat i.s i.Z i.bound) loaded solved
  refine ⟨e,src,r,hr',β,hβ,L,hL,?_⟩
  intro i
  refine ⟨u i,(h i).1,?_,(h i).2⟩
  intro q hq
  change i.val q = i.val (e.chart.symm (e.chart q))
  rw [e.chart.left_inv hq.1.1]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
