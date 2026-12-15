import JSPPenrose.ResponseFaceGraph

/-! Normalized solutions have a common first derivative modulus on charts centered at either Dirichlet face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScaledBoundaryJetMeas : MeasurableSpace M := borel M
local instance ScaledBoundaryJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet CompactFlatHessian
variable [ConnectedSpace M]

theorem scaled_boundary_jet (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ frontier A.cut) :
    CommonJetAt A.cut (fun i : A.ScaledInput B => i.val) p := by
  obtain ⟨e,src,center,a,f,⟨r,⟨T⟩⟩,K,hK,mass⟩ := A.response_face_chart B hb p hp
  have ha := f.pos
  let R := a/4
  let V := openUpperHalfBall 0 (0:SpatialPoint) R
  have hr : 0 < R := by unfold R; positivity
  have hr1 : R ≤ 1 := by unfold R; linarith [f.small]
  have target := f.hit.trans f.target
  obtain ⟨C,hC,load⟩ := A.coordinate_response_morrey B hb e
    (show IsOpen (upperHalfSpace (0:SpatialIndex)) from
      isOpen_lt continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous)
    ha f.small hK f.target f.inside mass
  obtain ⟨ell,he,M₀,hm,J,α,hα,mat⟩ := f.bounds B hb
  obtain ⟨H,_,grad⟩ := A.scaled_coordinate_bound B e (isCompact_closedBall _ _) target
  let Y (i : A.ScaledInput B) := (A.nextField i.s i.Z).val.val ∘ e.chart.symm
  let u (i : A.ScaledInput B) (x : SpatialPoint) := i.t * signedExtension 0 (-1) (Y i) x
  let P (i : A.ScaledInput B) := reflectedMatrix 0 (A.faceMatrix e i.s i.Z)
  let g (i : A.ScaledInput B) (x : SpatialPoint) :=
    i.t * signedExtension 0 (-1) (V.indicator (A.coordinateResponse e i.s i.Z)) x
  have loaded (i : A.ScaledInput B) : LocalMassControl (g i) R (2*C) := by
    have h := load i.s i.path i.Z i.bound
    exact (h.odd hC.le 0 (fun x hx => indicator_of_notMem
      (fun hy : x ∈ V => (not_lt.mpr hx) hy.2) _)).scale (by positivity) i.factor
  have solved (i : A.ScaledInput B) : Nonempty (WeakMassGraph (ball 0 R) (u i) (P i) (g i) H) := by
    obtain ⟨upper,both⟩ := mat i.s i.Z i.bound
    obtain ⟨graph⟩ := f.graph T i.s i.Z hα upper
    apply graph.scaled T.sub hα upper both
    · exact i.chart_regular e (inter_subset_left.trans (ball_subset_closedBall.trans target))
        (fun _ hx => f.upper hx)
    · exact i.cont.comp_continuousOn (e.chart.continuousOn_symm.mono (ball_subset_closedBall.trans target))
    · intro x hx hz
      exact i.out.val.off _ (f.zero x (f.hit (ball_subset_closedBall hx)) hz)
    · intro x hx
      exact grad i x (ball_subset_closedBall hx.1) (f.upper hx)
  obtain ⟨ρ,hρ,_,β,hβ,L,hL,h⟩ := WeakMassGraph.family hr hr1 he hm hα (by positivity : 0 ≤ 2*C)
    u P g (fun i => (mat i.s i.Z i.bound).2) loaded solved
  refine ⟨e,src,ρ,hρ,β,hβ,L,hL,?_⟩
  rw [center]
  intro i
  refine ⟨u i,(h i).1,?_,(h i).2⟩
  intro q hq
  have pos : 0 ≤ e.chart q 0 :=
    (sphere_chart_closure_iff e (interior A.cut) f.side hq.1.1).mp (by rw [A.denseInterior];exact hq.2)
  change i.t * (A.nextField i.s i.Z).val.val q = i.t * signedExtension 0 (-1) (Y i) (e.chart q)
  rw [signedExtension_of_nonneg _ _ _ pos]
  simp only [Y,Function.comp_apply,e.chart.left_inv hq.1.1]

theorem scaled_family_jet (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ A.cut) :
    CommonJetAt A.cut (fun i : A.ScaledInput B => i.val) p := by
  by_cases h : p ∈ interior A.cut
  · exact A.scaled_interior_jet B hb p h
  exact A.scaled_boundary_jet B hb p ⟨subset_closure hp,h⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
