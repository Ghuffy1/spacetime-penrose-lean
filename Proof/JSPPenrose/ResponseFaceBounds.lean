import JSPPenrose.ResponseFace

/-! Uniform ellipticity and a common Hölder exponent for the whole reflected response family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceBoundsMeas : MeasurableSpace M := borel M
local instance ResponseFaceBoundsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
open scoped Matrix.Norms.Elementwise

theorem smaller_upper {r a : ℝ} (h : r ≤ a) :
    openUpperHalfBall 0 (0:SpatialPoint) r ⊆ closedBall (0:SpatialPoint) a ∩ closedUpperHalfSpace 0 :=
  fun x hx => ⟨closedBall_subset_closedBall h (ball_subset_closedBall hx.1),(show 0 < x 0 from hx.2).le⟩

variable [ConnectedSpace M] {A} {e : SmoothCoordinateChart M} {a : ℝ}

theorem ResponseFace.bounds (f : A.ResponseFace e a) (B : ℝ) (hb : 0 ≤ B) :
    ∃ ell > (0:ℝ), ∃ M ≥ (0:ℝ), ∃ K α : ℝ≥0, 0 < α ∧
      ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B →
      ChartMatrixBounds (openUpperHalfBall 0 0 (a/4)) (A.faceMatrix e s Z) ell M K α ∧
      ChartMatrixBounds (ball 0 (a/4)) (reflectedMatrix 0 (A.faceMatrix e s Z)) ell M (6*K) α := by
  let U := openUpperHalfBall 0 (0:SpatialPoint) (a/2)
  let K := closedBall (0:SpatialPoint) (2*a) ∩ closedUpperHalfSpace 0
  have hi : 0 < a := f.pos
  have H : 2*(a/2) ≤ 1 := by linarith [f.small]
  have hit : closedBall (0:SpatialPoint) (a/2) ⊆ e.chart.target :=
    (closedBall_subset_closedBall (by linarith : a/2 ≤ 2*a)).trans f.target
  have hu : Convex ℝ U :=
    (convex_ball _ _).inter (convex_halfSpace_gt (f := fun x : SpatialPoint => x 0)
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0)
  have huK : U ⊆ K := smaller_upper (by linarith)
  have hp (x : SpatialPoint) (hx : x ∈ U) := f.inside _ (huK hx).1 hx.2
  obtain ⟨ell,he,N,hn,L,α,hα,_,mat⟩ := A.response_matrix_bounds B hb e (by positivity : 0 < a/2)
    H hit hu inter_subset_left hp
  refine ⟨ell,he,N,hn,L,α,hα,?_⟩
  intro s Z hZ
  have m : ChartMatrixBounds U (A.faceMatrix e s Z) ell N L α :=
    (mat s Z hZ).transfer Subset.rfl (fun {x} hx => faceMatrix_eq s Z (hp x hx))
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have c := hlinear.comp_continuousOn ((f.matrix_cont s Z).mono
    (closure_minimal huK (compact_upper _).isClosed))
  have sub : closedBall (0:SpatialPoint) (a/4) ∩ closedUpperHalfSpace 0 ⊆ closure U :=
    closed_upper_in_closure (by linarith)
  have h := (m.extend c).mono sub
  exact ⟨h.mono (smaller_upper le_rfl),h.reflect (f.matrix_mixed s Z)⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
