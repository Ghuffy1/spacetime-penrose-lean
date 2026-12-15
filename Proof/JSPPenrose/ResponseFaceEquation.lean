import JSPPenrose.ResponseFaceChart
import JSPPenrose.ResponseFaceLoad

/-! Pull the actual variational balance back to the inner half-ball without changing the interior coefficient or the volume density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceEquationMeas : MeasurableSpace M := borel M
local instance ResponseFaceEquationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet EllipticPdes.Embedding
open CompactFlatHessian NonlinearEvans
variable {A} {e : SmoothCoordinateChart M} {a R : ℝ}

theorem ResponseTrace.vector {r : ℝ} (T : A.ResponseTrace data e R r)
    (u : IntrinsicH1 data (interior A.cut) A.compactInterior) :
    vectorOfClasses (fun i => T.graph u i.succ) =ᵐ[volume.restrict (openUpperHalfBall 0 0 r)]
      vectorOfClasses (fun i => T.innerGraph u i.succ) := by
  have sub : openUpperHalfBall 0 (0:SpatialPoint) r ⊆ openUpperHalfBall 0 0 R :=
    inter_subset_inter_left _ (ball_subset_ball T.sub)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (vectorOfClasses_ae (fun i => T.graph u i.succ)), vectorOfClasses_ae (fun i => T.innerGraph u i.succ),
    ae_all_iff.mpr (T.inner_eq u)] with x h k he
  rw [h,k]
  ext i
  exact (he i.succ).symm

variable [ConnectedSpace M]

theorem ResponseFace.equation (f : A.ResponseFace e a) (T : A.ResponseTrace data e R (a/4))
    (s : ℝ) (Z : A.Input) :
    let V := openUpperHalfBall 0 (0:SpatialPoint) (a/4)
    ∃ u : IntrinsicH1 data (interior A.cut) A.compactInterior,
      (T.graph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] (A.nextField s Z).val.val ∘ e.chart.symm ∧
      ∀ ψ : SpatialPoint → ℝ, IsTestFn V ψ →
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ x in V,
          A.faceMatrix e s Z x i j * T.innerGraph u i.succ x * partialD j ψ x) +
        (∫ x in V, inner ℝ (e.weightedDrift data (A.responseDrift s Z) x) (_root_.gradient ψ x)) =
        -(∫ x in V, e.weightedSource data (A.responseSource s Z) x * ψ x) := by
  intro V
  let d := dataAt data s
  let P := A.input s (A.scalar s Z).val Z.val.val
  let S := A.responseSource s Z
  let D := A.responseDrift s Z
  let N := IntrinsicFixedProfileSecondMap.boundaryLoadExtension d P.prescribed P.function P.scale P.hscale
    P.homotopy P.boundaryWeight P.switch
  let K := closedBall (0:SpatialPoint) (2*a) ∩ closedUpperHalfSpace 0
  let L := T.atParameter s
  have hv := (isOpen_openUpperHalfBall 0 (0:SpatialPoint) (a/4)).measurableSet
  have sub : V ⊆ K := smaller_upper (by linarith [f.pos])
  have hit : K ⊆ e.chart.target := inter_subset_left.trans f.target
  have sm : AEStronglyMeasurable (S ∘ e.chart.symm) (volume.restrict V) :=
    ((A.response_source_continuous s Z).comp (e.chart.continuousOn_symm.mono (sub.trans hit))
      (fun _ hx => f.upper hx)).aestronglyMeasurable hv
  obtain ⟨hc,est,u,eq,rep⟩ := (A.solve_spec s (A.decode Z)).second
  obtain ⟨coeff,ht,hw,form,_⟩ := IntrinsicFixedProfileWithin.exists_within_profile_coefficient_of_original
    d A.cut A.uniqueMDiff P.prescribed P.function P.scale P.hscale Z.val.regular
    (A.solve_spec s (A.decode Z)).regular est.coefficient est.tensor_eq est.weight_eq A.compactInterior
  have mat : ContinuousOn (e.weightedPrincipal d coeff.tensor coeff.weight) K := by
    rw [ht,hw]
    exact f.matrix_cont s Z
  refine ⟨u,T.value u _ rep,?_⟩
  intro ψ hψ
  have coord := e.measurable_weighted_drift_coordinate_equation d isOpen_interior A.compactInterior
    (fun x _ => A.geom.interior x) coeff V K hv (compact_upper _) sub hit mat L.innerGraph L.inner_deriv
    S sm D est.drift_regular N u (by
      intro test
      rw [form]
      exact eq test) ψ hψ (by
        rintro _ ⟨x,hx,rfl⟩
        exact f.upper (hψ.tsupport_subset hx))
  rw [ht,hw] at coord
  exact coord

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
