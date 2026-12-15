import JSPPenrose.ResponseFace

/-! The value and generator derivatives of a localized Dirichlet solution on the inner half-ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseTraceMeas : MeasurableSpace M := borel M
local instance ResponseTraceBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet EllipticPdes.Embedding

structure ResponseTrace (d : SmoothInitialData M) (e : SmoothCoordinateChart M) (R r : ℝ) where
  sub : r ≤ R
  graph : IntrinsicH1 d (interior A.cut) A.compactInterior →L[ℝ] H1amb (openUpperHalfBall 0 (0:SpatialPoint) R)
  trace : ∀ u, graph u ∈ H01 (openUpperHalfBall 0 (0:SpatialPoint) R)
  value : ∀ (u : IntrinsicH1 d (interior A.cut) A.compactInterior) (Y : M → ℝ),
    (valueMap d A.compactInterior u : M → ℝ) =ᵐ[d.volume.restrict (interior A.cut)] Y →
    (graph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0:SpatialPoint) r)] Y ∘ e.chart.symm
  deriv : ∀ (g : EnergyGenerator d (interior A.cut) A.compactInterior) (i : SpatialIndex),
    (graph g i.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0:SpatialPoint) r)]
      partialD i ((EnergyGenerator.toSmooth d A.compactInterior g : M → ℝ) ∘ e.chart.symm)

variable {A} {d : SmoothInitialData M} {e : SmoothCoordinateChart M} {R r : ℝ}

def ResponseTrace.atParameter (T : A.ResponseTrace data e R r) (s : ℝ) :
    A.ResponseTrace (dataAt data s) e R r where
  sub := T.sub
  graph := T.graph
  trace := T.trace
  value := T.value
  deriv := T.deriv

def ResponseTrace.innerGraph (T : A.ResponseTrace d e R r) :
    IntrinsicH1 d (interior A.cut) A.compactInterior →L[ℝ] H1amb (openUpperHalfBall 0 (0:SpatialPoint) r) :=
  (restrictGraph _ _ (isOpen_openUpperHalfBall _ _ _).measurableSet).comp T.graph

theorem ResponseTrace.inner_eq (T : A.ResponseTrace d e R r)
    (u : IntrinsicH1 d (interior A.cut) A.compactInterior) (i : Fin 4) :
    (T.innerGraph u i : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0:SpatialPoint) r)] T.graph u i :=
  restrictGraph_ae (isOpen_openUpperHalfBall _ _ _).measurableSet
    (isOpen_openUpperHalfBall _ _ _).measurableSet
    (inter_subset_inter_left _ (ball_subset_ball T.sub)) (T.graph u) i

theorem ResponseTrace.inner_deriv (T : A.ResponseTrace d e R r)
    (g : EnergyGenerator d (interior A.cut) A.compactInterior) (i : SpatialIndex) :
    (T.innerGraph g i.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0:SpatialPoint) r)]
      partialD i ((EnergyGenerator.toSmooth d A.compactInterior g : M → ℝ) ∘ e.chart.symm) :=
  (T.inner_eq g i.succ).trans (T.deriv g i)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
