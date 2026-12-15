import JSPPenrose.ResponseFaceEquation
import JSPPenrose.OddScaledGraph

/-! The pulled-back Dirichlet response has the localized strong load in the weak equation on its upper half-ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceGraphMeas : MeasurableSpace M := borel M
local instance ResponseFaceGraphBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet EllipticPdes.Embedding
open CompactFlatHessian NonlinearEvans
variable {A} {e : SmoothCoordinateChart M} {a R : ℝ} [ConnectedSpace M]

theorem ResponseFace.graph (f : A.ResponseFace e a) (T : A.ResponseTrace data e R (a/4))
    (s : ℝ) (Z : A.Input) {ell M₀ : ℝ} {K α : ℝ≥0} (ha : 0 < α)
    (mat : ChartMatrixBounds (openUpperHalfBall 0 0 (a/4)) (A.faceMatrix e s Z) ell M₀ K α) :
    Nonempty (UpperResponseGraph 0 R (a/4) ((A.nextField s Z).val.val ∘ e.chart.symm)
      (A.faceMatrix e s Z) ((openUpperHalfBall 0 0 (a/4)).indicator (A.coordinateResponse e s Z))) := by
  let V := openUpperHalfBall 0 (0:SpatialPoint) (a/4)
  let P := A.faceMatrix e s Z
  let S := e.weightedSource data (A.responseSource s Z)
  let D := e.weightedDrift data (A.responseDrift s Z)
  have hv : MeasurableSet V := (isOpen_openUpperHalfBall _ _ _).measurableSet
  obtain ⟨u,val,bal⟩ := f.equation T s Z
  have hS := f.source_mem s Z
  obtain ⟨hD,parts⟩ := f.drift s Z
  have same : A.coordinateResponse e s Z =ᵐ[volume.restrict V] V.indicator (A.coordinateResponse e s Z) := by
    filter_upwards [ae_restrict_mem hv] with x hx
    exact (indicator_of_mem hx _).symm
  have mem : MemLp (A.coordinateResponse e s Z) 2 (volume.restrict V) := hS.sub hD
  refine ⟨⟨T.graph u,T.trace u,val,mem.ae_eq same,?_⟩⟩
  intro ψ hψ
  let g := T.innerGraph u
  have w := bal ψ hψ
  have pair := matrix_gradient_pairing_integral V g P
    ((ae_restrict_mem hv).mono fun _ hx => mat.symmetry hx)
    ((mat.holder.continuousOn ha).aestronglyMeasurable hv) M₀
    ((ae_restrict_mem hv).mono fun _ hx => mat.norm _ hx) ψ hψ
  have h₁ : Integrable (fun x => S x * ψ x) (volume.restrict V) := hS.integrable_mul hψ.memLp
  have h₂ : Integrable (fun x => interiorDriftDivergence D x * ψ x) (volume.restrict V) :=
    hD.integrable_mul hψ.memLp
  have weak : (∫ x in V, inner ℝ (Elliptic.matrixCLM (P x) (vectorOfClasses (fun i => g i.succ) x))
      (_root_.gradient ψ x)) = -(∫ x in V, (S x - interiorDriftDivergence D x) * ψ x) := by
    simp_rw [sub_mul]
    rw [integral_sub h₁ h₂]
    change (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∫ x in V,
        P x i j * g i.succ x * partialD j ψ x) +
      (∫ x in V, inner ℝ (D x) (_root_.gradient ψ x)) = -(∫ x in V, S x * ψ x) at w
    rw [pair] at w
    have h : (∫ x in V, inner ℝ (D x) (_root_.gradient ψ x)) =
      -(∫ x in V, interiorDriftDivergence D x * ψ x) := parts ψ hψ
    linarith only [w,h]
  refine Eq.trans ?_ (weak.trans ?_)
  · apply integral_congr_ae
    filter_upwards [T.vector u] with x he
    rw [he]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [same] with x he
  exact congrArg (fun v => v * ψ x) he

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
