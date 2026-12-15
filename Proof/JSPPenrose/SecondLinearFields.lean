import JSPPenrose.SecondFluxSmooth
import JSPPenrose.LinearHolderCenter

/-! The positive matrix and the drift of the second equation, as functions of the coordinate and the first jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


def secondState (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) :=
  secondFluxStateMaps c data P.n P.positive ∘ fieldFluxState f z

def secondMatrix (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) : LinearField :=
  fun x => Elliptic.matrixCLM (P.secondState c f z x).1

def secondDrift (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ) (x : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (P.secondState c f z x).2

omit [T2Space M] in
theorem secondMatrix_positive (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) : PositiveFieldAt (P.secondMatrix c f z) x := by
  let A := (P.secondState c f z x).1
  have pd : A.PosDef := principal_state_pos c data P.n P.positive (fieldFluxState f z x) hx
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr pd.isHermitian,?_⟩
  intro v hv
  rw [real_inner_comm]
  change 0 < inner ℝ v (Elliptic.matrixCLM A v)
  rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
  apply pd.dotProduct_mulVec_pos
  intro h
  apply hv
  ext j
  exact congrFun h j

omit [T2Space M] in
theorem second_linear_flux (c : SmoothCoordinateChart M) (F Z : M → ℝ) (k : SpatialIndex)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    P.chartFlux c F Z k x =
      (P.secondMatrix c f z x (_root_.gradient z x) + P.secondDrift c f z x) k := by
  intro f z
  rw [P.chartFlux_eq c F Z k hx]
  let A := (P.secondState c f z x).1
  have pd : A.PosDef := principal_state_pos c data P.n P.positive (fieldFluxState f z x) hx
  have symm (i : SpatialIndex) : A i k = A k i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun pd.isHermitian k) i
  change (∑ i, A i k * partialDerivative i z x) + max (1-(0:ℝ)) 0 * (P.secondState c f z x).2 k =
    Elliptic.matrixCLM A (_root_.gradient z x) k + (P.secondState c f z x).2 k
  simp only [sub_zero,max_eq_left zero_le_one,one_mul,Elliptic.matrixCLM_apply,
    gradient_coordinate_apply,symm]

omit [T2Space M] in
theorem second_fields_holder (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ)
    (h0 : (0 : SpatialPoint) ∈ c.chart.target)
    (hf : FirstHolder (fderiv ℝ f)) (hz : FirstHolder z) :
    FirstHolder (P.secondMatrix c f z) ∧ FirstHolder (P.secondDrift c f z) := by
  have arg : FirstHolder (fieldFluxState f z) :=
    (firstHolder_of_C2 (u:=fun x => x) contDiffAt_id).pair (hz.pair hf)
  have reg : FirstHolder (P.secondState c f z) := arg.comp
    ((second_flux_state_contDiffAt c data P.n P.positive (fieldFluxState f z 0) h0).of_le (by simp))
  have cm : ContDiff ℝ 2 (fun u : CovariantTensor × CartesianPoint => Elliptic.matrixCLM u.1) :=
    RegularizedNorm.matrixOperatorMap.contDiff.comp contDiff_fst
  have cb : ContDiff ℝ 2 (fun u : CovariantTensor × CartesianPoint =>
      (WithLp.toLp 2 u.2 : SpatialPoint)) := PiLp.contDiff_toLp.comp contDiff_snd
  exact ⟨reg.comp cm.contDiffAt,reg.comp cb.contDiffAt⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
