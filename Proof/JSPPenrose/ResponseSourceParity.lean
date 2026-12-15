import JSPPenrose.OddFirstField
import JSPPenrose.ReflectionJet

/-! The frozen bulk source is even, including all curvature, capillarity, weight and penalty terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseSourceParityMeas : MeasurableSpace M := borel M
local instance ResponseSourceParityBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open IntrinsicFixedProfileSecondMap CompactFlatHessian
open scoped Matrix.Norms.Elementwise

omit [T2Space M] in
theorem load_on_coordinates (e : SmoothCoordinateChart M) (x : SpatialPoint) (hx : x ∈ e.chart.target)
    (s : ℝ) (j : FixedProfileJet.Input) :
    let p := e.chart.symm x
    let w := twoEndWeight A.c A.b (max 1 (max A.r₁ A.r₂))
    A.loadOnJet e p (s,j) =
      FixedProfileJet.scalarLoad (e.metricInCoordinates data x)⁻¹ (tensorFactor s • e.tensorInCoordinates data x)
        A.n A.positive s A.δ A.τ A.ε A.size (A.κ*w 4 p) (w 4 p) (w (2*A.β) p) A.penalty j := by
  intro p w
  have hg : data.frameGram e.coordinateVector p = e.metricInCoordinates data x := by
    ext i j
    simp only [SmoothInitialData.frameGram,p,e.coordinateVector_in_chart _ hx]
    rfl
  have hk : tensorFrame e.coordinateVector data.secondFundamentalForm p = e.tensorInCoordinates data x := by
    ext i j
    simp only [tensorFrame,p,e.coordinateVector_in_chart _ hx]
    rfl
  unfold loadOnJet
  simp only [hg,hk,zero_smul,add_zero]
  rfl

variable [ConnectedSpace M]

theorem scalar_state_reflected (R : SheetReflection data) (h : A.Paired R)
    (i : ℝ × A.Input) (hz : i.2 ∈ A.evenInputs R.map)
    (e : SmoothCoordinateChart M) (x : SpatialPoint) (ht : x ∈ e.chart.target)
    (hi : e.chart.symm x ∈ interior A.cut) :
    A.scalarState (R.atlas e) i ((R.atlas e).chart.symm x) =
      reflectedJet (A.scalarState e i (e.chart.symm x)) := by
  have he : x ∈ (R.atlas e).chart.target := by rwa [R.atlas_target]
  have hh : (R.atlas e).chart.symm x ∈ interior A.cut := by
    change e.chart.symm x ∈ R.map ⁻¹' interior A.cut
    rwa [A.paired_interior R h]
  have z : A.chartPrescription (R.atlas e) i = A.chartPrescription e i := by
    funext y
    exact hz (e.chart.symm y)
  have f : A.chartScalar (R.atlas e) i = fun y => -A.chartScalar e i y := by
    funext y
    exact A.odd_scalar R h i.1 i.2 hz _
  have met : (R.atlas e).metricInCoordinates data =ᶠ[𝓝 x] e.metricInCoordinates data := by
    filter_upwards [e.chart.open_target.mem_nhds ht] with y hy
    exact R.atlas_metric e hy
  rw [A.scalar_state_coordinates _ _ he hh,A.scalar_state_coordinates _ _ ht hi,z,f,
    SheetReflection.mirror_hessian met]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  change (_root_.gradient (fun y => -A.chartScalar e i y) x).ofLp =
    -(_root_.gradient (A.chartScalar e i) x).ofLp
  funext k
  change _root_.gradient (fun y => -A.chartScalar e i y) x k =
    -_root_.gradient (A.chartScalar e i) x k
  rw [gradient_coordinate_apply,gradient_coordinate_apply,partialDerivative_neg]

theorem response_source_even (R : SheetReflection data) (h : A.Paired R)
    (s : ℝ) (Z : A.Input) (hz : Z ∈ A.evenInputs R.map) (p : M) (hp : p ∈ interior A.cut) :
    A.responseSource s Z (R.map p) = A.responseSource s Z p := by
  let e := interiorSmoothCoordinateChart p
  have he : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (A.geom.interior p)
  let x := e.chart p
  have eq : e.chart.symm x = p := e.chart.left_inv he
  have ht : x ∈ e.chart.target := e.chart.map_source he
  have hu : x ∈ (R.atlas e).chart.target := by rwa [R.atlas_target]
  have hh : R.map p ∈ interior A.cut := by
    change p ∈ R.map ⁻¹' interior A.cut
    rwa [A.paired_interior R h]
  let i := (s,Z)
  rw [A.scalar_state_formula (R.atlas e) i ((R.atlas_source e _).mpr he) hh,
    A.scalar_state_formula e i he hp,← eq]
  change A.loadOnJet (R.atlas e) ((R.atlas e).chart.symm x)
      (s,A.scalarState (R.atlas e) i ((R.atlas e).chart.symm x)) =
    A.loadOnJet e (e.chart.symm x) (s,A.scalarState e i (e.chart.symm x))
  rw [A.scalar_state_reflected R h i hz e x ht (eq ▸ hp),
    A.load_on_coordinates _ _ hu,A.load_on_coordinates _ _ ht]
  simp only [R.atlas_metric e ht,R.atlas_tensor e ht,R.atlas_inverse,
    A.paired_weights R h,smul_neg,reflected_scalar_load]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
