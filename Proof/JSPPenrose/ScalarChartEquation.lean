import JSPPenrose.JointFieldJet
import JSPPenrose.JointCapillaryData

/-! The varying first fields satisfy the exact coordinate equation and have continuous contracted Hessian on every interior patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarChartEquationMeas : MeasurableSpace M := borel M
local instance ScalarChartEquationBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CoupledWarp CompactFlatHessian
open scoped Matrix.Norms.Elementwise
variable [ConnectedSpace M]

def chartScalar (e : SmoothCoordinateChart M) (i : ℝ × A.Input) :=
  (A.scalar i.1 i.2).val ∘ e.chart.symm

def chartPrescription (e : SmoothCoordinateChart M) (i : ℝ × A.Input) :=
  i.2.val.val ∘ e.chart.symm

omit [ConnectedSpace M] in
theorem cut_jet_continuous (e : SmoothCoordinateChart M) {D : Set SpatialPoint}
    (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut)
    (f : ℝ × A.Input → A.Field) (hf : Continuous f) :
    ContinuousOn (fun z : (ℝ × A.Input) × SpatialPoint =>
      A.chartFieldJet e (f z.1) z.2) (univ ×ˢ D) := by
  let P (z : (ℝ × A.Input) × SpatialPoint) := (f z.1,z.2)
  have hP : Continuous P := (hf.comp continuous_fst).prodMk continuous_snd
  have ht' : MapsTo P (univ ×ˢ D) (univ ×ˢ D) := fun _ hz => ⟨mem_univ _,hz.2⟩
  simpa only [Function.comp_def,P,Function.uncurry] using!
    (A.continuous_chartFieldJet e hc ht hi).comp hP.continuousOn ht'

theorem chart_scalar_regular (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {x : SpatialPoint} (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut) :
    ContDiffAt ℝ 2 (A.chartScalar e i) x :=
  e.scalar_contDiffAt_of_contMDiffAt_two _ ht
    ((A.solve_spec i.1 (A.decode i.2)).regular.contMDiffAt (mem_interior_iff_mem_nhds.mp hi))

def chartPrincipal (e : SmoothCoordinateChart M) (i : ℝ × A.Input) :=
  capillaryPrincipal A.n A.positive (e.metricInCoordinates data)
    (A.chartPrescription e i) (A.chartScalar e i)

theorem chart_scalar_contraction (e : SmoothCoordinateChart M) (i : ℝ × A.Input)
    {x : SpatialPoint} (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut) :
    weakPrincipalValue (A.chartPrincipal e i) (classicalSecond (A.chartScalar e i)) x =
    capillaryLower (e.metricInCoordinates data) (e.tensorInCoordinates (dataAt data i.1))
      (A.chartPrincipal e i) (A.chartScalar e i)
      (capillaryWeight A.n A.positive (e.metricInCoordinates data)
        (A.chartPrescription e i) (A.chartScalar e i) x) A.τ x := by
  obtain ⟨h,prop⟩ := (A.solve_spec i.1 (A.decode i.2)).classicalFirst e
  obtain ⟨_,hh,he⟩ := prop x ht hi
  rw [zero_mul,add_zero] at he
  exact capillary_contraction A.n A.positive _ _ (A.chartPrescription e i)
    (A.chartScalar e i) h x A.τ (e.metricInCoordinates_posDef data ht)
    (A.chart_scalar_regular e i ht hi) hh he

theorem chart_scalar_data (e : SmoothCoordinateChart M) {D : Set SpatialPoint}
    (hc : IsCompact D) (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut) :
    let S : Set ((ℝ × A.Input) × SpatialPoint) := univ ×ˢ D
    ContinuousOn (Function.uncurry (A.chartScalar e)) S ∧
    (∀ k, ContinuousOn (fun z => _root_.gradient (A.chartScalar e z.1) z.2 k) S) ∧
    (∀ k l, ContinuousOn (fun z => A.chartPrincipal e z.1 z.2 k l) S) ∧
    ContinuousOn (fun z => weakPrincipalValue (A.chartPrincipal e z.1)
      (classicalSecond (A.chartScalar e z.1)) z.2) S := by
  let S : Set ((ℝ × A.Input) × SpatialPoint) := univ ×ˢ D
  have U := A.cut_jet_continuous e hc ht hi _ A.continuous_scalar
  have Z := A.cut_jet_continuous e hc ht hi (fun i => i.2.val)
    (continuous_subtype_val.comp continuous_snd)
  have hu : ContinuousOn (Function.uncurry (A.chartScalar e)) S := U.fst
  have hz : ContinuousOn (Function.uncurry (A.chartPrescription e)) S := Z.fst
  have hd : ContinuousOn (fun z : (ℝ × A.Input) × SpatialPoint =>
      _root_.gradient (A.chartScalar e z.1) z.2) S := U.snd
  let K (i : ℝ × A.Input) := e.tensorInCoordinates (dataAt data i.1)
  have hk (k l : SpatialIndex) : ContinuousOn (fun z : (ℝ × A.Input) × SpatialPoint =>
      K z.1 z.2 k l) S := by
    have cont : ContinuousOn (e.tensorInCoordinates data) D := fun x hx =>
      (e.tensorInCoordinates_contDiffAt data (ht hx)).continuousAt.continuousWithinAt
    have entry := continuousOn_pi.mp (continuousOn_pi.mp cont k) l
    have ke (j : ℝ × A.Input) (x : SpatialPoint) : K j x k l =
        tensorFactor j.1 * e.tensorInCoordinates data x k l := by
      change tensorFactor j.1 * e.tensorInCoordinates data x k l + 0 * _ = _
      rw [zero_mul,add_zero]
    simp_rw [ke]
    have ce : Continuous (fun z : (ℝ × A.Input) × SpatialPoint => tensorFactor z.1.1) :=
      tensorFactor_continuous.comp (continuous_fst.comp continuous_fst)
    exact ce.continuousOn.mul (entry.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  have both := joint_capillary_data A.n A.positive A.τ D (e.metricInCoordinates data)
    K (A.chartPrescription e) (A.chartScalar e)
    (fun _ hx => e.metricInCoordinates_contDiffAt data (ht hx))
    (fun _ hx => e.metricInCoordinates_posDef data (ht hx)) hk hz hu hd
    (fun j _ hx => A.chart_scalar_contraction e j (ht hx) (hi _ hx))
  refine ⟨hu,?_,both⟩
  intro k
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
