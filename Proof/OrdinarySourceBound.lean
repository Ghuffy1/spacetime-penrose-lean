module

public import PowerFreezing
import all ProfileEstimates.UniformProfileRegularity

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open CompactFlatHessian EllipticPdes.Sobolev EllipticPdes.Regularity
open CoupledWarp ClosedFloorEstimates SmoothCoordinateChart FixedProfileJet Matrix MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Bound the actual ordinary-coordinate source linearly in the size of the
capillary forcing, extrinsic tensor and Christoffel symbols. All constants
are independent of the derivatives of the second field. -/
theorem uniform_ordinary_source_of_geometry (scale floor ceiling m D : ℝ) (hs : 0 < scale)
    (hm : 0 ≤ m) (hD : 0 ≤ D) :
    ∃ C ≥ (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (f Z : SpatialPoint → ℝ) (K : TensorField) (a τ h : ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      |a| ≤ 1 → 0 ≤ h → (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ m) →
      (∀ i k, |K y i k| ≤ h) → floor ≤ c.profileHeightInChart data scale hs Z f y →
      Z y ≤ ceiling → |τ*f y| ≤ h → (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) →
      (∀ k, |(fderiv ℝ f y) (spatialDirection k)| ≤ D) →
      |ordinarySource c data scale τ a hs Z f K y| ≤ C*h := by
  obtain ⟨_,_,b₀,hb₀,hw⟩ := uniform_first_trace_weights scale floor ceiling hs
  refine ⟨(1+9*m)/b₀+27*m*D,by positivity,?_⟩
  intro c data f Z K a τ h y hy ha hh hg hK hf hz hc hΓ hder
  let g := (c.metricInCoordinates data y)⁻¹
  let j := joinChartJet (c.metricInCoordinates data) f Z y
  let b := fluxWeight g scale hs j
  let A := chartHeightAxial c data scale hs Z f y
  have hcoord := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : c.profileHeightInChart data scale hs Z f y = height g scale hs j := by
    unfold profileHeightInChart height; rw [hcoord]; rfl
  have hA : A = tracePrincipal g scale hs j := chart_axial_eq_trace_principal c data scale hs f Z y hy
  have hb : b₀ ≤ b := (hw g j (hf.trans_eq ht) hz).2.2
  have hKtr : |chartTensorTrace c data scale hs Z f K y| ≤ 9*m*h := by
    change |∑ i, ∑ k, A i k*K y i k| ≤ _
    rw [hA]
    exact trace_principal_tensor_bound (c.metricInCoordinates_posDef data hy).inv scale hs j (K y) m h hm hg hK
  have hforce : |chartNormalizedFirstForcing c data scale τ a hs f Z K y| ≤ ((1+9*m)/b₀)*h := by
    change |(τ*f y-a*chartTensorTrace c data scale hs Z f K y)/
      (profileLapse scale (c.profileHeightInChart data scale hs Z f y)/Real.sqrt
        (1+(profileLapse scale (c.profileHeightInChart data scale hs Z f y))^2*c.profileSlopeSquareInChart data f y))| ≤ _
    rw [ht,hcoord]
    change |(τ*f y-a*chartTensorTrace c data scale hs Z f K y)/b| ≤ _
    rw [abs_div,abs_of_nonneg (hb₀.le.trans hb)]
    calc
      _ ≤ (h+9*m*h)/b₀ := by
        apply div_le_div₀ (by positivity) _ hb₀ hb
        exact (abs_sub _ _).trans (add_le_add hc (by
          rw [abs_mul]; simpa only [one_mul] using mul_le_mul ha hKtr (abs_nonneg _) zero_le_one))
      _ = _ := by ring
  let E : CovariantTensor := fun i j => ∑ k, coordinateChristoffel (c.metricInCoordinates data) y k i j *
      (fderiv ℝ f y) (spatialDirection k)
  have hE (i j : SpatialIndex) : |E i j| ≤ 3*h*D := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : SpatialIndex, h*D := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hΓ k i j) (hder k) (abs_nonneg _) hh
      _ = _ := by simp; ring
  have hC : |matrixContraction A E| ≤ 9*m*(3*h*D) := by
    change |∑ i, ∑ k, A i k*E i k| ≤ _
    rw [hA]
    exact trace_principal_tensor_bound (c.metricInCoordinates_posDef data hy).inv scale hs j E m (3*h*D) hm hg hE
  change |-chartNormalizedFirstForcing c data scale τ a hs f Z K y - matrixContraction A E| ≤ _
  calc
    _ ≤ |chartNormalizedFirstForcing c data scale τ a hs f Z K y|+|matrixContraction A E| := by
      simpa only [abs_neg] using abs_sub (-chartNormalizedFirstForcing c data scale τ a hs f Z K y) (matrixContraction A E)
    _ ≤ ((1+9*m)/b₀)*h+9*m*(3*h*D) := add_le_add hforce hC
    _ = _ := by ring

end JSPPenrose.FixedAxisFreezing
