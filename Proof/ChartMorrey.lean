module

public import OrdinarySourceBound
public import AffineRemainderHessianEnergy
import all Freezing.FromValues
import all ProfileEstimates.UniformProfileRegularity

/-! Interior Morrey energy for the first graph equation at the physical height floor. -/

@[expose] public section
noncomputable section

namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- An explicit ellipticity constant for the actual coordinate trace equation, uniform over
both profiles. Only their height floor and scalar ceiling enter this bound. -/
theorem chart_axial_lower_of_floor
    (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ lower > (0 : ℝ), lower ≤ 1 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      lower ≤ axialCoefficient c data scale hs Z f y := by
  let E := Real.exp (8 * (ceiling - floor))
  have hE : 0 < E := Real.exp_pos _
  let lower := min 1 (4 / ((4 + scale) * E))
  refine ⟨lower, lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro c data Z f y hy hfloor hceil
  let g := (c.metricInCoordinates data y)⁻¹
  let jet := joinChartJet (c.metricInCoordinates data) f Z y
  let t := c.profileHeightInChart data scale hs Z f y
  let q := c.profileSlopeSquareInChart data f y
  let l := profileLapse scale t
  let p := profileSlope scale t
  have hq : 0 ≤ q := c.profileSlopeSquareInChart_nonneg data f hy
  have hl : 0 < l := profileLapse_pos _ _
  obtain ⟨hp, hps⟩ := profileSlope_bounds hs.le t
  change 0 ≤ p at hp
  change p ≤ scale at hps
  have hcoord := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : t = height g scale hs jet := by
    unfold t profileHeightInChart height
    rw [hcoord]
    rfl
  have hden : denominator g scale hs jet = 1 + l ^ 2 * q := by
    change 1 + profileLapse scale (height g scale hs jet) ^ 2 * slopeNormSq g jet = _
    rw [← ht, ← hcoord]
  have hlog := height_eq_residual g scale hs jet
  change height g scale hs jet + Real.log (denominator g scale hs jet) / 8 = Z y at hlog
  rw [← ht, hden] at hlog
  change floor ≤ t at hfloor
  have hpos : 0 < 1 + l ^ 2 * q := by positivity
  have hD : 1 + l ^ 2 * q ≤ E :=
    (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hd : 0 < 4 + (p + 4) * l ^ 2 * q := by positivity
  have hupper : 4 + (p + 4) * l ^ 2 * q ≤ (4 + scale) * E := by
    calc
      _ ≤ (4 + scale) * (1 + l ^ 2 * q) := by
        nlinarith only [hs.le, mul_nonneg (sub_nonneg.mpr hps) (mul_nonneg (sq_nonneg l) hq)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hid : axialCoefficient c data scale hs Z f y = 4 / (4 + (p + 4) * l ^ 2 * q) := by
    change (4 / ((p + 4) * l ^ 2)) / (4 / ((p + 4) * l ^ 2) + q) = _
    have hb : 0 < 4 / ((p + 4) * l ^ 2) := by positivity
    field_simp [hd.ne', (add_pos_of_pos_of_nonneg hb hq).ne',
      (by positivity : 0 < (p + 4) * l ^ 2).ne']
  rw [hid]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) hd hupper)

/-- The closed height floor and value ceiling also bound the Euclidean coordinate
derivatives of the first field on a normalized metric patch. -/
theorem chart_gradient_bound_of_floor
    (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ bound ≥ (0 : ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ 1 / 2 →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      ‖gradient f y‖ ≤ bound := by
  let S := Real.exp (4 * (ceiling - floor)) / profileLapse scale floor
  have hS : 0 < S := div_pos (Real.exp_pos _) (profileLapse_pos _ _)
  refine ⟨2 * S, by positivity, ?_⟩
  intro c data Z f y hy hnear hfloor hceil
  let g := (c.metricInCoordinates data y)⁻¹
  let A := Elliptic.matrixCLM g
  let v := gradient f y
  let jet := joinChartJet (c.metricInCoordinates data) f Z y
  have hcoord := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : c.profileHeightInChart data scale hs Z f y = height g scale hs jet := by
    unfold profileHeightInChart height
    rw [hcoord]
    rfl
  have hq := slope_le_of_prescribed_ceiling g scale floor ceiling hs jet (hfloor.trans_eq ht) hceil
  rw [← hcoord] at hq
  change Real.sqrt (inner ℝ v (A v)) ≤ S at hq
  have nonneg : 0 ≤ inner ℝ v (A v) := c.profileSlopeSquareInChart_nonneg data f hy
  have hqs : inner ℝ v (A v) ≤ S ^ 2 := by
    simpa only [Real.sq_sqrt nonneg] using (sq_le_sq₀ (Real.sqrt_nonneg _) hS.le).mpr hq
  have hrelative : |inner ℝ v (A v) - ‖v‖ ^ 2| ≤ (1/2) * ‖v‖ ^ 2 := by
    rw [show inner ℝ v (A v) - ‖v‖^2 = inner ℝ v ((A - 1) v) by simp [inner_sub_right]]
    calc _ ≤ ‖v‖ * ‖(A - 1) v‖ := abs_real_inner_le_norm _ _
         _ ≤ ‖v‖ * (‖A - 1‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((A-1).le_opNorm _) (norm_nonneg _)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hnear (sq_nonneg ‖v‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (by nlinarith only [(abs_le.mp hrelative).1, hqs, sq_nonneg S])

theorem chart_slope_bound_of_floor
    (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ bound ≥ (0 : ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ 1 / 2 →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      ∀ i, |(fderiv ℝ f y) (spatialDirection i)| ≤ bound := by
  obtain ⟨bound,hbound,hgrad⟩ := chart_gradient_bound_of_floor (M:=M) scale floor ceiling hs
  refine ⟨bound,hbound,?_⟩
  intro c data Z f y hy hnear hfloor hceil i
  rw [← inner_gradient_left]
  exact (abs_real_inner_le_norm _ _).trans
    (by simpa [spatialDirection] using hgrad c data Z f y hy hnear hfloor hceil)

/-- On normalized interior coordinates the actual axial operator is Cordes-elliptic,
and its ordinary source is controlled by the sizes of the geometric and capillary
forcing. Neither constant uses a derivative of the prescribed scalar. -/
theorem chart_cordes_bounds_of_floor
    (scale floor ceiling matrixBound : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ distortion > (0 : ℝ), ∃ defect ≥ (0 : ℝ), defect < 1 ∧
    ∃ forcing ≥ (0 : ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (K : TensorField) (a τ h : ℝ) (y : SpatialPoint),
      y ∈ c.chart.target → |a| ≤ 1 → 0 ≤ h →
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion →
      (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      (∀ i j, |K y i j| ≤ h) → |τ * f y| ≤ h →
      (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) →
      let A := chartHeightAxial c data scale hs Z f y
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (A i j - (1 : CovariantTensor) i j)^2) ≤ defect^2 ∧
      (∀ i j, |A i j| ≤ matrixBound) ∧ |ordinarySource c data scale τ a hs Z f K y| ≤ forcing*h := by
  obtain ⟨lower,hlower,hone,hax⟩ := chart_axial_lower_of_floor (M := M) scale floor ceiling hs
  obtain ⟨slope,hslope,hder⟩ := chart_slope_bound_of_floor (M := M) scale floor ceiling hs
  obtain ⟨forcing,hforcing,hsrc⟩ := uniform_ordinary_source_of_geometry (M := M)
    scale floor ceiling matrixBound slope hs hM hslope
  refine ⟨lower / 54, by positivity, 1-lower/2, by linarith, by linarith, forcing, hforcing, ?_⟩
  intro c data Z f K a τ h y hy ha hh hnear hdiag hf hz hK hcap hconnection A
  obtain ⟨_,hupper,hfactor⟩ := chart_axial_factorization c data scale hs Z f y hy
  have hfloorAx := hax c data Z f y hy hf hz
  refine ⟨?_, ?_, hsrc c data f Z K a τ h y hy ha hh hdiag hK hf hz hcap hconnection
    (hder c data Z f y hy (hnear.trans (by linarith)) hf hz)⟩
  · change (∑ i, ∑ j, ((fun i j => chartHeightAxial c data scale hs Z f y i j) i j -
        (1 : CovariantTensor) i j)^2) ≤ _
    simp_rw [hfactor]
    exact metric_axial_cordes_defect_le _ _ lower hlower hfloorAx hupper _ (lower/54)
      (by positivity) le_rfl hnear
  · intro i j
    change |chartHeightAxial c data scale hs Z f y i j| ≤ _
    rw [congrFun (congrFun (chart_axial_eq_trace_principal c data scale hs f Z y hy) i) j]
    exact trace_principal_entry_bound (c.metricInCoordinates_posDef data hy).inv
      scale hs _ matrixBound hM hdiag i j


end JSPPenrose.FixedAxisFreezing
