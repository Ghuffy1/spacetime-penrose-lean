module
public import SlopeSwitching
import all ProfileEstimates.UniformProfileRegularity

/-! Physical slope and dilation budgets for the interior dichotomy. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set SmoothCoordinateChart FixedProfileJet CoupledWarp ClosedFloorEstimates
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- One slope cap covers the entire family at the initial scale in each chart. -/
theorem chart_metric_slope_bound_of_floor (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ m > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (Z f : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      c.profileSlopeSquareInChart data f y ≤ m^2 := by
  let m := Real.exp (4*(ceiling-floor))/profileLapse scale floor
  have hm : 0 < m := div_pos (Real.exp_pos _) (profileLapse_pos _ _)
  refine ⟨m,hm,?_⟩
  intro c data Z f y hy hfl hce
  let g := (c.metricInCoordinates data y)⁻¹
  let jet := joinChartJet (c.metricInCoordinates data) f Z y
  have hcoord := chart_slope_eq_coordinate_jet c data f Z y hy
  have ht : c.profileHeightInChart data scale hs Z f y = height g scale hs jet := by
    unfold profileHeightInChart height
    rw [hcoord]
    rfl
  have hb := slope_le_of_prescribed_ceiling g scale floor ceiling hs jet (hfl.trans_eq ht) hce
  rw [←hcoord] at hb
  simpa only [Real.sq_sqrt (c.profileSlopeSquareInChart_nonneg data f hy)] using
    (sq_le_sq₀ (Real.sqrt_nonneg _) hm.le).mpr hb

/-- A fixed strict decrease of the squared slope pays for a positive power
of the radius. Choosing the exponent at most 1/2 also preserves the drift
budget after division by the squared slope. -/
theorem exponent_for_squared_slope_drop {k β γ : ℝ} (hk : 0 < k) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ α > (0:ℝ), α ≤ β ∧ 2*α ≤ 1 ∧ 1-γ ≤ (k^α)^2 := by
  have hc : ContinuousAt (fun a : ℝ => (k^a)^2) 0 := (Real.continuousAt_const_rpow hk.ne').pow 2
  have hzero : 1-γ < (k^(0:ℝ))^2 := by rw [Real.rpow_zero,one_pow]; linarith
  have hnb : {a : ℝ | 1-γ < (k^a)^2} ∈ 𝓝 0 := hc (Ioi_mem_nhds hzero)
  obtain ⟨e,he,heB⟩ := Metric.mem_nhds_iff.mp hnb
  let α := min (e/2) (min β (1/2))
  have hα : 0 < α := lt_min (half_pos he) (lt_min hβ (by norm_num))
  have hαβ : α ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hαhalf : α ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hαe : α < e := (min_le_left _ _).trans_lt (half_lt_self he)
  have hmem : α ∈ ball 0 e := by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hα] using hαe
  exact ⟨α,hα,hαβ,by linarith,(heB hmem).le⟩

/-- The first-order drift and the zeroth-order Bochner error, after normalization
by the squared slope, stay small on all subballs if they are small at the outer
radius. The scalar source has the corresponding bound with one slope factor. -/
theorem forcing_budgets_on_subballs {R s L h D F δ α : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hsR : s ≤ R) (hL : 0 ≤ L)
    (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hα : 2*α ≤ 1) (hα₁ : α ≤ 1)
    (hload : R*h ≤ δ*(L*R^α)) (hdrift : R*D ≤ δ*(L*R^α)^2)
    (hboch : R^2*F ≤ δ*(L*R^α)^2) :
    s*h ≤ δ*(L*s^α) ∧ s*D ≤ δ*(L*s^α)^2 ∧ s^2*F ≤ δ*(L*s^α)^2 := by
  have hsquare (r : ℝ) (hr : 0 < r) : δ*(L*r^α)^2 = (δ*L^2)*r^(2*α) := by
    rw [show 2*α=α+α by ring,Real.rpow_add hr]
    ring
  rw [hsquare R hR] at hdrift hboch
  rw [hsquare s hs]
  have hsup : 0 ≤ δ*L^2 := mul_nonneg hδ (sq_nonneg _)
  refine ⟨?_,linear_force_below_power_budget hs hR hsR hsup hα hdrift,?_⟩
  · simpa only [mul_assoc] using linear_force_below_power_budget hs hR hsR (mul_nonneg hδ hL)
      hα₁ (hload.trans_eq (mul_assoc _ _ _).symm)
  · have ht := linear_force_below_power_budget hs hR hsR hsup hα
      (h:=R*F) (show R*(R*F) ≤ (δ*L^2)*R^(2*α) by convert hboch using 1; ring)
    calc s^2*F = s*(s*F) := by ring
         _ ≤ s*(R*F) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsR hF) hs.le
         _ ≤ _ := ht

end JSPPenrose.FixedAxisFreezing
