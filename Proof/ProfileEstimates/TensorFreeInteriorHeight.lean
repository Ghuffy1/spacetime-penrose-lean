module

public import ProfileEstimates.InteriorCapillaryDivergence
public import ProfileEstimates.InteriorBochnerCoercivity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Filter Set Matrix Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem tensor_free_interior_load (scale : ℝ) (hs : 0 < scale) (j : Input)
    (haxis : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) (hsym : ∀ i k, j.2.2.2 i k = j.2.2.2 k i)
    (hcritical : heightCovector 1 scale hs j = 0)
    (s δ τ ε size ρ P₀ P₁ Ric : ℝ) (hp : s < 4) (hδ : δ ≤ 1/2) (hτ : 0 ≤ τ)
    (penalty : ℝ → ℝ) (hpen : penalty 0 = 1) (hfloor : height 1 scale hs j = -ε)
    (hρ : ρ < size * P₀) :
    let F := traceValue 1 0 scale hs j
    let h := sumTensor 1 0 scale hs j
    let w := slopeVector 1 scale hs j
    let d := (denominator 1 scale hs j)⁻¹
    profileSlope scale (-ε) * F^2 / 24 - Ric ≤ min 1 (4-s) * size * P₁ →
    scalarLoad 1 0 scale hs s δ τ ε size ρ P₀ P₁ penalty j <
      conformalWeight 1 scale hs j * (criticalBochnerTensor h w F + (1-d)*Ric +
        τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)) := by
  intro F h w d hcurv
  let p := profileSlope scale (height 1 scale hs j)
  let Q := quadratic 1 0 scale hs j
  let η := min 1 (4-s)
  let cap := τ*profileCapillarySlope scale (height 1 scale hs j) (slopeNormSq 1 j)
  have hS (i k : SpatialIndex) : h i k = h k i := by simp [h,sumTensor,hsym i k]
  have hB := orthonormal_critical_bochner_lower 0 scale hs j haxis hS hcritical
  change Q / 2 - p*(1-d)*F^2/24 ≤ criticalBochnerTensor h w F at hB
  have hQ : 0 ≤ Q := by
    refine le_trans ?_ (orthonormal_axial_quadratic_controls_height 0 scale hs j haxis (by simp) hsym)
    have hd := inv_pos.mpr (denominator_pos 1 scale hs j); positivity
  have hcap : 0 ≤ cap := mul_nonneg hτ
    (div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _))
  have hη : 0 < η := lt_min one_pos (sub_pos.mpr hp)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηδ : η*δ ≤ 1/2 := (mul_le_mul_of_nonneg_left hδ hη.le).trans (by linarith only [hη₁])
  have hd : 0 ≤ 1-d := by
    rw [← orthonormal_axial_slope_square scale hs j haxis]; exact sq_nonneg _
  have he : p*F^2/24-Ric ≤ η*size*P₁ := by simpa only [p,hfloor] using hcurv
  have hcomp : η*(δ*Q+ρ+δ*cap - size*(P₀+(1-d)*P₁)) < criticalBochnerTensor h w F+(1-d)*Ric+cap := by
    nlinarith only [hB,mul_le_mul_of_nonneg_right he hd,mul_lt_mul_of_pos_left hρ hη,
      mul_le_mul_of_nonneg_right hηδ hQ,mul_le_mul_of_nonneg_right (hηδ.trans (by norm_num : (1:ℝ)/2≤1)) hcap]
  have hu : 0 < conformalWeight 1 scale hs j := by
    rw [conformalWeight_eq_prescribed_exponential]
    exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left hcomp hu)
  unfold scalarLoad
  rw [show penalty (scale*(height 1 scale hs j + ε)) = 1 by simp [hfloor,hpen],one_mul]
  dsimp only [η,cap,profileCapillarySlope,profileRootDenominator,d,Q,denominator]
  ring

/-- Strict height at arbitrary slope on a tensor-free interior patch. The
curvature penalty is paid only in the slope direction. No derivatives of the
second field or of the Hessian of the first field appear in the margin. -/
theorem strict_height_on_tensor_free_interior [T2Space M]
    (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ) (a scale s δ τ ε size : ℝ)
    (hs : 0 < scale) (hs₄ : s < 4) (hδ : δ ≤ 1/2) (hτ : 0 ≤ τ)
    (hfirst : SolvesFirstTrace D data F Z a scale τ hs)
    (c : SmoothCoordinateChart M) (hint : ∀ y ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint y)
    {U : Set SpatialPoint} (ho : IsOpen U) (hu : U ⊆ c.chart.target)
    (hregion : ∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M)
    (hK : ∀ y ∈ U, data.secondFundamentalForm (c.chart.symm y) = 0)
    (x : SpatialPoint) (hx : x ∈ U) (hg : c.metricInCoordinates data x = 1)
    (ρ P₀ P₁ : SpatialPoint → ℝ) (penalty : ℝ → ℝ) (hρ : ContinuousOn ρ U) (h₀ : ContinuousOn P₀ U)
    (h₁ : ContinuousOn P₁ U) (hp : Continuous penalty) (hp₀ : penalty 0 = 1) :
    let f := F ∘ c.chart.symm
    let z := Z ∘ c.chart.symm
    let g := c.metricInCoordinates data
    let t := c.profileHeightInChart data scale hs z f
    ContDiffOn ℝ 1 z U → (∀ i ≠ (0 : SpatialIndex), partialDerivative i f x = 0) →
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z (c.tensorInCoordinates data) ρ P₀ P₁ penalty →
    (∀ y ∈ U, -ε ≤ t y) → ρ x < size*P₀ x →
    profileSlope scale (-ε)*(τ*f x)^2/24 - coordinateRicci g x 0 0 ≤ min 1 (4-s)*size*P₁ x →
    -ε < t x := by
  intro f z g t hz haxis hweak hfloor hcharge hcurv
  let zeroK : TensorField := fun _ => 0
  have hzero (y : SpatialPoint) (hy : y ∈ U) : c.tensorInCoordinates data y = 0 := by
    ext i k; simp [tensorInCoordinates,hK y hy]
  have hf : ContDiffOn ℝ 2 f U := fun y hy => (hfirst c y (hu hy) (hregion y hy)).1.contDiffWithinAt
  have hF (y : SpatialPoint) (hy : y ∈ U) := chart_trace_equation_of_classical_solution D data F Z
    a scale τ hs hfirst c y (hu hy) (hregion y hy)
  have hF₀ (y : SpatialPoint) (hy : y ∈ U) : ChartTraceEquation c data scale τ a hs z f zeroK y := by
    have h := hF y hy
    simpa only [ChartTraceEquation,chartTensorTrace,zeroK,hzero y hy] using h
  have hw₀ : CanonicalWeakBalanceOn c data scale s δ τ ε size hs U f z zeroK ρ P₀ P₁ penalty := by
    intro test ht hc hts
    convert hweak test ht hc hts using 1
    · exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun ho.measurableSet fun y hy => by
        simp only [canonicalCoordinateFlux,zeroK,hzero y hy]
    · exact setIntegral_congr_fun ho.measurableSet fun y hy => by
        simp only [canonicalCoordinateBulk,zeroK,hzero y hy]
  apply interior_height_comparison_of_scalar_equations c data hint scale s δ τ ε size a hs ho hu f z zeroK
    hf hz (fun _ _ _ _ => contDiffAt_const) ρ P₀ P₁ penalty hρ h₀ h₁ hp hF₀ hw₀ x hx hg haxis hfloor
  intro he
  let j := joinChartJet g f z x
  have ht : t x = height 1 scale hs j := by unfold t profileHeightInChart height; rw [normalized_chart_slope c data f z x hg]; rfl
  have hmin : IsLocalMin t x := by filter_upwards [ho.mem_nhds hx] with y hy; exact he.le.trans (hfloor y hy)
  have hcrit := hmin.fderiv_eq_zero
  have hcv := normalized_chart_critical_covector c data scale hs ho hu f z hz hf x hx hg hcrit
  have hsym := chart_jet_hessian_symmetric c data f z x (hf.contDiffAt (ho.mem_nhds hx))
  have htrace : traceValue 1 0 scale hs j = τ*f x := by
    have h := (hfirst c x (hu hx) (hregion x hx)).2
    rw [chart_first_jet_eq_local_jet c data F Z x (hf.contDiffAt (ho.mem_nhds hx)),hg,inv_one,
      show c.tensorInCoordinates data x = 0 from hzero x hx,smul_zero] at h
    exact h
  have hB := bochner_density_at_interior_critical_point c data scale hs ho hu f z hz hf x hx hg hcrit hsym
  have hR := capillary_divergence_at_critical_height c data scale s τ a hs ho hu f z hf hz x hx hg hcrit
  have hsource := tensor_free_interior_load scale hs j haxis hsym hcv s δ τ ε size (ρ x) (P₀ x) (P₁ x)
    (coordinateRicci g x 0 0) hs₄ hδ hτ penalty hp₀ (ht.symm.trans he) hcharge (by simpa only [htrace] using hcurv)
  have hRic : ricciAlong g x (slopeVector 1 scale hs j) =
      (1-(denominator 1 scale hs j)⁻¹)*coordinateRicci g x 0 0 := by
    unfold ricciAlong
    rw [orthonormal_axial_slopeVector scale hs j haxis,← orthonormal_axial_slope_square scale hs j haxis]
    simp [Fin.sum_univ_three,pow_two]
  unfold canonicalCoordinateBulk correctedDivergenceDensity
  dsimp only at hB hR ⊢
  rw [hg,inv_one,hB,hR,← mul_add,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (c.volumeDensity_pos data (hu hx))
  have hsumm (S : CovariantTensor) (w : CartesianPoint) (T : ℝ) :
      criticalBochnerTensor S w T = criticalBochnerTensor S w 0 + T*tensorTrace 1 S := by simp [criticalBochnerTensor]
  dsimp only [j,g] at hsource hRic htrace
  rw [hsumm _ _ (traceValue _ _ _ _ _),htrace] at hsource
  rw [hRic]
  convert hsource using 1
  ring

end JSPPenrose.FixedProfileJet
