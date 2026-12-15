module

public import InteriorAffine
import all ProfileEstimates.UniformProfileRegularity

@[expose] public section
noncomputable section

namespace JSPPenrose.FixedProfileJet
open CoupledWarp ClosedFloorEstimates SmoothCoordinateChart Matrix MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false

private def scaleHessian (t : ℝ) (j : Input) : Input :=
  (j.1, j.2.1, j.2.2.1, t • j.2.2.2)

private theorem trace_smul_left (G H : CovariantTensor) (t : ℝ) :
    tensorTrace G (t • H) = t*tensorTrace G H := by
  simp only [tensorTrace, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem normSq_smul_tensor (G H : CovariantTensor) (t : ℝ) :
    tensorNormSq G (t • H) = t^2*tensorNormSq G H := by
  simp only [tensorNormSq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  repeat' first | apply Finset.sum_congr rfl; intro _ _
  ring

private theorem pairing_smul_tensor (H : CovariantTensor) (v : CartesianPoint) (t : ℝ) :
    tensorPairing (t • H) v v = t*tensorPairing H v v := by
  simp only [tensorPairing, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem traceValue_scaleHessian (G K : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (j : Input) (a t : ℝ) :
    traceValue G (a • (t • K)) scale hs (scaleHessian t j) = t*traceValue G (a • K) scale hs j := by
  have hsum : sumTensor G (a • (t • K)) scale hs (scaleHessian t j) =
      t • sumTensor G (a • K) scale hs j := by
    change a • (t • K) + fluxWeight G scale hs j • (t • j.2.2.2) =
      t • (a • K + fluxWeight G scale hs j • j.2.2.2)
    rw [smul_add, smul_comm a t, smul_comm (fluxWeight G scale hs j) t]
  unfold traceValue
  rw [hsum,trace_smul_left,pairing_smul_tensor]
  rw [show gradient G (scaleHessian t j) = gradient G j from rfl]
  change t*_ - correction G scale hs j*(t*_) = t*_
  ring

/-- The Bochner error is quadratic in the amplitude of the tensor and capillary forcing
when the Ricci components are of quadratic size. Neither constant depends on the amplitude. -/
theorem scaled_bochner_error (scale floor ceiling M₀ : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀) :
    ∃ κ > (0:ℝ), ∃ N ≥ (0:ℝ), ∀ (h : ℝ), 0 < h →
    ∀ (G K Ric : CovariantTensor) (j : Input) (a cap : ℝ), G.PosDef → (∀ i, G i i ≤ M₀) →
      (∀ i k, |K i k| ≤ h) → (∀ i k, |Ric i k| ≤ h^2) →
      floor ≤ height G scale hs j → j.1 ≤ ceiling → |a| ≤ 1 → |cap| ≤ h →
      traceValue G (a • K) scale hs j = cap →
      let H := j.2.2.2
      let v := gradient G j
      κ*tensorNormSq G H-N*h^2 ≤ tensorNormSq G H-(tensorTrace G H)^2+
        ∑ i, ∑ k, v i*v k*Ric i k := by
  obtain ⟨κ,hκ,N,hN,hmain⟩ := uniform_metric_bochner_lower scale floor ceiling 1 M₀ 1 1
    hs zero_le_one hM zero_le_one zero_le_one
  refine ⟨κ,hκ,N,hN,?_⟩
  intro h hh G K Ric j a cap hG hd hK hR hf hz ha hc ht H v
  let t := h⁻¹
  have htpos : 0 < t := inv_pos.mpr hh
  have hth : t*h = 1 := inv_mul_cancel₀ hh.ne'
  have hr (i k) : |((t^2) • Ric) i k| ≤ 1 := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
    calc t^2*|Ric i k| ≤ t^2*h^2 := mul_le_mul_of_nonneg_left (hR i k) (sq_nonneg _)
         _ = 1 := by rw [← mul_pow, hth]; norm_num
  have hsmall (x : ℝ) (hx : |x| ≤ h) : |t*x| ≤ 1 := by
    rw [abs_mul, abs_of_pos htpos, ← hth]
    exact mul_le_mul_of_nonneg_left hx htpos.le
  have hbound := hmain G (t • K) (t^2 • Ric) (scaleHessian t j) a (t*cap) hG hd
    (fun i k => hsmall _ (hK i k)) hr hf hz ha (hsmall _ hc)
    (by rw [traceValue_scaleHessian, ht])
  change κ*tensorNormSq G (t • H)-N ≤ tensorNormSq G (t • H)-(tensorTrace G (t • H))^2+
    ∑ i, ∑ k, v i*v k*((t^2) • Ric) i k at hbound
  have hrSum : (∑ i, ∑ k, v i*v k*((t^2) • Ric) i k) =
      t^2 * ∑ i, ∑ k, v i*v k*Ric i k := by
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [normSq_smul_tensor,trace_smul_left,hrSum,mul_pow] at hbound
  have hp : t^2 * h^2 = 1 := by rw [← mul_pow,hth]; norm_num
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos htpos)).mp
  linarith only [hbound,congrArg (fun u : ℝ => N*u) hp]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem scaled_chart_bochner_lower (scale floor ceiling matrixBound : ℝ)
    (hs : 0 < scale) (hM : 0 ≤ matrixBound) :
    ∃ κ > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (h : ℝ), 0 < h → ∀ (D : Set M) (data : SmoothInitialData M)
      (F Z : M → ℝ) (a τ : ℝ), |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target →
      c.chart.symm x ∈ interior D ∩ (𝓡∂ 3).interior M →
      let g := c.metricInCoordinates data
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let H := jetHessian g x (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x)
      (∀ i, (g x)⁻¹ i i ≤ matrixBound) → (∀ i k, |c.tensorInCoordinates data x i k| ≤ h) →
      (∀ i k, |coordinateRicci g x i k| ≤ h^2) →
      floor ≤ c.profileHeightInChart data scale hs z f x → z x ≤ ceiling → |τ*f x| ≤ h →
      c.volumeDensity data x*(κ*tensorNormSq (g x)⁻¹ H-N*h^2) ≤ c.bochnerDivergenceDensity data f x := by
  obtain ⟨κ,hκ,N,hN,hbound⟩ := scaled_bochner_error scale floor ceiling matrixBound hs hM
  refine ⟨κ,hκ,N,hN,?_⟩
  intro h hh D data F Z a τ ha hfirst c x hx hreg g f z H hg hK' hRic hf hz hcap'
  let j := joinChartJet g f z x
  have hq := chart_slope_eq_coordinate_jet c data f z x hx
  have ht : c.profileHeightInChart data scale hs z f x = height (g x)⁻¹ scale hs j := by
    unfold profileHeightInChart height; rw [hq]; rfl
  obtain ⟨hregf,heq⟩ := hfirst c x hx hreg
  rw [chart_first_jet_eq_local_jet c data F Z x hregf] at heq
  have hp := hbound h hh (g x)⁻¹ (c.tensorInCoordinates data x) (fun i k => coordinateRicci g x i k)
    j a (τ*f x) (c.metricInCoordinates_posDef data hx).inv hg hK' hRic (hf.trans_eq ht) hz ha hcap' heq
  exact mul_le_mul_of_nonneg_left hp (c.volumeDensity_pos data hx).le

/-- The density-weighted drift is linear in the amplitude of capillarity and tensor terms. -/
theorem scaled_chart_drift (scale floor ceiling M₀ V : ℝ)
    (hs : 0 < scale) (hM : 0 ≤ M₀) (hV : 0 ≤ V) :
    ∃ L ≥ (0:ℝ), ∀ (h : ℝ), 0 < h → ∀ (c : SmoothCoordinateChart M)
      (data : SmoothInitialData M) (f z : SpatialPoint → ℝ) (K : TensorField) (a τ : ℝ)
      (y : SpatialPoint), y ∈ c.chart.target → |a| ≤ 1 →
      (∀ i, ((c.metricInCoordinates data y)⁻¹) i i ≤ M₀) → (∀ i j, |K y i j| ≤ h) →
      floor ≤ c.profileHeightInChart data scale hs z f y → z y ≤ ceiling → |τ*f y| ≤ h →
      c.volumeDensity data y ≤ V →
      ‖GradientPhase.chartDeficitDrift c data scale τ a hs f z K y‖ ≤ L*h := by
  obtain ⟨κ,_,Q,_,C,hC,hcoef⟩ := uniform_slope_equation_coefficients (M := M) scale floor ceiling
    1 M₀ 1 hs zero_le_one hM zero_le_one
  refine ⟨3*(V*C),by positivity,?_⟩
  intro h hh c data f z K a τ y hy ha hdiag hK hf hz hc hvol
  let K' : TensorField := fun x => h⁻¹ • K x
  have hsmall (v : ℝ) (hv : |v| ≤ h) : |h⁻¹*v| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
    exact (mul_le_mul_of_nonneg_left hv (inv_pos.mpr hh).le).trans_eq (inv_mul_cancel₀ hh.ne')
  have hb := (hcoef c data f z K' a (h⁻¹*τ) y hy ha hdiag
    (fun i j => hsmall _ (hK i j)) hf hz (by rw [mul_assoc]; exact hsmall _ hc)).2.1
  have hKt : chartTensorTrace c data scale hs z f K' y =
      h⁻¹*chartTensorTrace c data scale hs z f K y := by
    simp only [chartTensorTrace,K',Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hforce : chartNormalizedFirstForcing c data scale (h⁻¹*τ) a hs f z K' y =
      h⁻¹*chartNormalizedFirstForcing c data scale τ a hs f z K y := by
    unfold chartNormalizedFirstForcing
    rw [hKt]
    ring
  let force := chartNormalizedFirstForcing c data scale τ a hs f z K y
  let grad := jetGradient (c.metricInCoordinates data) y (fderiv ℝ f y)
  have hcoord (i : SpatialIndex) : |force * grad i| ≤ C*h := by
    have hv := hb i
    rw [hforce,mul_assoc,abs_mul,abs_of_pos (inv_pos.mpr hh)] at hv
    simpa [← mul_assoc,hh.ne',mul_comm h C] using mul_le_mul_of_nonneg_left hv hh.le
  have hn (i : SpatialIndex) : ‖(c.volumeDensity data y * force * grad i) • spatialDirection i‖ ≤ V*(C*h) := by
    rw [norm_smul,Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_pos (c.volumeDensity_pos data hy)]
    simpa [spatialDirection] using mul_le_mul hvol (hcoord i) (abs_nonneg _) hV
  change ‖∑ i, (c.volumeDensity data y * force * grad i) • spatialDirection i‖ ≤ _
  calc _ ≤ ∑ i : SpatialIndex, ‖(c.volumeDensity data y * force * grad i) • spatialDirection i‖ :=
            norm_sum_le _ _
       _ ≤ ∑ _ : SpatialIndex, V*(C*h) := Finset.sum_le_sum fun i _ => hn i
       _ = _ := by simp; ring

end JSPPenrose.FixedProfileJet