import JSPPenrose.PreparedHolderMap
import JSPPenrose.JangTensorGlobalBound
import JSPPenrose.CapillaryCoreStability

/-! The dependence of the scalar equation on the tensor parameter has a
uniform modulus, even with unbounded prescribed values and gradients. -/
noncomputable section
namespace JSPPenrose.CapillaryTrace
open Bundle Manifold Set CoupledWarp ProfileHomotopy
open scoped ContDiff Topology Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private theorem correction_sq_bound (n : ℝ) (hn : 0 < n) (h v : ℝ) (hv : 0 ≤ v) :
    let w := (profileSlope n h + 4) / normSquareResponse (profileLapse n) h v *
      normSquareFluxWeight (profileLapse n) h v ^ 2
    0 ≤ w ∧ w*v ≤ 1 := by
  intro w
  have slope := (profileSlope_bounds hn.le h).1
  have resp := normSquareResponse_pos (profileLapse n) (profileLapse_pos n)
    (profileLapse_monotone hn.le) h v hv
  have base : 0 < 1 + profileLapse n h ^ 2 * v := by positivity
  constructor
  · unfold w
    exact mul_nonneg (div_nonneg (by positivity) resp.le) (sq_nonneg _)
  unfold w normSquareFluxWeight
  rw [div_pow,Real.sq_sqrt base.le,div_mul_div_comm,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos resp base),one_mul]
  unfold normSquareResponse
  rw [logarithmicSlope_profileLapse]
  field_simp
  nlinarith only [base]

omit [T2Space M] in
theorem trace_tensor_change (d : SmoothInitialData M) (Z F : M → ℝ) (n : ℝ) (hn : 0<n)
    (p : M) (s t : ℝ) :
    traceValue (dataAt d s) Z F n hn p - traceValue (dataAt d t) Z F n hn p =
      (tensorFactor s - tensorFactor t) *
        (d.intrinsicTrace d.secondFundamentalForm p -
          correction d Z F n hn p * d.secondFundamentalForm p (d.gradient F p) (d.gradient F p)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨d.metric.toRiemannianMetric⟩
  have g (a : ℝ) : (dataAt d a).secondFundamentalForm p =
      tensorFactor a • d.secondFundamentalForm p := by
    ext v w
    change tensorFactor a * d.secondFundamentalForm p v w + 0 * d.metric.inner p v w = _
    rw [zero_mul,add_zero]
    rfl
  have e (a : ℝ) : (dataAt d a).intrinsicTrace (dataAt d a).secondFundamentalForm p =
      tensorFactor a * d.intrinsicTrace d.secondFundamentalForm p := by
    change MetricContraction.trace ((dataAt d a).secondFundamentalForm p) = _
    rw [g,MetricContraction.trace_smul]
    rfl
  have weight (a : ℝ) : fluxWeight (dataAt d a) Z F n hn p = fluxWeight d Z F n hn p := rfl
  have coeff (a : ℝ) : correction (dataAt d a) Z F n hn p = correction d Z F n hn p := rfl
  have lp (a : ℝ) : (dataAt d a).laplacian F p = d.laplacian F p := rfl
  have hs (a : ℝ) : (dataAt d a).hessianTensor F p = d.hessianTensor F p := rfl
  have gr (a : ℝ) : (dataAt d a).gradient F p = d.gradient F p := rfl
  simp only [traceValue,e,weight,coeff,lp,hs,gr,g,smul_apply,smul_eq_mul]
  ring

omit [T2Space M] in
theorem uniform_trace_tensor_modulus (d : SmoothInitialData M) (D : Set M) (compact : IsCompact D) :
    ∃ C > (0:ℝ), ∀ (Z F : M → ℝ) (n : ℝ) (hn : 0 < n) (s t : ℝ), ∀ p ∈ D,
      |traceValue (dataAt d s) Z F n hn p - traceValue (dataAt d t) Z F n hn p| ≤
        |tensorFactor s - tensorFactor t| * C := by
  obtain ⟨B,hB,K⟩ := d.exists_compact_tensor_pair_bound D compact
  have tr : Continuous (d.intrinsicTrace d.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ => (d.intrinsicTrace_smoothAt d.tensor_smooth.contMDiffAt).continuousAt
  obtain ⟨T,ht⟩ := compact.exists_bound_of_continuousOn tr.continuousOn
  refine ⟨|T| + B,by positivity,?_⟩
  intro Z F n hn s t p hp
  rw [trace_tensor_change,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  refine add_le_add ((Real.norm_eq_abs _).symm.trans_le ((ht p hp).trans (le_abs_self _))) ?_
  let v := d.gradient F p
  have eq : d.tangentNorm p v ^ 2 = slopeNormSq d F p := d.tangentNorm_sq p v
  have nn : 0 ≤ slopeNormSq d F p := eq ▸ sq_nonneg _
  have bd : 0 ≤ correction d Z F n hn p ∧ correction d Z F n hn p * slopeNormSq d F p ≤ 1 :=
    correction_sq_bound n hn (height d Z F n hn p) _ nn
  rw [abs_mul,abs_of_nonneg bd.1]
  calc
    _ ≤ correction d Z F n hn p * (B * d.tangentNorm p v * d.tangentNorm p v) :=
      mul_le_mul_of_nonneg_left (K p hp v v) bd.1
    _ = (correction d Z F n hn p * slopeNormSq d F p) * B := by rw [← eq]; ring
    _ ≤ B := mul_le_of_le_one_left hB.le bd.2

end JSPPenrose.CapillaryTrace
