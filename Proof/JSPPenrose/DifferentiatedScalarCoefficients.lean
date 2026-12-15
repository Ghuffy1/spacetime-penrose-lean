module

public import JSPPenrose.ScalarEquationCoefficients
public import JSPPenrose.ExteriorRadialBarrier
public import JSPPenrose.DecayPowers
public import JSPPenrose.EndCompactification

/-!
The scalar equation coefficients can be chosen with two derivatives of
decay. A fixed multiple of a radial weight dominates the second
fundamental form on the compact core and on the asymptotic tail.
The existing scalar coefficient structure is retained.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]

theorem exists_differentiated_weight_dominating_tensor
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    {tensorRate rate : ℝ} (hrate : 0 ≤ rate) (hslower : rate < tensorRate)
    (htensor : TensorDecay 1 tensorRate (endChart.tensorInCoordinates data)) :
    ∃ drift : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift ∧
      (∀ point, 0 < drift point) ∧
      (∀ point, Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) ≤ drift point) ∧
      DerivativeDecay 2 rate (drift ∘ endChart.chart.symm) := by
  obtain ⟨weight, hweightSmooth, hweightValues, weightRadius, _hweightRadius,
      hweightEnd, hweightTail⟩ :=
    endChart.exists_smooth_positive_radial_weight data hdecay rate hrate
  have htensorValue : DerivativeDecay 0 tensorRate (endChart.tensorInCoordinates data) :=
    (show DerivativeDecay 1 tensorRate (endChart.tensorInCoordinates data) from htensor).mono_order (by norm_num)
  let lowerConstant : ℝ := (2 : ℝ) ^ (-(rate / 2))
  have hlowerConstant : 0 < lowerConstant := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨tensorRadius, _htensorRadius, htensorTail⟩ :=
    htensorValue.eventually_norm_le_rpow hslower (lowerConstant / 18) (by positivity)
  obtain ⟨inverseRadius, _hinverseRadius, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let tailRadius := max weightRadius (max tensorRadius (max inverseRadius 1))
  have htailEnd : endChart.radius ≤ tailRadius := hweightEnd.trans (le_max_left _ _)
  have hcompact : IsCompact (endChart.outerTail tailRadius)ᶜ :=
    endChart.isCompact_compl_outerTail data hdecay hcore htailEnd
  let tensorNorm := fun point => Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point)
  have htensorContinuous : Continuous tensorNorm :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (data.intrinsicTensorNormSq data.secondFundamentalForm) from
        fun point => data.intrinsicTensorNormSq_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).continuous.sqrt
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn htensorContinuous.continuousOn
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hweightSmooth.continuous.continuousOn
    (fun point _ => (hweightValues point).1)
  let amplitude := max 1 (max bound 0 / lower)
  have hamplitude : 1 ≤ amplitude := le_max_left _ _
  have hamplitudePositive : 0 < amplitude := zero_lt_one.trans_le hamplitude
  have hcompactDominates (point : M) (hp : point ∈ (endChart.outerTail tailRadius)ᶜ) :
      tensorNorm point ≤ amplitude * weight point := by
    have hnorm : tensorNorm point ≤ bound := by
      simpa only [tensorNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hbound point hp
    calc
      tensorNorm point ≤ max bound 0 := hnorm.trans (le_max_left _ _)
      _ = (max bound 0 / lower) * lower := (div_mul_cancel₀ _ hlower.ne').symm
      _ ≤ amplitude * weight point :=
        mul_le_mul (le_max_right _ _) (hlowerBound point hp) hlower.le hamplitudePositive.le
  have htailDominates (coordinate : SpatialPoint) (hp : tailRadius < ‖coordinate‖) :
      tensorNorm (endChart.chart.symm coordinate) ≤ weight (endChart.chart.symm coordinate) := by
    have hweightPoint := (le_max_left weightRadius _).trans_lt hp
    have htensorPoint := (le_max_left tensorRadius _).trans_lt ((le_max_right weightRadius _).trans_lt hp)
    have hinversePoint := (le_max_left inverseRadius 1).trans_lt
      ((le_max_right tensorRadius _).trans_lt ((le_max_right weightRadius _).trans_lt hp))
    have honePoint : 1 ≤ ‖coordinate‖ := (le_max_right inverseRadius 1).trans
      ((le_max_right tensorRadius _).trans ((le_max_right weightRadius _).trans hp.le))
    have htarget : coordinate ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact htailEnd.trans_lt hp
    calc
      tensorNorm (endChart.chart.symm coordinate) ≤ 18 * ‖endChart.tensorInCoordinates data coordinate‖ :=
        endChart.secondFundamentalNorm_le_coordinates data htarget (hinverse coordinate hinversePoint)
      _ ≤ 18 * ((lowerConstant / 18) * ‖coordinate‖ ^ (-rate)) :=
        mul_le_mul_of_nonneg_left (htensorTail coordinate htensorPoint) (by norm_num)
      _ = lowerConstant * ‖coordinate‖ ^ (-rate) := by ring
      _ ≤ euclideanDecayWeight rate coordinate := euclideanDecayWeight_lower_bound rate hrate coordinate honePoint
      _ = weight (endChart.chart.symm coordinate) := (hweightTail coordinate hweightPoint).symm
  let drift := fun point => amplitude * weight point
  have hdriftSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift := contMDiff_const.mul hweightSmooth
  have hdriftDecay : DerivativeDecay 2 rate (drift ∘ endChart.chart.symm) := by
    have hscaled := (euclideanDecayWeight_derivativeDecay rate hrate).const_smul amplitude 0
      (fun _ _ => (euclideanDecayWeight_contDiff rate).contDiffAt.of_le (by norm_num))
    apply hscaled.congr_tail weightRadius
    intro coordinate hcoordinate
    change amplitude * euclideanDecayWeight rate coordinate =
      amplitude * weight (endChart.chart.symm coordinate)
    rw [hweightTail coordinate hcoordinate]
  refine ⟨drift, hdriftSmooth, (fun point => mul_pos hamplitudePositive (hweightValues point).1), ?_, hdriftDecay⟩
  intro point
  by_cases hp : point ∈ (endChart.outerTail tailRadius)ᶜ
  · exact hcompactDominates point hp
  · have htail : point ∈ endChart.outerTail tailRadius := by
      simpa only [mem_compl_iff, not_not] using hp
    obtain ⟨coordinate, hcoordinate, rfl⟩ := htail
    exact (htailDominates coordinate hcoordinate).trans
      (le_mul_of_one_le_left (hweightValues _).1.le hamplitude)

theorem exists_scalarEquationCoefficients_with_derivative_decay
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty) :
    ∃ coefficients : ScalarEquationCoefficients endChart data,
      DerivativeDecay 2 (1 + coefficients.beta) (coefficients.drift ∘ endChart.chart.symm) ∧
      DerivativeDecay 2 2 (coefficients.regularizer ∘ endChart.chart.symm) ∧
      DerivativeDecay 2 (3 + coefficients.delta) (coefficients.forcing ∘ endChart.chart.symm) := by
  have hdecayWitness := hdecay
  obtain ⟨rate, hrate, _hmetric, htensor⟩ := hdecayWitness
  let beta := rate / 2
  have hbeta : 0 < beta := by dsimp only [beta]; linarith
  let delta := min (beta / 2) (1 / 2)
  have hdelta : 0 < delta := lt_min (by positivity) (by norm_num)
  have hdeltabeta : delta < beta := (min_le_left _ _).trans_lt (by linarith)
  have hdeltaone : delta < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨drift, hdrift, hdriftPositive, hdriftDominates, hdriftDecay⟩ :=
    endChart.exists_differentiated_weight_dominating_tensor data hdecay hcore
      (by linarith : 0 ≤ 1 + beta) (show 1 + beta < rate + 1 by dsimp only [beta]; linarith) htensor
  obtain ⟨regularizer, hregularizer, hregularizerValues, hregularizerDecay⟩ :=
    endChart.exists_smooth_positive_differentiated_weight data hdecay 2 (by norm_num)
  obtain ⟨forcing, hforcing, hforcingValues, hforcingDecay⟩ :=
    endChart.exists_smooth_positive_differentiated_weight data hdecay (3 + delta) (by linarith)
  let coefficients : ScalarEquationCoefficients endChart data := {
    beta := beta
    beta_pos := hbeta
    delta := delta
    delta_pos := hdelta
    delta_lt_beta := hdeltabeta
    delta_lt_one := hdeltaone
    drift := drift
    regularizer := regularizer
    forcing := forcing
    drift_smooth := hdrift
    regularizer_smooth := hregularizer
    forcing_smooth := hforcing
    drift_dominates := hdriftDominates
    regularizer_pos := fun point => (hregularizerValues point).1
    forcing_pos := fun point => (hforcingValues point).1
    drift_decay := hdriftDecay.mono_order (by norm_num)
    regularizer_decay := hregularizerDecay.mono_order (by norm_num)
    forcing_decay := hforcingDecay.mono_order (by norm_num)
  }
  exact ⟨coefficients, hdriftDecay, hregularizerDecay, hforcingDecay⟩

end

end JSPPenrose.AsymptoticEnd
