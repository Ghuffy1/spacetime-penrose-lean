module

public import JSPPenrose.AsymptoticLimits
public import JSPPenrose.CoordinateVolumeFormula

/-!
Comparison of intrinsic and Euclidean integrability sufficiently far out
in the actual asymptotic coordinates.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace GeometricMeasure

variable {X : Type*} [MeasurableSpace X]

theorem withDensity_restrict_bounds (μ : Measure X) {w : X → ℝ≥0∞} {s : Set X}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, w x ≤ 2 ∧ 1 ≤ 2 * w x) :
    (μ.withDensity w).restrict s ≤ (2 : ℝ≥0∞) • μ.restrict s ∧
      μ.restrict s ≤ (2 : ℝ≥0∞) • (μ.withDensity w).restrict s := by
  constructor
  · apply Measure.le_iff.mpr
    intro t ht
    simp only [Measure.restrict_apply ht, smul_apply, smul_eq_mul,
      withDensity_apply w (ht.inter hs)]
    calc
      (∫⁻ x in t ∩ s, w x ∂μ) ≤ ∫⁻ _ in t ∩ s, (2 : ℝ≥0∞) ∂μ := by
        exact setLIntegral_mono' (ht.inter hs) fun x hx => (hw x hx.2).1
      _ = _ := by simp
  · apply Measure.le_iff.mpr
    intro t ht
    simp only [Measure.restrict_apply ht, smul_apply, smul_eq_mul,
      withDensity_apply w (ht.inter hs)]
    calc
      μ (t ∩ s) = ∫⁻ _ in t ∩ s, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x in t ∩ s, (2 : ℝ≥0∞) * w x ∂μ := by
        exact setLIntegral_mono' (ht.inter hs) fun x hx => (hw x hx.2).2
      _ = _ := lintegral_const_mul' _ _ (by norm_num)

theorem integrable_withDensity_restrict_iff (μ : Measure X) {w : X → ℝ≥0∞} {s : Set X}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, w x ≤ 2 ∧ 1 ≤ 2 * w x)
    {F : Type*} [NormedAddCommGroup F] (f : X → F) :
    Integrable f ((μ.withDensity w).restrict s) ↔ Integrable f (μ.restrict s) := by
  obtain ⟨hupper, hlower⟩ := withDensity_restrict_bounds μ hs hw
  constructor
  · intro h
    have hscaled := (integrable_smul_measure (c := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num)).mpr h
    exact hscaled.mono_measure hlower
  · intro h
    have hscaled := (integrable_smul_measure (c := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num)).mpr h
    exact hscaled.mono_measure hupper

end GeometricMeasure

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance asymptoticIntegralMeasurableSpace : MeasurableSpace M := borel M
local instance asymptoticIntegralBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_radius_integrableOn_iff (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    {F : Type*} [NormedAddCommGroup F] :
    ∃ radius > (0 : ℝ), ∀ f : SpatialPoint → F,
      IntegrableOn f {x | radius < ‖x‖} (endChart.coordinateVolume data) ↔
        IntegrableOn f {x | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨radius, hradius, hbound⟩ := endChart.exists_radius_volumeDensity_bounds data hdecay
  let R := max radius endChart.radius
  let s : Set SpatialPoint := {x | R < ‖x‖}
  have hs : MeasurableSet s := (isOpen_lt continuous_const continuous_norm).measurableSet
  have htarget : s ⊆ endChart.chart.target := by
    intro x hx
    have hx' : max radius endChart.radius < ‖x‖ := hx
    rw [endChart.chart_target]
    exact (le_max_right _ _).trans_lt hx'
  have hmeasure : (endChart.coordinateVolume data).restrict s =
      ((volume : Measure SpatialPoint).withDensity
        (fun x => ENNReal.ofReal (endChart.volumeDensity data x))).restrict s := by
    rw [endChart.coordinateVolume_eq data, Measure.restrict_restrict_of_subset htarget]
  refine ⟨R, hradius.trans_le (le_max_left _ _), ?_⟩
  intro f
  change Integrable f ((endChart.coordinateVolume data).restrict s) ↔ _
  rw [hmeasure]
  apply GeometricMeasure.integrable_withDensity_restrict_iff _ hs
  intro x hx
  have hx' : max radius endChart.radius < ‖x‖ := hx
  have hρ := hbound x ((le_max_left _ _).trans_lt hx')
  constructor
  · simpa using ENNReal.ofReal_le_ofReal hρ.2
  · have hreal : (1 : ℝ) ≤ 2 * endChart.volumeDensity data x := by linarith
    have h := ENNReal.ofReal_le_ofReal hreal
    simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using h

end AsymptoticEnd

end

end JSPPenrose
