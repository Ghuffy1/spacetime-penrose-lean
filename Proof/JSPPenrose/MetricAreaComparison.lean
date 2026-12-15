module

public import JSPPenrose.ConformalPerturbationCharges
public import JSPPenrose.SmoothEnclosingSurface

/-!
Comparison of normalized Hausdorff area for two Riemannian distances on
the same manifold. The underlying measurable sets are preserved.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

theorem normalizedArea_le_of_edist_le {X : Type*} (first second : EMetricSpace X)
    (measurable : MeasurableSpace X)
    (hfirst : @BorelSpace X first.toUniformSpace.toTopologicalSpace measurable)
    (hsecond : @BorelSpace X second.toUniformSpace.toTopologicalSpace measurable)
    (factor : ℝ≥0)
    (hcomparison : ∀ source target, first.edist source target ≤ (factor : ℝ≥0∞) * second.edist source target)
    (set : Set X) :
    @GeometricMeasure.ofDimension 2 X first measurable hfirst set ≤
      (factor : ℝ≥0∞) ^ 2 * @GeometricMeasure.ofDimension 2 X second measurable hsecond set := by
  have hlipschitz : @LipschitzOnWith X X second.toPseudoEMetricSpace first.toPseudoEMetricSpace
      factor id set := by
    intro source _ target _
    exact hcomparison source target
  have h := @GeometricMeasure.lipschitzOn_image_le X X second first measurable hsecond measurable hfirst
    2 factor id set hlipschitz
  simpa only [Set.image_id, ENNReal.rpow_natCast] using h

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem surfaceAreaMeasure_le_of_riemannianEDist_le (first second : SmoothInitialData M)
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hcomparison : ∀ source target, first.riemannianEDist source target ≤
      ENNReal.ofReal factor * second.riemannianEDist source target) (set : Set M) :
    first.surfaceAreaMeasure set ≤ (ENNReal.ofReal factor) ^ 2 * second.surfaceAreaMeasure set := by
  let measurable : MeasurableSpace M := borel M
  have hfirst : @BorelSpace M first.metricEMetricSpace.toUniformSpace.toTopologicalSpace measurable := by
    rw [first.metricEMetricSpace_topology]
    exact ⟨rfl⟩
  have hsecond : @BorelSpace M second.metricEMetricSpace.toUniformSpace.toTopologicalSpace measurable := by
    rw [second.metricEMetricSpace_topology]
    exact ⟨rfl⟩
  let factorNN : ℝ≥0 := ⟨factor, hfactor⟩
  have hmetric : ∀ source target, first.metricEMetricSpace.edist source target ≤
      (factorNN : ℝ≥0∞) * second.metricEMetricSpace.edist source target := by
    intro source target
    rw [first.metricEMetricSpace_edist_eq, second.metricEMetricSpace_edist_eq,
      ← ENNReal.ofReal_coe_nnreal]
    exact hcomparison source target
  have h := normalizedArea_le_of_edist_le first.metricEMetricSpace second.metricEMetricSpace
    measurable hfirst hsecond factorNN hmetric set
  have hfactorNN : ENNReal.ofReal (factorNN : ℝ) = ENNReal.ofReal factor := rfl
  simpa only [surfaceAreaMeasure, ← ENNReal.ofReal_coe_nnreal, hfactorNN] using h

end SmoothInitialData

namespace SmoothClosedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem realArea_le_of_riemannianEDist_le (surface : SmoothClosedSurface M)
    (first second : SmoothInitialData M) (factor : ℝ) (hfactor : 0 ≤ factor)
    (hcomparison : ∀ source target, first.riemannianEDist source target ≤
      ENNReal.ofReal factor * second.riemannianEDist source target) :
    surface.realArea first ≤ factor ^ 2 * surface.realArea second := by
  have harea := first.surfaceAreaMeasure_le_of_riemannianEDist_le second factor hfactor hcomparison surface.carrier
  have hfinite : (ENNReal.ofReal factor) ^ 2 * surface.area second ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by finiteness) (surface.area_lt_top second).ne
  have hreal := ENNReal.toReal_mono hfinite harea
  simpa only [realArea, area, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hfactor] using hreal

end SmoothClosedSurface

end

end JSPPenrose
