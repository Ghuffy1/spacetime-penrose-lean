module

public import JSPPenrose.IntrinsicVolume
public import JSPPenrose.ContractionRegularity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
Global integrability of the actual energy and momentum constraint densities
with respect to intrinsic volume. Smoothness handles every compact region.
The remaining global hypothesis is integrability on the asymptotic end.
-/

@[expose] public section

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M

local instance : BorelSpace M := ⟨rfl⟩

/-- The metric norm of the momentum covector. -/
def intrinsicMomentumNorm (data : SmoothInitialData M) (x : M) : ℝ :=
  Real.sqrt (data.intrinsicMomentumNormSq x)

theorem intrinsicMomentumNorm_nonneg (data : SmoothInitialData M) (x : M) :
    0 ≤ data.intrinsicMomentumNorm x := Real.sqrt_nonneg _

theorem intrinsicMomentumNorm_eq_dualNorm (data : SmoothInitialData M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    data.intrinsicMomentumNorm x = ‖data.momentumCovector x‖ := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change Real.sqrt (‖data.momentumCovector x‖ ^ 2) = ‖data.momentumCovector x‖
  exact Real.sqrt_sq (ContinuousLinearMap.opNorm_nonneg _)

theorem intrinsicMomentumNorm_continuous (data : SmoothInitialData M) :
    Continuous data.intrinsicMomentumNorm :=
  data.intrinsicMomentumNormSq_smooth.continuous.sqrt

variable [T2Space M]

/-- Both constraint densities are globally `L¹` for the original Riemannian metric. -/
def HasIntegrableConstraints (data : SmoothInitialData M) : Prop :=
  Integrable data.intrinsicEnergyDensity data.volume ∧
    Integrable data.intrinsicMomentumNorm data.volume

theorem continuous_integrableOn_compact (data : SmoothInitialData M)
    {f : M → ℝ} (hf : Continuous f) {s : Set M} (hs : IsCompact s) :
    IntegrableOn f s data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact hf.continuousOn.integrableOn_compact hs

theorem constraints_integrableOn_compact (data : SmoothInitialData M)
    {s : Set M} (hs : IsCompact s) :
    IntegrableOn data.intrinsicEnergyDensity s data.volume ∧
      IntegrableOn data.intrinsicMomentumNorm s data.volume := by
  exact ⟨data.continuous_integrableOn_compact data.intrinsicEnergyDensity_smooth.continuous hs,
    data.continuous_integrableOn_compact data.intrinsicMomentumNorm_continuous hs⟩

theorem continuous_integrable_iff_compl_compact (data : SmoothInitialData M)
    {f : M → ℝ} (hf : Continuous f) {s : Set M} (hs : IsCompact s) :
    Integrable f data.volume ↔ IntegrableOn f sᶜ data.volume := by
  have hcompact := data.continuous_integrableOn_compact hf hs
  rw [← integrableOn_univ, ← Set.union_compl_self s, integrableOn_union]
  exact and_iff_right hcompact

theorem hasIntegrableConstraints_iff_on_end (data : SmoothInitialData M)
    (endChart : AsymptoticEnd M) :
    data.HasIntegrableConstraints ↔
      IntegrableOn data.intrinsicEnergyDensity endChart.chart.source data.volume ∧
        IntegrableOn data.intrinsicMomentumNorm endChart.chart.source data.volume := by
  unfold HasIntegrableConstraints
  rw [data.continuous_integrable_iff_compl_compact
      data.intrinsicEnergyDensity_smooth.continuous endChart.compactSet_isCompact,
    data.continuous_integrable_iff_compl_compact
      data.intrinsicMomentumNorm_continuous endChart.compactSet_isCompact,
    ← endChart.chart_source]

theorem hasIntegrableConstraints_iff_energy_of_dominantEnergy
    (data : SmoothInitialData M) (hdec : data.SatisfiesDominantEnergyCondition) :
    data.HasIntegrableConstraints ↔ Integrable data.intrinsicEnergyDensity data.volume := by
  constructor
  · exact And.left
  · intro henergy
    refine ⟨henergy, henergy.mono'
      data.intrinsicMomentumNorm_continuous.aestronglyMeasurable ?_⟩
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (data.intrinsicMomentumNorm_nonneg x)]
    exact hdec x

end

end JSPPenrose.SmoothInitialData
