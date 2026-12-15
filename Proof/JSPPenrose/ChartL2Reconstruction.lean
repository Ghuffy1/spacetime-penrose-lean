module

public import JSPPenrose.AnalyticChartMeasureDomination
public import EllipticPdes.Analysis.LpExtendByZero

/-!
A coordinate pullback on a measurable manifold region, followed by
extension by zero, is a bounded map into the global L2 space. The bound
is derived from the coordinate measure domination. Almost-everywhere
representatives commute with this construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X]

def chartValueReconstruction
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint)) :
    Lp ℝ 2 (volume : Measure SpatialPoint) →L[ℝ] Lp ℝ 2 measure :=
  (lpExtendByZero measure 2 region hregion).toContinuousLinearMap.comp
    (ChartLpTransfer.pullback coordinate hcoordinate bound hbound hdomination)

theorem chartValueReconstruction_norm_apply_le
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint))
    (value : Lp ℝ 2 (volume : Measure SpatialPoint)) :
    ‖chartValueReconstruction measure region hregion coordinate hcoordinate bound hbound
      hdomination value‖ ≤ bound.toReal ^ (1 / (2 : ℝ)) * ‖value‖ := by
  change ‖lpExtendByZero measure 2 region hregion
    (ChartLpTransfer.pullback coordinate hcoordinate bound hbound hdomination value)‖ ≤ _
  rw [(lpExtendByZero measure 2 region hregion).norm_map]
  exact (ChartLpTransfer.pullback coordinate hcoordinate bound hbound hdomination).le_opNorm value
    |>.trans (mul_le_mul_of_nonneg_right
      (ChartLpTransfer.pullback_norm_le coordinate hcoordinate bound hbound hdomination)
      (norm_nonneg value))

theorem chartValueReconstruction_norm_le
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint)) :
    ‖chartValueReconstruction measure region hregion coordinate hcoordinate bound hbound
      hdomination‖ ≤ bound.toReal ^ (1 / (2 : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (ENNReal.toReal_nonneg) _)
    (chartValueReconstruction_norm_apply_le measure region hregion coordinate hcoordinate
      bound hbound hdomination)

theorem chartValueReconstruction_ae_eq
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint))
    (value : Lp ℝ 2 (volume : Measure SpatialPoint)) :
    (chartValueReconstruction measure region hregion coordinate hcoordinate bound hbound
      hdomination value : X → ℝ) =ᵐ[measure]
        region.indicator (fun point => value (coordinate point)) := by
  have hpullback := ChartLpTransfer.pullback_ae_eq coordinate hcoordinate bound hbound
    hdomination value
  have hpullbackOn := (ae_restrict_iff' hregion).mp hpullback
  have hextension := coeFn_lpExtendByZero hregion
    (ChartLpTransfer.pullback coordinate hcoordinate bound hbound hdomination value)
  filter_upwards [hextension, hpullbackOn] with point hextensionPoint hpullbackPoint
  change lpExtendByZero measure 2 region hregion
    (ChartLpTransfer.pullback coordinate hcoordinate bound hbound hdomination value) point = _
  rw [hextensionPoint]
  by_cases hpoint : point ∈ region
  · simp only [indicator_of_mem hpoint, hpullbackPoint hpoint]
  · simp only [indicator_of_notMem hpoint]

theorem chartValueReconstruction_ae_eq_of_representative
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint))
    (value : Lp ℝ 2 (volume : Measure SpatialPoint)) (representative : SpatialPoint → ℝ)
    (hrepresentative : (value : SpatialPoint → ℝ) =ᵐ[volume] representative) :
    (chartValueReconstruction measure region hregion coordinate hcoordinate bound hbound
      hdomination value : X → ℝ) =ᵐ[measure]
        region.indicator (representative ∘ coordinate) := by
  have hquasi : QuasiMeasurePreserving coordinate (measure.restrict region) volume :=
    ⟨hcoordinate.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hpullback := hquasi.ae_eq_comp hrepresentative
  have hpullbackOn := (ae_restrict_iff' hregion).mp hpullback
  filter_upwards [chartValueReconstruction_ae_eq measure region hregion coordinate hcoordinate
    bound hbound hdomination value, hpullbackOn] with point hvalue hpoint
  rw [hvalue]
  by_cases hmem : point ∈ region
  · simp only [indicator_of_mem hmem, Function.comp_apply]
    exact hpoint hmem
  · simp only [indicator_of_notMem hmem]

theorem chartValueReconstruction_actual_scalar
    (measure : Measure X) (region : Set X) (hregion : MeasurableSet region)
    (coordinate : X → SpatialPoint) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate (measure.restrict region) ≤
      bound • (volume : Measure SpatialPoint))
    (value : Lp ℝ 2 (volume : Measure SpatialPoint)) (representative : SpatialPoint → ℝ)
    (hrepresentative : (value : SpatialPoint → ℝ) =ᵐ[volume] representative)
    (scalar : X → ℝ)
    (hequal : ∀ point ∈ region, representative (coordinate point) = scalar point)
    (hzero : ∀ point, point ∉ region → scalar point = 0) :
    (chartValueReconstruction measure region hregion coordinate hcoordinate bound hbound
      hdomination value : X → ℝ) =ᵐ[measure] scalar := by
  apply (chartValueReconstruction_ae_eq_of_representative measure region hregion coordinate
    hcoordinate bound hbound hdomination value representative hrepresentative).trans
  exact Eventually.of_forall fun point => by
    by_cases hpoint : point ∈ region
    · rw [indicator_of_mem hpoint]
      exact hequal point hpoint
    · rw [indicator_of_notMem hpoint, hzero point hpoint]

end

end JSPPenrose.ManifoldMixedGraph
