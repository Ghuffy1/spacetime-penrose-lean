module

public import JSPPenrose.ChartVolumeComparison
public import JSPPenrose.CompactAnalyticPartition
public import EllipticPdes.Embedding.Convolution

/-!
An actual local chart with two-sided measure comparison induces bounded
linear maps between the corresponding L2 spaces. These maps transport
the values in a finite manifold partition to Euclidean chart values and
back. The estimates require finite domination constants and measurability,
which the geometric local-volume comparison supplies after restriction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartLpTransfer

noncomputable section

open Filter MeasureTheory Set
open MeasureTheory.Lp
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {sourceMeasure : Measure X} {targetMeasure : Measure Y}

def pullback
    (coordinate : X → Y) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate sourceMeasure ≤ bound • targetMeasure) :
    Lp ℝ 2 targetMeasure →L[ℝ] Lp ℝ 2 sourceMeasure :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ coordinate (hcoordinate.measurePreserving sourceMeasure)).toContinuousLinearMap.comp
    (LpToLpOfMeasureLeSMul hbound hdomination)

theorem pullback_ae_eq
    (coordinate : X → Y) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate sourceMeasure ≤ bound • targetMeasure)
    (value : Lp ℝ 2 targetMeasure) :
    pullback coordinate hcoordinate bound hbound hdomination value
      =ᵐ[sourceMeasure] fun point => value (coordinate point) := by
  have hfirst := Lp.coeFn_compMeasurePreserving
    (LpToLpOfMeasureLeSMul hbound hdomination value)
    (hcoordinate.measurePreserving sourceMeasure)
  have hsecond := coeFn_LpToLpOfMeasureLeSMul hbound hdomination value
  have hsecondPullback := (hcoordinate.quasiMeasurePreserving sourceMeasure).ae_eq_comp hsecond
  exact hfirst.trans hsecondPullback

theorem pullback_norm_le
    (coordinate : X → Y) (hcoordinate : Measurable coordinate)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map coordinate sourceMeasure ≤ bound • targetMeasure) :
    ‖pullback coordinate hcoordinate bound hbound hdomination‖ ≤ bound.toReal ^ (1 / (2 : ℝ)) := by
  apply le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
  have hcomposition :
      ‖(Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ coordinate
        (hcoordinate.measurePreserving sourceMeasure)).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun value => by
      change ‖Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ coordinate
        (hcoordinate.measurePreserving sourceMeasure) value‖ ≤ 1 * ‖value‖
      rw [one_mul]
      exact ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ coordinate
        (hcoordinate.measurePreserving sourceMeasure)).norm_map value).le)
  have hidentity : ‖LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hbound hdomination‖ ≤
      bound.toReal ^ (1 / (2 : ℝ)) := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      (norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) hbound hdomination)
  calc
    ‖(Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ coordinate
        (hcoordinate.measurePreserving sourceMeasure)).toContinuousLinearMap‖ *
        ‖LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hbound hdomination‖
        ≤ 1 * bound.toReal ^ (1 / (2 : ℝ)) :=
      mul_le_mul hcomposition hidentity (norm_nonneg _) zero_le_one
    _ = bound.toReal ^ (1 / (2 : ℝ)) := one_mul _

theorem inverse_pullback
    (coordinate : X → Y) (inverse : Y → X)
    (hcoordinate : Measurable coordinate) (hinverse : Measurable inverse)
    (forwardBound inverseBound : ℝ≥0∞)
    (hforwardBound : forwardBound ≠ ⊤) (hinverseBound : inverseBound ≠ ⊤)
    (hforward : Measure.map coordinate sourceMeasure ≤ forwardBound • targetMeasure)
    (hbackward : Measure.map inverse targetMeasure ≤ inverseBound • sourceMeasure)
    (hleftInverse : ∀ point, inverse (coordinate point) = point)
    (value : Lp ℝ 2 sourceMeasure) :
    pullback coordinate hcoordinate forwardBound hforwardBound hforward
      (pullback inverse hinverse inverseBound hinverseBound hbackward value) = value := by
  apply Lp.ext
  have hfirst := pullback_ae_eq coordinate hcoordinate forwardBound hforwardBound hforward
    (pullback inverse hinverse inverseBound hinverseBound hbackward value)
  have hsecond := pullback_ae_eq inverse hinverse inverseBound hinverseBound hbackward value
  have hquasi : QuasiMeasurePreserving coordinate sourceMeasure targetMeasure :=
    ⟨hcoordinate.aemeasurable, Measure.absolutelyContinuous_of_le_smul hforward⟩
  have hsecondPullback := hquasi.ae_eq_comp hsecond
  filter_upwards [hfirst, hsecondPullback] with point hfirstPoint hsecondPoint
  dsimp only [Function.comp_apply] at hsecondPoint
  rw [hfirstPoint, hsecondPoint, hleftInverse]

end

end JSPPenrose.ChartLpTransfer
