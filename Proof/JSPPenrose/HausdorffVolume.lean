module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
The project's dimensional volume notation uses mathlib's Euclidean Hausdorff
measure. Its normalization is fixed by Euclidean Lebesgue volume. These
properties supply intrinsic volume and surface area for the Riemannian distance.
-/

@[expose] public section

namespace JSPPenrose.GeometricMeasure

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

/-- The positive normalization making Hausdorff measure agree with Euclidean volume. -/
def normalization (dimension : ℕ) : ℝ≥0 :=
  Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin dimension)))
    (Measure.hausdorffMeasure (dimension : ℝ))

theorem normalization_pos (dimension : ℕ) : 0 < normalization dimension :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Hausdorff measure with the same dimensional normalization as Euclidean volume. -/
def ofDimension (dimension : ℕ) (X : Type*) [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  Measure.euclideanHausdorffMeasure dimension

theorem euclidean_eq_volume (dimension : ℕ) :
    ofDimension dimension (EuclideanSpace ℝ (Fin dimension)) = volume :=
  EuclideanSpace.euclideanHausdorffMeasure_eq_volume dimension

theorem measurePreserving_isometryEquiv (dimension : ℕ) (e : X ≃ᵢ Y) :
    MeasurePreserving e (ofDimension dimension X) (ofDimension dimension Y) :=
  e.measurePreserving_euclideanHausdorffMeasure dimension

theorem isometryEquiv_image (dimension : ℕ) (e : X ≃ᵢ Y) (s : Set X) :
    ofDimension dimension Y (e '' s) = ofDimension dimension X s :=
  e.isometry.euclideanHausdorffMeasure_image s

theorem lipschitzOn_image_le (dimension : ℕ) {constant : ℝ≥0} {f : X → Y}
    {s : Set X} (h : LipschitzOnWith constant f s) :
    ofDimension dimension Y (f '' s) ≤
      (constant : ℝ≥0∞) ^ (dimension : ℝ) * ofDimension dimension X s := by
  have hbound := h.hausdorffMeasure_image_le (Nat.cast_nonneg dimension : (0 : ℝ) ≤ dimension)
  simp only [ofDimension, Measure.euclideanHausdorffMeasure_def, smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  calc
    (normalization dimension : ℝ≥0∞) * Measure.hausdorffMeasure (dimension : ℝ) (f '' s)
        ≤ normalization dimension * ((constant : ℝ≥0∞) ^ (dimension : ℝ) *
          Measure.hausdorffMeasure (dimension : ℝ) s) := by
            gcongr
    _ = _ := by ac_rfl

theorem integrable_iff_hausdorff (dimension : ℕ) {E : Type*}
    [NormedAddCommGroup E] {f : X → E} :
    Integrable f (ofDimension dimension X) ↔
      Integrable f (Measure.hausdorffMeasure (dimension : ℝ)) := by
  rw [ofDimension, Measure.euclideanHausdorffMeasure_def]
  exact integrable_smul_measure (by exact_mod_cast (normalization_pos dimension).ne')
    ENNReal.coe_ne_top

end

end JSPPenrose.GeometricMeasure
