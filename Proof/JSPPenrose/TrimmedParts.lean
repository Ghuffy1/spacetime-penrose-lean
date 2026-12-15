import JSPPenrose.CutoffSources

/-! Integration of the compactly trimmed fields against arbitrary smooth weights by parts, in full space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {w : E → ℝ} {H : Field}

theorem trim_compact (H : Field) (i j : I) : HasCompactSupport (trim H i j) :=
  IsCompact.of_isClosed_subset cut.compact (isClosed_tsupport _)
    (tsupport_mul_subset_left (f := cut.fn) (g := H i j))

theorem trim_regular (h : Regular H) : Regular (trim H) :=
  fun i j => cut.smooth.mul (h i j)

theorem weighted_test_integrable {u : E → ℝ} (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Integrable (fun x => w x * u x) :=
  (hw.continuous.mul hu.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem trimmed_scalar_parts (hw : ContDiff ℝ ∞ w) (h : Regular H) :
    (∫ x, w x * linearScalar (trim H) x) =
    ∑ i, ∑ j, ∫ x, ∂ₑ j (∂ₑ i w) x * trim (traceChange 1 H) i j x := by
  let A := trim (traceChange 1 H)
  have hr : Regular A := trim_regular (h.trace 1)
  have hc (i j : I) : HasCompactSupport (A i j) := trim_compact _ _ _
  have h₁ (i j : I) : HasCompactSupport (∂ₑ j (A i j)) :=
    (hc i j).fderiv_apply ℝ (spatialDirection j)
  have hi (i j : I) : Integrable (fun x => w x * ∂ₑ i (∂ₑ j (A i j)) x) :=
    weighted_test_integrable hw (smooth_partial (smooth_partial (hr i j) j) i)
      ((h₁ i j).fderiv_apply ℝ (spatialDirection i))
  simp only [linearScalar,trim_trace,doubleDiv,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hi i j]
  apply Finset.sum_congr rfl
  intro j _
  rw [compact_ibp hw (smooth_partial (hr i j) j) (h₁ i j),
    compact_ibp (smooth_partial hw i) (hr i j) (hc i j),neg_neg]

theorem trimmed_vector_parts (hw : ContDiff ℝ ∞ w) (h : Regular H) (i : I) :
    (∫ x, w x * linearMomentum (trim H) i x) =
    - ∑ j, ∫ x, ∂ₑ j w x * trim (traceChange 1 H) i j x := by
  let A := trim (traceChange 1 H)
  have hr : Regular A := trim_regular (h.trace 1)
  have hc (j : I) : HasCompactSupport (A i j) := trim_compact _ _ _
  have hi (j : I) : Integrable (fun x => w x * ∂ₑ j (A i j) x) :=
    weighted_test_integrable hw (smooth_partial (hr i j) j)
      ((hc j).fderiv_apply ℝ (spatialDirection j))
  simp only [linearMomentum,trim_trace,Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi j,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => compact_ibp hw (hr i j) (hc j) j

end JSPPenrose.RestCorrection
