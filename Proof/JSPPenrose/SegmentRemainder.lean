import JSPPenrose.SegmentSource

/-! Localization of the affine residual, preservation of the total integral and a smooth local inverse modulo that residual. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace JSPPenrose.RestCorrection.Source
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (f g : Source)

def remainderField (y : E) : ℝ := f.total * g y + ∑ i, ∂ₑ i (f.flux g i) y

theorem remainder_smooth : ContDiff ℝ ∞ (f.remainderField g) :=
  (contDiff_const.mul g.smooth).add
    (ContDiff.sum fun i _ => smooth_partial (f.flux_smooth g i) i)

theorem flux_support (i : I) : tsupport (f.flux g i) ⊆ tsupport g.fn := by
  refine closure_minimal ?_ (isClosed_tsupport g.fn)
  intro x h
  exact subset_tsupport g.fn (right_ne_zero_of_mul h)

theorem remainder_support : tsupport (f.remainderField g) ⊆ tsupport g.fn := by
  refine closure_minimal ?_ (isClosed_tsupport g.fn)
  intro x h
  by_contra hx
  have hz : g x = 0 := by by_contra hh; exact hx (subset_tsupport g.fn hh)
  have hp (i : I) : ∂ₑ i (f.flux g i) x = 0 := by
    have hn : x ∉ tsupport (f.flux g i) := fun hi => hx (f.flux_support g i hi)
    have e : fderiv ℝ (f.flux g i) x = 0 := by
      by_contra hh
      exact hn (tsupport_fderiv_subset ℝ (subset_tsupport _ hh))
    simp [partialDerivative,e]
  apply h
  simp [remainderField,hz,hp]

def remainder : Source where
  fn := f.remainderField g
  smooth := f.remainder_smooth g
  compact := IsCompact.of_isClosed_subset g.compact (isClosed_tsupport _) (f.remainder_support g)

theorem local_inverse (h : g.total = 1) (y : E) :
    (∑ i, ∑ j, ∂ₑ i (∂ₑ j ((f.joint g).stress i j)) y) = f y - f.remainder g y := by
  rw [(f.joint g).stress_double_div, f.finish, f.start,h,one_mul]
  simp_rw [f.vel_start]
  exact sub_sub _ _ _

theorem remainder_total (h : g.total = 1) : (f.remainder g).total = f.total := by
  have hi (i : I) : Integrable (∂ₑ i (f.flux g i)) :=
    (smooth_partial (f.flux_smooth g i) i).continuous.integrable_of_hasCompactSupport
      ((f.flux_compact g i).fderiv_apply ℝ _)
  change (∫ y, f.total * g y + ∑ i, ∂ₑ i (f.flux g i) y) = _
  rw [integral_add (g.integrable.const_mul _) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i,integral_const_mul]
  change f.total * g.total + _ = _
  have hz (i : I) := compact_partial_integral (f.flux_smooth g i) (f.flux_compact g i) i
  simp [h,hz]

end JSPPenrose.RestCorrection.Source
