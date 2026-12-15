import JSPPenrose.MomentTransport

/-! Splitting a compact source by a cutoff preserves the exact sum of the affine residuals. -/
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

variable {f u v : Source}

theorem split_total (he : ∀ z, f z = u z + v z) : f.total = u.total + v.total := by
  change (∫ x, f x) = _
  simp_rw [he]
  exact integral_add u.integrable v.integrable

theorem split_moment (he : ∀ z, f z = u z + v z) (i : I) :
    f.moment i = u.moment i + v.moment i := by
  change (∫ x, x i * f x) = _
  simp_rw [he,mul_add]
  exact integral_add (u.coord_integrable i) (v.coord_integrable i)

theorem split_remainder (g : Source) (he : ∀ z, f z = u z + v z) (y : E) :
    f.remainder g y = u.remainder g y + v.remainder g y := by
  have e (i : I) : f.flux g i = fun z => u.flux g i z + v.flux g i z := by
    funext z
    simp only [flux,split_total he,split_moment he]
    ring
  have hd (i : I) := part_add (u.flux_smooth g i) (v.flux_smooth g i) i y
  simp only [remainder,remainderField,split_total he,e,hd,Finset.sum_add_distrib]
  ring

def piece (a f : Source) : Source where
  fn x := a x * f x
  smooth := a.smooth.mul f.smooth
  compact := by
    exact HasCompactSupport.intro (K := tsupport a.fn) a.compact
      (fun x hx => not_ne_iff.mp fun hh => hx (subset_tsupport _ (left_ne_zero_of_mul hh)))

def rest (a f : Source) : Source where
  fn x := f x - a x * f x
  smooth := f.smooth.sub (a.smooth.mul f.smooth)
  compact := f.compact.sub (piece a f).compact

theorem piece_support (a f : Source) : tsupport (piece a f).fn ⊆ tsupport a.fn :=
  tsupport_mul_subset_left

theorem rest_support {a f : Source} {K U : Set E} (hc : IsClosed K)
    (hs : tsupport f.fn ⊆ K) (ho : IsOpen U) (ha : ∀ x ∈ U, a x = 1) :
    tsupport (rest a f).fn ⊆ K \ U := by
  refine closure_minimal ?_ (hc.sdiff ho)
  intro x hx
  constructor
  · apply hs
    apply subset_tsupport
    intro e
    exact hx (by simp [rest,e])
  · intro hi
    exact hx (by simp [rest,ha x hi])

theorem split_identity (a f : Source) (x : E) :
    f x = piece a f x + rest a f x := by
  simp [piece,rest]

end JSPPenrose.RestCorrection.Source
