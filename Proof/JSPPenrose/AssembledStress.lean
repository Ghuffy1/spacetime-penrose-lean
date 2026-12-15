import JSPPenrose.CompactMomentCover

/-! Assemble arbitrary row solutions with a common affine remainder into the symmetric momentum tensor. -/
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

def assembled (V : I → Source) (g : Source) (A : I → Field) (i j : I) (x : E) : ℝ :=
  liftStress A i j x - centered V i j * g x

variable (V : I → Source) (g : Source) {A : I → Field}

theorem assembled_symmetric (h : ∀ k, Symmetric (A k)) : Symmetric (assembled V g A) := by
  intro i j
  funext x
  rw [assembled,assembled,lift_symmetric h i j,centered,centered,add_comm]

theorem assembled_local {K : Set E} (hc : IsClosed K)
    (h : ∀ k, Localized (A k) K) (hg : tsupport g.fn ⊆ K) :
    Localized (assembled V g A) K := by
  intro i j
  refine closure_minimal ?_ hc
  intro x hx
  by_contra he
  have ht : liftStress A i j x = 0 := by
    by_contra hh
    exact he (lift_local hc h i j (subset_tsupport _ hh))
  have hz : g x = 0 := by by_contra hh; exact he (hg (subset_tsupport _ hh))
  apply hx
  simp [assembled,ht,hz]

theorem assembled_div (hr : ∀ k, Regular (A k))
    (hd : ∀ i x, doubleDiv (A i) x = V i x - (V i).remainder g x) (i : I) (x : E) :
    linearMomentum (traceChange (1/2) (assembled V g A)) i x =
      V i x - vectorResidual V g i x := by
  have ha (j : I) : ∂ₑ j (assembled V g A i j) x =
      ∂ₑ j (liftStress A i j) x - ∂ₑ j (fun z => centered V i j * g z) x :=
    part_sub (lift_smooth hr i j) (contDiff_const.mul g.smooth) j x
  have hb (j : I) : (fun z : E => (z j * (V i).total - rotation V i j) * g z) =
      fun z => (V i).flux g j z + centered V i j * g z := by
    funext z
    simp only [rotation,Source.flux,centered]
    ring
  rw [linearMomentum,trace_cancel]
  simp_rw [ha]
  rw [Finset.sum_sub_distrib,lift_div hr,hd,vectorResidual]
  have he (j : I) := part_add ((V i).flux_smooth g j)
    (contDiff_const (c := centered V i j) |>.mul g.smooth) j x
  simp_rw [hb,he]
  rw [Finset.sum_add_distrib]
  simp only [Source.remainder,Source.remainderField]
  ring

end JSPPenrose.RestCorrection
