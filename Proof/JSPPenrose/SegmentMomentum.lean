import JSPPenrose.SegmentLift

/-! The symmetric momentum correction leaves only translation and rotation moments, with no conditions on the other first moments. -/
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

variable (V : I → Source) (g : Source)

def centered (i j : I) : ℝ := ((V i).moment j + (V j).moment i)/2

def rotation (i j : I) : ℝ := ((V i).moment j - (V j).moment i)/2

def rows (i : I) : Field := ((V i).joint g).stress

def vectorStress (i j : I) (x : E) : ℝ := liftStress (rows V g) i j x - centered V i j * g x

def vectorCorrection : Field := traceChange (1/2) (vectorStress V g)

def vectorResidual (i : I) (x : E) : ℝ :=
  (V i).total * g x +
    ∑ j, ∂ₑ j (fun z => (z j * (V i).total - rotation V i j) * g z) x

theorem rows_regular (i : I) : Regular (rows V g i) := (V i).stress_regular g

theorem vector_symmetric : Symmetric (vectorStress V g) := by
  intro i j
  have h : ∀ k, Symmetric (rows V g k) := fun k => (V k).stress_symmetric g
  funext x
  rw [vectorStress,vectorStress,lift_symmetric h i j,centered,centered,add_comm]

theorem vector_regular : Regular (vectorStress V g) := fun i j =>
  (lift_smooth (rows_regular V g) i j).sub (contDiff_const.mul g.smooth)

theorem vector_local {K : Set E} (hc : IsClosed K) (hk : Convex ℝ K)
    (hf : ∀ i, tsupport (V i).fn ⊆ K) (hg : tsupport g.fn ⊆ K) :
    Localized (vectorStress V g) K := by
  have h : ∀ k, Localized (rows V g k) K :=
    fun k => (V k).stress_local g hc hk (hf k) hg
  intro i j
  refine closure_minimal ?_ hc
  intro x hx
  by_contra he
  have ht : liftStress (rows V g) i j x = 0 := by
    by_contra hh
    exact he (lift_local hc h i j (subset_tsupport _ hh))
  have hz : g x = 0 := by by_contra hh; exact he (hg (subset_tsupport _ hh))
  apply hx
  simp [vectorStress,ht,hz]

theorem vector_correction (h : g.total = 1) (i : I) (x : E) :
    linearMomentum (vectorCorrection V g) i x = V i x - vectorResidual V g i x := by
  have hr := rows_regular V g
  have ha (j : I) : ∂ₑ j (vectorStress V g i j) x =
      ∂ₑ j (liftStress (rows V g) i j) x - ∂ₑ j (fun z => centered V i j * g z) x :=
    part_sub (lift_smooth hr i j) (contDiff_const.mul g.smooth) j x
  have hb (j : I) : (fun z : E => (z j * (V i).total - rotation V i j) * g z) =
      fun z => (V i).flux g j z + centered V i j * g z := by
    funext z
    simp only [rotation,Source.flux,centered]
    ring
  have hd : doubleDiv (rows V g i) x = V i x - (V i).remainder g x :=
    (V i).local_inverse g h x
  rw [linearMomentum,vectorCorrection,trace_cancel]
  simp_rw [ha]
  rw [Finset.sum_sub_distrib,lift_div hr,hd,vectorResidual]
  have he (j : I) := part_add ((V i).flux_smooth g j)
    (contDiff_const (c := centered V i j) |>.mul g.smooth) j x
  simp_rw [hb,he]
  rw [Finset.sum_add_distrib]
  simp only [Source.remainder,Source.remainderField]
  ring

theorem momentum_inverse {K : Set E} (hc : IsClosed K) (hk : Convex ℝ K)
    (hf : ∀ i, tsupport (V i).fn ⊆ K) (hg : tsupport g.fn ⊆ K)
    (h : g.total = 1) (hm : ∀ i, (V i).total = 0)
    (hv : ∀ i j, (V i).moment j = (V j).moment i) :
    Regular (vectorCorrection V g) ∧ Symmetric (vectorCorrection V g) ∧
      Localized (vectorCorrection V g) K ∧
      ∀ i, linearMomentum (vectorCorrection V g) i = (V i).fn := by
  refine ⟨(vector_regular V g).trace _,(vector_symmetric V g).trace _,
    (vector_local V g hc hk hf hg).trace hc _,?_⟩
  intro i
  funext x
  have e (j : I) : rotation V i j = 0 := by simp [rotation,hv i j]
  rw [vector_correction V g h]
  simp [vectorResidual,hm,e]

end JSPPenrose.RestCorrection
