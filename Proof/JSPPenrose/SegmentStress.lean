import JSPPenrose.SegmentDivergence
import JSPPenrose.SegmentProduct

/-! The smooth symmetric tensor given by the second displacement moment, and its exact double divergence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.RestCorrection.Density
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (D : Density) (t : ℝ) (y x : E)

def stress (i j : I) (y : E) : ℝ :=
  ((D.vel i).vel j).avg (fun s => 1-s) y + ((D.flip.vel i).vel j).avg id y

theorem stress_symmetric (i j : I) : D.stress i j = D.stress j i := by
  funext y
  rw [stress,stress,D.vel_comm i j,D.flip.vel_comm i j]

theorem stress_smooth (i j : I) : ContDiff ℝ ∞ (D.stress i j) :=
  (((D.vel i).vel j).smooth_avg (w := fun s => 1-s) (by fun_prop)).add
    (((D.flip.vel i).vel j).smooth_avg contDiff_id)

theorem stress_div (i : I) :
    (fun z => ∑ j, ∂ₑ j (D.stress i j) z) =
      fun z => ((D.vel i).avg (fun _ => 1) z - (D.flip.vel i).avg (fun _ => 1) z) -
        (D.vel i).push 0 z := by
  funext z
  have h (j : I) : ∂ₑ j (D.stress i j) z =
      ∂ₑ j (((D.vel i).vel j).avg (fun s => 1-s)) z +
        ∂ₑ j (((D.flip.vel i).vel j).avg id) z :=
    part_add (((D.vel i).vel j).smooth_avg (by fun_prop)) (((D.flip.vel i).vel j).smooth_avg
      contDiff_id) j z
  simp_rw [h]
  rw [Finset.sum_add_distrib,(D.vel i).div_early,(D.flip.vel i).div_late,D.vel_mid]
  ring

theorem stress_double_div :
    (∑ i, ∑ j, ∂ₑ i (∂ₑ j (D.stress i j)) y) =
      D.flip.push 0 y - D.push 0 y - ∑ i, ∂ₑ i ((D.vel i).push 0) y := by
  have h (i : I) : (∑ j, ∂ₑ i (∂ₑ j (D.stress i j)) y) =
      (∂ₑ i ((D.vel i).avg (fun _ => 1)) y -
        ∂ₑ i ((D.flip.vel i).avg (fun _ => 1)) y) -
        ∂ₑ i ((D.vel i).push 0) y := by
    rw [← part_sum (F := fun j => ∂ₑ j (D.stress i j))
      (fun j => smooth_partial (D.stress_smooth i j) j),D.stress_div]
    have ha := (D.vel i).smooth_avg (w := fun _ => 1) contDiff_const
    have hb := (D.flip.vel i).smooth_avg (w := fun _ => 1) contDiff_const
    rw [part_sub (ha.sub hb) ((D.vel i).smooth_at_time 0),part_sub ha hb]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,D.div_unweighted,D.flip.div_unweighted,
    D.push_mid]
  ring

end JSPPenrose.RestCorrection.Density
