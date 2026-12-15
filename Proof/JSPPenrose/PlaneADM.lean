import JSPPenrose.PlaneExpansion

/-! Realization of a timelike ADM vector by explicit plane fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable (b : Boost)

theorem Boost.outer_scale {x : E} (hx : b.m < ‖x‖) : b.scale x < 1 := by
  have hp := b.positive
  have hh : b.m < b.radius x := hx.trans_le (b.expands x)
  rw [scale,← div_eq_mul_inv,div_lt_one (hp.trans hh)]
  linarith

theorem Boost.plane_symm (x : E) (i j : I) : b.planeMetric x i j = b.planeMetric x j i := by
  simp only [planeMetric,Matrix.of_apply,Matrix.one_apply,eq_comm (a := i) (b := j)]
  ring

theorem Boost.form_symm (x : E) (i j : I) : b.planeK x i j = b.planeK x j i := by
  simp only [planeK,Matrix.of_apply,planeTerms,Matrix.one_apply,eq_comm (a := i) (b := j)]
  ring

theorem Boost.plane_pair :
    DecayPair (offset b.m b.planeMetric) (extend b.m b.planeK) 1 := by
  have hp := b.positive
  have hs (x : E) (hx : b.m < ‖x‖) := norm_pos_iff.mp (hp.trans hx)
  refine ⟨extend_regular hp (fun x hx => (b.metric_smooth (hs x hx)).sub contDiffAt_const),
    extend_regular hp (fun x hx => b.form_smooth (hs x hx) (b.outer_scale hx)),
    extend_symm hp ?_, extend_symm hp (fun x _ => b.form_symm x),by norm_num,
    tensorDecay_of_coordinate_tail_eq (extend_equal hp _) (b.plane_decay 2).1, ?_⟩
  · intro x _ i j
    simp only [Matrix.sub_apply,b.plane_symm x i j,Matrix.one_apply,eq_comm (a := i) (b := j)]
  · rw [show (1:ℝ) + 1 = 2 by norm_num]
    exact tensorDecay_of_coordinate_tail_eq (extend_equal hp _) (b.plane_decay 1).2

theorem Boost.plane_expansion :
    BoostExpansion b (offset b.m b.planeMetric) (extend b.m b.planeK) :=
  ⟨b.plane_pair,b.metric_remainder b.positive 1,b.form_remainder b.positive 0⟩

def Boost.adm (b : Boost) : ADMCharges b.planeMetric b.planeK :=
  b.plane_expansion.charges.ofCoordinateTailEq (3*b.m)
    (fun _ hx => (extend_metric b.positive b.planeMetric _ hx).symm)
    (fun _ hx => (extend_equal b.positive b.planeK _ hx).symm)

theorem Boost.energy : b.adm.energy = b.m * b.γ := rfl
theorem Boost.momentum : b.adm.momentum = b.m • b.p := rfl
theorem Boost.mass : b.adm.mass = b.m := b.plane_expansion.mass

theorem plane_realizes {g k : TensorField} (q : ADMCharges g k) (h : ‖q.momentum‖ < q.energy) :
    ∃ u : Boost, u.adm.energy = q.energy ∧ u.adm.momentum = q.momentum ∧ u.m = q.mass := by
  obtain ⟨u,hm,he,hp⟩ := Boost.of_timelike q.energy q.momentum h
  exact ⟨u,he,hp,hm⟩

end JSPPenrose.RestCorrection
