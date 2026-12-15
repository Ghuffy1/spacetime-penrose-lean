import JSPPenrose.ExteriorSlowCoefficients
import JSPPenrose.ExteriorSource

/-! Quadratic scaling controls both the normalized value and the derivative of the geometric source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem FieldRates.covariant (h : FieldRates d D U) :
    SlowRate d (3/2) (coordinateHessian U.g U.f) := by
  have hg (i : SpatialIndex) : SlowJet d (fun _ => partialD i U.f) (0:ℝ) :=
    h.state.value.map (u:=fun s => s.2.2 i)
      ((contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd)) i)
  exact slow_pi fun i => slow_pi fun j => (h.hess i j).minus
    (slow_sum fun k => (h.christoffel k i j).value.right (hg k))

theorem FieldRates.energy (h : FieldRates d D U) :
    SlowRate d 3 (fun x => Exterior.energy D.n D.hn (U.state x)
      (grad U.z x) (coordinateHessian U.g U.f x)) := by
  have hz : SlowRate d (3/2) (grad U.z) := slow_pi h.grad_z
  have hv := h.state.value.prod (hz.jet.prod h.covariant.jet)
  have hr := hv.map ((energy_smooth D.n D.hn 0 0 0).of_le (m:=1) (by simp))
  have he : Exterior.energy D.n D.hn (flat 0) 0 0 = 0 := by
    simpa using (energy_scale D (flat 0) 0 0 0)
  dsimp only at hr
  rw [he] at hr
  apply hr.congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [energy_scale D,smul_eq_mul,pow_two,← Real.rpow_add hx,show (3:ℝ)/2+3/2 = 3 by norm_num]

theorem FieldRates.slopeSq (h : FieldRates d D U)
    (hv : ∀ i, SlowRate d 3 (partialD i U.f)) :
    SlowRate d 3 (fun x => Exterior.slopeSq (U.state x).1⁻¹ (U.state x).2.2) := by
  have hg (i : SpatialIndex) : SlowJet d (fun _ => partialD i U.f) (0:ℝ) :=
    h.state.value.map (u:=fun s => s.2.2 i)
      ((contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd)) i)
  have he := slow_sum fun i => slow_sum fun j => ((hv i).right
    ((h.inverse.entry i j).value.mul (hg j)))
  apply he.congr
  filter_upwards [h.state.value.value.eventually (inverse_positive 0)] with x hx
  rw [Exterior.slopeSq,max_eq_right (hx _)]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  rfl

end JSPPenrose.FixedProfileJet.Exterior
