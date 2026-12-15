import JSPPenrose.ExteriorSlowEnergy

/-! Control the differentiated divergence equation in the common principal matrix, including the floor and weight terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem FieldRates.factor (h : FieldRates d D U) :
    SlowJet d (fun _ x => Exterior.factor D.n D.hn (U.state x))
      (Exterior.factor D.n D.hn (flat 0)) :=
  h.state.value.map ((coefficients_smooth D.n D.hn 0).2.2.1.of_le (by simp))

theorem FieldRates.weight (h : FieldRates d D U) :
    SlowJet d (fun _ x => D.weight (U.state x)) (D.weight (flat 0)) := by
  have hv := (coefficients_smooth D.n D.hn 0).2.1
  have hp : mass D.n D.hn (flat 0) ≠ 0 :=
    inv_ne_zero (EndBarrier.flux_range _ D.n D.hn _).1.ne'
  have k := h.state.value.map ((hv.inv hp).of_le (m:=1) (by simp))
  simpa only [Pi.inv_apply,mass,inv_inv,Parameters.weight] using k

theorem FieldRates.amplitude (h : FieldRates d D U) (hp : ContDiff ℝ (⊤:ℕ∞) D.penalty) :
    SlowJet d (fun _ x => D.lossAmplitude (U.state x)) (D.lossAmplitude (flat 0)) := by
  have h₁ := (ht_smooth D.n D.hn 0).of_le (m:=1) (by simp)
  have h₂ : ContDiffAt ℝ 1 D.lossAmplitude (flat 0) :=
    ((hp.of_le (m:=1) (by simp)).contDiffAt.comp _
      (contDiffAt_const.mul (h₁.add contDiffAt_const))).mul contDiffAt_const
  exact h.state.value.map h₂

theorem FieldRates.remainder (h : FieldRates d D U) (hp : ContDiff ℝ (⊤:ℕ∞) D.penalty)
    (hv : ∀ i, SlowRate d 3 (partialD i U.f)) (hq : SlowRate d 3 U.q)
    (hr : SlowJet d (fun _ => U.r) 0) :
    SlowRate d 3 (fun x => D.remainder (U.state x) (U.state x).2.2 (U.q x) (U.r x)) := by
  have hl := h.amplitude hp
  have hw := h.weight
  have h₁ := hq.left ((SlowJet.constant d D.κ).sub hl)
  have h₂ := (h.slopeSq hv).left (((SlowJet.constant d (D.δ * D.τ)).mul hw).sub
    ((hl.mul (hw.mul hw)).mul hr))
  have h₃ := (h₁.plus h₂).left (h.factor.mul (SlowJet.constant d (4:ℝ)⁻¹))
  simpa only [Parameters.remainder,pow_two,div_eq_mul_inv] using h₃

theorem FieldRates.second (h : FieldRates d D U) (hp : ContDiff ℝ (⊤:ℕ∞) D.penalty)
    (hv : ∀ i, SlowRate d 3 (partialD i U.f)) (hq : SlowRate d 3 U.q)
    (hr : SlowJet d (fun _ => U.r) 0) :
    SlowRate d 3 (L (D.A U) U.z) := by
  have hs : SlowRate d 3 (D.secondRhs U) := (h.energy.left (SlowJet.constant d D.δ)).plus
    (h.remainder hp hv hq hr)
  have h₁ := slow_sum fun i => slow_sum fun j =>
    ((h.flux.entry i j).scalar i).mul (h.grad_z j)
  rw [show (3:ℝ)/2+3/2 = 3 by norm_num] at h₁
  have k := (hs.minus h₁).div h.factor (factor_flat D.n D.hn 0).ne'
  apply k.congr
  filter_upwards [h.solves,h.C1] with x hx hc
  apply (div_eq_iff (factor_pos D.n D.hn (U.state x) hx.positive.det_pos).ne').mpr
  rw [mul_comm (L _ _ _),hx.linear_second hc.2]
  rfl

end JSPPenrose.FixedProfileJet.Exterior
