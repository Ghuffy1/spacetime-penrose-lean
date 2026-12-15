import JSPPenrose.ExteriorCurrentCharge
import JSPPenrose.ExteriorRayPositive

/-! Positive limit of the divergence plus an integrable weight after normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem comparison_of_limits {a b c d k : ℕ → ℝ} {e u v : ℝ}
    (hb : Tendsto (fun i => (a i)⁻¹ * b i) atTop (𝓝 e))
    (hc : Tendsto (fun i => ((a i)⁻¹)^2 * c i) atTop (𝓝 u))
    (hd : Tendsto (fun i => ((a i)⁻¹)^2 * d i) atTop (𝓝 v))
    (hp : 0 < v + e^2) (hk : Tendsto k atTop atTop) :
    ∀ᶠ i in atTop, (k i)⁻¹ * c i < d i + (b i)^2 := by
  have hv : Tendsto (fun i => (k i)⁻¹) atTop (𝓝 0) := hk.inv_tendsto_atTop
  have hl := hv.mul hc
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_lt (hd.add (hb.pow 2)) hp] with i hi
  rw [mul_left_comm,mul_pow,← mul_add] at hi
  exact lt_of_mul_lt_mul_left hi (sq_nonneg _)

theorem Ray.current_good {z e : ℝ} {b k : ℕ → ℝ} (ht : R.t = 0)
    (hx : ∀ i, R.m i = ‖R.x i‖)
    (hz : Tendsto (fun i => R.m i * (R.u i).z (R.x i)) atTop (𝓝 z))
    (hb : Tendsto (fun i => (R.a i)⁻¹ * b i) atTop (𝓝 e))
    (hn : e + ‖R.T‖ + ‖R.p‖ = 1)
    (hk : Tendsto k atTop atTop) :
    ∀ᶠ i in atTop, (k i)⁻¹ * D.charge (R.u i) (R.x i) <
      spatialDivergence (D.current (R.u i)) (R.x i) + (b i)^2 := by
  obtain ⟨c,hc⟩ := R.charge_limit hx hz
  exact comparison_of_limits (c:=fun i => D.charge (R.u i) (R.x i))
    (d:=fun i => spatialDivergence (D.current (R.u i)) (R.x i)) (k:=k) (b:=b) (a:=R.a)
    hb hc (R.divergence_limit ht) (positive_total (s:=(1:ℝ)) one_ne_zero hn) hk

end JSPPenrose.FixedProfileJet.Exterior
