import JSPPenrose.ExteriorSlowCoefficients

/-! Decay of the equation for the first spatial derivatives. The Hessian enters with a decaying coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem FieldRates.first (h : FieldRates d D U) {p : ℝ}
    (hf : SlowRate d p U.f) (hv : ∀ i, SlowRate d (3/2+p) (partialD i U.f))
    (hh : ∀ i j, SlowRate d p (fun x => Exterior.hess U.f x i j)) (k : SpatialIndex) :
    SlowRate d (3/2+p) (L (D.A U) (partialD k U.f)) := by
  have h₁ := ((h.massive.scalar k).mul hf).plus ((hv k).left h.massive.value)
  have h₂ := slow_sum (fun i => (((h.connection i).slope k).mul
    ((hv i).lower (show p < 3/2+p by linarith))).plus ((h.connection i).value.mul (hh k i)))
  have h₃ := slow_sum (fun i => slow_sum (fun j =>
    ((h.principal.entry i j).scalar k).mul (hh i j)))
  apply ((h₁.plus h₂).minus h₃).congr
  filter_upwards [h.solves,h.C1,h.massive.value.diff] with x hx ha hc
  rw [hx.linear_first ha.1,hx.rhs_derivative ha.1 hc]
  rfl

theorem FieldRates.first_limit (h : FieldRates d D U)
    (hf : SlowRate d 3 U.f) (hv : ∀ i, SlowRate d 3 (partialD i U.f)) (k : SpatialIndex) :
    SlowRate d 3 (L (D.A U) (partialD k U.f)) := by
  have eq : (3:ℝ)/2+3/2 = 3 := by norm_num
  rw [← eq]
  exact h.first (hf.lower (by norm_num)) (fun i => eq.symm ▸ hv i) h.hess k

end JSPPenrose.FixedProfileJet.Exterior
