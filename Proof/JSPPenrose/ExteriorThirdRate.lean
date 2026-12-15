import JSPPenrose.ExteriorCoupledJet

/-! The differentiated system closes at inverse-cube decay, using the shrinking spatial scale only to establish the drift estimate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

theorem coupled_third_rate (h : RegularEnd U D (1/2)) {q B : ℝ}
    (hg : TensorDecay 3 q (fun y => U.g y - 1)) (hq : 1/2 < q)
    (hp : ContDiff ℝ (⊤:ℕ∞) D.penalty)
    (hf : ∀ p, EndSmall p U.f) (hd : ∀ p i, EndSmall p (partialD i U.f))
    (hw : ∀ᶠ x in cocompact SpatialPoint, ∀ i, ContDiffAt ℝ 3 (U.systemVector i) x)
    (hb : 0 < B)
    (hv : ∀ᶠ x in cocompact SpatialPoint, ∀ i, |jetVector U.systemVector i x| ≤ B/‖x‖^2)
    (h₁ : SlowRate U.spatialScale 3 U.q) (h₂ : SlowJet U.spatialScale (fun _ => U.r) 0) :
    ∀ᶠ x in cocompact SpatialPoint,
      vSize (jetVector U.systemVector) x ≤ 20000*(4*B+1) / ‖x‖^3 := by
  have hs := h.normalized hg hq hw hv
  obtain ⟨hu,hv'⟩ := (h.stationary (tensorDecay_mono_order (by norm_num) hg) hq).fast_scales
    hf hd U.scale_le
  have hl (i : Option SpatialIndex) : SlowRate U.spatialScale 3 (L (D.A U) (U.systemVector i)) := by
    cases i with
    | none => exact hs.second hp hv' h₁ h₂
    | some i => exact hs.first_limit hu hv' i
  exact drift_conclusion hs.slope_end hb (jetVector_smooth hw) hv
    (scaled_L_derivative hs.principal (hs.C1.mono fun _ hx => hx.1) hw hl)

end JSPPenrose.FixedProfileJet.Exterior
