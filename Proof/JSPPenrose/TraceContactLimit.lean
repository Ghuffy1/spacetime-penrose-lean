import JSPPenrose.TraceTangentialPassage
import JSPPenrose.TraceLevelTest

/-! A sequence of signed reparametrized contacts gives a one-sided bound on the limiting surface expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

attribute [local irreducible] tangentialValue covSquare firstLapse

theorem contact_limit {K : TensorField} {f₀ z : ℕ → SpatialPoint → ℝ}
    {n t : ℕ → ℝ} {y : ℕ → SpatialPoint} {hn : ∀ i, 0 < n i} {u : ℝ}
    (heq : ∀ i, TraceAt g K (f₀ i) (z i) (n i) (t i) (hn i) (y i))
    (ht : ∀ i, 0 < t i) (hs : |s| = 1)
    (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef) (hk : ContinuousAt K x)
    (hφ : ContDiffAt ℝ 2 φ x) (hv : grad φ x ≠ 0)
    (hφ' : ∀ i, ContDiffAt ℝ 2 φ (y i)) (hv' : ∀ i, grad φ (y i) ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hmono : Monotone ψ)
    (hm : ∀ i, IsLocalMax (fun p => φ p - ψ (signedCap s (t i) (f₀ i) p)) (y i))
    (hy : Tendsto y atTop (𝓝 x))
    (hu : Tendsto (fun i => signedCap s (t i) (f₀ i) (y i)) atTop (𝓝 u))
    (hr : Tendsto (fun i => t i / firstLapse g (f₀ i) (z i) (n i) (hn i) (y i)) atTop (𝓝 0)) :
    levelTest g K s φ x ≤ u := by
  have hG := (inv_smooth hg hp.det_pos.ne').continuousAt
  have hK : ContinuousAt (fun y => s • K y) x :=
    (show ContinuousAt (fun _ : SpatialPoint => s) x from continuousAt_const).smul hk
  have hH := test_hessian_continuous hg hp.det_pos.ne' hφ
  have hV := test_gradient_continuous hφ
  have hd : ContDiff ℝ 1 (deriv ψ) := (show ContDiff ℝ (1+1) ψ from hψ).deriv'
  have h₁ := (hd.continuous.tendsto u).comp hu
  have h₂ := ((hd.continuous_deriv le_rfl).tendsto u).comp hu
  unfold levelTest
  refine tangential_le_limit (hG.tendsto.comp hy) (hV.tendsto.comp hy)
    (hK.tendsto.comp hy) (hH.tendsto.comp hy) (covSquare_pos hp.inv hv)
    hu h₁ h₂ hr ?_
  intro i
  simpa only [Function.comp_apply,← mul_div_assoc] using
    (heq i).contact (ht i) hs (hφ' i) (hv' i) hψ hmono (hm i)

end JSPPenrose.FixedProfileJet.Exterior
