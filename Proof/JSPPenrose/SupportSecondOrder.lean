import JSPPenrose.SupportArc
import JSPPenrose.SupportFirstOrder

/-! The second variation of a supporting test is bounded above on directions tangent to the inner surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem SupportsBelow.arc (h : SupportsBelow φ f x) (hf : ContDiffAt ℝ 2 f x)
    (hφ : ContDiffAt ℝ 2 φ x) {v w : SpatialPoint} (hv : fderiv ℝ f x v = 0)
    (ha : secondForm f x v v + 2 * fderiv ℝ f x w < 0) :
    secondForm φ x v v + 2 * fderiv ℝ φ x w ≤ 0 := by
  let γ := supportArc x v w
  have he : γ 0 = x := arc_zero _ _ _
  have hc : ContDiffAt ℝ 2 γ 0 := (arc_smooth _ _ _).contDiffAt
  have h₁ : ContDiffAt ℝ 2 (f ∘ γ) 0 := (show ContDiffAt ℝ 2 f (γ 0) by rwa [he]).comp 0 hc
  have h₂ : ContDiffAt ℝ 2 (φ ∘ γ) 0 := (show ContDiffAt ℝ 2 φ (γ 0) by rwa [he]).comp 0 hc
  have hd := arc_chain hf v w
  have hm : IsLocalMax (f ∘ γ) 0 :=
    isLocalMax_of_deriv_deriv_neg (hd.2.trans_lt ha) (hd.1.trans hv) h₁.continuousAt
  have hm' : IsLocalMax (φ ∘ γ) 0 := by
    have hu : Tendsto γ (𝓝 0) (𝓝 x) := he ▸ hc.continuousAt.tendsto
    filter_upwards [hu.eventually h,hm] with t ht hm
    simpa only [Function.comp_apply,he] using ht (by simpa only [Function.comp_apply,he] using hm)
  exact (arc_chain hφ v w).2.symm.trans_le (second_deriv_nonpos hm' h₂)

theorem SupportsBelow.second (h : SupportsBelow φ f x) (hf : ContDiffAt ℝ 2 f x)
    (hφ : ContDiffAt ℝ 2 φ x) (hreg : grad f x ≠ 0) {a : ℝ} (ha : 0 < a)
    (he : ∀ v, fderiv ℝ φ x v = a * fderiv ℝ f x v)
    {v : SpatialPoint} (hv : fderiv ℝ f x v = 0) :
    secondForm φ x v v ≤ a * secondForm f x v v := by
  obtain ⟨q,hq⟩ := regular_direction hreg
  by_contra! hlt
  let t := -(secondForm f x v v + secondForm φ x v v/a)/4
  have ht : secondForm f x v v + 2*t < 0 := by
    unfold t
    field_simp
    linarith only [hlt]
  have ht' : 0 < secondForm φ x v v + 2*(a*t) := by
    unfold t
    field_simp
    linarith only [hlt]
  have h' := h.arc hf hφ (w:=t • q) hv (by rw [map_smul,hq,smul_eq_mul,mul_one]; exact ht)
  rw [he,map_smul,hq,smul_eq_mul,mul_one] at h'
  exact ht'.not_ge h'

end JSPPenrose.FixedProfileJet.Exterior
