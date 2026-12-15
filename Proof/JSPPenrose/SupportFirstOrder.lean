import JSPPenrose.TraceStrictTest
import JSPPenrose.ExteriorSecondForm

/-! First-order comparison of two regular defining functions supporting nested regions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def SupportsBelow (φ f : SpatialPoint → ℝ) (x : SpatialPoint) : Prop :=
  ∀ᶠ y in 𝓝 x, f y ≤ f x → φ y ≤ φ x

theorem SupportsBelow.direction (h : SupportsBelow φ f x) (hf : DifferentiableAt ℝ f x)
    (hφ : DifferentiableAt ℝ φ x) {v : SpatialPoint} (hv : fderiv ℝ f x v < 0) :
    fderiv ℝ φ x v ≤ 0 := by
  let γ := fun t : ℝ => x + t • v
  have e : γ 0 = x := by simp [γ]
  have d : HasDerivAt γ v 0 := hasDerivAt_add_smul _ _ _
  have h₁ : HasDerivAt (f ∘ γ) (fderiv ℝ f x v) 0 :=
    (show HasFDerivAt f (fderiv ℝ f x) (γ 0) by rw [e]; exact hf.hasFDerivAt).comp_hasDerivAt 0 d
  have h₂ : HasDerivAt (φ ∘ γ) (fderiv ℝ φ x v) 0 :=
    (show HasFDerivAt φ (fderiv ℝ φ x) (γ 0) by rw [e]; exact hφ.hasFDerivAt).comp_hasDerivAt 0 d
  have hh : ∀ᶠ t in 𝓝 0, f (γ t) ≤ f x → φ (γ t) ≤ φ x :=
    (show Tendsto γ (𝓝 0) (𝓝 x) from e ▸ d.continuousAt.tendsto).eventually h
  apply le_of_tendsto h₂.tendsto_slope_zero_right
  filter_upwards [h₁.tendsto_slope_zero_right.eventually_lt_const hv,
    self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with t ht ht' he
  simp only [smul_eq_mul,zero_add,Function.comp_apply,e] at ht ⊢
  have hi : 0 < t⁻¹ := inv_pos.mpr ht'
  have hd : f (γ t) < f x := sub_neg.mp (neg_of_mul_neg_right ht hi.le)
  exact mul_nonpos_of_nonneg_of_nonpos hi.le (sub_nonpos.mpr (he hd.le))

theorem regular_direction (hv : grad f x ≠ 0) :
    ∃ v, fderiv ℝ f x v = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, grad f x i ≠ 0 :=
    not_forall.mp (fun h => hv (funext h))
  refine ⟨(grad f x i)⁻¹ • spatialDirection i,?_⟩
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hi

theorem SupportsBelow.multiplier (h : SupportsBelow φ f x) (hf : DifferentiableAt ℝ f x)
    (hφ : DifferentiableAt ℝ φ x) (hv : grad f x ≠ 0) (hu : grad φ x ≠ 0) :
    ∃ a > (0:ℝ), ∀ v, fderiv ℝ φ x v = a * fderiv ℝ f x v := by
  obtain ⟨w,hw⟩ := regular_direction hv
  let a := fderiv ℝ φ x w
  have ha : 0 ≤ a := by
    have hd := h.direction hf hφ (v:=-w) (by rw [map_neg,hw]; norm_num)
    rwa [map_neg,neg_nonpos] at hd
  have hle (v : SpatialPoint) : fderiv ℝ φ x v ≤ a * fderiv ℝ f x v := by
    have hb (t : ℝ) (ht : 0 < t) : fderiv ℝ φ x v ≤ (fderiv ℝ f x v + t) * a := by
      have hh := h.direction hf hφ (v:=v - (fderiv ℝ f x v + t) • w)
        (by rw [map_sub,map_smul,hw,smul_eq_mul]; linarith)
      rwa [map_sub,map_smul,smul_eq_mul,sub_nonpos] at hh
    have he := le_of_tendsto_of_tendsto tendsto_const_nhds
      ((show Continuous (fun t : ℝ => (fderiv ℝ f x v + t)*a) by fun_prop).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0)).tendsto
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ φ x v ≤ (fderiv ℝ f x v + t)*a from
        mem_of_superset self_mem_nhdsWithin fun t ht => hb t ht)
    simpa only [add_zero,mul_comm a] using he
  have he (v : SpatialPoint) : fderiv ℝ φ x v = a * fderiv ℝ f x v := by
    apply (hle v).antisymm
    simpa only [map_neg,mul_neg,neg_le_neg_iff] using hle (-v)
  refine ⟨a,ha.lt_of_ne fun e => hu ?_,he⟩
  funext i
  exact (he (spatialDirection i)).trans (by rw [← e,zero_mul]; rfl)

end JSPPenrose.FixedProfileJet.Exterior
