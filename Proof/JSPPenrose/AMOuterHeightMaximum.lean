import JSPPenrose.AMOuterHeightCutoff
import JSPPenrose.AMOuterHeightEnergy

/-! Maximum principle on a compact height slab, independent of the forcing outside it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {C β z : ℝ}

private theorem maximum_algebra {W x t E Y F Q : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (ht : |t| ≤ 1) (hC : 1 ≤ C)
    (hm : 0 < m) (hm1 : m ≤ 1) (hW : 1 ≤ W) (he : W^2 = 1 + 2*E)
    (hb : x * β = 8 * t * E) (hq : Q ≤ 2)
    (hy : m * W * (2*E) - 4 * C * W^2 - 8 * C * |β| ≤ Y - β * W * F)
    (h : x^5 * Y + E * (4 * x^4 * (-2*t*(W*F) - 2*Q) -
      20 * x^3 * (-2*t*(-2*t*Q))) ≤ 0) :
    m * x^2 * W ≤ 150*C := by
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  have hw : 0 < W := lt_of_lt_of_le one_pos hW
  have hx2 : x^2 ≤ 1 := pow_le_one₀ hx.le hx1
  by_cases hsmall : W ≤ 2
  · have hml := mul_le_mul hm1 hx2 (sq_nonneg _) zero_le_one
    linarith only [mul_le_mul_of_nonneg_right hml hw.le,hsmall,hC]
  have he1 : 1 ≤ E := by nlinarith
  have he0 := one_pos.trans_le he1
  have hmax : x^2 * (Y - β * W * F) ≤ E * (8*x+80*t^2)*Q := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < x^3)).mp
    linear_combination h - x^4 * W * F * hb
  have ht2 : t^2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hq' : E * (8*x+80*t^2)*Q ≤ 176*E := by
    have hcoef : 8*x+80*t^2 ≤ 88 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ E * (8*x+80*t^2)),
      mul_le_mul_of_nonneg_left hcoef he0.le]
  have hb' : x^2 * |β| ≤ 8 * E := by
    have h' := congrArg abs hb
    rw [abs_mul,abs_of_pos hx,abs_mul,abs_mul,abs_of_pos he0,abs_of_pos (by norm_num : (0:ℝ)<8)] at h'
    linarith only [mul_le_mul_of_nonneg_right hx1 (by positivity : 0 ≤ x*|β|),h',
      mul_le_mul_of_nonneg_right ht he0.le]
  have hw' : x^2 * W^2 ≤ 3*E := by
    linarith only [mul_le_mul_of_nonneg_right hx2 (sq_nonneg W),he,he1]
  apply (mul_le_mul_iff_left₀ he0).mp
  linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg x),hmax,hq',
    mul_le_mul_of_nonneg_left hb' hc.le, mul_le_mul_of_nonneg_left hw' hc.le,
    mul_le_mul_of_nonneg_right hC he0.le,he0]

theorem Q_axis_le (hν : 0 ≤ ν) (hs : ν * D.jangWeight u p ^ 3 ≤ 1) :
    Q D u ν (D.gradient u p) (D.gradient u p) ≤ 2 := by
  rw [Q_axis, ← D.tangentNorm_sq]
  have hw := D.jangWeight_pos u p
  have hh : D.tangentNorm p (D.gradient u p) ^ 2 ≤ D.jangWeight u p ^ 2 := by
    rw [weight_sq]; linarith
  apply (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p)).trans
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith


theorem height_at_maximum (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hmx : IsLocalMax (score D u (heightCut u z) 0) p) (hx : 0 < heightCut u z p)
    (ht : |u p-z| ≤ 1) (hν : 0 ≤ ν) (hs : ν * D.jangWeight u p ^ 3 ≤ 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (hval : |m * u p| ≤ C)
    (heq : ∀ᶠ x in 𝓝 p, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) :
    m * heightCut u z p ^ 2 * D.jangWeight u p ≤ 150*C := by
  obtain ⟨β,hβ,hg⟩ := heightCut_critical hu hp hmx hx
  have h := second_balance hu (heightCut_smooth hu z) hp hmx hx.le hν heq.self_of_nhds
  obtain ⟨hgrad,hL⟩ := heightCut_jet D ν hu p z
  rw [hgrad,hL,Q_scale,Q_scale',eqn heq.self_of_nhds] at h
  simp only [mul_zero,zero_mul,add_zero,sub_zero] at h
  have hx1 : heightCut u z p ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine maximum_algebra hx hx1 ht hb.one hm hm1 (weight_one D u p) ?_ hβ
    (Q_axis_le hν hs) ?_ h
  · rw [weight_sq,energy_value]
    ring
  · have he := hb.parallel_energy (mem_interiorSmoothCoordinateChart_source hp)
      hu hν hs hval hg heq
    rw [energy_value, show ∀ a : ℝ, 2 * (a/2) = a by intro; ring]
    exact he

end JSPPenrose.AMOuter.Gradient
