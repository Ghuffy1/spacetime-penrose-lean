import JSPPenrose.AMOuterGradOp

/-! Scalar absorption at a high interior maximum. The height term absorbs the cut-off viscosity error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {W x m C V q B ν u F H T Y Z : ℝ}

private theorem high_inputs (hW : 1 ≤ W) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hC : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1)
    (hq : W ^ 2 = 1 + q) (hu : |m * u| ≤ C) (h : 1000 * C ^ 2 ≤ m * x ^ 2 * W) :
    0 < x ∧ W ^ 2 ≤ 2 * q ∧ 1 ≤ x * W ^ 2 ∧ 1000 * C * |u| ≤ x ^ 2 * W := by
  have hw := one_pos.trans_le hW
  have hc := one_pos.trans_le hC
  have hl : 2 ≤ x ^ 2 * W := calc
    2 ≤ 1000 * C ^ 2 := by nlinarith only [hC]
    _ ≤ m * x ^ 2 * W := h
    _ ≤ x ^ 2 * W := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hm1
  have hxx : x ^ 2 ≤ 1 := by nlinarith
  have hww := hl.trans (mul_le_of_le_one_left hw.le hxx)
  refine ⟨lt_of_le_of_ne hx ?_, by nlinarith only [hww,hq], ?_, ?_⟩
  · intro hh
    rw [← hh] at hl
    norm_num at hl
  · have hxx' : x ^ 2 ≤ x := by nlinarith
    have hww' : W ≤ W ^ 2 := by nlinarith
    exact le_trans (by norm_num : (1:ℝ) ≤ 2) (hl.trans (mul_le_mul hxx' hww' hw.le hx))
  · rw [abs_mul, abs_of_pos hm] at hu
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [h, mul_le_mul_of_nonneg_left hu hc.le]

private theorem lower_terms (hW : 0 < W) (hx : 0 < x) (hx1 : x ≤ 1)
    (hC : 1 ≤ C) (hν : 0 ≤ ν) (hq : 0 ≤ q) (hq' : q ≤ W ^ 2)
    (hB : B = 100 * C ^ 2) (hu : 1000 * C * |u| ≤ x ^ 2 * W)
    (hV : x ^ 4 * V ≤ 2 * x ^ 3 * W ^ 2 * C + 2 * B * |u| * W)
    (hh : -(2 * C * (1 + ν * W)) ≤ H) (hy : Y ≤ C ^ 2 * (1 + ν * W)) :
    10 * C * x ^ 5 * ((1 + ν * W) * W ^ 2 + V) -
      q / 2 * (4 * x ^ 4 * H - 20 * x ^ 3 * Y) ≤
      60 * (C ^ 2 * x ^ 3 * W ^ 2 + C ^ 2 * x * ν * W ^ 3) := by
  have hc := one_pos.trans_le hC
  have hs : C ≤ C ^ 2 := by nlinarith only [hC]
  have h3 : x ^ 3 ≤ x := pow_le_of_le_one hx.le hx1 (by decide)
  have h4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have h5 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by decide)
  have ha : 0 ≤ 1 + ν * W := by positivity
  have ht : C ^ 2 * x ^ 3 * W ^ 2 * (1 + ν * W) ≤
      C ^ 2 * x ^ 3 * W ^ 2 + C ^ 2 * x * ν * W ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ C ^ 2 * ν * W ^ 3 by positivity)]
  have hV' : C * x ^ 5 * V ≤ 11 / 5 * (C ^ 2 * x ^ 3 * W ^ 2) := by
    rw [hB] at hV
    linarith only [mul_le_mul_of_nonneg_left hV (show 0 ≤ C * x by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ C ^ 2 * x * W by positivity),
      mul_le_mul_of_nonneg_right h4 (show 0 ≤ C ^ 2 * W ^ 2 by positivity)]
  have hf : C * x ^ 5 * W ^ 2 * (1 + ν * W) ≤
      C ^ 2 * x ^ 3 * W ^ 2 * (1 + ν * W) := by gcongr
  have hg : C * x ^ 4 * q * (1 + ν * W) ≤
      C ^ 2 * x ^ 3 * W ^ 2 * (1 + ν * W) := by gcongr
  have hj : C ^ 2 * x ^ 3 * q * (1 + ν * W) ≤
      C ^ 2 * x ^ 3 * W ^ 2 * (1 + ν * W) := by gcongr
  linarith only [ht,hV',hf,hg,hj,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ x ^ 4 * q by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ x ^ 3 * q by positivity),
    show 0 ≤ C ^ 2 * x ^ 3 * W ^ 2 by positivity,
    show 0 ≤ C ^ 2 * x * ν * W ^ 3 by positivity]

private theorem height_terms (hW : 0 < W) (hx : 0 < x) (hx1 : x ≤ 1)
    (hC : 1 ≤ C) (hν : 0 ≤ ν) (hxw : 1 ≤ x * W ^ 2)
    (hB : B = 100 * C ^ 2) (hu : 1000 * C * |u| ≤ x ^ 2 * W)
    (hF : |F| ≤ 3 * C) (hT : |T| ≤ C * W) :
    16 * B * u * (1 / W ^ 2 + ν * W) * T - 2 * B * x * (u * W * F) ≤
     5 * (C ^ 2 * x ^ 3 * W ^ 2 + C ^ 2 * x * ν * W ^ 3) := by
  have hc := one_pos.trans_le hC
  have h1 : u * W * F ≥ -(3 * C * |u| * W) := by
    have h := mul_le_mul_of_nonneg_left hF (show 0 ≤ |u * W| by positivity)
    rw [← abs_mul, abs_mul u W, abs_of_pos hW] at h
    linarith only [(abs_le.mp h).1]
  have h2 : u * T / W ^ 2 ≤ x ^ 3 * W ^ 2 / 1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hT (abs_nonneg u)
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hu hW.le,
      mul_le_mul_of_nonneg_right hxw (show 0 ≤ x ^ 2 * W ^ 2 by positivity)]
  have h3 : u * T * ν * W ≤ x * ν * W ^ 3 / 1000 := by
    have h := mul_le_mul_of_nonneg_left hT (abs_nonneg u)
    rw [← abs_mul] at h
    have h4 : u * T ≤ x * W ^ 2 / 1000 := by
      linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_right hu hW.le,
        mul_le_mul_of_nonneg_right hx1 (show 0 ≤ x * W ^ 2 by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ ν * W by positivity)]
  subst B
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ C ^ 2 * x by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ C ^ 2 * x * W by positivity),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg C), mul_le_mul_of_nonneg_left h3 (sq_nonneg C),
    show 0 ≤ C ^ 2 * x ^ 3 * W ^ 2 by positivity, show 0 ≤ C ^ 2 * x * ν * W ^ 3 by positivity]

theorem critical_estimate (hW : 1 ≤ W) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hC : 1 ≤ C) (hν : 0 ≤ ν) (hm : 0 < m) (hm1 : m ≤ 1)
    (hq : W ^ 2 = 1 + q) (hu : |m * u| ≤ C) (hB : B = 100 * C ^ 2)
    (hV : x ^ 4 * V ≤ 2 * x ^ 3 * W ^ 2 * C + 2 * B * |u| * W)
    (hh : -(2 * C * (1 + ν * W)) ≤ H) (hy : Y ≤ C ^ 2 * (1 + ν * W))
    (hF : |F| ≤ 3 * C) (hT : |T| ≤ C * W)
    (hz : m * W * q - 10 * C * ((1 + ν * W) * W ^ 2 + V) ≤ Z)
    (hcritical : x ^ 5 * Z +
      q / 2 * (4 * x ^ 4 * H - 20 * x ^ 3 * Y) +
      2 * B * x * (u * W * F + (1 / W ^ 2 + ν * W) * q) -
      16 * B * u * (1 / W ^ 2 + ν * W) * T ≤ 0) :
    m * x ^ 2 * W < 1000 * C ^ 2 := by
  by_contra! h
  obtain ⟨hx',hq',hxw,hs⟩ := high_inputs hW hx hx1 hC hm hm1 hq hu h
  have hq0 : 0 ≤ q := by linarith only [sq_nonneg W, hq']
  have hw := one_pos.trans_le hW
  have hc := one_pos.trans_le hC
  have hlow := lower_terms hw hx' hx1 hC hν hq0 (show q ≤ W ^ 2 by linarith only [hq])
    hB hs hV hh hy
  have hhi := height_terms hw hx' hx1 hC hν hxw hB hs hF hT
  have hμ : 500 * C ^ 2 * x ^ 3 * W ^ 2 ≤ m * x ^ 5 * W * q := by
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x ^ 3 * q by positivity),
      mul_le_mul_of_nonneg_left hq' (show 0 ≤ C ^ 2 * x ^ 3 by positivity)]
  have hn : 100 * C ^ 2 * x * ν * W ^ 3 ≤ 2 * B * x * ((1 / W ^ 2 + ν * W) * q) := by
    rw [hB]
    have h0 : 0 ≤ C ^ 2 * x * (1 / W ^ 2) * q := by positivity
    linarith only [h0, mul_le_mul_of_nonneg_left hq' (show 0 ≤ C ^ 2 * x * ν * W by positivity)]
  linarith only [hcritical,hμ,hn,hlow,hhi,mul_le_mul_of_nonneg_left hz (pow_nonneg hx 5),
    show 0 < C ^ 2 * x ^ 3 * W ^ 2 by positivity, show 0 ≤ C ^ 2 * x * ν * W ^ 3 by positivity]

end JSPPenrose.AMOuter.Gradient
