import JSPPenrose.RepairOutside

/-! The source strictly offsets any allowed deficit and preserves strictness on the original inner band. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {B C t m R ε r : ℝ} {x : E}

variable {g k : TensorField}

variable {S : Set FirstData} {d : FirstData} {n : E}

variable {G K : Field} {δ η : ℝ}


def chartMargin (g k : TensorField) (x : E) :=
  energyDensity g k x - Real.sqrt (momentumNormSq g k x)

theorem chartMargin_congr {u v : TensorField} (hg : g =ᶠ[𝓝 x] u) (hk : k =ᶠ[𝓝 x] v) :
    chartMargin g k x = chartMargin u v x := by
  simp only [chartMargin,energyDensity_congr hg hk,momentumNormSq,momentumDensity_congr hg hk,
    hg.eq_of_nhds]

theorem BentSplice.inner_margin (hs : BentSplice g k m B R η S G K)
    (hx : R/2 < ‖x‖) (hu : ‖x‖ < R) : margin G K x = chartMargin g k x := by
  have ht : ∀ᶠ z in 𝓝 x, ‖z‖ ∈ Ioo (R/2) R := continuous_norm.continuousAt.eventually (Ioo_mem_nhds hx hu)
  exact chartMargin_congr (g := toTensor G) (k := toTensor K)
    (ht.mono fun z hz => (hs.inner z hz.1 hz.2.le).1)
    (ht.mono fun z hz => (hs.inner z hz.1 hz.2.le).2)

theorem pay_algebra {u a v d : ℝ} (hu : 0 < u) (hf : u ≤ 2)
    (hd : 0 < d) (ha : -d ≤ a) (hv : d ≤ -v) :
    0 < u*a - 4*v := by
  linarith only [hd,hv,mul_le_mul_of_nonneg_left ha hu.le,
    mul_le_mul_of_nonneg_right hf hd.le]

theorem interior_pay {u a v : ℝ} (hu : 0 < u) (ha : 0 < a) (hv : 0 ≤ -v) :
    0 < u*a - 4*v := by
  linarith only [mul_pos hu ha,hv]

set_option maxHeartbeats 980000 in
theorem RepairParameters.strict_supply (h : RepairParameters S B C δ)
    (hs : BentSplice g k m B R (ε*δ) S G K) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hx : R/2 < ‖x‖) (hf : repairFactor (B+1) C R ε x ≤ 2)
    (hi : 0 < chartMargin g k x) :
    0 < repairSupply G K (repairFactor (B+1) C R ε) x := by
  have hp := hm.trans_le hr
  have hu : 0 < repairFactor (B+1) C R ε x :=
    one_pos.trans (repairValue_one C ‖x‖ (show 0 ≤ B+1 by linarith only [h.large]) hp he)
  rcases lt_or_ge (4*R) ‖x‖ with ht|ht
  · exact h.outside hs hm hr he ht
  rcases lt_or_ge ‖x‖ R with hz|hz
  · have hh := h.source hs hp he hx (ht.trans_lt (mul_lt_mul_of_pos_right
      (by linarith only [h.large] : 4 < B+1) hp))
    have hm' := (mul_nonneg (by positivity : 0 ≤ ε/R^3)
      (repairSpeed_nonneg (B+1) C (‖x‖/R))).trans hh
    have hpos : 0 < margin G K x := hi.trans_eq (hs.inner_margin hx hz).symm
    exact interior_pay (v := coordinateSource (toTensor G) (toTensor K) (repairFactor (B+1) C R ε) x) hu hpos hm'
  have hh := h.pays hs hp he hz ht
  have hd := hs.deficit x hz ht
  have hb : -(ε*δ/R^3) ≤ margin G K x := by
    rw [← neg_div,div_le_iff₀ (pow_pos hp 3),mul_comm (margin G K x)]
    exact hd
  have hq : 0 < ε*δ/R^3 := div_pos (mul_pos he h.speed) (by positivity)
  exact pay_algebra (v := coordinateSource (toTensor G) (toTensor K) (repairFactor (B+1) C R ε) x) hu hf hq hb hh

end JSPPenrose.RestCorrection
