import JSPPenrose.MomentumFluxOrder
import JSPPenrose.LinearizedFlux

/-! Rescaling the radial coordinate and momentum flux on the end. -/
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

variable {A H : Field} {σ : ℝ}

theorem radial_unchanged {r : ℝ} (hr : 0 < r) (z : E) (j : I) :
    (r⁻¹ • z : E) j / ‖r⁻¹ • z‖ = z j / ‖z‖ := by
  rw [PiLp.smul_apply,smul_eq_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    mul_div_mul_left _ _ (inv_ne_zero hr.ne')]

theorem zoom_radial_momentum (A H : Field) (i : I) {r : ℝ} (hr : 0 < r) (z : E) :
    momentumFluxIntegrand (toTensor (restore (zoom r 1 A))) (toTensor (zoom r r H))
        i (r⁻¹ • z) - radialContraction (fluxRows (zoom r r H) i) (r⁻¹ • z) =
    r ^ 1 * (momentumFluxIntegrand (toTensor (restore A)) (toTensor H) i z -
      radialContraction (fluxRows H i) z) := by
  rw [restore_zoom,pow_one]
  simp only [momentumFluxIntegrand,radialContraction,fluxRows,zoom_trace_value,zoom_value,
    zoom_trace,Matrix.smul_apply,smul_eq_mul,radial_unchanged hr,smul_inv_smul₀ hr.ne',
    mul_sub,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [zoom,smul_inv_smul₀ hr.ne',mul_assoc]

theorem DecayPair.flux_tail (h : DecayPair A H σ) (i : I) :
    TailOrder (σ+σ+1) (fun z =>
      momentumFluxIntegrand (toTensor (restore A)) (toTensor H) i z -
      radialContraction (fluxRows H i) z) := by
  obtain ⟨r,hw⟩ := h.near
  rw [show (1:ℝ) = ((1:ℕ):ℝ) by norm_num]
  apply tail_of_windows (m := 1) (hw.radial_error i)
  exact fun _ hr z => zoom_radial_momentum A H i hr z

theorem DecayPair.det_tail (h : DecayPair A H σ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : E, r < ‖z‖ → (toTensor (restore A) z).det ≠ 0 := by
  obtain ⟨r,hw⟩ := h.near
  obtain ⟨s,hs⟩ := eventually_atTop.1 (eventually_prod_principal_iff.mp hw.det_eventually)
  refine ⟨max 1 (max s (r+1)),one_pos.trans_le (le_max_left _ _),?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  obtain ⟨hsz,hrz⟩ := max_lt_iff.mp hz₂
  have hp : 0 < ‖z‖ := by linarith
  have he : radii r ‖z‖ = ‖z‖ := max_eq_right hrz.le
  have hd := hs ‖z‖ hsz.le (‖z‖⁻¹ • z) (scaled_position hp le_rfl (by linarith))
  dsimp only at hd
  rwa [he,restore_zoom,zoom_one,smul_inv_smul₀ hp.ne'] at hd

end JSPPenrose.RestCorrection
