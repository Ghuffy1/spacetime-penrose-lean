import JSPPenrose.DilationMargin
import JSPPenrose.AnnularLoss

/-! Position and margin when the scaled blend is returned to physical coordinates. -/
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

variable {G K : Field} {R : ℝ}

theorem restore_zoom (R : ℝ) (A : Field) :
    restore (zoom R 1 A) = zoom R 1 (restore A) := by
  funext i j x
  simp [restore,unitField,zoom]

theorem scaled_position (hr : 0 < R) {z : E} (hz : R ≤ ‖z‖) (hs : ‖z‖ ≤ 4 * R) :
    R⁻¹ • z ∈ window := by
  have e : ‖R⁻¹ • z‖ = ‖z‖ / R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]
  exact ⟨by rw [e,le_div_iff₀ hr,one_mul]; exact hz,by rw [e]; exact (div_le_iff₀ hr).mpr hs⟩

theorem margin_scaled_point (hg : Regular G) (hk : Regular K) (hr : 0 < R) (z : E) :
    margin (restore (zoom R 1 G)) (zoom R R K) (R⁻¹ • z) =
      R^2 * margin (restore G) K z := by
  rw [restore_zoom,zoom_margin (restored_regular hg) hk hr,smul_inv_smul₀ hr.ne']

theorem margin_unscale (hg : Regular G) (hk : Regular K) (hr : 0 < R) (z : E) :
    R^3 * margin (zoom R⁻¹ 1 (restore G)) (zoom R⁻¹ R⁻¹ K) z =
      R * margin (restore G) K (R⁻¹ • z) := by
  rw [zoom_margin (restored_regular hg) hk (inv_pos.mpr hr)]
  field_simp

theorem norm_undo (hr : 0 < R) (z : E) : ‖R⁻¹ • z‖ = ‖z‖ / R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),div_eq_inv_mul]

theorem undo_metric (G : Field) (hr : 0 < R) (i j : I) (z : E) :
    zoom R⁻¹ 1 (restore (zoom R 1 G)) i j z = restore G i j z := by
  simp [restore,unitField,zoom,smul_inv_smul₀ hr.ne']

theorem undo_tensor (K : Field) (hr : 0 < R) (i j : I) (z : E) :
    zoom R⁻¹ R⁻¹ (zoom R R K) i j z = K i j z := by
  simp [zoom,smul_inv_smul₀ hr.ne',inv_mul_cancel_left₀ hr.ne']

end JSPPenrose.RestCorrection
