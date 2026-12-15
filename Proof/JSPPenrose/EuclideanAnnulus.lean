import JSPPenrose.ConvexPatches
import Mathlib.Analysis.Normed.Module.Connected

/-! Connectedness of a Euclidean three-dimensional open annulus via radial scaling of the unit sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

def shell (a b : ℝ) : Set E := {x | a < ‖x‖ ∧ ‖x‖ < b}

theorem open_shell (a b : ℝ) : IsOpen (shell a b) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem connected_shell {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : IsConnected (shell a b) := by
  have h : IsConnected (Ioo a b ×ˢ sphere (0:E) (1:ℝ)) :=
    (isConnected_Ioo hab).prod (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      simp [SpatialPoint,SpatialIndex]) (0:E) zero_le_one)
  have he : (fun p : ℝ × E => p.1 • p.2) '' (Ioo a b ×ˢ sphere (0:E) (1:ℝ)) = shell a b := by
    ext x
    constructor
    · rintro ⟨⟨r,z⟩,⟨hr,hz⟩,rfl⟩
      have hn : ‖z‖ = 1 := by simpa using hz
      have h0 : 0 ≤ r := ha.trans hr.1.le
      change a < ‖r • z‖ ∧ ‖r • z‖ < b
      rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_nonneg h0]
      exact hr
    · intro hx
      have hn : 0 < ‖x‖ := ha.trans_lt hx.1
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,?_⟩,?_⟩
      · simp [norm_smul,hn.ne']
      · exact smul_inv_smul₀ hn.ne' _
  rw [←he]
  exact h.image _ (by fun_prop)

end JSPPenrose.RestCorrection
