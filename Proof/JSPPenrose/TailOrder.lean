import JSPPenrose.PhysicalSplice
import JSPPenrose.DecayIntegrability

/-! Converting uniform dilated bounds into unscaled power decay. -/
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

def TailOrder (a : ℝ) (f : E → ℝ) : Prop :=
  ∃ C ≥ (0:ℝ), ∃ r ≥ (1:ℝ), ∀ z : E, r < ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ (-a)

theorem tail_of_windows {r : ℝ} {m : ℕ} {f : E → ℝ} {u : ℝ × E → ℝ}
    (hu : u =O[windowFilter atTop] fun t => sqScale (powerRate (radii r) σ) t.1)
    (hf : ∀ t : ℝ, 0 < radii r t → ∀ z : E,
      u (t,(radii r t)⁻¹ • z) = radii r t ^ m * f z) :
    TailOrder (σ + σ + m) f := by
  obtain ⟨C,hc,h⟩ := hu.exists_nonneg
  obtain ⟨s,hs⟩ := eventually_atTop.1 (eventually_prod_principal_iff.mp h.bound)
  refine ⟨C,hc,max 1 (max s (r+1)),le_max_left _ _,?_⟩
  intro z hz
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  obtain ⟨hsz,hrz⟩ := max_lt_iff.mp hz₂
  have hp : 0 < ‖z‖ := by linarith
  have he : radii r ‖z‖ = ‖z‖ := max_eq_right hrz.le
  have hu' := hs ‖z‖ hsz.le (‖z‖⁻¹ • z) (scaled_position hp le_rfl (by linarith))
  have hf' := hf ‖z‖ (he.symm ▸ hp) z
  rw [he] at hf'
  change ‖u (‖z‖,‖z‖⁻¹ • z)‖ ≤ C * ‖radii r ‖z‖ ^ (-σ) * radii r ‖z‖ ^ (-σ)‖ at hu'
  rw [hf',he,norm_mul,Real.norm_of_nonneg (pow_pos hp m).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (-σ) * ‖z‖ ^ (-σ))] at hu'
  apply le_of_mul_le_mul_left _ (pow_pos hp m)
  refine hu'.trans (le_of_eq ?_)
  rw [mul_left_comm (‖z‖ ^ m),← Real.rpow_natCast,← Real.rpow_add hp,← Real.rpow_add hp]
  ring_nf

end JSPPenrose.RestCorrection
