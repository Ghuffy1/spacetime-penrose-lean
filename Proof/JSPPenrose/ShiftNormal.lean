import JSPPenrose.SliceSlope

/-! The explicit future unit normal of a graph with spatial slope p divided by γ. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

variable {p : E} {γ : ℝ} {P : E → E}

def shiftVec (m : ℝ) (y p : E) : E := (lapseAt m ‖y‖ / sizeAt m ‖y‖) • p

def shiftSq (m γ : ℝ) (y p : E) : ℝ := γ^2 - ⟪shiftVec m y p,shiftVec m y p⟫

def shiftNormal (m γ : ℝ) (Y P : E → E) (x : E) : V :=
  (Real.sqrt (shiftSq m γ (Y x) (P x)))⁻¹ • (γ, shiftVec m (Y x) (P x))

def spaceFrame (m γ : ℝ) (t : E → ℝ) (Y P : E → E) :=
  paramFrame m t Y (shiftNormal m γ Y P)

theorem shiftSq_pos {y : E} (h : ExteriorPoint m y) (hs : ‖p‖ < γ) :
    0 < shiftSq m γ y p := by
  rw [shiftSq,sub_pos,real_inner_self_eq_norm_sq,shiftVec,norm_smul,
    Real.norm_eq_abs,abs_of_pos (div_pos h.lapse h.size)]
  apply sq_lt_sq₀ (mul_nonneg (div_pos h.lapse h.size).le (norm_nonneg p))
    ((norm_nonneg p).trans hs.le) |>.mpr
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg p)
    ((div_le_one h.size).mpr h.sizes)) hs

theorem shift_unit (h : ExteriorPoint m (Y x)) (hs : ‖P x‖ < γ) :
    lor (shiftNormal m γ Y P x) (shiftNormal m γ Y P x) = -1 := by
  have hp := shiftSq_pos h hs
  have he : lor (γ,shiftVec m (Y x) (P x)) (γ,shiftVec m (Y x) (P x)) =
      -(shiftSq m γ (Y x) (P x)) := by simp only [lor,shiftSq]; ring
  rw [shiftNormal,lor_smul,lor_smul_right,he,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hp.le]
  field_simp

theorem shift_orth (h : ExteriorPoint m (Y x)) (hs : SliceSlope t Y γ (P x) x) (i : I) :
    lor (paramT m t Y i x) (shiftNormal m γ Y P x) = 0 := by
  rw [shiftNormal,lor_smul_right]
  suffices he : lor (paramT m t Y i x) (γ, shiftVec m (Y x) (P x)) = 0 by rw [he,mul_zero]
  simp only [lor,paramT,spacePart,shiftVec,real_inner_smul_right,
    real_inner_comm (P x) _,hs.pairing]
  have := h.size
  field_simp
  ring

theorem shift_smooth (h : ExteriorPoint m (Y x)) (hs : ‖P x‖ < γ)
    (hy : ContDiffAt ℝ ∞ Y x) (hp : ContDiffAt ℝ ∞ P x) :
    ContDiffAt ℝ ∞ (shiftNormal m γ Y P) x := by
  have hv : ContDiffAt ℝ ∞ (fun z => shiftVec m (Y z) (P z)) x :=
    ((h.lapse_smooth hy).div (h.size_smooth hy) h.size.ne').smul hp
  have hz : ContDiffAt ℝ ∞ (fun z => shiftSq m γ (Y z) (P z)) x :=
    contDiffAt_const.sub (hv.inner ℝ hv)
  have hu := shiftSq_pos h hs
  exact ((hz.sqrt hu.ne').inv (Real.sqrt_pos.mpr hu).ne').smul (contDiffAt_const.prodMk hv)

theorem shift_basis (h : ExteriorPoint m (Y x)) (hs : SliceSlope t Y γ (P x) x) :
    SliceBasis (spaceFrame m γ t Y P) x :=
  ⟨shift_unit h hs.small,shift_orth h hs,hs.positive h _⟩

end JSPPenrose.RestCorrection
