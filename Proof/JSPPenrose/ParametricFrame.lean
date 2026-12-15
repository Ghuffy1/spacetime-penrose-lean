import JSPPenrose.ExteriorPoint

/-! The connection one-forms evaluated on an arbitrary smooth slice in isotropic coordinates. -/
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

def paramT (m : ℝ) (t : E → ℝ) (Y : E → E) (i : I) (z : E) : V :=
  (lapseAt m ‖Y z‖ * ∂ᵥ i t z, sizeAt m ‖Y z‖ • ∂ᵥ i Y z)

def paramFrame (m : ℝ) (t : E → ℝ) (Y : E → E) (N : E → V) : SliceFrame :=
  spinFrame (paramT m t Y) N (timeField m Y) (spaceField m Y)

theorem ExteriorPoint.tangent_smooth (h : ExteriorPoint m (Y x)) (ht : ContDiffAt ℝ ∞ t x)
    (hy : ContDiffAt ℝ ∞ Y x) (i : I) :
    ContDiffAt ℝ ∞ (paramT m t Y i) x :=
  ((h.lapse_smooth hy).mul (RestCorrection.space_smooth ht i)).prodMk
    ((h.size_smooth hy).smul (RestCorrection.space_smooth hy i))

theorem ExteriorPoint.jet (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x) (t : E → ℝ) :
    SpinAt (paramT m t Y) (timeField m Y) (spaceField m Y) x
      (schwarzJet (Y x) (potentialAt m ‖Y x‖)) := by
  refine ⟨rfl,rfl,h.time_smooth hy,h.space_smooth hy,fun i => ?_,fun i => ?_⟩
  · exact part_radius_vector (hy.differentiableAt (by simp)) h.pos
      (time_deriv h.pos h.lo h.hi) h.size i rfl
  · exact part_radius_vector (hy.differentiableAt (by simp)) h.pos
      (space_deriv h.pos h.lo) h.size i rfl

theorem ExteriorPoint.dlapse (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x)
    (t : E → ℝ) (i : I) :
    ∂ᵥ i (fun z => lapseAt m ‖Y z‖) x =
      lapseAt m ‖Y x‖ * ⟪timeField m Y x,(paramT m t Y i x).2⟫ := by
  rw [part_radius (hy.differentiableAt (by simp)) h.pos (lapse_deriv h.pos h.lo)]
  simp only [timeField,timeAt,timeCoeff,lapseAt,staticLapse,paramT,sizeAt,real_inner_smul_left,
    real_inner_smul_right]
  have := h.lo
  have := sub_pos.mpr h.hi
  have := h.pos
  field_simp

theorem ExteriorPoint.dsize (h : ExteriorPoint m (Y x)) (hy : ContDiffAt ℝ ∞ Y x)
    (t : E → ℝ) (i : I) :
    ∂ᵥ i (fun z => sizeAt m ‖Y z‖) x =
      sizeAt m ‖Y x‖ * ⟪spaceField m Y x,(paramT m t Y i x).2⟫ := by
  rw [part_radius (hy.differentiableAt (by simp)) h.pos (size_deriv m h.pos)]
  simp only [spaceField,spaceAt,spaceCoeff,paramT,sizeAt,real_inner_smul_left,
    real_inner_smul_right]
  have := h.lo
  have := h.pos
  field_simp

end JSPPenrose.RestCorrection
