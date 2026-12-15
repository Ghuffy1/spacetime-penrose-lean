import JSPPenrose.BendLimits

/-! Joint regularity at the zero-mass endpoint on each fixed annulus. -/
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

variable {b : Boost} (W : BendWindow b) {x : E}

local notation "U" => ℝ × E
variable {m : ℝ}


structure BendPoint (m : ℝ) (x : E) : Prop where
  nonneg : 0 ≤ m
  exterior : m < ‖x‖

theorem BendPoint.pos (h : BendPoint m x) : 0 < ‖x‖ := h.nonneg.trans_lt h.exterior

theorem BendPoint.spatial (h : BendPoint m x) : 0 < ‖W.space x‖ := h.pos.trans_le (W.expands x)

theorem BendPoint.lo (h : BendPoint m x) : 0 ≤ potentialAt m ‖W.space x‖ :=
  mul_nonneg (div_nonneg h.nonneg (by norm_num)) (inv_nonneg.mpr (norm_nonneg _))

theorem BendPoint.hi (h : BendPoint m x) : potentialAt m ‖W.space x‖ < 1 := by
  rw [potentialAt,← div_eq_mul_inv,div_lt_one (h.spatial W)]
  exact ((half_le_self h.nonneg).trans_lt h.exterior).trans_le (W.expands x)

theorem BendPoint.normal (h : BendPoint m x) : 0 < shiftSq m b.γ (W.space x) (W.tilt x) := by
  have hp := (W.slope h.pos).small
  rcases h.nonneg.eq_or_lt with he|he
  · subst m
    simp only [shiftSq,shiftVec,lapseAt,sizeAt,staticLapse,potentialAt,zero_div,zero_mul,
      add_zero,sub_zero,div_one,one_pow,one_smul,real_inner_self_eq_norm_sq]
    exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) b.future.le).mpr hp)
  · exact shiftSq_pos ⟨he,((half_lt_self he).trans h.exterior).trans_le (W.expands x)⟩ hp

theorem BendPoint.radius (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => ‖W.space c.2‖) (m,x) :=
  by
    have hs : ContDiffAt ℝ ∞ (fun c : U => W.space c.2) (m,x) :=
      (W.space_smooth h.pos).comp (f := Prod.snd) (m,x) contDiffAt_snd
    exact hs.norm ℝ (norm_pos_iff.mp (h.spatial W))

theorem BendPoint.potential (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => potentialAt c.1 ‖W.space c.2‖) (m,x) :=
  (contDiffAt_fst.div_const _).mul ((h.radius W).inv (h.spatial W).ne')

theorem BendPoint.lapse (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => lapseAt c.1 ‖W.space c.2‖) (m,x) :=
  (contDiffAt_const.sub (h.potential W)).div (contDiffAt_const.add (h.potential W)) (by
    change 1+potentialAt m ‖W.space x‖ ≠ 0
    have := h.lo W
    positivity)

theorem BendPoint.size (h : BendPoint m x) :
    ContDiffAt ℝ ∞ (fun c : U => sizeAt c.1 ‖W.space c.2‖) (m,x) :=
  (contDiffAt_const.add (h.potential W)).pow 2

end JSPPenrose.RestCorrection
