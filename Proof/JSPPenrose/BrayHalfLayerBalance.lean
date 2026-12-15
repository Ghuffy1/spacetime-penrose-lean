import JSPPenrose.BrayHalfShellSelection

/-! The strict gap is preserved when both relative losses are sufficiently small. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}

variable {B E ε X Y Z P W₀ M₀ t : ℝ}

structure Gap (B E ε : ℝ) : Prop where
  pos : 0 < ε
  small : 0 < 1-2049*ε
  strict : (1+2048*ε)*(2*Real.pi*E+ε) < (1-2049*ε)*(B/2-ε)

theorem gap_exists (h : 4*Real.pi*E < B) : ∃ ε, Gap B E ε := by
  let U := {s : ℝ | (1+2048*s)*(2*Real.pi*E+s) < (1-2049*s)*(B/2-s)}
  have hu : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have h0 : (0:ℝ) ∈ U := by
    change (1+2048*0)*(2*Real.pi*E+0) < (1-2049*0)*(B/2-0)
    linarith
  obtain ⟨r,hr,hh⟩ := isOpen_iff.mp hu 0 h0
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min r (1/2049) from by positivity)
  refine ⟨ε,hε,by linarith [(lt_min_iff.mp hε').2],hh ?_⟩
  rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hε.le]
  exact (lt_min_iff.mp hε').1

theorem Gap.contra (h : Gap B E ε)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hw : 0 ≤ W₀) (hm : 0 ≤ M₀)
    (hlive : 0 < X + W₀) (hstore : W₀ ≤ 4*X + 4*Y + 2040*Z) (ht : t ≤ ε)
    (hlo : M₀*B ≤ 2*(X + t*W₀ + ε*M₀))
    (hhi : 8*((1-ε)*X + Y + Z) ≤ (16*Real.pi*E+ε)*M₀ + ε*W₀) : False := by
  let Q := X+Y+Z
  have hQ : 0 < Q := by unfold Q; linarith
  have hW : W₀ ≤ 2048*Q := by unfold Q; linarith
  have he := h.pos
  have hεW := mul_le_mul_of_nonneg_left hW he.le
  have hb : (B/2-ε)*M₀ ≤ (1+2048*ε)*Q := by
    unfold Q at *
    linarith only [hlo,hεW,hy,hz,mul_le_mul_of_nonneg_right ht hw]
  have ha : (1-2049*ε)*Q ≤ (2*Real.pi*E+ε)*M₀ := by
    unfold Q at *
    linarith only [hhi,hεW,mul_nonneg he.le hm,mul_nonneg he.le hy,
      mul_nonneg he.le hz,mul_nonneg he.le hw]
  have hp : 0 < M₀ := by
    by_contra! hn
    have hzero := le_antisymm hn hm
    rw [hzero,mul_zero] at ha
    exact (mul_pos h.small hQ).not_ge ha
  linarith only [mul_le_mul_of_nonneg_left hb h.small.le,
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+2048*ε),
    mul_lt_mul_of_pos_right h.strict hp]

end JSPPenrose.BrayHalf.Shell
