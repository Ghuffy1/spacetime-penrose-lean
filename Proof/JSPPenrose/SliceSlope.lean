import JSPPenrose.ParametricVacuum
import JSPPenrose.ShellPositive

/-! Positivity of the induced quadratic form from the spatial Jacobian and the slope inequality. -/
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

structure SliceSlope (t : E → ℝ) (Y : E → E) (γ : ℝ) (p x : E) : Prop where
  small : ‖p‖ < γ
  injective : Function.Injective (fderiv ℝ Y x)
  pairing : ∀ v, ⟪p,fderiv ℝ Y x v⟫ = γ * fderiv ℝ t x v

theorem SliceSlope.timelike (h : SliceSlope t Y γ p x) : 0 < γ :=
  (norm_nonneg _).trans_lt h.small

theorem SliceSlope.strict (h : SliceSlope t Y γ p x) {v : E} (hv : v ≠ 0) :
    |fderiv ℝ t x v| < ‖fderiv ℝ Y x v‖ := by
  have hn := norm_pos_iff.mpr ((map_ne_zero_iff _ h.injective).mpr hv)
  apply lt_of_mul_lt_mul_left _ h.timelike.le
  rw [← abs_of_pos h.timelike,← abs_mul,abs_of_pos h.timelike,← h.pairing]
  exact (abs_real_inner_le_norm _ _).trans_lt (mul_lt_mul_of_pos_right h.small hn)

theorem slice_quadratic (F : SliceFrame) (x v : E) :
    normForm (F.metric x) v =
      lor (∑ i, v i • F.tangent i x) (∑ i, v i • F.tangent i x) := by
  simp only [normForm,SliceFrame.metric,Matrix.of_apply,lor_sum,lor_smul,lor_sum_right,
    lor_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [lor_comm]; ring

theorem param_sum (m : ℝ) (t : E → ℝ) (Y : E → E) (x v : E) :
    (∑ i, v i • paramT m t Y i x) =
      (lapseAt m ‖Y x‖ * fderiv ℝ t x v,sizeAt m ‖Y x‖ • fderiv ℝ Y x v) := by
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst,paramT,smul_eq_mul,spacePart]
    conv_rhs => arg 2; arg 2; rw [← direction_sum v]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Prod.snd_sum,Prod.smul_snd,paramT,spacePart]
    conv_rhs => arg 2; arg 2; rw [← direction_sum v]
    simp only [map_sum,map_smul,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem param_quadratic (m : ℝ) (t : E → ℝ) (Y : E → E) (N : E → V) (x v : E) :
    normForm ((paramFrame m t Y N).metric x) v =
      (sizeAt m ‖Y x‖ * ‖fderiv ℝ Y x v‖)^2 - (lapseAt m ‖Y x‖ * fderiv ℝ t x v)^2 := by
  rw [slice_quadratic]
  simp only [paramFrame,spinFrame,param_sum,lor,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem SliceSlope.positive (h : SliceSlope t Y γ p x) (he : ExteriorPoint m (Y x)) (N : E → V) :
    ((paramFrame m t Y N).metric x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,SliceFrame.metric,Matrix.of_apply]
    exact lor_comm _ _
  intro v hv
  rw [normForm_matrix,param_quadratic,sub_pos,← sq_abs (lapseAt m ‖Y x‖ * _), abs_mul,
    abs_of_pos he.lapse]
  apply sq_lt_sq' <;> have ha := (mul_lt_mul_of_pos_left
    (h.strict (v := WithLp.toLp 2 v) (fun e => hv (congrArg WithLp.ofLp e))) he.lapse).trans_le
      (mul_le_mul_of_nonneg_right he.sizes (norm_nonneg _))
  · linarith [mul_nonneg he.lapse.le (abs_nonneg (fderiv ℝ t x (WithLp.toLp 2 v)))]
  · exact ha

end JSPPenrose.RestCorrection
