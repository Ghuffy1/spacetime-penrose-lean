import JSPPenrose.ExteriorScaledInputs

/-! The source separates into a weighted quadratic term, a decaying prescribed weight and terms with a squared first covector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

structure Parameters where
  n : ℝ
  hn : 0 < n
  τ : ℝ
  δ : ℝ
  κ : ℝ
  ε : ℝ
  size : ℝ
  penalty : ℝ → ℝ
  continuous : Continuous penalty

def slopeSq (g : CovariantTensor) (p : CartesianPoint) := max 0 (p ⬝ᵥ (g *ᵥ p))

theorem slope_scale (g : CovariantTensor) (a : ℝ) (p : CartesianPoint) :
    slopeSq g (a • p) = a^2 * slopeSq g p := by
  unfold slopeSq
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,mul_max_of_nonneg _ _ (sq_nonneg a),mul_zero]

theorem slope_ratio (g : CovariantTensor) (n : ℝ) (hn : 0<n) (j : Input) :
    1 - (denominator g n hn j)⁻¹ = (fluxWeight g n hn j)^2 * slopeNormSq g j := by
  have h := denominator_pos g n hn j
  rw [fluxWeight,div_pow,Real.sq_sqrt h.le]
  field_simp
  unfold denominator
  ring

variable (D : Parameters)

def Parameters.weight (s : State) := fluxWeight s.1⁻¹ D.n D.hn (reduced s)

def Parameters.lossAmplitude (s : State) :=
  D.penalty (D.n * (height s.1⁻¹ D.n D.hn (reduced s) + D.ε)) * D.size

def Parameters.remainder (s : State) (p : CartesianPoint) (q r : ℝ) :=
  factor D.n D.hn s / 4 * ((D.κ - D.lossAmplitude s) * q +
    (D.δ * D.τ * D.weight s - D.lossAmplitude s * (D.weight s)^2 * r) * slopeSq s.1⁻¹ p)

theorem Parameters.remainder_scale (s : State) (a : ℝ) (p : CartesianPoint) (q r : ℝ) :
    D.remainder s (a • p) (a^2 * q) r = a^2 * D.remainder s p q r := by
  rw [remainder,remainder,slope_scale]
  ring

end JSPPenrose.FixedProfileJet.Exterior
