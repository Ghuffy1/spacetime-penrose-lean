import JSPPenrose.TraceScaledFactors
import JSPPenrose.TraceProjection

/-! Exact coefficients for both signs after a monotone reparametrization, and the bound for the extra axial term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {g : CovariantTensor} {v w : CartesianPoint} {a s b : ℝ}

theorem projection_scale (g : CovariantTensor) (hg : g.PosDef) (n : ℝ)
    (hn : 0 < n) (j : Input) (hs : s^2 = 1) (ha : 0 < a)
    (hv : v = (a*s) • j.2.2.1) :
    let l := profileLapse n (height g n hn j)
    ∃ e ∈ Icc (0:ℝ) ((a/l)^2),
      tracePrincipal g n hn j = tangentMatrix g v e ∧
      fluxWeight g n hn j = a * (Real.sqrt (covSquare g v + (a/l)^2))⁻¹ := by
  intro l
  let p := profileSlope n (height g n hn j)
  let m := slopeNormSq g j
  have hp : 0 ≤ p := (profileSlope_bounds hn.le _).1
  have hm : 0 ≤ m := le_max_left _ _
  have hl : 0 < l := profileLapse_pos _ _
  have eq : covSquare g v = a^2 * m := by
    rw [hv,covSquare_scale,mul_pow,hs,mul_one]
    exact congrArg (a^2 * ·) (max_eq_right (covSquare_nonneg hg j.2.2.1)).symm
  let e := (a/l)^2 * (4/(p+4))
  refine ⟨e,scaled_error hp,?_,?_⟩
  · have hc : correction g n hn j = (covSquare g v + e)⁻¹ * a^2 := by
      rw [eq,correction,response,normSquareResponse,logarithmicSlope_profileLapse]
      exact scaled_correction ha hl hp hm
    unfold tracePrincipal tangentMatrix
    rw [hc]
    apply congrArg (g - ·)
    ext i k
    simp only [Matrix.smul_apply,Matrix.vecMulVec_apply,gradient,hv,Matrix.mulVec_smul,
      Pi.smul_apply,smul_eq_mul]
    ring_nf
    simp only [hs,mul_one]
  · rw [eq]
    exact scaled_flux_factor ha hl hm

theorem projection_error {e τ l : ℝ} (hl : 0 < l) (hs : s^2 = 1)
    (ha : 0 < a) (hv : 0 < covSquare g v) (he : e ∈ Icc 0 ((a/l)^2))
    (h : v = (a*s) • w) :
    τ^2 * covSquare (tangentMatrix g v e) w ≤ (τ/l)^2 := by
  have h₁ := (projection_defect he.1 hv).trans he.2
  have h₂ : a^2 * covSquare (tangentMatrix g v e) w ≤ (a/l)^2 := by
    rw [show a^2 = (a*s)^2 by rw [mul_pow,hs,mul_one],← covSquare_scale,h.symm]
    exact h₁
  have h₃ : covSquare (tangentMatrix g v e) w ≤ 1/l^2 := by
    rw [div_pow] at h₂
    field_simp at h₂ ⊢
    exact h₂
  rw [div_pow]
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg τ)).trans_eq (by ring)

end JSPPenrose.FixedProfileJet.Exterior
