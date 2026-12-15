import JSPPenrose.LossAbsorption

/-! On the active band the lapse is at most exp(1) times the floor lapse. The possible negative source is bounded by two integrable weights. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def floorScale (n ε : ℝ) := Real.exp (1 - n*ε)

def firstCost (n ε size : ℝ) := floorScale n ε * size

def squareCost (n ε size δ τ : ℝ) := 2 * (firstCost n ε size)^2 / (δ*τ)

def deficit (n ε size δ τ p₀ p₁ : ℝ) :=
  firstCost n ε size * p₀ + squareCost n ε size δ τ * (p₀^2 + p₁^2)

theorem deficit_nonneg {n ε size δ τ p₀ p₁ : ℝ}
    (hC : 0 ≤ size) (hδ : 0 < δ) (hτ : 0 < τ) (h₀ : 0 ≤ p₀) :
    0 ≤ deficit n ε size δ τ p₀ p₁ := by
  unfold deficit squareCost firstCost floorScale
  positivity

theorem band_lapse {n ε t : ℝ} (hn : 0 < n) (he : 1 ≤ n*ε) (hb : n*(t+ε) < 1) :
    Real.exp (2*t) * profileLapse n t ≤ profileLapse n t ∧ profileLapse n t ≤ floorScale n ε := by
  have ht : t ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [he,hb] : n*t ≤ 0) hn
  constructor
  · exact mul_le_of_le_one_left (profileLapse_pos _ _).le
      (Real.exp_le_one_iff.mpr (by linarith only [ht]))
  rw [profileLapse_of_nonpos hn.le ht,floorScale,Real.exp_le_exp]
  linarith only [hb]

variable {S : System} {x : SpatialPoint}

theorem System.Matches.weighted_capillary (h : S.Matches x) :
    S.u x * along S.s S.F x =
      factor S.t x * S.l x * S.τ * S.l x * gradientPairing S.g S.f S.f x := by
  rw [h.weight_eq,h.capillary_eq,h.flux_weight,h.slope_sq]
  unfold lapseWeight
  have hw := (weight_pos S.g S.l S.f h.patch.positive).ne'
  field_simp

theorem System.Matches.penalty_bound (h : S.Matches x)
    {δ ε size p₀ p₁ : ℝ} {penalty : ℝ → ℝ} (hδ : 0 < δ) (hτ : 0 < S.τ)
    (he : 1 ≤ S.n * ε) (hC : 0 ≤ size) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁)
    (hpen : ∀ t, penalty t ≤ 1) (hoff : ∀ t, 1 ≤ t → penalty t = 0) :
    S.u x * S.loss ε size p₀ p₁ penalty x ≤ δ/4 * (S.u x * along S.s S.F x) +
      deficit S.n ε size δ S.τ p₀ p₁ := by
  have hu : 0 < S.u x := by
    rw [h.weight_eq]
    exact mul_pos (Real.exp_pos _) (mul_pos (profileLapse_pos _ _)
      (weight_pos _ _ _ h.patch.positive))
  rcases le_or_gt 1 (S.n*(S.t x+ε)) with off|band
  · rw [System.loss,hoff _ off,zero_mul,zero_mul,mul_zero]
    exact add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg hu.le (h.capillary_nonneg hτ.le))) (deficit_nonneg hC hδ hτ h₀)
  have hl : 0 < S.l x := profileLapse_pos _ _
  obtain ⟨low,high⟩ := band_lapse S.hn he band
  let L := factor S.t x * S.l x
  have hL : 0 ≤ L := mul_nonneg (Real.exp_pos _).le hl.le
  have hw : weight S.g S.l S.f x ^ 2 = S.D x :=
    Real.sq_sqrt (denominator_pos S.g S.l S.f h.patch.positive).le
  have heq : S.u x = L * weight S.g S.l S.f x := by
    rw [h.weight_eq,lapseWeight,←mul_assoc]
  have bd := absorb_band hL (low.trans high) hl high
    (weight_pos S.g S.l S.f h.patch.positive) (coordinateSquaredSlope_nonneg S.g S.f h.patch.positive)
    hδ hτ hC h₀ h₁ (hpen (S.n*(S.t x+ε))) hw heq
  rw [hw,add_assoc] at bd
  rw [h.weighted_capillary]
  exact bd

end JSPPenrose.Deformation
