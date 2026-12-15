import JSPPenrose.DeformationQuadraticMatch

/-! Substitution of the actual scalar load cancels the divergence and leaves the fraction of the quadratic source retained by the curvature. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

def System.loss (S : System) (ε size p₀ p₁ : ℝ) (penalty : ℝ → ℝ) (x : SpatialPoint) :=
  penalty (S.n * (S.t x + ε)) * size * (p₀ + (1 - (S.D x)⁻¹) * p₁)

def System.bulk (S : System) (δ ε size ρ p₀ p₁ : ℝ) (penalty : ℝ → ℝ) (x : SpatialPoint) :=
  density S.g x * FixedProfileJet.scalarLoad (S.inv x) (S.K x) S.n S.hn 0 δ S.τ
    ε size ρ p₀ p₁ penalty (S.jet x)

variable {S : System} {x : SpatialPoint}

theorem System.Matches.D_one (h : S.Matches x) : 1 ≤ S.D x := by
  change 1 ≤ 1 + S.l x ^ 2 * (differential S.f x ⬝ᵥ ((S.g x)⁻¹ *ᵥ differential S.f x))
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by
    change 0 ≤ gradientPairing S.g S.f S.f x
    exact coordinateSquaredSlope_nonneg S.g S.f h.patch.positive))

theorem System.Matches.loss_nonneg (h : S.Matches x)
    (ε : ℝ) {size p₀ p₁ : ℝ} {penalty : ℝ → ℝ}
    (hs : 0 ≤ size) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (hp : ∀ t, 0 ≤ penalty t) :
    0 ≤ S.loss ε size p₀ p₁ penalty x := by
  have a := sub_nonneg.mpr (inv_le_one_of_one_le₀ h.D_one)
  exact mul_nonneg (mul_nonneg (hp _) hs) (add_nonneg h₀ (mul_nonneg a h₁))

theorem System.Matches.bulk_eq (h : S.Matches x) (δ ε size ρ p₀ p₁ : ℝ) (penalty : ℝ → ℝ) :
    S.bulk δ ε size ρ p₀ p₁ penalty x = density S.g x * S.u x *
      (δ * S.Q x + ρ + δ * along S.s S.F x - S.loss ε size p₀ p₁ penalty x) := by
  unfold System.bulk FixedProfileJet.scalarLoad
  rw [show min (1:ℝ) (4-0) = 1 by norm_num,one_mul,h.height,h.denominator_eq,
    h.capillary_eq,h.flux_weight]
  unfold System.loss System.u System.Q System.D weight System.l
  simp only [Function.comp_apply]
  ring

theorem System.source_identity (ha : ∀ᶠ y in 𝓝 x, S.Matches y)
    (δ ε size ρ p₀ p₁ : ℝ) (penalty : ℝ → ℝ)
    (hdiv : div S.flux x = S.bulk δ ε size ρ p₀ p₁ penalty x) :
    Real.exp (4*S.t x) * coordinateScalarCurvature S.physical x / 2 =
      energyDensity S.g S.K x + momentum S.g S.K S.s x +
        (1-δ) * (S.Q x + along S.s S.F x) -
        S.F x * tensorTrace S.g S.K x - ρ + S.loss ε size p₀ p₁ penalty x := by
  have h := ha.self_of_nhds
  have eq : charge S.g S.l S.f S.t x *
      (Real.exp (4*S.t x) * coordinateScalarCurvature S.physical x / 2) + div S.flux x =
      charge S.g S.l S.f S.t x *
        (energyDensity S.g S.K x + momentum S.g S.K S.s x +
          quadraticForm S.g S.B S.l S.f S.t S.F (S.p x) x +
          along S.s S.F x - S.F x * tensorTrace S.g S.K x) :=
    geometric_identity (ha.mono fun _ hy => hy.patch) h.smooth h.symmetric h.first_diff
      (S.p x) h.lapse_derivative
  rw [h.charge_eq,hdiv,h.bulk_eq,← h.quadratic_eq,← mul_add] at eq
  have eq' := mul_left_cancel₀ h.charge_pos.ne' eq
  linarith only [eq']

end JSPPenrose.Deformation
