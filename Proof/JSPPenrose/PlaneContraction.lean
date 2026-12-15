import JSPPenrose.ShiftNormal
import JSPPenrose.PlaneCoefficients

/-! Contraction with the future unit normal and comparison of normalization factors. -/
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

theorem plane_contraction {p y v w : E} {γ a ai aj δ τ : ℝ}
    (c L d f u z : ℝ) (ha : 0 < a)
    (h₁ : ⟪y,v⟫ = ai) (h₂ : ⟪y,w⟫ = aj) (h₃ : ⟪v,w⟫ = δ+u*z)
    (h₄ : ⟪v,p⟫ = γ*u) (h₅ : ⟪w,p⟫ = γ*z) (h₆ : ⟪y,p⟫ = γ*τ) :
    -lor (bendTerm (d • y) (f • y) (L*u,a • v) (L*z,a • w)) (c • (γ,(L/a) • p)) =
      γ * L * c * ((a*d - a*f) * (u*aj+z*ai) +
        (a*f*(δ+u*z) - L^2/a*d*u*z)*τ) := by
  rw [lor_smul_right]
  simp only [bendTerm,spin,lor,Prod.snd_add,Prod.fst_add,inner_add_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_right,h₁,h₂,h₃,h₄,h₅,h₆]
  field_simp
  ring

variable (b : Boost) {x : E}

theorem Boost.shift_square (x : E) :
    shiftSq b.m b.γ (b.spatial x) b.p = b.redshift (b.scale x) := by
  rw [shiftSq,redshift,shiftVec,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  change b.γ^2 - staticLapse (b.scale x)/(1+b.scale x)^2 *
    (staticLapse (b.scale x)/(1+b.scale x)^2*‖b.p‖^2) = _
  unfold staticFactor
  rw [← mul_assoc,← sq,div_pow,← pow_mul]


end JSPPenrose.RestCorrection
