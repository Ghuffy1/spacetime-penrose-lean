import JSPPenrose.StaticSpin

/-! Algebraic curvature expression in terms of two radial gradients and their derivatives. -/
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


structure StaticJet where
  y : E
  a : ℝ
  b : ℝ
  a₀ : ℝ
  a₁ : ℝ
  b₀ : ℝ
  b₁ : ℝ

def radialLin (y : E) (c d : ℝ) (v : V) : E :=
  c • v.2 + (d * ⟪y,v.2⟫) • y

theorem radialLin_add (y : E) (c d : ℝ) (v w : V) :
    radialLin y c d (v+w) = radialLin y c d v + radialLin y c d w := by
  simp only [radialLin,Prod.snd_add,inner_add_right]
  module

theorem radialLin_smul (y : E) (c d t : ℝ) (v : V) :
    radialLin y c d (t • v) = t • radialLin y c d v := by
  simp only [radialLin,Prod.smul_snd,real_inner_smul_right]
  module

variable (J : StaticJet)

def StaticJet.C (J : StaticJet) (v w : V) := spin (J.a • J.y) (J.b • J.y) v w

def StaticJet.D (J : StaticJet) (u v w : V) :=
  spin (radialLin J.y J.a₀ J.a₁ u) (radialLin J.y J.b₀ J.b₁ u) v w

def StaticJet.curve (J : StaticJet) (u v w : V) :=
  J.D u v w - J.D v u w - J.C (J.C u v) w + J.C (J.C v u) w +
    J.C u (J.C v w) - J.C v (J.C u w)

theorem StaticJet.add (u v w z : V) :
    J.curve (u+v) w z = J.curve u w z + J.curve v w z := by
  simp only [curve,D,C,radialLin_add,spin_coeff_add,spin_left_add,spin_right_add]
  abel

theorem StaticJet.scale (t : ℝ) (u v w : V) :
    J.curve (t • u) v w = t • J.curve u v w := by
  simp only [curve,D,C,radialLin_smul,spin_coeff_smul,spin_left_smul,spin_right_smul,
    smul_sub,smul_add]

theorem StaticJet.linear (v w : V) :
    ∃ L : V →ₗ[ℝ] V, ∀ u, J.curve u v w = L u :=
  ⟨⟨⟨fun u => J.curve u v w,fun u u' => J.add u u' v w⟩,fun t u => J.scale t u v w⟩,
    fun _ => rfl⟩

theorem StaticJet.anti (u v w : V) : J.curve u v w = -J.curve v u w := by
  unfold curve
  abel

theorem StaticJet.C_skew (u v w : V) :
    lor (J.C u v) w + lor (J.C u w) v = 0 := spin_skew _ _ u v w

theorem StaticJet.D_skew (u v w z : V) :
    lor (J.D u v w) z + lor (J.D u v z) w = 0 := spin_skew _ _ v w z

theorem StaticJet.skew (u v w z : V) :
    lor (J.curve u v w) z + lor (J.curve u v z) w = 0 := by
  simp only [curve,lor_add,lor_sub]
  have h₁ := J.C_skew u (J.C v w) z
  have h₂ := J.C_skew v (J.C u z) w
  have h₃ := J.C_skew u (J.C v z) w
  have h₄ := J.C_skew v (J.C u w) z
  rw [lor_comm (J.C v w)] at h₂
  rw [lor_comm (J.C v z)] at h₄
  linarith only [h₁,h₂,h₃,h₄,J.D_skew u v w z,J.D_skew v u w z,
    J.C_skew (J.C u v) w z,J.C_skew (J.C v u) w z]

end JSPPenrose.RestCorrection
