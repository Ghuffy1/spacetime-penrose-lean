import JSPPenrose.StaticNoNull
import JSPPenrose.ConformalConnection

/-! Isotropic Schwarzschild radius and dilation field on a static vacuum region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open SmoothInitialData


namespace Static
variable (P : Static M) {m : ℝ}

def rad (m l : ℝ) := m/2 * (1+l)/(1-l)
def dilation (m l : ℝ) := 8*m^2/(1-l^2)^3
def scale (x : M) := (1 + P.L x)/2
def radius (m : ℝ) := rad m ∘ P.L
def coeff (m : ℝ) := dilation m ∘ P.L
def X (m : ℝ) : SpatialVectorField M := P.coeff m • P.V

lemma scale_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ P.scale :=
  (contMDiff_const.add P.regular).div₀ contMDiff_const (fun _ => by norm_num)

lemma scale_pos (x : M) : 0 < P.scale x := by unfold scale; linarith [P.positive x]

def flat := P.h.conformal P.scale P.scale_smooth P.scale_pos

lemma flat_metric (x : M) (v w : SpatialTangent x) :
    P.flat.metric.inner x v w = P.scale x ^ 4 * P.h.metric.inner x v w := rfl

lemma radius_smooth (m : ℝ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.radius m) :=
  (contMDiff_const.mul (contMDiff_const.add P.regular)).div₀ (contMDiff_const.sub P.regular)
    (fun x => (sub_pos.mpr (P.below x)).ne')

lemma coeff_smooth (m : ℝ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (P.coeff m) := by
  change ContMDiff _ _ _ (fun x => 8*m^2 / (P.d x)^3)
  exact contMDiff_const.div₀ (P.d_smooth.pow 3) (fun x => pow_ne_zero 3 (P.d_pos x).ne')

lemma X_smooth (m : ℝ) : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    (fun x => TotalSpace.mk' SpatialPoint x (P.X m x)) :=
  (P.coeff_smooth m).smul_section
    (show ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (P.V x)) from
        fun x => P.h.gradient_smooth (P.regular x))

lemma half_lt_radius (hm : 0 < m) (x : M) : m/2 < P.radius m x := by
  change _ < m/2 * (1+P.L x)/(1-P.L x)
  rw [lt_div_iff₀ (sub_pos.mpr (P.below x))]
  exact mul_lt_mul_of_pos_left (by linarith [P.positive x]) (by positivity)

lemma scale_derivative (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) P.scale x v = (1/2:ℝ) * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  have h : HasDerivAt (fun l : ℝ => (1+l)/2) (1/2) (P.L x) :=
    ((hasDerivAt_id' (P.L x)).const_add 1).div_const 2
  exact P.test_deriv h v

lemma radius_derivative (m : ℝ) (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (P.radius m) x v =
      m / (1-P.L x)^2 * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  have hi := hasDerivAt_id' (P.L x)
  have h : HasDerivAt (rad m) (m / (1-P.L x)^2) (P.L x) := by
    convert (((hi.const_add 1).const_mul (m/2)).div (hi.const_sub 1)
      (sub_pos.mpr (P.below x)).ne') using 1
    · rfl
    ring
  exact P.test_deriv h v

lemma coeff_derivative (m : ℝ) (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (P.coeff m) x v =
      (P.coeff m x * (6 * P.L x / P.d x)) * mvfderiv (I := 𝓡∂ 3) P.L x v := by
  have hd : 0 < 1 - P.L x^2 := P.d_pos x
  have hi := (hasDerivAt_id' (P.L x)).pow 2
  have h : HasDerivAt (dilation m) (P.coeff m x * (6 * P.L x / P.d x)) (P.L x) := by
    convert ((hasDerivAt_const (P.L x) (8*m^2)).div ((hi.const_sub 1).pow 3)
      (by dsimp; positivity)) using 1
    · rfl
    dsimp [coeff,dilation,d,s]
    field_simp [hd.ne']
    ring
  exact P.test_deriv h v

end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
