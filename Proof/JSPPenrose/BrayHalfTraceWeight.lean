import JSPPenrose.BrayHalfPositiveExterior

/-! Local positive scalar curvature pays for the variation of a compactly
supported multiple of the square of any smooth function. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfTraceWeightMeas : MeasurableSpace M := borel M
local instance BrayHalfTraceWeightBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}


variable {ρ u : M → ℝ}

omit [T2Space M] in
theorem speed_mul (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (x : M) :
    speed D (fun x => f x * g x) x ≤ |f x| * speed D g x + |g x| * speed D f x := by
  unfold speed
  rw [D.gradient_mul f g x (hf.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x)]
  refine (tangent_add_le D _ _).trans ?_
  rw [D.tangentNorm_smul,D.tangentNorm_smul]

omit [T2Space M] in
theorem speed_weight (D : SmoothInitialData M)
    (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ρ) (hb : ∀ x, ρ x ∈ Icc (0:ℝ) 1)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (x : M) :
    speed D (fun x => ρ x * u x ^ 2) x ≤ speed D u x ^ 2 + (speed D ρ x + 1) * u x ^ 2 := by
  have h₁ := speed_mul D hρ (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun y => u y ^ 2) from hu.pow 2) x
  rw [abs_of_nonneg (hb x).1,abs_of_nonneg (sq_nonneg _)] at h₁
  have h₂ : speed D (fun y => u y ^ 2) x ≤ u x ^ 2 + speed D u x ^ 2 := by
    have hm : (fun y => u y ^ 2) = (fun y => u y * u y) := funext fun _ => sq _
    rw [hm]
    refine (speed_mul D hu hu x).trans ?_
    nlinarith only [sq_nonneg (|u x| - speed D u x),sq_abs (u x)]
  refine h₁.trans ?_
  have h₃ := mul_le_of_le_one_left (speed_nonneg D (fun y => u y^2) x) (hb x).2
  linarith only [h₂,h₃]

theorem density_continuous (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) : Continuous (density D u) :=
  ((D.defining_gradient_norm_continuous _ hu).pow 2).add
    ((D.scalarCurvature_smooth.continuous.mul (hu.continuous.pow 2)).div_const 8)

omit [T2Space M] in
theorem density_nn (hp : ∀ x, 0 < D.scalarCurvature x) (u : M → ℝ) (x : M) :
    0 ≤ density D u x :=
  add_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (hp x).le (sq_nonneg _)) (by norm_num))

theorem weight_constant (hp : ∀ x, 0 < D.scalarCurvature x)
    (hρ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ρ) (hb : ∀ x, ρ x ∈ Icc (0:ℝ) 1)
    (hk : HasCompactSupport ρ) :
    ∃ C > (0:ℝ), ∀ u, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u →
      ∀ x ∈ tsupport ρ, speed D (fun x => ρ x * u x ^ 2) x ≤ C * density D u x := by
  have hc : Continuous (fun x => 8 * (speed D ρ x + 1) / D.scalarCurvature x) :=
    (continuous_const.mul ((D.defining_gradient_norm_continuous _ hρ).add continuous_const)).div
      D.scalarCurvature_smooth.continuous (fun x => (hp x).ne')
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),fun u hu x hx => ?_⟩
  have hl : 8 * (speed D ρ x + 1) / D.scalarCurvature x ≤ max B 1 :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_left _ _))
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp x)).mp hl) (sq_nonneg (u x))
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right B 1) (sq_nonneg (speed D u x))
  refine (speed_weight D hρ hb hu x).trans ?_
  unfold density
  linarith only [h₁,h₂]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

