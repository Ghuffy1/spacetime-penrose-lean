import JSPPenrose.AMOuterGradTrace

/-! Fourth-power cutoff and second order product identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {B : ℝ}
def score (D : SmoothInitialData M) (u χ : M → ℝ) (B : ℝ) (p : M) : ℝ :=
  χ p ^ 4 * D.gradientEnergy u p + B * u p ^ 2

theorem score_smooth (D : SmoothInitialData M) (B : ℝ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (score D u χ B) :=
  ((hχ.pow 4).mul (D.gradientEnergy_smooth u hu)).add (contMDiff_const.mul (hu.pow 2))

theorem Q_add (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (X Y Z : SpatialTangent p) :
    Q D u ν X (Y + Z) = Q D u ν X Y + Q D u ν X Z := by
  simp only [Q, map_add, _root_.add_apply]
  ring

theorem Q_scale (D : SmoothInitialData M) (u : M → ℝ) (ν a : ℝ) (X Y : SpatialTangent p) :
    Q D u ν (a • X) Y = a * Q D u ν X Y := by
  simp only [Q, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem Q_scale' (D : SmoothInitialData M) (u : M → ℝ) (ν a : ℝ) (X Y : SpatialTangent p) :
    Q D u ν X (a • Y) = a * Q D u ν X Y := by
  simp only [Q, map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem Q_zero (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (X : SpatialTangent p) :
    Q D u ν X 0 = 0 := by
  simp [Q]

theorem Q_axis (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (X : SpatialTangent p) :
    Q D u ν X (D.gradient u p) = (1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p) *
       D.metric.inner p X (D.gradient u p) := by
  have hw := D.jangWeight_pos u p
  unfold Q
  rw [← D.tangentNorm_sq]
  rw [show D.tangentNorm p (D.gradient u p) ^ 2 = D.jangWeight u p ^ 2 - 1 by
    rw [weight_sq]; ring]
  field_simp
  ring

theorem L_sq (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    L D u ν (fun x => f x ^ 2) p =
      2 * f p * L D u ν f p + 2 * Q D u ν (D.gradient f p) (D.gradient f p) := by
  rw [show (fun x => f x ^ 2) = (fun x => f x * f x) by ext; exact sq _,
    L_mul D u ν hf hf]
  ring

theorem grad_fourth (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    D.gradient (fun x => f x ^ 4) p = (4 * f p ^ 3) • D.gradient f p := by
  have hf' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ 2) := hf.pow 2
  rw [show (fun x => f x ^ 4) = (fun x => (f x ^ 2) ^ 2) by ext; ring,
    D.gradient_square _ p (hf'.mdifferentiableAt (by simp)),
    D.gradient_square _ p (hf.mdifferentiableAt (by simp)), smul_smul]
  congr 1
  ring

theorem L_fourth (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    L D u ν (fun x => f x ^ 4) p =
      4 * f p ^ 3 * L D u ν f p + 12 * f p ^ 2 * Q D u ν (D.gradient f p) (D.gradient f p) := by
  have hf' : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => f x ^ 2) := hf.pow 2
  rw [show (fun x => f x ^ 4) = (fun x => (f x ^ 2) ^ 2) by ext; ring,
    L_sq D u ν hf', L_sq D u ν hf,
    D.gradient_square _ p (hf.mdifferentiableAt (by simp)), Q_scale, Q_scale']
  ring

theorem grad_balance (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hm : IsLocalMax (score D u χ B) p) :
    χ p ^ 4 • D.gradient (D.gradientEnergy u) p +
        (4 * χ p ^ 3 * D.gradientEnergy u p) • D.gradient χ p +
        (2 * B * u p) • D.gradient u p = 0 := by
  have hg := mvfderiv_eq_zero_at_interior_minimum (fun x => - score D u χ B x)
    ((score_smooth D B hu hχ).neg.mdifferentiableAt (by simp)) hp hm.neg
  rw [mvfderiv_fun_neg, neg_eq_zero] at hg
  have he := (D.gradient_eq_zero_iff _ _).mpr hg
  have he' := D.gradientEnergy_smooth u hu
  have h1 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => χ x ^ 4) := hχ.pow 4
  have h2 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => u x ^ 2) := hu.pow 2
  have h3 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => B * u x ^ 2) :=
    contMDiff_const.mul h2
  unfold score at he
  erw [grad_add D (h1.mul he') h3, D.gradient_mul _ _ p (h1.mdifferentiableAt (by simp))
    (he'.mdifferentiableAt (by simp)), grad_fourth D hχ, grad_mul D B h2,
    D.gradient_square _ p (hu.mdifferentiableAt (by simp)), smul_smul, smul_smul] at he
  rw [mul_comm (D.gradientEnergy u p), show B * (2 * u p) = 2 * B * u p by ring] at he
  exact he

end JSPPenrose.AMOuter.Gradient
