import JSPPenrose.AMOuterBarrierProduct
import JSPPenrose.AMOuterGradInterior

/-! The capillary-height cutoff and exact first variation at its weighted maximum. -/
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

variable {C β z : ℝ}

def heightCut (u : M → ℝ) (z : ℝ) (p : M) : ℝ := 1 - (u p - z)^2

theorem heightCut_smooth (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (z : ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (heightCut u z) :=
  contMDiff_const.sub ((hu.sub contMDiff_const).pow 2)

theorem heightCut_jet (D : SmoothInitialData M) (ν : ℝ)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (p : M) (z : ℝ) :
    D.gradient (heightCut u z) p = (-2 * (u p-z)) • D.gradient u p ∧
    L D u ν (heightCut u z) p = -2 * (u p-z) * L D u ν u p -
      2 * Q D u ν (D.gradient u p) (D.gradient u p) := by
  let f := fun x => -z + 1 * u x
  have he : heightCut u z = fun x => 1 + -1 * f x ^ 2 := by
    funext x; unfold heightCut f; ring
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f := contMDiff_const.add (contMDiff_const.mul hu)
  have h2 : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun x => f x ^ 2) := hf.pow 2
  have hg : D.gradient f p = D.gradient u p := by
    unfold f; rw [D.gradient_affine (hu.mdifferentiableAt (by simp)),one_smul]
  have hl : L D u ν f p = L D u ν u p := by
    unfold f; rw [L_affine D u ν _ _ hu,one_mul]
  rw [he]
  constructor
  · rw [D.gradient_affine (h2.mdifferentiableAt (by simp)),
      D.gradient_square _ _ (hf.mdifferentiableAt (by simp)),hg,smul_smul]
    congr 1; unfold f; ring
  · rw [L_affine D u ν _ _ h2, L_sq D u ν hf, hl,hg]
    unfold f; ring

theorem heightCut_critical (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hm : IsLocalMax (score D u (heightCut u z) 0) p) (hx : 0 < heightCut u z p) :
    ∃ β : ℝ, heightCut u z p * β = 8 * (u p-z) * D.gradientEnergy u p ∧
      D.gradient (D.gradientEnergy u) p = β • D.gradient u p := by
  let x := heightCut u z p
  let β := 8 * (u p-z) * D.gradientEnergy u p / x
  have hx' : 0 < x := hx
  have hb : x * β = 8 * (u p-z) * D.gradientEnergy u p := by
    unfold β; field_simp
  refine ⟨β,hb,?_⟩
  have h := grad_balance hu (heightCut_smooth hu z) hp hm
  rw [(heightCut_jet D 0 hu p z).1,smul_smul] at h
  simp only [mul_zero,zero_mul,zero_smul,add_zero] at h
  rw [add_eq_zero_iff_eq_neg,← neg_smul] at h
  apply (smul_right_injective _ (pow_ne_zero 4 hx.ne'))
  dsimp only
  rw [h, smul_smul]
  congr 1
  change - (4 * x ^ 3 * D.gradientEnergy u p * (-2 * (u p-z))) = x ^ 4 * β
  linear_combination -(x ^ 3) * hb

end JSPPenrose.AMOuter.Gradient
