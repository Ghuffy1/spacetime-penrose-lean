import JSPPenrose.AMOuterGradCritical

/-! A reciprocal cutoff test for forcing the capillary height away from zero. -/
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

variable {b R C : ℝ}

theorem L_affine (D : SmoothInitialData M) (u : M → ℝ) (ν a b : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    L D u ν (fun x => b + a * f x) p = a * L D u ν f p := by
  unfold L
  rw [D.laplacian_affine f hf, D.hessianTensor_affine f hf]
  ring

theorem product_contact (D : SmoothInitialData M) (u : M → ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hp : (𝓡∂ 3).IsInteriorPoint p) (hν : 0 ≤ ν)
    (hm : IsLocalMax (fun y => χ y * f y) p)
    (he : χ p * f p = 1) (hx : 0 < χ p) :
    D.gradient χ p = (-(χ p ^ 2)) • D.gradient f p ∧
    L D u ν χ p + χ p ^ 2 * L D u ν f p ≤
      2 * χ p ^ 3 * Q D u ν (D.gradient f p) (D.gradient f p) := by
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => χ y * f y) := hχ.mul hf
  have hg := mvfderiv_eq_zero_at_interior_minimum (fun y => -(χ y * f y))
    (hsm.neg.mdifferentiableAt (by simp)) hp hm.neg
  rw [mvfderiv_fun_neg, neg_eq_zero] at hg
  have hz := (D.gradient_eq_zero_iff _ _).mpr hg
  rw [D.gradient_mul _ _ p (hχ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))] at hz
  have hX : D.gradient χ p = (-(χ p ^ 2)) • D.gradient f p := by
    have h := congrArg (fun v : SpatialTangent p => χ p • v) hz
    rw [smul_add,smul_smul,smul_smul,he,one_smul,smul_zero,← sq] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  refine ⟨hX,?_⟩
  have h := L_max D u hν hsm hp hm
  rw [L_mul D u ν hχ hf,hX,Q_scale] at h
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx.le h, congrArg (fun y => y * L D u ν χ p) he]

theorem shifted_contact (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hp : (𝓡∂ 3).IsInteriorPoint p) (hν : 0 ≤ ν)
    (hm : IsLocalMax (fun y => χ y * (u y - b)) p)
    (he : χ p * (u p - b) = 1) (hx : 0 < χ p) :
    χ p ^ 4 + 2 * D.gradientEnergy χ p = (χ p ^ 2 * D.jangWeight u p) ^ 2 ∧
    L D u ν χ p + χ p ^ 2 * L D u ν u p ≤
      2 * χ p ^ 3 * ((1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p) *
        D.tangentNorm p (D.gradient u p) ^ 2) := by
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => u y - b) := hu.sub contMDiff_const
  obtain ⟨hg,hl⟩ := product_contact D u hf hχ hp hν hm he hx
  have hg' := D.gradient_affine ((hu p).mdifferentiableAt (by simp)) (-b) 1
  have hl' := L_affine D u ν 1 (-b) hu p
  have hfun : (fun y => -b + 1 * u y) = fun y => u y - b := by ext; ring
  rw [hfun,one_smul] at hg'
  rw [hfun,one_mul] at hl'
  rw [hg'] at hg
  rw [hg', hl', Q_axis, ← D.tangentNorm_sq] at hl
  refine ⟨?_,hl⟩
  unfold gradientEnergy
  rw [hg,map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
    ← D.tangentNorm_sq,mul_pow,weight_sq]
  ring

theorem barrier_bound (hb : Bounds D χ C p) (hν : 0 ≤ ν)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hp : (𝓡∂ 3).IsInteriorPoint p) (hvisc : ν * D.jangWeight u p ^ 3 ≤ 1)
    (hm : IsLocalMax (fun y => χ y * (u y - b)) p)
    (he : χ p * (u p - b) = 1) (hx : 0 < χ p) (hx' : χ p ≤ 1) :
    χ p ^ 2 * L D u ν u p ≤ 4 + 4 * C := by
  have hc := hb.pos
  have hw := D.jangWeight_pos u p
  have hw1 := weight_one D u p
  have hs := weight_sq D u p
  have hq : D.tangentNorm p (D.gradient u p) ^ 2 ≤ D.jangWeight u p ^ 2 := by linarith only [hs]
  have hh : ν * D.jangWeight u p ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hw1 (by decide : (3:ℕ) ≠ 0)) hν).trans hvisc
  have h1 : (1 / D.jangWeight u p ^ 2 + ν * D.jangWeight u p) *
      D.tangentNorm p (D.gradient u p) ^ 2 ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left hq (by positivity)).trans
    rw [add_mul,one_div,inv_mul_cancel₀ (by positivity)]
    linarith only [hvisc]
  have hl := (shifted_contact D hu hχ hp hν hm he hx).2.trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hh' := (hb.cutoff u hν).1
  linarith only [hl,hh',mul_le_mul_of_nonneg_left hh hc.le,
    pow_le_one₀ hx.le hx' (n:=3)]

end JSPPenrose.AMOuter.Gradient
