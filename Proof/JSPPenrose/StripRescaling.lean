import JSPPenrose.SmoothSeam

/-! A change of surface labels and a constant positive rescaling of the normal coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}


variable {X : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    (j : X ≃ₘ⟮𝓡 2,𝓡 2⟯ S) (hk : 0 < κ) {y : ℝ × X}

def stripScale (hk : 0 < κ) : (ℝ × S) ≃ₜ (ℝ × X) where
  toFun := Prod.map (fun t => κ*t) j.symm
  invFun := Prod.map (fun t => t/κ) j
  left_inv := by
    intro x
    exact Prod.ext (mul_div_cancel_left₀ x.1 hk.ne') (j.apply_symm_apply x.2)
  right_inv := by
    intro y
    exact Prod.ext (mul_div_cancel₀ y.1 hk.ne') (j.symm_apply_apply y.2)
  continuous_toFun := (continuous_const.mul continuous_id).prodMap j.symm.continuous
  continuous_invFun := (continuous_id.div_const _).prodMap j.continuous

theorem scale_forward : ContMDiff 𝓟₃ 𝓟₃ ∞ (stripScale j hk) :=
  (contMDiff_const.mul contMDiff_id).prodMap j.symm.contMDiff

theorem scale_back : ContMDiff 𝓟₃ 𝓟₃ ∞ (stripScale j hk).symm :=
  (show ContDiff ℝ ∞ (fun t : ℝ => t/κ) by fun_prop).contMDiff.prodMap j.contMDiff

def scaleVector (κ : ℝ) (y : ℝ × X) (v : ℝ × SurfacePoint) : ℝ × SurfacePoint :=
  (v.1/κ,mfderiv (𝓡 2) (𝓡 2) j y.2 v.2)

theorem scale_differential (v : ℝ × SurfacePoint) :
    mfderiv 𝓟₃ 𝓟₃ (stripScale j hk).symm y v = scaleVector j κ y v := by
  let g := fun t : ℝ => t/κ
  have h : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : deriv g y.1 = 1/κ := ((hasDerivAt_id' y.1).div_const κ).deriv
  change mfderiv 𝓟₃ 𝓟₃ (Prod.map g j) y v = _
  rw [mfderiv_prodMap (h.contMDiff.mdifferentiable (by simp) y.1)
    (j.mdifferentiable (by simp) y.2)]
  refine Prod.ext ((scalar_deriv_apply g y.1 v.1).trans ?_) rfl
  change v.1 * deriv g y.1 = v.1 / κ
  rw [hd,mul_one_div]

theorem scale_norm (data : SmoothInitialData M) {f : ℝ × S → M}
    (hf : MDifferentiableAt 𝓟₃ (𝓡∂ 3) f ((stripScale j hk).symm y)) (v : ℝ × SurfacePoint) :
    stripNorm data (f ∘ (stripScale j hk).symm) y v =
      stripNorm data f ((stripScale j hk).symm y) (scaleVector j κ y v) := by
  unfold stripNorm
  rw [mfderiv_comp y hf ((scale_back j hk).mdifferentiable (by simp) y)]
  exact congrArg (fun w => data.tangentNorm (f _) (mfderiv 𝓟₃ (𝓡∂ 3) f _ w))
    (scale_differential j hk v)

end JSPPenrose.FixedProfileJet.ExhaustionData
