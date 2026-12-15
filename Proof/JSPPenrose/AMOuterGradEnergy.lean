import JSPPenrose.AMOuterGradOp

/-! Differentiation away from critical points, including the viscosity term. -/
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

def axial (D : SmoothInitialData M) (u : M → ℝ) (p : M) : ℝ :=
  D.hessianTensor u p (D.gradient u p) (D.gradient u p)

theorem acceleration (hc : p ∈ c.chart.source) (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    D.connection (D.gradient u) p (D.gradient u p) = D.gradient (D.gradientEnergy u) p :=
  (D.gradientEnergy_gradient_in_chart c hc u hu).symm

theorem axial_pair (D : SmoothInitialData M) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (p : M) :
    axial D u p = D.metric.inner p (D.gradient (D.gradientEnergy u) p) (D.gradient u p) := by
  rw [D.gradient_pairing, D.gradientEnergy_derivative u hu]
  rfl

theorem axial_deriv (hc : p ∈ c.chart.source) (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    mvfderiv (I := 𝓡∂ 3) (axial D u) p (D.gradient u p) =
      D.hessianTensor (D.gradientEnergy u) p (D.gradient u p) (D.gradient u p) +
        D.tangentNorm p (D.gradient (D.gradientEnergy u) p) ^ 2 := by
  have h := D.hessianTensor_apply_of_field (D.gradientEnergy_smooth u hu p)
    ((D.gradient_smooth (hu p)).mdifferentiableAt (by simp)) (D.gradient u p)
  rw [acceleration hc D hu, ← D.gradient_pairing (D.gradientEnergy u), ← D.tangentNorm_sq] at h
  have he : axial D u =
      fun x => mvfderiv (I := 𝓡∂ 3) (D.gradientEnergy u) x (D.gradient u x) := by
    funext x
    exact (D.gradientEnergy_derivative u hu x _).symm
  rw [he]
  linarith only [h]

private theorem algebra {w ν a d d' r f f' e v h : ℝ} (hw : 0 < w) (ha : 0 ≤ ν)
    (heq : (1 + ν * w) * d - h / w ^ 2 = w * f)
    (hd : (w * w) * ((1 + ν * w) * d' + d * (ν * (h / w)) -
           (w * f' + f * (h / w))) + ((1 + ν * w) * d - w * f) *
           (w * (h / w) + w * (h / w)) = e + v) :
    (1 + ν * w) * (a + d' + r) - e / w ^ 2 =
      (1 + ν * w) * (a + r) + w * f' + f * h / ((1 + ν * w) * w) +
        v / w ^ 2 - (2 + ν * w / (1 + ν * w)) * h ^ 2 / w ^ 4 := by
  have hw' : 0 < 1 + ν * w := by positivity
  field_simp at heq hd ⊢
  linear_combination w ^ 2 * (1 + ν * w) * hd - (2 + 3 * ν * w) * h * heq

theorem energy_eq (hc : p ∈ c.chart.source) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hν : 0 ≤ ν)
    (heq : ∀ᶠ x in 𝓝 p, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) :
    L D u ν (D.gradientEnergy u) p =
      (1 + ν * D.jangWeight u p) *
        (D.intrinsicTensorNormSq (D.hessianTensor u) p +
          D.ricciValue p (D.gradient u p) (D.gradient u p)) +
      D.jangWeight u p *
        (mvfderiv (I := 𝓡∂ 3) (D.jangTensorTrace D.secondFundamentalForm u) p (D.gradient u p) +
          m * D.tangentNorm p (D.gradient u p) ^ 2) +
      forcing D u m p * axial D u p / ((1 + ν * D.jangWeight u p) * D.jangWeight u p) +
      D.tangentNorm p (D.gradient (D.gradientEnergy u) p) ^ 2 / D.jangWeight u p ^ 2 -
      (2 + ν * D.jangWeight u p / (1 + ν * D.jangWeight u p)) * axial D u p ^ 2 /
        D.jangWeight u p ^ 4 := by
  let w := D.jangWeight u
  let a : M → ℝ := fun x => 1 + ν * w x
  let d := D.laplacian u
  let f := forcing D u m
  have ht : (fun x => w x * w x * (a x * d x - w x * f x)) =ᶠ[𝓝 p] axial D u := by
    filter_upwards [heq] with x hx
    have h := eqn hx
    unfold L at h
    dsimp only [w, a, d, f, axial]
    have hw := D.jangWeight_pos u x
    field_simp at h
    linarith only [h]
  have hd := congrArg (fun A : SpatialTangent p →L[ℝ] ℝ => A (D.gradient u p))
    (ht.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)))
  change mvfderiv (I := 𝓡∂ 3) (fun x => w x * w x * (a x * d x - w x * f x)) p
    (D.gradient u p) = mvfderiv (I := 𝓡∂ 3) (axial D u) p (D.gradient u p) at hd
  have hw : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) w p :=
    ((D.jangWeight_smooth u hu) p).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) a p :=
    mdifferentiableAt_const.add (mdifferentiableAt_const.mul hw)
  have hd' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) d p :=
    (D.laplacian_smoothAt (hu p)).mdifferentiableAt (by simp)
  have ht' := ((D.jangTensorTrace_smooth u hu) p).mdifferentiableAt (by simp)
  have hu' := (hu p).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f p :=
    ht'.add (mdifferentiableAt_const.mul hu')
  erw [mvfderiv_fun_mul (hw.mul hw) ((ha.mul hd').sub (hw.mul hf)),
    mvfderiv_fun_mul hw hw, mvfderiv_fun_sub (ha.mul hd') (hw.mul hf),
    mvfderiv_fun_mul ha hd', mvfderiv_fun_mul hw hf] at hd
  have hfa : mvfderiv (I := 𝓡∂ 3) a p = ν • mvfderiv (I := 𝓡∂ 3) w p :=
    affine_mvfderiv hw 1 ν
  have hff : mvfderiv (I := 𝓡∂ 3) f p =
      mvfderiv (I := 𝓡∂ 3) (D.jangTensorTrace D.secondFundamentalForm u) p +
        m • mvfderiv (I := 𝓡∂ 3) u p := by
    unfold f forcing
    erw [mvfderiv_fun_add ht' (mdifferentiableAt_const.mul hu'),
      mvfderiv_fun_mul mdifferentiableAt_const hu', mvfderiv_const,
      smul_zero, add_zero]
  have hinner : mvfderiv (I := 𝓡∂ 3) u p (D.gradient u p) =
      D.tangentNorm p (D.gradient u p) ^ 2 := by rw [← D.gradient_pairing, D.tangentNorm_sq]
  simp only [hfa, hff, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, hinner, axial_deriv hc D hu] at hd
  have hw' : mvfderiv (I := 𝓡∂ 3) w p (D.gradient u p) = axial D u p / w p :=
    D.jangWeight_derivative u hu p _
  rw [hw'] at hd
  unfold L
  rw [D.bochner_identity_in_chart c hc u hu]
  exact algebra (D.jangWeight_pos u p) hν (eqn heq.self_of_nhds) hd

end JSPPenrose.AMOuter.Gradient
