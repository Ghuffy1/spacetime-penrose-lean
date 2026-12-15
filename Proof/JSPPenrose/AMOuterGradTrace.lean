import JSPPenrose.AMOuterGradEnergy

/-! Tensor variation along the gradient with pointwise norm control. -/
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

theorem trace_deriv (hc : p ∈ c.chart.source) (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    D.jangWeight u p ^ 2 * mvfderiv (I := 𝓡∂ 3)
        (D.jangTensorTrace D.secondFundamentalForm u) p (D.gradient u p) =
      D.jangWeight u p ^ 2 * mvfderiv (I := 𝓡∂ 3)
          (D.intrinsicTrace D.secondFundamentalForm) p (D.gradient u p) -
      D.secondFundamentalDerivative p (D.gradient u p) (D.gradient u p) (D.gradient u p) -
      D.secondFundamentalForm p (D.gradient (D.gradientEnergy u) p) (D.gradient u p) -
      D.secondFundamentalForm p (D.gradient u p) (D.gradient (D.gradientEnergy u) p) +
      2 * (D.intrinsicTrace D.secondFundamentalForm p -
        D.jangTensorTrace D.secondFundamentalForm u p) * axial D u p := by
  let k := D.secondFundamentalForm
  let w := D.jangWeight u
  let t := D.intrinsicTrace k
  let z := D.jangTensorTrace k u
  let v := D.gradient u
  have hgrad := (D.gradient_smooth (hu p)).mdifferentiableAt (by simp)
  have hw := ((D.jangWeight_smooth u hu) p).mdifferentiableAt (by simp)
  have ht := (D.intrinsicTrace_smoothAt (D.tensor_smooth.contMDiffAt (x := p))).mdifferentiableAt (by simp)
  have hz := ((D.jangTensorTrace_smooth u hu) p).mdifferentiableAt (by simp)
  have he : (fun x => w x * w x * (t x - z x)) = (fun x => k x (v x) (v x)) := by
    ext x
    simp only [w, t, z, jangTensorTrace, v]
    field_simp [(D.jangWeight_pos u x).ne']
    <;> ring
  have hd := congrArg (fun g : M → ℝ => mvfderiv (I := 𝓡∂ 3) g p (v p)) he
  erw [mvfderiv_fun_mul (hw.mul hw) (ht.sub hz), mvfderiv_fun_mul hw hw,
    mvfderiv_fun_sub ht hz] at hd
  have hdw : mvfderiv (I := 𝓡∂ 3) (D.jangWeight u) p (v p) = axial D u p / w p :=
    D.jangWeight_derivative u hu p _
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hdw] at hd
  have hk := D.secondFundamentalDerivative_apply (D.gradient u p) hgrad hgrad
  unfold tensorDerivativeOnFields at hk
  rw [acceleration hc D hu] at hk
  have hw' : D.jangWeight u p * (axial D u p / w p) = axial D u p := by
    dsimp [w]
    field_simp [(D.jangWeight_pos u p).ne']
  dsimp only [w, t, z, k, v] at hd hw'
  rw [hw'] at hd
  simp only [Pi.mul_apply, Pi.sub_apply] at hd
  linarith only [hk, hd]

theorem weight_sq (D : SmoothInitialData M) (u : M → ℝ) (p : M) :
    D.jangWeight u p ^ 2 = 1 + D.tangentNorm p (D.gradient u p) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem weight_ge (D : SmoothInitialData M) (u : M → ℝ) (p : M) :
    D.tangentNorm p (D.gradient u p) ≤ D.jangWeight u p := by
  nlinarith [D.jangWeight_pos u p, weight_sq D u p]

theorem weight_one (D : SmoothInitialData M) (u : M → ℝ) (p : M) :
    1 ≤ D.jangWeight u p := by
  nlinarith [D.jangWeight_pos u p, weight_sq D u p, sq_nonneg (D.tangentNorm p (D.gradient u p))]

theorem inner_bound (D : SmoothInitialData M) (A B : SpatialTangent p) :
    |D.metric.inner p A B| ≤ D.tangentNorm p A * D.tangentNorm p B := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  rw [D.tangentNorm_eq_bundle_norm, D.tangentNorm_eq_bundle_norm]
  exact abs_real_inner_le_norm A B

theorem axial_bound (D : SmoothInitialData M) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (p : M) :
    |axial D u p| ≤ D.jangWeight u p * D.tangentNorm p (D.gradient (D.gradientEnergy u) p) := by
  rw [axial_pair D hu, mul_comm]
  exact (inner_bound D _ _).trans
    (mul_le_mul_of_nonneg_left (weight_ge D u p) (D.tangentNorm_nonneg _ _))

theorem tensor_bound {A : IntrinsicTensorField M} {C : ℝ} (hC : 0 ≤ C)
    (ht : D.intrinsicTensorNormSq A p ≤ C ^ 2) (X Y : SpatialTangent p) :
    |A p X Y| ≤ C * D.tangentNorm p X * D.tangentNorm p Y := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  rw [D.tangentNorm_eq_bundle_norm, D.tangentNorm_eq_bundle_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow]
  exact (MetricContraction.apply_sq_le_normSq_mul_norm_sq (A p) X Y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) (sq_nonneg _))

end JSPPenrose.AMOuter.Gradient
