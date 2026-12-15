import JSPPenrose.JangBackgroundBounds
import JSPPenrose.AxialHessianCoercivity
import JSPPenrose.ScalarProductRules

/-! Viscous Jang inverse metric as a scalar operator and its maximum principle. -/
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

def L (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (f : M → ℝ) (p : M) : ℝ :=
  (1 + ν * D.jangWeight u p) * D.laplacian f p -
    D.hessianTensor f p (D.gradient u p) (D.gradient u p) / D.jangWeight u p ^ 2

def Q (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) {p : M}
    (A B : SpatialTangent p) : ℝ :=
  (1 + ν * D.jangWeight u p) * D.metric.inner p A B -
    D.metric.inner p A (D.gradient u p) * D.metric.inner p B (D.gradient u p) /
      D.jangWeight u p ^ 2

def forcing (D : SmoothInitialData M) (u : M → ℝ) (m : ℝ) (p : M) : ℝ :=
  D.jangTensorTrace D.secondFundamentalForm u p + m * u p

theorem eqn (h : D.regularizedJang D.secondFundamentalForm m u p +
    ν * D.laplacian u p = 0) :
    L D u ν u p = D.jangWeight u p * forcing D u m p := by
  unfold regularizedJang jangMeanCurvature at h
  unfold L forcing
  have hp := D.jangWeight_pos u p
  field_simp at h ⊢
  linarith only [h]

theorem grad_add (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g) (p : M) :
    D.gradient (fun x => f x + g x) p = D.gradient f p + D.gradient g p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_add (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)), map_add]

theorem grad_mul (D : SmoothInitialData M) (a : ℝ) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (p : M) :
    D.gradient (fun x => a * f x) p = a • D.gradient f p := by
  simpa only [zero_add] using D.gradient_affine (hf.mdifferentiableAt (by simp) (x := p)) 0 a

theorem L_add (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (p : M) :
    L D u ν (fun x => f x + g x) p = L D u ν f p + L D u ν g p := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent p)
  have hH (a b : SpatialTangent p) :
      D.hessianTensor (fun x => f x + g x) p a b =
        D.hessianTensor f p a b + D.hessianTensor g p a b := by
    have hgrad : D.gradient (fun x => f x + g x) = D.gradient f + D.gradient g :=
      funext (grad_add D hf hg)
    have ht := D.connection.isCovariantDerivativeOnUniv.add
      ((D.gradient_smooth (hf p)).mdifferentiableAt (by simp))
      ((D.gradient_smooth (hg p)).mdifferentiableAt (by simp))
    simp only [hessianTensor, hgrad, ht, ContinuousLinearMap.comp_apply, _root_.add_apply, map_add]
  unfold L
  rw [D.laplacian_eq_sum _ p basis, D.laplacian_eq_sum f p basis, D.laplacian_eq_sum g p basis]
  simp_rw [hH]
  rw [Finset.sum_add_distrib]
  ring

theorem L_scale (D : SmoothInitialData M) (u : M → ℝ) (ν a : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    L D u ν (fun x => a * f x) p = a * L D u ν f p := by
  have hl := D.laplacian_affine f hf 0 a p
  have hh := D.hessianTensor_affine f hf 0 a p (D.gradient u p) (D.gradient u p)
  simp only [zero_add] at hl hh
  unfold L
  rw [hl, hh]
  ring

theorem L_mul (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (p : M) :
    L D u ν (fun x => f x * g x) p =
      f p * L D u ν g p + g p * L D u ν f p +
        2 * Q D u ν (D.gradient f p) (D.gradient g p) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent p)
  have hsum : (∑ i, mvfderiv (I := 𝓡∂ 3) f p (basis i) *
        mvfderiv (I := 𝓡∂ 3) g p (basis i)) =
      D.metric.inner p (D.gradient f p) (D.gradient g p) := by
    simp_rw [← D.gradient_pairing, D.metric.symm p (D.gradient g p)]
    exact basis.sum_inner_mul_inner _ _
  have hterm (i) : D.hessianTensor (fun x => f x * g x) p (basis i) (basis i) =
      f p * D.hessianTensor g p (basis i) (basis i) +
        g p * D.hessianTensor f p (basis i) (basis i) +
        2 * (mvfderiv (I := 𝓡∂ 3) f p (basis i) * mvfderiv (I := 𝓡∂ 3) g p (basis i)) := by
    rw [D.hessianTensor_mul f g hf hg]
    ring
  unfold L Q
  rw [D.laplacian_eq_sum _ p basis, D.laplacian_eq_sum f p basis, D.laplacian_eq_sum g p basis]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum, D.hessianTensor_mul f g hf hg, D.gradient_pairing f p (D.gradient u p),
    D.gradient_pairing g p (D.gradient u p)]
  ring

theorem L_max (D : SmoothInitialData M) (u : M → ℝ) (hν : 0 ≤ ν)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hm : IsLocalMax f p) :
    L D u ν f p ≤ 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hH (v : SpatialTangent p) : D.hessianTensor f p v v ≤ 0 := by
    have h := D.hessian_nonneg_at_interior_minimum (fun x => -f x) hf.neg hp hm.neg v
    have he := D.hessianTensor_affine f hf 0 (-1) p v v
    simp only [zero_add, neg_one_mul] at he
    rw [he] at h
    linarith only [h]
  have hzero : MetricContraction.trace (0 : SpatialTangent p →L[ℝ] SpatialTangent p →L[ℝ] ℝ) = 0 :=
    (MetricContraction.traceMap :
      (SpatialTangent p →L[ℝ] SpatialTangent p →L[ℝ] ℝ) →L[ℝ] ℝ).map_zero
  have hbound := Jang.graphTrace_mono (D.hessianTensor f p) 0 (D.gradient u p)
    (fun v => by simpa only [_root_.zero_apply] using hH v)
  have hw : Jang.graphWeight (D.gradient u p) = D.jangWeight u p := by
    simp only [Jang.graphWeight, jangWeight, D.tangentNorm_eq_bundle_norm]
  change D.laplacian f p - D.hessianTensor f p (D.gradient u p) (D.gradient u p) /
    Jang.graphWeight (D.gradient u p) ^ 2 ≤ _ at hbound
  simp only [Jang.graphTrace, hzero, _root_.zero_apply, zero_div, sub_zero, hw] at hbound
  have hd : D.laplacian f p ≤ 0 := by
    rw [D.laplacian_eq_sum _ p (stdOrthonormalBasis ℝ (SpatialTangent p))]
    exact Finset.sum_nonpos fun _ _ => hH _
  unfold L
  linarith only [hbound, mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hν (D.jangWeight_pos u p).le) hd]

end JSPPenrose.AMOuter.Gradient
