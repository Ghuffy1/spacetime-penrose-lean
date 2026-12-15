import JSPPenrose.BrayHalfSubharmonic
import JSPPenrose.BrayHalfStep

/-! Exact telescoping of the Dirichlet error for nested smooth capacitary cutoffs. -/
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

local instance BrayHalfIncrementMeas : MeasurableSpace M := borel M
local instance BrayHalfIncrementBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


variable {g : M → ℝ}

omit [T2Space M] in
theorem pairing_bound (D : SmoothInitialData M) (f w : M → ℝ) (x : M) :
    ‖pairing D f w x‖ ≤ speed D f x ^ 2 + speed D w x ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have h : ‖D.metric.inner x (D.gradient w x) (D.gradient f x)‖ ≤
      D.tangentNorm x (D.gradient w x) * D.tangentNorm x (D.gradient f x) := by
    simp only [D.tangentNorm_eq_bundle_norm]
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (D.gradient w x) (D.gradient f x)
  rw [D.gradient_pairing] at h
  refine h.trans ?_
  change speed D w x * speed D f x ≤ _
  nlinarith only [sq_nonneg (speed D f x - speed D w x),sq_nonneg (speed D f x),sq_nonneg (speed D w x)]

theorem pairing_integrable
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (he : FiniteEnergy D f) (he' : FiniteEnergy D g) :
    Integrable (pairing D f g) D.volume :=
  (Integrable.add he he').mono' (pairing_continuous D hf hg).aestronglyMeasurable
    (Eventually.of_forall (pairing_bound D f g))

omit [T2Space M] in
theorem gradient_sub (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) : D.gradient (fun y => f y - g y) x = D.gradient f x - D.gradient g x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  rw [mvfderiv_fun_sub (hf.mdifferentiable (by simp) _) (hg.mdifferentiable (by simp) _),map_sub]

omit [T2Space M] in
theorem speed_sub (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) : speed D (fun y => f y - g y) x ≤ speed D f x + speed D g x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  simp only [speed,gradient_sub D hf hg,D.tangentNorm_eq_bundle_norm]
  exact norm_sub_le _ _

theorem finite_sub
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (he : FiniteEnergy D f) (he' : FiniteEnergy D g) :
    FiniteEnergy D (fun y => f y - g y) := by
  have hc : Continuous (fun x => speed D (fun y => f y - g y) x ^ 2) :=
    (D.defining_gradient_norm_continuous _ (hf.sub hg)).pow 2
  refine ((Integrable.add he he').const_mul 2).mono' hc.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  change ‖speed D (fun y => f y - g y) x ^ 2‖ ≤ 2 * (speed D f x ^ 2 + speed D g x ^ 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (speed_nonneg _ _ _) (speed_sub D hf hg x) 2).trans
    (by linarith only [sq_nonneg (speed D f x - speed D g x)])

omit [T2Space M] in
theorem polarization (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (x : M) : speed D (fun y => f y - g y) x ^ 2 =
      speed D g x ^ 2 - speed D f x ^ 2 + 2 * pairing D f (fun y => f y - g y) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  rw [pairing,← D.gradient_pairing]
  simp only [speed,D.tangentNorm_sq,gradient_sub D hf hg,map_sub,sub_apply]
  rw [D.metric.symm x (D.gradient f x) (D.gradient g x)]
  ring

theorem energy_increment [SigmaCompactSpace M] (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : Subharmonic D f) (hg : Cutoff Ω g)
    (he : FiniteEnergy D f) (he' : FiniteEnergy D g)
    (ht : Tendsto (fun y => f y - g y) (cocompact M) (𝓝 0))
    (hn : ∀ x, f x - g x ∈ Icc (0:ℝ) 1) :
    energy D (fun y => f y - g y) ≤ energy D g - energy D f := by
  have hd := finite_sub hf.smooth hg.smooth he he'
  have hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun y => f y - g y) := hf.smooth.sub hg.smooth
  have hp := pairing_integrable hf.smooth hw he hd
  have h := (hf.test hi hw ht hn hp).2
  have hu : Integrable (fun x => speed D g x ^ 2 - speed D f x ^ 2) D.volume :=
    Integrable.sub he' he
  unfold energy
  simp_rw [polarization D hf.smooth hg.smooth]
  rw [integral_add hu (hp.const_mul 2),integral_sub he' he,integral_const_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
end Diffuse

end JSPPenrose.BrayHalf

