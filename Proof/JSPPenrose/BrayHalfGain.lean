import JSPPenrose.BrayHalfClip
import JSPPenrose.LevelSetRiccati
import JSPPenrose.AmbientVectorGreenAlgebra
import JSPPenrose.InteriorGreen

/-! The calibration integrand for an outward displacement of a test level. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


def regularOn (F θ : M → ℝ) : Prop :=
  ∀ x ∈ tsupport θ, mvfderiv (I:=𝓡∂ 3) F x ≠ 0

def normalWeight (D : SmoothInitialData M) (F θ : M → ℝ) (x : M) :=
  (speed D F x)⁻¹ * θ x

def gain (D : SmoothInitialData M) (F θ : M → ℝ) (x : M) :=
  D.scalarGreenIntegrand F (normalWeight D F θ) x - speed D θ x

omit [T2Space M] in
theorem weight_support (D : SmoothInitialData M) (F θ : M → ℝ) :
    tsupport (normalWeight D F θ) ⊆ tsupport θ :=
  tsupport_mul_subset_right

omit [T2Space M] in
theorem weight_smooth (D : SmoothInitialData M) (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (hr : regularOn F θ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (normalWeight D F θ) := by
  intro x
  by_cases hx : x ∈ tsupport θ
  · exact ((D.gradientNorm_smoothAt (hF x) (hr _ hx)).inv₀
      (D.gradient_norm_pos (hr _ hx)).ne').mul (hθ x)
  apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
    contMDiffAt_const).congr_of_eventuallyEq
  exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (weight_support D F θ h))

theorem gain_zero (D : SmoothInitialData M) (F : M → ℝ) {x : M} (hx : x ∉ tsupport θ) :
    gain D F θ x = 0 := by
  have he : θ =ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [gain,D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport F (normalWeight D F θ) (point:=x) (fun h => hx (weight_support D F θ h)),
    speed_zero D he,sub_zero]

theorem gain_continuous (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (hr : regularOn F θ) :
    Continuous (gain D F θ) :=
  (D.scalarGreenIntegrand_continuous hF (weight_smooth D hF hθ hr)).sub
    (D.defining_gradient_norm_continuous _ hθ)

theorem gain_value (D : SmoothInitialData M)
    {x : M} (hF : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F x)
    (hθ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ x)
    (hr : mvfderiv (I:=𝓡∂ 3) F x ≠ 0) :
    gain D F θ x =
      mvfderiv (I:=𝓡∂ 3) θ x (D.unitGradient F x) +
        θ x * D.levelMeanCurvature F x - speed D θ x := by
  have hw : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun y => (speed D F y)⁻¹) x :=
    (D.gradientNorm_smoothAt hF hr).inv₀ (D.gradient_norm_pos hr).ne'
  have he := D.vectorGreenIntegrand_smul_gradient _ _ _ hw hF hθ
  change D.vectorGreenIntegrand (D.unitGradient F) θ x =
    D.scalarGreenIntegrand F (normalWeight D F θ) x at he
  rw [gain,← he,SmoothInitialData.vectorGreenIntegrand,D.vectorDivergence_unitGradient hF hr]
  rfl

omit [T2Space M] in
theorem d_normal_le (D : SmoothInitialData M) (f F : M → ℝ) (x : M) :
    mvfderiv (I:=𝓡∂ 3) f x (D.unitGradient F x) ≤ speed D f x := by
  by_cases hr : mvfderiv (I:=𝓡∂ 3) F x = 0
  · simp [SmoothInitialData.unitGradient,(D.gradient_eq_zero_iff F x).mpr hr,speed_nonneg]
  have he : D.tangentNorm x (D.unitGradient F x) = 1 := by
    rw [SmoothInitialData.tangentNorm,D.unitGradient_unit hr,Real.sqrt_one]
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have h : D.metric.inner x (D.gradient f x) (D.unitGradient F x) ≤
      D.tangentNorm x (D.gradient f x) * D.tangentNorm x (D.unitGradient F x) := by
    simp only [D.tangentNorm_eq_bundle_norm]
    exact real_inner_le_norm (D.gradient f x) (D.unitGradient F x)
  rw [D.gradient_pairing,he,mul_one] at h
  exact h

omit [T2Space M] in
theorem green_product (D : SmoothInitialData M)
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ F)
    (hθ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ θ) (hr : regularOn F θ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    D.scalarGreenIntegrand F (fun y => (1-f y)*normalWeight D F θ y) x =
      (1-f x) * D.scalarGreenIntegrand F (normalWeight D F θ) x -
        θ x * mvfderiv (I:=𝓡∂ 3) f x (D.unitGradient F x) := by
  have hv : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-f y) x :=
    mdifferentiableAt_const.sub (hf.mdifferentiable (by simp) x)
  have hw := (weight_smooth D hF hθ hr).mdifferentiable (by simp) x
  rw [SmoothInitialData.scalarGreenIntegrand,SmoothInitialData.scalarGreenIntegrand,
    mvfderiv_fun_mul hv hw,mvfderiv_fun_sub mdifferentiableAt_const (hf.mdifferentiable (by simp) _),
    mvfderiv_const]
  simp only [add_apply,smul_apply,smul_eq_mul,zero_sub,
    neg_apply,SmoothInitialData.unitGradient,map_smul]
  unfold normalWeight speed
  ring

end Diffuse

end JSPPenrose.BrayHalf

