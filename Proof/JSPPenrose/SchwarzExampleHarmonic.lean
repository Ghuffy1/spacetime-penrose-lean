import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleRadial
import JSPPenrose.ConformalScalarCurvature
import JSPPenrose.LocalNormalizedScalarEquation
import JSPPenrose.BrayHalfSource

/-! The Schwarzschild conformal factor is harmonic and the metric is scalar flat. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

open RestCorrection
set_option synthInstance.maxHeartbeats 145000

def w (p : X) := -(‖B.x p‖⁻¹ ^ 3)

theorem wSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ B.w := by
  have h : B.w = fun p => -((B.u p - 1)^3) := by
    funext p
    simp [w,u]
  rw [h]
  exact ((B.smooth.sub contMDiff_const).pow 3).neg

theorem dw (p : X) (v : SpatialTangent p) :
    δ B.w p v = 3 * (‖B.x p‖⁻¹ ^ 5) * δ B.f p v := by
  let W := fun s : ℝ => -((s - 1)^3)
  have h : B.w = W ∘ B.u := by
    funext t
    simp [W,w,u]
  have hw : HasDerivAt W (-(3 * (B.u p - 1)^2)) (B.u p) := by
    simpa +instances [W] using! ((((hasDerivAt_id' (B.u p)).sub_const 1).pow 3).neg)
  rw [h,mvfderiv_comp _ hw.differentiableAt.mdifferentiableAt
    (B.smooth.mdifferentiable (by simp) _),mvfderiv_eq_fderiv,hw.hasFDerivAt.fderiv]
  change δ B.u p v * -(3 * (B.u p - 1)^2) = _
  rw [B.du, u, add_sub_cancel_left]
  ring

theorem uGradient : B.flat.gradient B.u = B.w • B.flat.gradient B.f := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.flat.metric.toRiemannianMetric⟩
  funext t
  apply ext_inner_right ℝ
  intro v
  change B.flat.metric.inner t (B.flat.gradient B.u t) v =
    B.flat.metric.inner t (B.w t • B.flat.gradient B.f t) v
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
    B.flat.gradient_pairing,B.flat.gradient_pairing,B.du]
  rfl

theorem fLap (hp : p ∈ B.C) : B.flat.laplacian B.f p = 3 := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨B.flat.metric.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (SpatialTangent p)
  have hd : Module.finrank ℝ (SpatialTangent p) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have he (k) : B.flat.metric.inner p (b k) (b k) = 1 := by
    change ⟪b k,b k⟫ = 1
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
  rw [B.flat.laplacian_eq_sum B.f p b]
  simp only [B.fHess hp,he, Finset.sum_const,Finset.card_univ,Fintype.card_fin,hd,nsmul_eq_mul]
  norm_num

theorem harmonic (p : X) : B.flat.laplacian B.u p = 0 := by
  by_cases hp : p ∈ B.C
  · rw [← B.flat.vectorDivergence_gradient,B.uGradient,
      B.flat.vectorDivergence_smul (B.wSmooth.mdifferentiable (by simp) p)
        ((B.flat.gradient_smooth (B.fReg p)).mdifferentiableAt (by simp)),
      B.flat.vectorDivergence_gradient,B.dw,B.normGrad hp,B.fLap hp,w]
    have := B.pos p
    field_simp
    <;> ring
  obtain ⟨a,ha,he⟩ := B.other
  have h : B.u =ᶠ[𝓝 p] fun _ => 2 := by
    filter_upwards [B.clopen.isClosed.isOpen_compl.mem_nhds hp] with z hz
    simp [u,he z hz,ha]
    <;> norm_num
  rw [B.flat.laplacian_eq_of_eventuallyEq h contMDiffAt_const,BrayHalf.Diffuse.laplacian_const]
  rfl

theorem scalar (p : X) : B.d.scalarCurvature p = 0 := by
  simp [d,SmoothInitialData.conformal_scalarCurvature,B.flatCurvature,B.harmonic]

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
