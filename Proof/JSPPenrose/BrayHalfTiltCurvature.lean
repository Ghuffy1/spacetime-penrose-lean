import JSPPenrose.BrayHalfTiltPatch

/-! Strict negativity of the mean curvature after tilting. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfTiltCurvatureMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltCurvatureBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Tilt
open SmoothPositivePartApproximation
variable {φ ψ η v w : M → ℝ} {Ω H : Set M} {δ k₀ : ℝ}
variable [T2Space M] {χ : M → ℝ}

omit [T2Space M] in
theorem mean_change (D : SmoothInitialData M) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ) (hp : ∀ x, 0 < φ x)
    (he : φ p = 1) (hr : mvfderiv (I:=I₃) g p ≠ 0)
    (hd : D.gradient φ p = (-k₀) • D.unitGradient g p) :
    (D.conformal φ hφ hp).levelMeanCurvature g p = D.levelMeanCurvature g p - 4*k₀ := by
  have hu : (D.conformal φ hφ hp).unitGradient g p = D.unitGradient g p := by
    simp only [SmoothInitialData.unitGradient,D.conformal_gradient,D.conformal_tangentNorm,he,
      one_pow,inv_one,one_smul,one_mul]
  have h₂ : mvfderiv (I:=I₃) φ p (D.unitGradient g p) = -k₀ := by
    rw [← D.gradient_pairing,hd,map_smul,smul_apply,smul_eq_mul,D.unitGradient_unit hr,mul_one]
  rw [SmoothInitialData.levelMeanCurvature,SmoothInitialData.levelMeanCurvature,hu,
    D.conformal_laplacian _ _ _ (hg p),D.conformal_hessianTensor _ _ _ (hg p),
    D.conformal_gradient,D.conformal_tangentNorm,he,hd,map_smul,smul_eq_mul,
    D.unitGradient_unit hr,D.unitGradient_derivative hr,h₂]
  simp only [one_pow,inv_one,one_smul]
  field_simp [(D.gradient_norm_pos hr).ne']
  ring

theorem negative (hg : OuterCut D Ω H k₀ g)
    (h : CollarWeight g η χ O K) (hk : 0 < k₀) (hz : g p = 0) :
    (D.conformal (factor D k₀ g η) (factor_smooth D k₀ hg.smooth h)
      (factor_positive D k₀ g η)).levelMeanCurvature g p < 0 := by
  have he : factor D k₀ g η p = 1 := by simp [factor,hz]
  have hd : D.gradient (factor D k₀ g η) p = (-k₀) • D.unitGradient g p := by
    rw [factor_grad D k₀ hg.smooth h,he,hz]
    simp only [zero_smul,zero_add,one_mul,normalWeight,h.one p hz,mul_one]
    rfl
  rw [mean_change D hg.smooth _ _ he (hg.regular p hz) hd]
  linarith only [hg.curvature p hz,hk]

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
