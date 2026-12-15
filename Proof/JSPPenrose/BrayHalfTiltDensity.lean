import JSPPenrose.BrayHalfTiltGreen

/-! Pointwise divergence form of the conformal change of the scalar energy. -/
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

local instance BrayHalfTiltDensityMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltDensityBorel : BorelSpace M := ⟨rfl⟩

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

theorem pairing_mul (D : SmoothInitialData M) (f : M → ℝ)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w) (x : M) :
    pairing D f (g*w) x = g x * pairing D f w x + w x * pairing D f g x := by
  unfold pairing
  rw [show g*w = fun x => g x*w x from rfl,mvfderiv_fun_mul
    (hg.mdifferentiable (by simp) x) (hw.mdifferentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]

theorem conformal_identity (D : SmoothInitialData M)
    (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ) (hp : ∀ x, 0 < φ x)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    φ x ^ 6 * Capacity.density (D.conformal φ hφ hp) f x =
      Capacity.density D (φ*f) x - D.scalarGreenIntegrand φ (φ*f*f) x := by
  rw [density_conformal,SmoothInitialData.scalarGreenIntegrand]
  change _ = (speed D (φ*f) x ^ 2 + D.scalarCurvature x * (φ x * f x) ^ 2 / 8) -
    (pairing D φ (φ*f*f) x + φ x*f x*f x * D.laplacian φ x)
  rw [← pairing_self D (φ*f),pairing_mul D (φ*f) hφ hf,pairing_symm D (φ*f) f,
    pairing_symm D (φ*f) φ,pairing_mul D f hφ hf,pairing_mul D φ hφ hf,
    pairing_mul D φ (hφ.mul hf) hf,pairing_mul D φ hφ hf,pairing_self D f,
    pairing_symm D f φ]
  simp only [Pi.mul_apply]
  ring

variable [T2Space M]

theorem div_weight (D : SmoothInitialData M) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w) (x : M) :
    D.vectorDivergence (w • D.gradient f) x = D.scalarGreenIntegrand f w x := by
  rw [D.vectorDivergence_smul (hw.mdifferentiable (by simp) x)
    ((D.gradient_smooth (hf x)).mdifferentiableAt (by simp)),D.vectorDivergence_gradient]
  exact add_comm _ _

theorem split_green (D : SmoothInitialData M) (k : ℝ)
    (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ) (hψ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ ψ)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (hw : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ w) (hv : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ v)
    (he : ψ • D.gradient φ = (fun _ : M => k) • (w • D.gradient f + v • D.gradient g))
    (x : M) :
    D.scalarGreenIntegrand φ ψ x = k *
      (D.scalarGreenIntegrand f w x + D.scalarGreenIntegrand g v x) := by
  have h₁ := (hw x).smul_section (D.gradient_smooth (hf x))
  have h₂ := (hv x).smul_section (D.gradient_smooth (hg x))
  rw [← div_weight D hφ hψ,he,D.vectorDivergence_smul mdifferentiableAt_const
    ((h₁.add_section h₂).mdifferentiableAt (by simp)),mvfderiv_const,
    D.vectorDivergence_add (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)),
    div_weight D hf hw,div_weight D hg hv]
  simp only [zero_apply,add_zero]

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
