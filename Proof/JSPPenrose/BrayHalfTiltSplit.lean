import JSPPenrose.BrayHalfTiltPatch

/-! Exact divergence splitting for the compact tilt. -/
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

local instance BrayHalfTiltSplitMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltSplitBorel : BorelSpace M := ⟨rfl⟩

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

theorem split_field (D : SmoothInitialData M) (k : ℝ) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (h : CollarWeight g η χ O K) (f : M → ℝ) :
    let φ := factor D k g η
    let u := φ*f
    (φ*f*f) • D.gradient φ = (fun _ : M => -k) •
      (normalWeight D g (η * u^2) • D.gradient g +
        (g * (χ * u^2)) • D.gradient (normalWeight D g η)) := by
  intro φ u
  funext x
  have hw : χ x • D.gradient (normalWeight D g η) x = D.gradient (normalWeight D g η) x := by
    by_cases hx : x ∈ tsupport η
    · rw [h.cover _ hx,one_smul]
    have hz : D.gradient (normalWeight D g η) x = 0 :=
      (D.tangentNorm_eq_zero_iff _ _).mp (speed_zero D
        (notMem_tsupport_iff_eventuallyEq.mp (fun hy => hx (weight_support D g η hy))))
    rw [hz,smul_zero]
  have hz : D.gradient φ x =
      (φ x * -k) • (g x • D.gradient (normalWeight D g η) x +
        normalWeight D g η x • D.gradient g x) := factor_grad D k hg h x
  simp only [Pi.smul_apply',Pi.mul_apply,Pi.add_apply,Pi.pow_apply,hz,smul_add]
  rw [add_comm]
  congr 1
  · simp only [← mul_smul,normalWeight,u,Pi.mul_apply,Pi.pow_apply]
    congr 1
    ring
  · rw [show g x * (χ x * u x ^ 2) = (g x * u x ^ 2)*χ x by ring,
      mul_smul (g x * u x ^ 2) (χ x),hw]
    simp only [← mul_smul,u,Pi.mul_apply]
    congr 1
    ring

theorem split_density (D : SmoothInitialData M) (k : ℝ) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (h : CollarWeight g η χ O K) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    let φ := factor D k g η
    let u := φ*f
    φ x ^ 6 * Capacity.density
        (D.conformal φ (factor_smooth D k hg h) (factor_positive D k g η)) f x =
      Capacity.density D u x + k *
        (normalDivergence D g (η * u^2) x +
          D.scalarGreenIntegrand (normalWeight D g η) (g*(χ * u^2)) x) := by
  intro φ u
  have hφ := factor_smooth D k hg h
  have hu : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (u^2) := (hφ.mul hf).pow 2
  have hw := Diffuse.weight_smooth D hg h.smooth h.regular
  have hw' := Diffuse.weight_smooth D hg (h.smooth.mul hu)
    (fun x hx => h.regular x (tsupport_mul_subset_left hx))
  rw [conformal_identity D hφ _ hf,
    split_green D (-k) hφ ((hφ.mul hf).mul hf) hg hw hw' (hg.mul (h.cutoff.mul hu))
      (split_field D k hg h f),neg_mul,sub_neg_eq_add]
  rfl

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
