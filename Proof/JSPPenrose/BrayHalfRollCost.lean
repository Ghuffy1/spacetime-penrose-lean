import JSPPenrose.BrayHalfRollTube
import JSPPenrose.BrayHalfRollCompare

/-! Evaluation of the chartwise quadratic forms. -/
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

local instance BrayHalfRollCostMeas : MeasurableSpace M := borel M
local instance BrayHalfRollCostBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

def localState (c : SmoothCoordinateChart M) (f : M → ℝ) (x : SpatialPoint) : Rounding.State :=
  (f (c.chart.symm x),grad (f ∘ c.chart.symm) x)

theorem state_cont (hx : x ∈ c.chart.target) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    ContinuousAt (localState c f) x := by
  have hc := c.scalar_contDiffAt f hf hx
  exact hc.continuousAt.prodMk (test_gradient_continuous (hc.of_le (by simp)))

theorem state_mul (hx : x ∈ c.chart.target)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) :
    localState c (f*g) x = weighted (localState c f x) (localState c g x) := by
  refine Prod.ext rfl ?_
  funext i
  exact partialDerivative_mul ((c.scalar_contDiffAt _ hf hx).differentiableAt (by simp))
    ((c.scalar_contDiffAt _ hg hx).differentiableAt (by simp)) i |>.trans
      (congrArg (· + _) (mul_comm _ _))

theorem state_value (D : SmoothInitialData M) (hx : x ∈ c.chart.target)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    Rounding.form (c.metricInCoordinates D x) (D.scalarCurvature (c.chart.symm x))
      (localState c f x) = c.volumeDensity D x * Capacity.density D f (c.chart.symm x) := by
  rw [Capacity.density,speed,level_norm D hx (hf.mdifferentiable (by simp) _),
    Real.sq_sqrt (covSquare_nonneg (c.metricInCoordinates_posDef D hx).inv _)]
  rfl

def LocalCost (D D₁ D₂ : SmoothInitialData M) (φ : M → ℝ) (δ : ℝ)
    (c : SmoothCoordinateChart M) (p : M) : Prop :=
  ∀ f : M → ℝ, ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f →
    c.volumeDensity D₁ (c.chart p) * Capacity.density D₁ f p ≤
    c.volumeDensity D₂ (c.chart p) * Capacity.density D₂ f p +
      c.volumeDensity D (c.chart p) * (δ * Capacity.density D (φ*f) p)

theorem comparison_cost (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ) (hp : p ∈ c.chart.source)
    (h : Comparison (c.metricInCoordinates D₁ (c.chart p))
      (c.metricInCoordinates D₂ (c.chart p)) (c.metricInCoordinates D (c.chart p))
      (D₁.scalarCurvature p) (D₂.scalarCurvature p) (D.scalarCurvature p) δ
      (localState c φ (c.chart p))) :
    LocalCost D D₁ D₂ φ δ c p := by
  intro f hf
  have hx := c.chart.map_source hp
  have hs := h (localState c f (c.chart p))
  rw [← state_mul hx hφ hf] at hs
  rw [mul_left_comm (c.volumeDensity D _)]
  have he (G : SmoothInitialData M) (u : M → ℝ) (hu : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ u) :
      Rounding.form (c.metricInCoordinates G (c.chart p)) (G.scalarCurvature p)
        (localState c u (c.chart p)) = c.volumeDensity G (c.chart p) * Capacity.density G u p := by
    simpa only [c.chart.left_inv hp] using state_value G hx hu
  rw [← he D₁ _ hf,← he D₂ _ hf,← he D _ (hφ.mul hf)]
  exact hs

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
