import JSPPenrose.AMOuterMinAction
import JSPPenrose.AmbientVectorGreenAlgebra
import JSPPenrose.InteriorGreen
import JSPPenrose.FiniteJangFlux

/-! Localized Green formula for the viscous graph calibration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

def green (D : SmoothInitialData M) (u : M → ℝ) (ν : ℝ) (g : M → ℝ) (x : M) :=
  D.scalarGreenIntegrand u (fun y => (D.jangWeight u y)⁻¹ * g y) x +
    ν * D.scalarGreenIntegrand u g x

theorem weight_inv_smooth (D : SmoothInitialData M) (hu : C∞ u) :
    C∞ (fun y => (D.jangWeight u y)⁻¹) :=
  fun x => ((D.jangWeight_smooth u hu) x).inv₀ (D.jangWeight_pos u x).ne'

theorem green_integral (D : SmoothInitialData M) (ν : ℝ)
    (hi : c.chart.source ⊆ (𝓡∂ 3).interior M) (hs : S ⊆ c.chart.source)
    (hc : IsCompact S) (hu : C∞ u) (hg : C∞ g) (ht : tsupport g ⊆ S) :
    IntegrableOn (green D u ν g) S D.volume ∧ (∫ x in S, green D u ν g x ∂D.volume) = 0 := by
  have h := c.integral_scalarGreenIntegrand_on_compact_eq_zero D (fun _ h => hi h)
    u g hu hg (hc.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs) hc ht
  have hv : tsupport (fun y => (D.jangWeight u y)⁻¹ * g y) ⊆ S :=
    tsupport_mul_subset_right.trans ht
  have h' := c.integral_scalarGreenIntegrand_on_compact_eq_zero D (fun _ h => hi h)
    u (fun y => (D.jangWeight u y)⁻¹ * g y) hu ((weight_inv_smooth D hu).mul hg) (hc.of_isClosed_subset (isClosed_tsupport _) hv)
      (hv.trans hs) hc hv
  refine ⟨h'.1.add (h.1.const_mul ν),?_⟩
  unfold green
  rw [integral_add h'.1 (h.1.const_mul ν),integral_const_mul,h'.2,h.2,mul_zero,add_zero]

def Equation (D : SmoothInitialData M) (F u : M → ℝ) (m ν : ℝ) (x : M) : Prop :=
  D.jangMeanCurvature u x + ν * D.laplacian u x =
    (2 + 1 / D.jangWeight u x ^ 2) * F x + m * u x

def forced (D : SmoothInitialData M) (hF : C∞ F) :=
  Gradient.shifted (D.affineSecondFundamental 0 0) hF

theorem forced_jang (D : SmoothInitialData M) (hF : C∞ F) (u : M → ℝ) (p : M) :
    (forced D hF).jangTensorTrace (forced D hF).secondFundamentalForm u p =
      (2 + 1 / D.jangWeight u p ^ 2) * F p := by
  unfold forced
  rw [Gradient.shifted_jang,jangTensorTrace,D.affineSecondFundamental_trace]
  change 0 * _ + 3 * 0 - (0 * D.secondFundamentalForm p (D.gradient u p) (D.gradient u p) +
    0 * D.metric.inner p (D.gradient u p) (D.gradient u p)) / D.jangWeight u p ^ 2 +
    (2 + 1 / D.jangWeight u p ^ 2) * F p = _
  ring

theorem equation_forced_iff (D : SmoothInitialData M) (hF : C∞ F) :
    (forced D hF).regularizedJang (forced D hF).secondFundamentalForm m u p +
      ν * (forced D hF).laplacian u p = 0 ↔ Equation D F u m ν p := by
  rw [regularizedJang,forced_jang,Equation]
  change D.jangMeanCurvature u p - (2 + 1 / D.jangWeight u p ^ 2) * F p - m * u p +
    ν * D.laplacian u p = 0 ↔ _
  constructor <;> intro h <;> linarith

theorem green_eq (hu : C∞ u) (hg : C∞ g) (he : Equation D F u m ν p) :
    green D u ν g p = action D u ν g p +
      g p * ((2 + 1 / D.jangWeight u p ^ 2) * F p + m * u p) := by
  have heq := D.vectorGreenIntegrand_smul_gradient _ u g (weight_inv_smooth D hu p) (hu p) (hg p)
  change D.vectorGreenIntegrand (D.jangFlux u) g p = _ at heq
  rw [vectorGreenIntegrand,D.vectorDivergence_jangFlux_of_contMDiffAt_two ((hu p).of_le (by simp))] at heq
  rw [green,← heq,action,scalarGreenIntegrand,← he]
  simp only [jangFlux,map_smul,smul_eq_mul]
  ring

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
