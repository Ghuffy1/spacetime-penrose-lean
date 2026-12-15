import JSPPenrose.AMOuterMinWidth
import JSPPenrose.AMOuterMinPassage

/-! Two essential phases in a small ball force opposite orientations on the two sides. -/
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

open Curvature Curvature.Pinning Curvature.Sheets
variable {x y z : SpatialPoint} {R r d t σ : ℝ} {e : SpatialIndex} {A : Field}

def Apart (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (E : Set M)
    (x : SpatialPoint) (r t : ℝ) (A : Field) (σ : ℝ) : Prop :=
  ∀ y ∈ ball x r, (t < σ * A y → c.chart.symm y ∉ phase D E) ∧
    (σ * A y < -t → c.chart.symm y ∉ phase D Eᶜ)

theorem Passage.orient (P : Passage D c E x e r t A)
    (hy : y ∈ ball x r) (hz : z ∈ ball x r)
    (hee : c.chart.symm y ∈ phase D E) (hec : c.chart.symm z ∈ phase D Eᶜ)
    (hat : t < |A y|) (hbt : t < |A z|) :
    ∃ σ : ℝ, |σ| = 1 ∧ Apart D c E x r t A σ := by
  obtain ⟨σ,hσ,hz'⟩ : ∃ σ : ℝ, |σ| = 1 ∧ t < σ * A z := by
    rcases lt_abs.mp hbt with h|h
    · exact ⟨1,abs_one,by simpa only [one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul]; linarith⟩
  have hball : ball x r ⊆ ball x (12*r) :=
    ball_subset_ball (by linarith only [P.pos])
  have hzn : c.chart.symm z ∉ phase D E :=
    fun h => hbt.not_ge (P.enclosure z (hball hz) ⟨h,hec⟩)
  have hneg : t < -σ * A y := by
    rw [← one_mul |A y|,← hσ,← abs_mul] at hat
    rcases lt_abs.mp hat with h|h
    · exact (hzn ((P.same hσ hy hz h hz').mp hee)).elim
    · rw [neg_mul]; linarith only [h]
  refine ⟨σ,hσ,fun w hw => ⟨fun h => mt (P.same hσ hw hz h hz').mp hzn,?_⟩⟩
  intro h h'
  have hσ' : |-σ| = 1 := by rw [abs_neg,hσ]
  have hw' : t < -σ * A w := by rw [neg_mul]; linarith only [h]
  have hwe := (P.same hσ' hy hw hneg hw').mp hee
  have hwa : t < |A w| := by
    simpa only [abs_mul,hσ',one_mul] using hw'.trans_le (le_abs_self _)
  exact hwa.not_ge (P.enclosure w (hball hw) ⟨hwe,h'⟩)

theorem Passage.from_width (P : Passage D c E x e r (105*d) A)
    (hR : ball y R ⊆ ball x r) (he : Wide D c E y R d) (hc : Wide D c Eᶜ y R d) :
    ∃ σ : ℝ, |σ| = 1 ∧ Apart D c E x r (105*d) A σ := by
  obtain ⟨u,hu,hue,hut⟩ := he e A P.affine
  obtain ⟨v,hv,hvc,hvt⟩ := hc e A P.affine
  exact P.orient (hR hu) (hR hv) hue hvc hut hvt

theorem constant_orientation {Q : ℕ → ℝ → Prop}
    (he : ∀ᶠ n in atTop, ∃ σ : ℝ, |σ| = 1 ∧ Q n σ) :
    ∃ (σ : ℝ) (i : ℕ → ℕ), |σ| = 1 ∧ StrictMono i ∧ ∀ n, Q (i n) σ := by
  by_cases h : ∃ᶠ n in atTop, Q n 1
  · obtain ⟨i,hi,hh⟩ := extraction_of_frequently_atTop h
    exact ⟨1,i,abs_one,hi,hh⟩
  have hc : ∀ᶠ n in atTop, Q n (-1) := by
    filter_upwards [he,not_frequently.mp h] with n hn hh
    obtain ⟨σ,hσ,hq⟩ := hn
    rcases eq_or_eq_neg_of_abs_eq (show |σ| = |(1:ℝ)| by rw [hσ,abs_one]) with rfl|rfl
    · exact (hh hq).elim
    · exact hq
  obtain ⟨i,hi,hh⟩ := extraction_of_eventually_atTop hc
  exact ⟨-1,i,by norm_num,hi,hh⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
