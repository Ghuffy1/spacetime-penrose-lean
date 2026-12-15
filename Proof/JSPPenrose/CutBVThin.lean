import JSPPenrose.CutBVGlobal
import JSPPenrose.CutBinaryLimit
import JSPPenrose.CutDeviation

/-! Compactness for thin transitions tending to the minimum enclosing area. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


theorem Thin.compact (e : AsymptoticEnd X) (h : Thin d F Z W) (hf : ∀ n, Admissible (F n))
    (hz : ∀ n, MeasurableSet (Z n))
    (hc : Tendsto (fun n => total d (F n)) atTop (𝓝 d.minimumSmoothEnclosingArea)) :
    ∃ (E : Set X) (φ : ℕ → ℕ), StrictMono φ ∧ Approaches d E (F ∘ φ) ∧
      LocalL1 d E (fun n => flag (Z (φ n))) := by
  obtain ⟨ψ,hψ,hδ⟩ := h.subsequence (fun n => (hf n).unit.1) hz
  obtain ⟨b,hb⟩ := hc.bddAbove_range
  obtain ⟨θ,hθ,hθ'⟩ := extract (d:=d) (b:=b) (F:=F ∘ ψ) e
    (fun n => hf (ψ n)) (fun n => hb (mem_range_self (ψ n)))
  let φ := ψ ∘ θ
  let E := retained (Z ∘ φ)
  have hφ : StrictMono φ := hψ.comp hθ
  have he : MeasurableSet E := retained_meas (fun n => hz (φ n))
  have ht : ∀ᵐ x ∂d.volume, Tendsto (fun n => F (φ n) x) atTop (𝓝 (flag E x)) ∧
      Tendsto (fun n => flag (Z (φ n)) x) atTop (𝓝 (flag E x)) := by
    filter_upwards [hδ,hθ'] with x hx hx'
    obtain ⟨t,ht⟩ := hx'
    have ht' : Tendsto (fun n => F (φ n) x) atTop (𝓝 t) := ht
    have hz' : Tendsto (fun n => flag (Z (φ n)) x) atTop (𝓝 t) := by
      have ha : Tendsto (fun n => F (φ n) x - flag (Z (φ n)) x) atTop (𝓝 0) :=
        hx.comp hθ.tendsto_atTop
      simpa only [sub_zero,sub_sub_cancel] using ht'.sub ha
    have he' : t = flag E x := retained_limit (Z:=Z ∘ φ) hz'
    rw [← he']
    exact ⟨ht',hz'⟩
  refine ⟨E,φ,hφ,⟨he,fun n => hf (φ n),?_,hc.comp hφ.tendsto_atTop⟩,?_⟩
  · exact localL1_of_ae (fun n => (hf (φ n)).unit.1.continuous.measurable)
      (fun n => (hf (φ n)).unit.2) he (ht.mono fun _ h => h.1)
  exact localL1_of_ae (fun n => measurable_const.indicator (hz (φ n)))
    (fun n => flag_unit _) he (ht.mono fun _ h => h.2)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
