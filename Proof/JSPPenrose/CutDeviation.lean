import JSPPenrose.CutMinimizer

/-! A vanishing discrepancy over an increasing exhaustion identifies binary limits almost everywhere. -/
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


def discrepancy (F : ℕ → X → ℝ) (Z : ℕ → Set X) (W : CompactExhaustion X)
    (n : ℕ) : X → ℝ := (W n).indicator (fun x => F n x - flag (Z n) x)

def Thin (d : SmoothInitialData X) (F : ℕ → X → ℝ) (Z : ℕ → Set X)
    (W : CompactExhaustion X) : Prop :=
  Tendsto (fun n => ∫ x in W n, |F n x - flag (Z n) x| ∂d.volume) atTop (𝓝 0)

lemma Thin.subsequence (h : Thin d F Z W) (hf : ∀ n, C∞ (F n))
    (hz : ∀ n, MeasurableSet (Z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂d.volume, Tendsto (fun n => F (φ n) x - flag (Z (φ n)) x) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm (discrepancy F Z W n) 1 d.volume =
      ENNReal.ofReal (∫ x in W n, |F n x - flag (Z n) x| ∂d.volume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm,ofReal_integral_eq_lintegral_ofReal
      (int_error d (W.isCompact n) (hz n) (hf n)) (Eventually.of_forall fun _ => abs_nonneg _),
      ← lintegral_indicator (W.isCompact n).measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ W n <;> simp [discrepancy,hx,Real.eNorm_eq_ofReal_abs]
    exact (((hf n).continuous.measurable.sub (measurable_const.indicator (hz n))).indicator
      (W.isCompact n).measurableSet).aestronglyMeasurable
  have ht : TendstoInMeasure d.volume (discrepancy F Z W) atTop (0 : X → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    simp only [sub_zero,he]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  obtain ⟨φ,hφ,hg⟩ := ht.exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hg] with x hx
  apply hx.congr'
  obtain ⟨N,hN⟩ := W.exists_mem x
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
  exact indicator_of_mem (W.subset hn hN) _


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
