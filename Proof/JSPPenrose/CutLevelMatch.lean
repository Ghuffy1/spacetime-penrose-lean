import JSPPenrose.CutLevelStep

/-! Restriction of the Green and mismatch tests to the region of agreement with a local graph. -/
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


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


namespace Level

def Matches (d : SmoothInitialData X) (E : Set X) (g : X → ℝ) (U : Set X) : Prop :=
  ∀ᵐ x ∂d.volume, x ∈ U → (x ∈ E ↔ g x ≤ 0)

omit [T2Space X] in
lemma zero_speed (D : SmoothInitialData X) (hx : x ∉ tsupport η) : speed D η x = 0 := by
  apply Strip.vanish D (a:=0)
  filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma Matches.green (h : Matches d E g U) (hm : MeasurableSet E) (hg : C∞ g)
    (ht : tsupport η ⊆ U) :
    (∫ x in sub g, d.scalarGreenIntegrand g η x ∂d.volume) =
      ∫ x in E, d.scalarGreenIntegrand g η x ∂d.volume := by
  rw [← integral_indicator (meas hg),← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases hu : x ∈ tsupport η
  · have he : x ∈ E ↔ x ∈ sub g := hx (ht hu)
    by_cases hh : x ∈ sub g <;> simp [he,hh]
  have he := image_eq_zero_of_notMem_tsupport (mt (fun hm => Joint.green_support d g η hm) hu)
  simp [indicator,he]

lemma Matches.mismatch (h : Matches d E g U) (hg : C∞ g)
    (he : C∞ η) (hc : HasCompactSupport η) (ht : tsupport η ⊆ U) :
    Tendsto (fun n => gapTerm d η (step g n) E) atTop (𝓝 0) := by
  let F := step g
  have hz := weighted_L1 d (f:=fun _ => (0:ℝ))
    (H:=fun n x => |F n x - flag (sub g) x|)
    (fun _ _ => integrableOn_zero) (fun n _ hk => int_error d hk (meas hg) (unit hg n).1)
    (by
      intro K hk
      simp only [sub_zero,abs_abs]
      exact near_sub d hg K hk) (speed_cont d he) (speed_supp d hc)
  simp only [mul_zero,integral_zero] at hz
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [h] with x hx
  by_cases hu : x ∈ tsupport η
  · have he : x ∈ E ↔ x ∈ sub g := hx (ht hu)
    by_cases hh : x ∈ sub g <;> simp [F,he,hh,flag]
  simp [zero_speed d hu]

end Level
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
