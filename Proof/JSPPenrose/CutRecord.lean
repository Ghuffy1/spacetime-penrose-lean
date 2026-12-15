import JSPPenrose.CutBinaryLimit

/-! Record a measurable cut by its indicator in the countable product of local L¹ spaces. -/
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


open Filter Topology


abbrev Records (d : SmoothInitialData X) (W : CompactExhaustion X) :=
  (n : ℕ) → X →₁[d.volume.restrict (W n)] ℝ

lemma integrable_flag (D : SmoothInitialData X) (hK : IsCompact K) (he : MeasurableSet E) :
    IntegrableOn (flag E) K D.volume :=
  (show IntegrableOn (fun _ => (1:ℝ)) K D.volume from
    integrableOn_const (D.volume_compact_lt_top hK).ne).indicator he

def record (d : SmoothInitialData X) (W : CompactExhaustion X) (E : Set X)
    (he : MeasurableSet E) : Records d W :=
  fun n => (integrable_flag d (W.isCompact n) he).toL1 (flag E)

lemma record_distance (D : SmoothInitialData X) (W : CompactExhaustion X)
    (he : MeasurableSet E) (hg : MeasurableSet G) (n : ℕ) :
    dist (record D W E he n) (record D W G hg n) =
      ∫ x in W n, |flag E x - flag G x| ∂D.volume := by
  rw [dist_eq_norm,record,record,← Integrable.toL1_sub,L1.norm_of_fun_eq_integral_norm]
  simp only [Pi.sub_apply,Real.norm_eq_abs]

lemma record_tendsto (D : SmoothInitialData X) (W : CompactExhaustion X)
    (he : MeasurableSet E) (hz : ∀ n, MeasurableSet (Z n)) :
    Tendsto (fun n => record D W (Z n) (hz n)) atTop (𝓝 (record D W E he)) ↔
    LocalL1 D E (fun n => flag (Z n)) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h K hK
    obtain ⟨j,hj⟩ := W.exists_superset_of_isCompact hK
    have h' := tendsto_iff_dist_tendsto_zero.mp (h j)
    simp_rw [record_distance] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro n
    refine setIntegral_mono_set
      (((integrable_flag D (W.isCompact j) (hz n)).sub
        (integrable_flag D (W.isCompact j) he)).abs) ?_ (Eventually.of_forall hj)
    exact Eventually.of_forall fun _ => abs_nonneg _
  intro h n
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [record_distance]
  exact h _ (W.isCompact n)

def family (d : SmoothInitialData X) (W : CompactExhaustion X) : Set (Records d W) :=
  {t | ∃ (E : Set X) (he : MeasurableSet E), Minimizer d E ∧ record d W E he = t}


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
