import JSPPenrose.CutTaper

/-! Limit of the enclosed indicators against continuous probes, including the defining Laplacian. -/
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


namespace Strip

variable (h : Strip d R g U K r) (hε : ε ∈ Ioc (0:ℝ) r)


variable (hκ : ∀ n, κ n ∈ Ioc (0:ℝ) r) (ht : Tendsto κ atTop (𝓝 0))
include h hκ ht


lemma value (x : X) : Tendsto (fun n => taper R g U (κ n) x) atTop (𝓝 (flag R.region x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ R.region
  · exact Eventually.of_forall fun n => by dsimp only; rw [h.inside_eq (hκ n).1 hx,flag,indicator_of_mem hx]
  by_cases hu : x ∈ U
  · have ha : 0 < g x := lt_of_not_ge (mt (h.side x hu).mpr hx)
    filter_upwards [ht.eventually (gt_mem_nhds ha)] with n hn
    rw [(h.local_eq (κ n) hu).eq_of_nhds,flag,indicator_of_notMem hx]
    exact (down_right (hκ n).1 hn.le).symm
  exact Eventually.of_forall fun n => (h.outside (hκ n) (mt (@h.core x) hu)).symm

lemma local_limit : LocalL1 d R.region (fun n => taper R g U (κ n)) :=
  localL1_of_ae (fun n => (h.admissible (hκ n)).unit.1.continuous.measurable)
    (fun n => h.point (κ n)) R.isCompact.measurableSet (Eventually.of_forall (h.value hκ ht))

omit ht in
lemma compact_support (n : ℕ) :
    tsupport (taper R g U (κ n)) ⊆ R.region ∪ K := by
  apply closure_minimal _ (R.isCompact.union h.compact).isClosed
  intro x hx
  by_contra hn
  exact hx ((h.outside (hκ n) fun hk => hn (.inr hk)).trans
    (indicator_of_notMem (fun hr => hn (.inl hr)) _))

lemma probe (hv : Continuous v) :
    Tendsto (fun n => ∫ x, taper R g U (κ n) x * v x ∂d.volume) atTop
      (𝓝 (∫ x in R.region, v x ∂d.volume)) := by
  let T := R.region ∪ K
  have hc : IsCompact T := R.isCompact.union h.compact
  have hi : Integrable (T.indicator (fun x => ‖v x‖)) d.volume :=
    (integrable_indicator_iff hc.measurableSet).mpr (d.continuous_integrableOn_compact hv.norm hc)
  rw [← integral_indicator R.isCompact.measurableSet]
  apply tendsto_integral_of_dominated_convergence _
    (fun n => ((h.admissible (hκ n)).unit.1.continuous.mul hv).aestronglyMeasurable) hi
  · intro n
    refine Eventually.of_forall fun x => ?_
    simp only [Pi.mul_apply]
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (h.point (κ n) x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.point (κ n) x).2
    have hz := image_eq_zero_of_notMem_tsupport (mt (fun hm => h.compact_support hκ n hm) hx)
    rw [indicator_of_notMem hx,hz,zero_mul,norm_zero]
  refine Eventually.of_forall fun x => ?_
  have ha := (h.value hκ ht x).mul_const (v x)
  by_cases hx : x ∈ R.region <;> simpa [flag,hx] using ha

end Strip


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
