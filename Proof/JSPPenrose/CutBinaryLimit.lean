import JSPPenrose.CutMinimizer

/-! Almost everywhere limits of characteristic functions identify a measurable set, with local L¹ convergence. -/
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


def retained (Z : ℕ → Set X) := ⋃ n, ⋂ k ≥ n, Z k

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] in
lemma retained_limit (h : Tendsto (fun n => flag (Z n) x) atTop (𝓝 t)) :
    t = flag (retained Z) x := by
  by_cases ht : (1:ℝ)/2 < t
  · obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds ht))
    have he (k : ℕ) (hk : k ≥ n) : x ∈ Z k := by
      by_contra hx
      have ha := hn k hk
      norm_num [flag,hx] at ha
    have hm : x ∈ retained Z := mem_iUnion.mpr ⟨n,mem_iInter₂.mpr he⟩
    rw [flag,indicator_of_mem hm]
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [flag,he k hk]
  have ht' : t < 1 := by linarith
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds ht'))
  have he (k : ℕ) (hk : k ≥ n) : x ∉ Z k := by
    intro hx
    have ha := hn k hk
    simp [flag,hx] at ha
  have hm : x ∉ retained Z := by
    intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact he (max j n) (le_max_right _ _) (mem_iInter₂.mp hj _ (le_max_left _ _))
  rw [flag,indicator_of_notMem hm]
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  simp [flag,he k hk]

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma retained_meas (hz : ∀ n, MeasurableSet (Z n)) :
    MeasurableSet (retained Z) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hz k

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] in
lemma flag_unit (E : Set X) (x : X) : flag E x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ E <;> simp [flag,hx]

lemma localL1_of_ae (hF : ∀ n, Measurable (F n)) (hu : ∀ n x, F n x ∈ Icc (0:ℝ) 1)
    (he : MeasurableSet E) (ha : ∀ᵐ x ∂d.volume,
      Tendsto (fun n => F n x) atTop (𝓝 (flag E x))) :
    LocalL1 d E F := by
  intro K hK
  have hm : Measurable (flag E) := measurable_const.indicator he
  have hi : IntegrableOn (fun _ => (1:ℝ)) K d.volume :=
    integrableOn_const (d.volume_compact_lt_top hK).ne
  have h := tendsto_integral_of_dominated_convergence
    (f:=fun _ => (0:ℝ)) (F:=fun n x => |F n x - flag E x|) _
    (fun n => (continuous_abs.measurable.comp ((hF n).sub hm)).aestronglyMeasurable) hi
  rw [integral_zero] at h
  apply h
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith only [(hu n x).1,(hu n x).2,(flag_unit E x).1,(flag_unit E x).2]
  filter_upwards [ae_restrict_of_ae ha] with x hx
  simpa using (hx.sub_const (flag E x)).abs


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
