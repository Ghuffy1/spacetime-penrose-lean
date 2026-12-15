import JSPPenrose.VariationAdjoint
import JSPPenrose.ChartVolumeComparison

/-! Interior cutoffs that exhaust the volume and are fixed on any prescribed compact interior set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

lemma unit_cut (e : AsymptoticEnd X) {K : Set X} (hc : IsCompact K)
    (hi : K ⊆ (𝓡∂ 3).interior X) :
    ∃ f : X → ℝ, InteriorTest f ∧ (∀ x, f x ∈ Icc 0 1) ∧ ∀ x ∈ K, f x = 1 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨A,hA,ha,ha'⟩ := exists_compact_between hc
    ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) hi
  obtain ⟨η,hone,hzero,hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3) hc.isClosed ha (n := (⊤ : ℕ∞))
  have hs : tsupport η ⊆ A := by
    apply closure_minimal _ hA.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  exact ⟨η,⟨η.contMDiff,hA.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ha'⟩,hrange,fun x hx => hone.self_of_nhdsSet x hx⟩

lemma exhaust (e : AsymptoticEnd X) (d : SmoothInitialData X) {K : Set X}
    (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X) :
    ∃ F : ℕ → X → ℝ, (∀ n, InteriorTest (F n)) ∧ (∀ n x, F n x ∈ Icc 0 1) ∧
      (∀ n, ∀ x ∈ K, F n x = 1) ∧ (∀ᵐ x ∂d.volume, ∀ᶠ n in atTop, F n x = 1) := by
  let : SecondCountableTopology X := e.secondCountableTopology
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let S := (𝓡∂ 3).interior X
  have hs : IsOpen S := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  let : LocallyCompactSpace S := hs.locallyCompactSpace
  let A := CompactExhaustion.choice S
  have ha (n : ℕ) : IsCompact (K ∪ Subtype.val '' A n) :=
    hc.union ((A.isCompact n).image continuous_subtype_val)
  have hb (n : ℕ) : K ∪ Subtype.val '' A n ⊆ S := union_subset hi (by
    rintro y ⟨z,_,rfl⟩
    exact z.property)
  choose F hF hL hE using fun n => unit_cut e (ha n) (hb n)
  refine ⟨F,hF,hL,fun n x hx => hE n x (Or.inl hx),?_⟩
  rw [← d.volume_restrict_interior e]
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
  obtain ⟨n,hn⟩ := A.exists_mem ⟨x,hx⟩
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hE m x (Or.inr ⟨⟨x,hx⟩,A.subset hm hn,rfl⟩)

lemma cutoff_integral (d : SmoothInitialData X) {F : ℕ → X → ℝ} (h : ∀ n, InteriorTest (F n))
    (hr : ∀ n x, F n x ∈ Icc 0 1) (he : ∀ᵐ x ∂d.volume, ∀ᶠ n in atTop, F n x = 1)
    (hg : Integrable g d.volume) :
    Tendsto (fun n => ∫ x, F n x * g x ∂d.volume) atTop (𝓝 (∫ x, g x ∂d.volume)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) ?_ hg.norm ?_ ?_
  · exact fun n => (h n).1.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr n x).2
  filter_upwards [he] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with n hn
  rw [hn,one_mul]

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
