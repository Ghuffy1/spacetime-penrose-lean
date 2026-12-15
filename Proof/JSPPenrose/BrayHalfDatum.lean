import JSPPenrose.BrayHalfReduction

/-! The affine space of smooth functions vanishing near the obstacle and
equal to one at the chosen infinity. Variations have compact support. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfDatumMeas : MeasurableSpace M := borel M
local instance BrayHalfDatumBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


structure Test (W : Set M) (w : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w
  inside : tsupport w ⊆ W
  compact : HasCompactSupport w

structure Datum (W : Set M) (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  inside : tsupport f ⊆ W
  tail : ∃ K, IsCompact K ∧ ∀ x ∈ closure W, x ∉ K → f x = 1

def minimum (D : SmoothInitialData M) (W : Set M) : ℝ :=
  sInf (energy D '' {f | Datum W f})

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.zero (hf : Datum W f) (x : M) (hx : x ∉ W) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun ht => hx (hf.inside ht)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.transition (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) : Transition W f :=
  ⟨hf.smooth,hb,hf.zero,hf.tail⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.endCutoff (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) : EndCutoff W f := by
  obtain ⟨K,hK,h₁⟩ := hf.tail
  refine ⟨⟨hf.smooth,hb,hf.zero⟩,hf.inside,fun a ha => ⟨K,hK,fun x hx hn => ?_⟩⟩
  rw [h₁ _ hx hn,sub_self]
  exact ha.le

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.sub (hf : Datum W f) (hg : Datum W g) : Test W (fun x => f x - g x) := by
  refine ⟨hf.smooth.sub hg.smooth,fun x hx => ?_,?_⟩
  · by_contra hn
    have h₁ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hf.inside h))
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hg.inside h))
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [h₁,h₂] with y hy hy'
    simp [hy,hy']
  obtain ⟨K,hK,h₁⟩ := hf.tail
  obtain ⟨L,hL,h₂⟩ := hg.tail
  apply (hK.union hL).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hK.union hL).isClosed
  intro x hx
  by_contra hn
  apply hx
  change f x - g x = 0
  by_cases h : x ∈ closure W
  · rw [h₁ x h (fun he => hn (.inl he)),h₂ x h (fun he => hn (.inr he)),sub_self]
  have hn' : x ∉ W := fun he => h (subset_closure he)
  rw [hf.zero _ hn',hg.zero _ hn',sub_zero]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.vary (hf : Datum W f) (hw : Test W w) (t : ℝ) : Datum W (advance f t w) := by
  refine ⟨hf.smooth.add (contMDiff_const.mul hw.smooth),fun x hx => ?_,?_⟩
  · by_contra hn
    have h₁ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hf.inside h))
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hw.inside h))
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [h₁,h₂] with y hy hy'
    simp [advance,hy,hy']
  obtain ⟨K,hK,h₁⟩ := hf.tail
  refine ⟨_,hK.union hw.compact,fun x hx hn => ?_⟩
  have h₀ := image_eq_zero_of_notMem_tsupport (f:=w) (x:=x) (fun he => hn (.inr he))
  simp [advance,h₀,h₁ x hx (fun he => hn (.inl he))]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.comp (hf : Datum W f) {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ)
    (hz : χ 0 = 0) (hone : χ 1 = 1) : Datum W (χ ∘ f) := by
  refine ⟨hs.contMDiff.comp hf.smooth,(closure_mono ?_).trans hf.inside,?_⟩
  · exact fun x hx hn => hx (by rw [comp_apply,hn,hz])
  obtain ⟨K,hK,h₁⟩ := hf.tail
  exact ⟨K,hK,fun x hx hn => by rw [comp_apply,h₁ _ hx hn,hone]⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem Datum.const (hf : Datum W f) (ho : IsOpen W) :
    ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, ∃ a : ℝ, f =ᶠ[𝓝 x] fun _ => a := by
  obtain ⟨K,hK,h₁⟩ := hf.tail
  refine ⟨K,hK,fun x hx => ?_⟩
  by_cases h : x ∈ W
  · refine ⟨1,?_⟩
    filter_upwards [ho.mem_nhds h,hK.isClosed.isOpen_compl.mem_nhds hx] with y hy hy'
    exact h₁ y (subset_closure hy) hy'
  exact ⟨0,notMem_tsupport_iff_eventuallyEq.mp (fun ht => h (hf.inside ht))⟩

theorem Datum.compact_speed (hf : Datum W f) (ho : IsOpen W) (D : SmoothInitialData M) :
    HasCompactSupport (speed D f) := by
  obtain ⟨K,hK,h₁⟩ := hf.const ho
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  obtain ⟨a,ha⟩ := h₁ x hn
  exact hx (speed_zero D ha)

theorem square_finite (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hs : HasCompactSupport (speed D f)) :
    FiniteEnergy D f := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  unfold FiniteEnergy
  simp_rw [sq]
  have hc := D.defining_gradient_norm_continuous _ hf
  exact (hc.mul hc).integrable_of_hasCompactSupport hs.mul_left

theorem Datum.finite (hf : Datum W f) (ho : IsOpen W) (D : SmoothInitialData M) :
    FiniteEnergy D f := square_finite D hf.smooth (hf.compact_speed ho D)

theorem Test.finite (hw : Test W w) (D : SmoothInitialData M) :
    FiniteEnergy D w := square_finite D hw.smooth
      (hw.compact.of_isClosed_subset (isClosed_tsupport _) (tsupport_speed D w))

theorem minimum_le (hf : Datum W f) (D : SmoothInitialData M) : minimum D W ≤ energy D f := by
  refine csInf_le ⟨0,?_⟩ ⟨_,hf,rfl⟩
  rintro _ ⟨g,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

theorem minimum_near (hne : ∃ f, Datum W f) (D : SmoothInitialData M) (hδ : 0 < δ) :
    ∃ g, Datum W g ∧ energy D g < minimum D W + δ := by
  have hn : (energy D '' {f | Datum W f}).Nonempty := by
    obtain ⟨f,hf⟩ := hne
    exact ⟨_,_,hf,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
    (show minimum D W < minimum D W + δ from lt_add_of_pos_right _ hδ)
  exact ⟨g,hg,he⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

