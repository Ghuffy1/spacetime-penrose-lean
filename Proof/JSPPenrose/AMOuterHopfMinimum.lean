import JSPPenrose.AMOuterHopfTilt

/-! Small tangential perturbations are lower supports. Only the interior comparison principle is needed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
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

namespace Hopf

/-- A strict tangential maximum on the contact set, with ambient and tangential defining functions. -/
structure Touch (S : Set M) (p : M) (f g : M → ℝ) : Prop where
  smooth : C∞ f
  test : C∞ g
  zero : f p = 0
  test_zero : g p = 0
  regular : mvfderiv (I:=𝓡∂ 3) f p ≠ 0
  transverse : Transverse f g p
  signs : ∀ᶠ z in 𝓝 p, 0 ≤ f z ∧ (f z = 0 ↔ z ∈ (𝓡∂ 3).boundary M) ∧
    (z ∈ S → z ∈ (𝓡∂ 3).boundary M → z ≠ p → g z < 0)

theorem Touch.rim (h : Touch S p f g) (hc : IsClosed S) (hK : IsCompact K)
    (hk : p ∈ interior K)
    (he : ∀ z ∈ K, 0 ≤ f z ∧ (f z = 0 ↔ z ∈ (𝓡∂ 3).boundary M) ∧
      (z ∈ S → z ∈ (𝓡∂ 3).boundary M → z ≠ p → g z < 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ K ∩ S, z ∉ interior K → 0 ≤ g z → t < f z := by
  let B := ((K ∩ S) \ interior K) ∩ {z | 0 ≤ g z}
  have hB : IsCompact B :=
    ((hK.inter_right hc).diff isOpen_interior).inter_right (isClosed_le continuous_const h.test.continuous)
  rcases B.eq_empty_or_nonempty with hb|hb
  · exact Eventually.of_forall fun t z hz hn hg =>
      (notMem_empty z (hb ▸ (show z ∈ B from ⟨⟨hz,hn⟩,hg⟩))).elim
  obtain ⟨z,hz,hm⟩ := hB.exists_isMinOn hb h.smooth.continuous.continuousOn
  have ht := he z hz.1.1.1
  have hp : 0 < f z := lt_of_le_of_ne ht.1 fun heq =>
    (not_lt.mpr hz.2) (ht.2.2 hz.1.1.2 (ht.2.1.mp heq.symm) (fun hh => hz.1.2 (hh.symm ▸ hk)))
  filter_upwards [Iio_mem_nhds hp] with t ht z hz hn hg
  exact lt_of_lt_of_le ht (hm (show z ∈ B from ⟨⟨hz,hn⟩,hg⟩))

theorem Touch.lower {s : ℝ} (h : Touch S p f g) (hc : IsClosed S)
    (hi : FreeBarrier D S) (hl : LinearBound D s f g p) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ᶠ z in 𝓝 p, z ∈ S → t * g z ≤ f z := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,ht⟩ := choose_bend h.smooth h.test h.regular h.transverse h.test_zero hl
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ht
  obtain ⟨K,hK,hk,hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hV h.signs))
  have hk' := hsub.trans interior_subset
  have he := h.rim hc hK hk (fun z hz => (hk' hz).2)
  filter_upwards [hU,he] with t ht he ht'
  filter_upwards [mem_interior_iff_mem_nhds.mp hk] with y hy hy'
  by_contra! hfy
  let u := bend f g t L
  have hf : u y < 0 := by
    unfold u
    rw [bend_eq,sub_neg]
    apply hfy.trans_le
    apply mul_le_mul_of_nonneg_left _ ht'.le
    nlinarith [mul_nonneg hL.le (sq_nonneg (g y))]
  obtain ⟨z,hz,hm⟩ := (hK.inter_right hc).exists_isMinOn ⟨y,hy,hy'⟩
    (bend_smooth h.smooth h.test t L).continuous.continuousOn
  have hn : bend f g t L z < 0 := (hm ⟨hy,hy'⟩).trans_lt hf
  rw [bend_eq,sub_neg] at hn
  obtain ⟨hv,hnf,hbd,hgt⟩ := hk' hz.1
  obtain ⟨he',ht'',hr,hs⟩ :=
    hUV (show (t,z) ∈ U ×ˢ V from ⟨ht,hv⟩) ht'
  have hft : f z < t := hn.trans (by simpa using mul_lt_mul_of_pos_left ht'' ht')
  have hg : 0 < g z := pos_of_mul_pos_left (pos_of_mul_pos_right (hnf.trans_lt hn) ht'.le) he'.le
  have hz' : z ∈ interior K := by
    by_contra ha
    exact (he z hz ha hg.le).not_ge hft.le
  have hzi : z ∈ (𝓡∂ 3).interior M := by
    by_contra ha
    have hh : z ∈ (𝓡∂ 3).boundary M := by rw [← (𝓡∂ 3).compl_interior]; exact ha
    exact hg.not_ge (hgt hz.2 hh (by rintro rfl; exact hg.ne' h.test_zero)).le
  have hb : ∀ᶠ w in 𝓝 z, w ∈ S → u z ≤ u w := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz'] with w hw hw' using hm ⟨hw,hw'⟩
  exact (hi z hzi hz.2 _ (bend_smooth h.smooth h.test t L) hr hb s).not_gt (hs hft)

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
