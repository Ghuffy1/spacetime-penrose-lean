import JSPPenrose.AMOuterMinPlane

/-! The lattice property forces a common tangent plane at every interior contact. -/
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

theorem phase_inter_or (h : p ∈ phase D E) :
    p ∈ phase D (E ∩ T) ∨ p ∈ phase D Tᶜ := by
  by_contra! hh
  simp only [phase,mem_setOf_eq,not_forall,Classical.not_imp,not_lt,nonpos_iff_eq_zero] at hh
  obtain ⟨⟨U,hU,hu⟩,V,hV,hv⟩ := hh
  apply (h _ (inter_mem hU hV)).ne'
  apply measure_mono_null _ (measure_union_null hu hv)
  rintro y ⟨⟨hy,hy'⟩,he⟩
  by_cases ht : y ∈ T
  · exact Or.inl ⟨hy,he,ht⟩
  exact Or.inr ⟨hy',ht⟩

namespace RegularInterface
variable (hf : RegularInterface D E p f)
include hf

theorem nested (hi : (𝓡∂ 3).IsInteriorPoint p) (hg : RegularInterface D T p g)
    (ht : phase D E ⊆ phase D T) : SamePlane f g p := by
  apply plane_nested hi hf.smooth hg.smooth hf.regular hg.regular
  filter_upwards [hf.sides,hg.sides] with z he he'
  rw [hf.zero,hg.zero]
  exact fun h => he'.1.mp (ht (he.1.mpr h))

theorem common [SigmaCompactSpace M] (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hg : RegularInterface D T p g) (h : Optimal D (E ∩ T)) : SamePlane f g p := by
  by_cases hp : p ∈ phase D (E ∩ T)
  · have hs : p ∈ surface D (E ∩ T) := ⟨hp,
      phase_mono D (compl_subset_compl.mpr inter_subset_left) hf.mem.2⟩
    obtain ⟨u,hu⟩ := h.interface hi hs
    exact (hu.nested hi hf (phase_mono D inter_subset_left)).symm.trans
      (hu.nested hi hg (phase_mono D inter_subset_right))
  have hn : SamePlane f (-g) p := by
    apply plane_nested hi hf.smooth hg.smooth.neg hf.regular
      (by rw [mvfderiv_fun_neg]; exact neg_ne_zero.mpr hg.regular)
    filter_upwards [hf.sides,hg.sides,(phase_closed D (E ∩ T)).isOpen_compl.mem_nhds hp]
      with z he he' hz
    rw [hf.zero,hg.zero,neg_le_neg_iff]
    exact fun h => he'.2.mp ((phase_inter_or (T:=T) (he.1.mpr h)).resolve_left hz)
  exact hn.trans ⟨-1,by norm_num,by rw [mvfderiv_neg,neg_one_smul,neg_neg]⟩

theorem common_trace [SigmaCompactSpace M] (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hg : RegularInterface D T p g) (h : Optimal D (E ∩ T)) :
    D.levelTensorTrace f p = D.levelTensorTrace g p :=
  (hf.common hi hg h).trace D

theorem plane_of_ae (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hg : C∞ g) (hr : mvfderiv (I:=𝓡∂ 3) g p ≠ 0) (hz : g p = 0)
    (hU : S ∈ 𝓝 p) (ho : IsOpen S) (ha : ∀ᵐ x ∂D.volume.restrict S, x ∈ E → g x ≤ 0) :
    SamePlane f g p := by
  rw [ae_restrict_iff' ho.measurableSet] at ha
  apply plane_nested hi hf.smooth hg hf.regular hr
  filter_upwards [hf.sides,hU] with y he hy
  rw [hf.zero,hz]
  intro hh
  by_contra! hp
  let U := S ∩ g ⁻¹' Ioi 0
  have hu : U ∈ 𝓝 y := inter_mem (ho.mem_nhds hy)
    (hg.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp))
  apply (he.1.mpr hh U hu).ne'
  have hn : ∀ᵐ x ∂D.volume, x ∉ U ∩ E := by
    filter_upwards [ha] with x hx h using (not_lt.mpr (hx h.1.1 h.2)) h.1.2
  simp only [ae_iff,not_not] at hn
  exact hn

end RegularInterface

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
