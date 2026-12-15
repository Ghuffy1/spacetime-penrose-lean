import JSPPenrose.RestMixedSearch

/-! A compact initial strip of an outward variation stays inside the prescribed search domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

theorem shifted_level (data : SmoothInitialData M) (σ : HorizonSign) (k : ℝ)
    (hv : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    lev (data.traceShift σ k) .future f p = lev data σ f p - k := by
  unfold lev SmoothInitialData.levelTensorTrace
  have hg : (data.traceShift σ k).unitGradient f p = data.unitGradient f p := rfl
  have hh : (data.traceShift σ k).levelMeanCurvature f p = data.levelMeanCurvature f p := rfl
  rw [hg,hh,data.traceShift_trace,data.traceShift_apply,data.unitGradient_unit hv]
  simp only [HorizonSign.factor]
  ring

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem small_strip [CompactSpace S]
    (hr : 0 < r) (hc : c.source = Ioo (-r) r ×ˢ (univ : Set S))
    (hi : ∀ z, c (0,z) ∈ interior H) :
    ∃ d > (0:ℝ), d < r ∧ c '' (Icc 0 d ×ˢ (univ : Set S)) ⊆ H := by
  let N := c.source ∩ c ⁻¹' interior H
  have ho : IsOpen N := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_interior
  have hs : ({0}:Set ℝ) ×ˢ (univ : Set S) ⊆ N := by
    rintro ⟨a,z⟩ ⟨ha,_⟩
    obtain rfl : a = 0 := ha
    exact ⟨by rw [hc]; exact ⟨⟨neg_lt_zero.mpr hr,hr⟩,mem_univ _⟩,hi z⟩
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton 0)))
  refine ⟨min d r / 2,half_pos (lt_min hd hr),
    (half_lt_self (lt_min hd hr)).trans_le (min_le_right _ _),?_⟩
  rintro _ ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
  have hu' : x ∈ U := by
    apply hD
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact hx.2.trans_lt ((half_lt_self (lt_min hd hr)).trans_le (min_le_left _ _))
  exact interior_subset (hsub (show (x,z) ∈ U ×ˢ V from ⟨hu',hv hz⟩)).2

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem strip_source (hc : c.source = Ioo (-r) r ×ˢ (univ : Set S)) (z : S)
    (ht : |t| < r) : (t,z) ∈ c.source := by
  rw [hc]
  exact ⟨abs_lt.mp ht,mem_univ _⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
