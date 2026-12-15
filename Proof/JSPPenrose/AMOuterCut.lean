import JSPPenrose.AMOuterLocal

/-! Compact subsets with a locally smooth free frontier have a global regular sublevel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


open TopologicalSpace SmoothWindow
variable [T2Space M] [SigmaCompactSpace M]

theorem cover_body (hc : IsCompact E) (hi : frontier E ⊆ (𝓡∂ 3).interior M)
    (hr : AtFront E) : Covered E E := by
  refine hc.induction_on (p := Covered E) ?_ ?_ ?_ ?_
  · exact ⟨∅,fun _ => 0,isOpen_empty,Subset.rfl,contMDiff_const,fun _ _ => le_rfl,
      fun _ _ => le_rfl,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro A B h ⟨U,f,ho,hu,hf⟩
    exact ⟨U,f,ho,h.trans hu,hf⟩
  · rintro A B ⟨U,f,ho,hu,hf⟩ ⟨V,g,ho',hv,hg⟩
    exact ⟨U ∪ V,_,ho.union ho',union_subset_union hu hv,hf.add hg ho ho' hi⟩
  intro p hp
  obtain ⟨f,hf⟩ : ∃ f, ∀ᶠ z in 𝓝 p, Defines E f z := by
    by_cases h : p ∈ interior E
    · refine ⟨fun _ => -1,?_⟩
      filter_upwards [isOpen_interior.mem_nhds h] with z hz
      exact ⟨contMDiffAt_const,iff_of_true (interior_subset hz) (by norm_num),fun _ => by norm_num,
        fun he => (he.2 hz).elim⟩
    exact hr p ⟨subset_closure hp,h⟩
  obtain ⟨U,hU,hh⟩ := local_patch hf
  exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,hh⟩

theorem exists_cut (hc : IsCompact E) (hi : frontier E ⊆ (𝓡∂ 3).interior M)
    (hr : AtFront E) : ∃ f, Cut f ∧ body f = E := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨U,f,ho,hu,hf⟩ := cover_body hc hi hr
  obtain ⟨ρ,hone,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    hc.isClosed (show E ⊆ interior U by rwa [ho.interior_eq]) (n := (⊤ : ℕ∞))
  let g := fun p => f p + (1-ρ p)
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g := hf.smooth.add (contMDiff_const.sub ρ.property)
  have he (p : M) (hp : p ∈ E) : g =ᶠ[𝓝 p] f := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hp)] with z hz'
    simp only [g,hz',sub_self,add_zero]
  have hout (p : M) (hp : p ∉ E) : 0 < g p := by
    by_cases h : p ∈ U
    · exact add_pos_of_pos_of_nonneg (hf.detects _ h hp) (sub_nonneg.mpr (hb p).2)
    exact add_pos_of_nonneg_of_pos (hf.outside _ hp) (sub_pos.mpr (by rw [hz _ h]; norm_num))
  have hbody : body g = E := by
    ext p
    exact ⟨fun h => Classical.byContradiction fun hn => (hout p hn).not_ge h,
      fun h => (he p h).eq_of_nhds.trans_le (hf.inside _ h)⟩
  have hzero (p : M) (h : g p = 0) : p ∈ frontier E := by
    have hp : p ∈ E := hbody.subset (show g p ≤ 0 from h.le)
    refine ⟨subset_closure hp,fun hm => ?_⟩
    exact ((he p hp).eq_of_nhds.trans_lt (hf.negative p (hu hp) hm)).ne h
  refine ⟨g,⟨hg,by change IsCompact (body g); rwa [hbody],fun p h => hi (hzero p h),?_⟩,hbody⟩
  intro p h
  have hp := hc.isClosed.frontier_subset (hzero p h)
  exact (show mvfderiv (I:=𝓡∂ 3) g p = mvfderiv (I:=𝓡∂ 3) f p from
    (he p hp).mfderiv_eq).trans_ne (hf.regular _ (hu hp) (hzero p h))

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
