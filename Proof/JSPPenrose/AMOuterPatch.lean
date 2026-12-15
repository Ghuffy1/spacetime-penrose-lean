import JSPPenrose.AMOuterSum

/-! Combining sign-compatible smooth cutoffs on overlapping neighborhoods. -/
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


variable {f g : M → ℝ} {U V' : Set M}

structure Patch (E U : Set M) (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  inside : ∀ p ∈ E, f p ≤ 0
  outside : ∀ p ∉ E, 0 ≤ f p
  detects : ∀ p ∈ U, p ∉ E → 0 < f p
  negative : ∀ p ∈ U, p ∈ interior E → f p < 0
  regular : ∀ p ∈ U, p ∈ frontier E → mvfderiv (I:=𝓡∂ 3) f p ≠ 0

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem Patch.zero (h : Patch E U f) (hp : p ∈ frontier E) : f p = 0 := by
  have ha : closure E ⊆ {q | f q ≤ 0} :=
    closure_minimal (fun q hq => h.inside q hq) (isClosed_le h.smooth.continuous continuous_const)
  have hb : closure Eᶜ ⊆ {q | 0 ≤ f q} :=
    closure_minimal (fun q hq => h.outside q hq) (isClosed_le continuous_const h.smooth.continuous)
  exact le_antisymm (ha hp.1) (hb (by rw [closure_compl]; exact hp.2))

theorem Patch.regular_add (h : Patch E U f) (h' : Patch E V' g) (ho : IsOpen U)
    (hi : frontier E ⊆ (𝓡∂ 3).interior M) (hp : p ∈ frontier E) (hu : p ∈ U) :
    mvfderiv (I:=𝓡∂ 3) (fun q => f q + g q) p ≠ 0 := by
  refine AMOuter.regular_add (hi hp) h.smooth h'.smooth (h.regular _ hu hp) ?_
  rw [h.zero hp,h'.zero hp]
  filter_upwards [ho.mem_nhds hu] with z hz hle
  exact h'.inside z (Classical.byContradiction fun hn => hle.not_gt (h.detects z hz hn))

theorem Patch.add (h : Patch E U f) (h' : Patch E V' g) (ho : IsOpen U) (hv : IsOpen V')
    (hi : frontier E ⊆ (𝓡∂ 3).interior M) :
    Patch E (U ∪ V') (fun p => f p + g p) := by
  refine ⟨h.smooth.add h'.smooth,fun p hp => add_nonpos (h.inside _ hp) (h'.inside _ hp),
    fun p hp => add_nonneg (h.outside _ hp) (h'.outside _ hp),?_,?_,?_⟩
  · rintro p (hu|hu) hp
    · exact add_pos_of_pos_of_nonneg (h.detects _ hu hp) (h'.outside _ hp)
    exact add_pos_of_nonneg_of_pos (h.outside _ hp) (h'.detects _ hu hp)
  · rintro p (hu|hu) hp
    · exact add_neg_of_neg_of_nonpos (h.negative _ hu hp) (h'.inside _ (interior_subset hp))
    exact add_neg_of_nonpos_of_neg (h.inside _ (interior_subset hp)) (h'.negative _ hu hp)
  rintro p (hu|hu) hp
  · exact h.regular_add h' ho hi hp hu
  simpa only [add_comm] using h'.regular_add h hv hi hp hu

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
