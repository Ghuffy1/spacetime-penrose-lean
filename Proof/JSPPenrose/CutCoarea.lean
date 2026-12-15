import JSPPenrose.CutTransition

/-! Coarea with boundary for smooth functions constant near the boundary, using the interior chart argument of BrayHalfCoarea. -/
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

open BrayHalf BrayHalf.Slice Function
open scoped Matrix.Norms.Elementwise
variable [SecondCountableTopology X]

omit [T2Space X] in
theorem Admissible.ae (h : Admissible f) :
    ∀ᵐ t ∂volume, ∀ x, f x = t → mvfderiv (I := 𝓡∂ 3) f x ≠ 0 := by
  have hf := h.unit.1
  let s := {x | (𝓡∂ 3).IsInteriorPoint x ∧ mvfderiv (I := 𝓡∂ 3) f x = 0}
  have hn : volume (f '' s) = 0 := by
    apply Sard.null_image_of_local (HereditarilyLindelofSpace.isLindelof _)
    intro x hxi
    let c := interiorSmoothCoordinateChart x
    have hx : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hxi.1
    let g := f ∘ c.chart.symm
    have hg : ContDiffOn ℝ ∞ g c.chart.target :=
      fun y hy => (c.scalar_contDiffAt f hf hy).contDiffWithinAt
    refine ⟨c.chart.source,c.chart.open_source.mem_nhds hx,
      measure_mono_null ?_ (Sard.critical_values c.chart.open_target hg)⟩
    rintro _ ⟨z,⟨hz,hzc⟩,rfl⟩
    have he := c.chart.left_inv hzc
    refine ⟨c.chart z,⟨c.chart.map_source hzc,?_⟩,congrArg f he⟩
    have heq := mvfderiv_comp (c.chart z) (hf.mdifferentiable (by simp) _)
      (c.chart_differentiable.mdifferentiableAt_symm (c.chart.map_source hzc))
    rw [mvfderiv_eq_fderiv] at heq
    have hz' : mvfderiv (I := 𝓡∂ 3) f (c.chart.symm (c.chart z)) = 0 := by
      rw [he]
      exact hz.2
    rw [hz',ContinuousLinearMap.zero_comp] at heq
    exact heq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn,measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ:=volume) (1:ℝ))] with t ht h1 x he hz
  by_cases hi : (𝓡∂ 3).IsInteriorPoint x
  · exact ht ⟨x,⟨hi,hz⟩,he⟩
  have hb := not_not.mp (mt ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hi)
  exact h1 ((he.symm.trans (h.face x hb).self_of_nhds))


theorem Admissible.coarea (h : Admissible f) (D : SmoothInitialData X) :
    (∫⁻ t : ℝ, D.surfaceAreaMeasure {x | f x = t}) =
      ∫⁻ x, BrayHalf.Slice.rate D f x ∂D.volume := by
  classical
  have hf := h.unit.1
  let S := {x | mvfderiv (I := 𝓡∂ 3) f x ≠ 0}
  have hs : ∀ x ∉ S, BrayHalf.Slice.rate D f x = 0 := by
    intro x hx
    have hz : mvfderiv (I := 𝓡∂ 3) f x = 0 := not_not.mp hx
    simp [BrayHalf.Slice.rate,(D.gradient_eq_zero_iff f x).mpr hz]
  have heq : (∫⁻ t : ℝ, D.surfaceAreaMeasure {x | f x = t}) =
      ∫⁻ t : ℝ, D.surfaceAreaMeasure (S ∩ {x | f x = t}) := by
    apply lintegral_congr_ae
    filter_upwards [h.ae] with t ht
    rw [inter_eq_self_of_subset_right (show {x | f x = t} ⊆ S from fun x hx => ht x hx)]
  rw [heq]
  by_cases hne : S.Nonempty
  · let : Nonempty S := hne.to_subtype
    have hloc (p : S) : ∃ c : SmoothCoordinateChart X, p.val ∈ c.chart.source ∧
        (∀ x ∈ c.chart.source, c.chart x 0 = f x) ∧ c.chart.source ⊆ S := by
      obtain ⟨a⟩ := RegularLevelSurface.exists_level_chart f hf (h.interior p.property) p.property
      let c := FlatSlice.spatialLevelChart a
      have hc : ∀ x ∈ c.chart.source, c.chart x 0 = f x :=
        fun _ hx => FlatSlice.spatialLevelChart_height a hx
      refine ⟨c,⟨a.mem_source,mem_univ _⟩,hc,fun x hx => ?_⟩
      have he : f =ᶠ[𝓝 x] c.normalCoordinate := by
        filter_upwards [c.chart.open_source.mem_nhds hx] with y hy
        exact (hc y hy).symm
      change mvfderiv (I := 𝓡∂ 3) f x ≠ 0
      rw [mvfderiv_eq_of_eventuallyEq he]
      exact c.normalCoordinate_regular hx
    choose c hmem hc hsub using hloc
    obtain ⟨index,hcover⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover
      (fun p => (c p).chart.source) (fun _ => (c _).chart.open_source)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem _⟩)
    let U := fun n => (c (index n)).chart.source
    let W := disjointed U
    have hu : (⋃ n, W n) = S := by
      rw [show W = _ from rfl,iUnion_disjointed]
      exact Subset.antisymm (iUnion_subset fun n => hsub _) hcover
    have hm : ∀ n, MeasurableSet (W n) :=
      MeasurableSet.disjointed (fun _ => (c _).chart.open_source.measurableSet)
    have hd : Pairwise (Disjoint on W) := disjoint_disjointed U
    let L : ℕ → ℝ → ℝ≥0∞ := fun n t => D.surfaceAreaMeasure (W n ∩ {x | f x = t})
    have hL (n : ℕ) : Measurable (L n) ∧ (∫⁻ t, L n t) =
        ∫⁻ x in W n, BrayHalf.Slice.rate D f x ∂D.volume :=
      coarea_local D (fun x hx => h.interior (hsub (index n) hx)) hf (hm n) (disjointed_subset U n) (hc (index n))
    have he (t : ℝ) :
        D.surfaceAreaMeasure (S ∩ {x | f x = t}) = ∑' n, L n t := by
      rw [← hu,iUnion_inter]
      exact measure_iUnion (hd.mono fun _ _ => Disjoint.mono inter_subset_left inter_subset_left)
        (fun n => (hm n).inter (isClosed_eq hf.continuous continuous_const).measurableSet)
    have hS : MeasurableSet S := hu ▸ MeasurableSet.iUnion hm
    have hiS : S.indicator (BrayHalf.Slice.rate D f) = BrayHalf.Slice.rate D f := by
      ext x
      by_cases hx : x ∈ S
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,hs x hx]
    simp_rw [he]
    rw [lintegral_tsum (fun n => (hL n).1.aemeasurable)]
    calc
      _ = ∑' n, ∫⁻ x in W n, BrayHalf.Slice.rate D f x ∂D.volume :=
        tsum_congr fun n => (hL n).2
      _ = ∫⁻ x, BrayHalf.Slice.rate D f x ∂D.volume := by
        rw [← lintegral_iUnion hm hd,hu,← lintegral_indicator hS,hiS]
  · have hzero : BrayHalf.Slice.rate D f = fun _ => 0 := funext fun x => hs _ (fun hx => hne ⟨x,hx⟩)
    simp [not_nonempty_iff_eq_empty.mp hne,hzero]


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
