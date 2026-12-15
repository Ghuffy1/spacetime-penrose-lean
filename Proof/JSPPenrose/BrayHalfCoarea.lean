import JSPPenrose.BrayHalfCoareaLocal
import JSPPenrose.BrayHalfRegular
import JSPPenrose.CollarAreaComparison

/-! Coarea for smooth functions on the interior three-manifold. Neither the
critical set nor a level surface has to have finitely many components. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise


open Function FixedProfileJet.ExhaustionData

namespace Slice

variable [SecondCountableTopology M]

theorem coarea (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) :
    (∫⁻ t : ℝ, D.surfaceAreaMeasure {x | f x = t}) =
      ∫⁻ x, rate D f x ∂D.volume := by
  classical
  let S := {x | mvfderiv (I := 𝓡∂ 3) f x ≠ 0}
  have hs : ∀ x ∉ S, rate D f x = 0 := by
    intro x hx
    have hz : mvfderiv (I := 𝓡∂ 3) f x = 0 := not_not.mp hx
    simp [rate,(D.gradient_eq_zero_iff f x).mpr hz]
  have heq : (∫⁻ t : ℝ, D.surfaceAreaMeasure {x | f x = t}) =
      ∫⁻ t : ℝ, D.surfaceAreaMeasure (S ∩ {x | f x = t}) := by
    apply lintegral_congr_ae
    filter_upwards [ae_regular hi hf] with t ht
    rw [inter_eq_self_of_subset_right (show {x | f x = t} ⊆ S from fun x hx => ht x hx)]
  rw [heq]
  by_cases hne : S.Nonempty
  · let : Nonempty S := hne.to_subtype
    have hloc (p : S) : ∃ c : SmoothCoordinateChart M, p.val ∈ c.chart.source ∧
        (∀ x ∈ c.chart.source, c.chart x 0 = f x) ∧ c.chart.source ⊆ S := by
      obtain ⟨a⟩ := RegularLevelSurface.exists_level_chart f hf (hi p.val) p.property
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
        ∫⁻ x in W n, rate D f x ∂D.volume :=
      coarea_local D (fun x _ => hi x) hf (hm n) (disjointed_subset U n) (hc (index n))
    have he (t : ℝ) :
        D.surfaceAreaMeasure (S ∩ {x | f x = t}) = ∑' n, L n t := by
      rw [← hu,iUnion_inter]
      exact measure_iUnion (hd.mono fun _ _ => Disjoint.mono inter_subset_left inter_subset_left)
        (fun n => (hm n).inter (isClosed_eq hf.continuous continuous_const).measurableSet)
    have hS : MeasurableSet S := hu ▸ MeasurableSet.iUnion hm
    have hiS : S.indicator (rate D f) = rate D f := by
      ext x
      by_cases hx : x ∈ S
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx,hs x hx]
    simp_rw [he]
    rw [lintegral_tsum (fun n => (hL n).1.aemeasurable)]
    calc
      _ = ∑' n, ∫⁻ x in W n, rate D f x ∂D.volume :=
        tsum_congr fun n => (hL n).2
      _ = ∫⁻ x, rate D f x ∂D.volume := by
        rw [← lintegral_iUnion hm hd,hu,← lintegral_indicator hS,hiS]
  · have hzero : rate D f = fun _ => 0 := funext fun x => hs _ (fun hx => hne ⟨x,hx⟩)
    simp [not_nonempty_iff_eq_empty.mp hne,hzero]

theorem initial_bound (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (h : Transition Ω f) :
    ENNReal.ofReal (halfArea D Ω) ≤ ∫⁻ x, rate D f x ∂D.volume := by
  rw [← coarea D hi h.smooth]
  let I := Ioo (0:ℝ) 1
  calc
    _ = ∫⁻ _ in I, ENNReal.ofReal (halfArea D Ω) := by
      simp [I,Real.volume_Ioo]
    _ ≤ ∫⁻ t in I, D.surfaceAreaMeasure {x | f x = t} := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        (ae_regular hi h.smooth).filter_mono (ae_restrict_le)] with t ht hreg
      obtain ⟨S,hcut,hS⟩ := h.cut hi ht hreg
      have ha : halfArea D Ω ≤ S.realArea D :=
        minimumEnclosingArea_le_cut (fun T _ => T.realArea_nonneg _) hcut
      rw [← hS]
      exact (ENNReal.ofReal_le_ofReal ha).trans_eq (S.ofReal_realArea D)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end Slice

end JSPPenrose.BrayHalf

