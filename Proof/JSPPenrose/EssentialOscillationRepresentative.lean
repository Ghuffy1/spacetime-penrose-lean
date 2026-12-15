module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
Shrinking essential value intervals determine an actual continuous
representative. Positive measure of overlapping open balls identifies
their interval limits, and a countable subcover gives equality almost
everywhere.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

theorem nested_interval_limit {lower upper : ℕ → ℝ}
    (hlower : Monotone lower) (hupper : Antitone upper)
    (horder : ∀ index, lower index ≤ upper index)
    (hwidth : Tendsto (fun index => upper index - lower index) atTop (𝓝 0)) :
    ∃ value, (∀ index, lower index ≤ value ∧ value ≤ upper index) ∧
      Tendsto lower atTop (𝓝 value) ∧ Tendsto upper atTop (𝓝 value) := by
  have hbounded : BddAbove (range lower) := ⟨upper 0, by
    rintro _ ⟨index, rfl⟩
    exact (horder index).trans (hupper (Nat.zero_le index))⟩
  let value := ⨆ index, lower index
  have hlowerValue : ∀ index, lower index ≤ value := fun index => le_ciSup hbounded index
  have hvalueUpper (index : ℕ) : value ≤ upper index := by
    apply ciSup_le
    intro other
    rcases le_total other index with hle | hle
    · exact (hlower hle).trans (horder index)
    · exact (horder other).trans (hupper hle)
  have hlowerLimit : Tendsto lower atTop (𝓝 value) := tendsto_atTop_ciSup hlower hbounded
  have hupperLimit : Tendsto upper atTop (𝓝 value) := by
    have hsum := hlowerLimit.add hwidth
    have hfunctions : (fun index => lower index + (upper index - lower index)) = upper := by
      funext index
      ring
    change Tendsto (fun index => lower index + (upper index - lower index)) atTop
      (𝓝 (value + 0)) at hsum
    rw [hfunctions, add_zero] at hsum
    exact hsum
  exact ⟨value, fun index => ⟨hlowerValue index, hvalueUpper index⟩, hlowerLimit, hupperLimit⟩

theorem interval_limit_on_neighborhood
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (measure : Measure X) [measure.IsOpenPosMeasure]
    (value : X → ℝ) (center : X) (radii : ℕ → ℝ)
    (hradii : ∀ index, 0 < radii index) (hlimit : Tendsto radii atTop (𝓝 0))
    (lower upper : ℕ → ℝ)
    (hrange : ∀ index, ∀ᵐ point ∂measure.restrict (ball center (radii index)),
      lower index ≤ value point ∧ value point ≤ upper index)
    (limit : ℝ) (hlower : Tendsto lower atTop (𝓝 limit)) (hupper : Tendsto upper atTop (𝓝 limit))
    {region : Set X} (hregion : region ∈ 𝓝 center) {a b : ℝ}
    (hvalue : ∀ᵐ point ∂measure.restrict region, a ≤ value point ∧ value point ≤ b) :
    a ≤ limit ∧ limit ≤ b := by
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hregion
  have heventual : ∀ᶠ index in atTop, radii index < radius := hlimit.eventually (gt_mem_nhds hradius)
  have hcomparison : ∀ᶠ index in atTop, a ≤ upper index ∧ lower index ≤ b := by
    filter_upwards [heventual] with index hsmall
    have hsubset : ball center (radii index) ⊆ region :=
      (ball_subset_ball hsmall.le).trans hball
    obtain ⟨point, hpoint, hboth⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (isOpen_ball.measure_ne_zero measure ⟨center, mem_ball_self (hradii index)⟩)
      ((hrange index).and (ae_restrict_of_ae_restrict_of_subset hsubset hvalue))
    exact ⟨hboth.2.1.trans hboth.1.2, hboth.1.1.trans hboth.2.2⟩
  exact ⟨ge_of_tendsto hupper (hcomparison.mono fun _ h => h.1),
    le_of_tendsto hlower (hcomparison.mono fun _ h => h.2)⟩

theorem ae_of_local_ae
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] (measure : Measure X) {domain : Set X} {property : X → Prop}
    (hlocal : ∀ point ∈ domain, ∃ region, IsOpen region ∧ point ∈ region ∧
      ∀ᵐ other ∂measure.restrict region, property other) :
    ∀ᵐ point ∂measure.restrict domain, property point := by
  classical
  choose region hopen hmem hproperty using hlocal
  let regions : domain → Set X := fun point => region point point.2
  obtain ⟨indices, hcountable, hcover⟩ := (HereditarilyLindelofSpace.isLindelof domain).elim_countable_subcover
    regions (fun point => hopen point point.2) (fun point hpoint =>
      mem_iUnion.mpr ⟨⟨point, hpoint⟩, hmem point hpoint⟩)
  apply ae_restrict_of_ae_restrict_of_subset hcover
  apply (ae_restrict_biUnion_iff regions hcountable property).mpr
  intro index hindex
  exact hproperty index index.2

theorem continuous_representative_of_shrinking_intervals
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (measure : Measure X) [measure.IsOpenPosMeasure]
    (domain : Set X) (hdomain : IsOpen domain) (value : X → ℝ)
    (radii : ℕ → ℝ) (hradii : ∀ index, 0 < radii index)
    (hradiiLimit : Tendsto radii atTop (𝓝 0))
    (bound rate : ℝ) (hbound : 0 ≤ bound) (hrate : 0 ≤ rate) (hrateSmall : rate < 1)
    (hintervals : ∀ center ∈ domain, ∃ lower upper : ℕ → ℝ,
      Monotone lower ∧ Antitone upper ∧ (∀ index, lower index ≤ upper index) ∧
      (∀ index, ∀ᵐ point ∂measure.restrict (ball center (radii index)),
        lower index ≤ value point ∧ value point ≤ upper index) ∧
      ∀ index, upper index - lower index ≤ bound * rate ^ index) :
    ∃ representative : X → ℝ, ContinuousOn representative domain ∧
      representative =ᵐ[measure.restrict domain] value ∧
      ∀ center ∈ domain, ∀ index, ∀ other ∈ domain,
        other ∈ ball center (radii index) →
        |representative other - representative center| ≤ bound * rate ^ index := by
  classical
  choose lower upper hlower hupper horder hrange hwidth using hintervals
  have hwidthLimit (center : X) (hcenter : center ∈ domain) :
      Tendsto (fun index => upper center hcenter index - lower center hcenter index) atTop (𝓝 0) := by
    apply squeeze_zero (fun index => sub_nonneg.mpr (horder center hcenter index))
      (hwidth center hcenter)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate hrateSmall).const_mul bound
  choose limit hlimit using fun center hcenter => nested_interval_limit
    (hlower center hcenter) (hupper center hcenter) (horder center hcenter) (hwidthLimit center hcenter)
  let representative : X → ℝ := fun point => if hpoint : point ∈ domain then limit point hpoint else 0
  have hrep (point : X) (hpoint : point ∈ domain) : representative point = limit point hpoint := by
    simp only [representative, dif_pos hpoint]
  have hrepInterval (center : X) (hcenter : center ∈ domain) (index : ℕ)
      (other : X) (hother : other ∈ domain) (hball : other ∈ ball center (radii index)) :
      lower center hcenter index ≤ representative other ∧ representative other ≤ upper center hcenter index := by
    rw [hrep other hother]
    exact interval_limit_on_neighborhood measure value other radii hradii hradiiLimit
      (lower other hother) (upper other hother) (hrange other hother)
      (limit other hother) (hlimit other hother).2.1 (hlimit other hother).2.2
      (isOpen_ball.mem_nhds hball) (hrange center hcenter index)
  have hoscillation (center : X) (hcenter : center ∈ domain) (index : ℕ)
      (other : X) (hother : other ∈ domain) (hball : other ∈ ball center (radii index)) :
      |representative other - representative center| ≤ bound * rate ^ index := by
    have hotherBounds := hrepInterval center hcenter index other hother hball
    have hcenterBounds := (hlimit center hcenter).1 index
    rw [← hrep center hcenter] at hcenterBounds
    exact (abs_le.mpr ⟨by linarith [hwidth center hcenter index],
      by linarith [hwidth center hcenter index]⟩)
  have hboundLimit : Tendsto (fun index => bound * rate ^ index) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate hrateSmall).const_mul bound
  have hcontinuous : ContinuousOn representative domain := by
    intro center hcenter
    apply Metric.continuousWithinAt_iff.mpr
    intro epsilon hepsilon
    obtain ⟨index, hindex⟩ := (hboundLimit.eventually (gt_mem_nhds hepsilon)).exists
    refine ⟨radii index, hradii index, ?_⟩
    intro other hother hdist
    rw [Real.dist_eq]
    exact (hoscillation center hcenter index other hother hdist).trans_lt hindex
  refine ⟨representative, hcontinuous, ?_, hoscillation⟩
  have happroximation (index : ℕ) : ∀ᵐ point ∂measure.restrict domain,
      |representative point - value point| ≤ bound * rate ^ index := by
    apply ae_of_local_ae measure
    intro center hcenter
    refine ⟨domain ∩ ball center (radii index), ?_, ?_, ?_⟩
    · exact hdomain.inter isOpen_ball
    · exact ⟨hcenter, mem_ball_self (hradii index)⟩
    · filter_upwards [ae_restrict_mem (hdomain.inter isOpen_ball).measurableSet,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (hrange center hcenter index)] with point hpoint hvalue
      have hrepBounds := hrepInterval center hcenter index point hpoint.1 hpoint.2
      exact abs_le.mpr ⟨by linarith [hwidth center hcenter index],
        by linarith [hwidth center hcenter index]⟩
  filter_upwards [ae_all_iff.mpr happroximation] with point hpoint
  have hzero : |representative point - value point| ≤ 0 :=
    ge_of_tendsto hboundLimit (Eventually.of_forall hpoint)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

end

end JSPPenrose.DeGiorgi
