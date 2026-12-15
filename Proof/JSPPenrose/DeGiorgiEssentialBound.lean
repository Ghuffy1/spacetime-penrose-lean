module

public import JSPPenrose.DeGiorgiLevelRecurrence
public import JSPPenrose.DeGiorgiBallCutoff
public import JSPPenrose.DeGiorgiDyadic

/-!
A small upper-level energy yields an essential upper bound on an
inner ball. The recurrence is derived from the measurable weak PDE.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem ae_le_of_vanishing_truncation_energy
    {X : Type*} [MeasurableSpace X] {measure : Measure X} [IsFiniteMeasure measure]
    (function : X → ℝ) (hfunction : MemLp function 2 measure)
    (domains : ℕ → Set X) (inner : Set X) (hinner : MeasurableSet inner)
    (hdomains : ∀ index, inner ⊆ domains index)
    (levels : ℕ → ℝ) (limit : ℝ) (hlevels : ∀ index, levels index ≤ limit)
    (henergy : Tendsto (fun index => ∫ point in domains index,
      max (function point - levels index) 0 ^ 2 ∂measure) atTop (𝓝 0)) :
    ∀ᵐ point ∂measure.restrict inner, function point ≤ limit := by
  have htruncated : MemLp (fun point => max (function point - limit) 0) 2 measure :=
    (hfunction.sub (memLp_const limit)).pos_part
  have hbound (index : ℕ) : (∫ point in inner, max (function point - limit) 0 ^ 2 ∂measure) ≤
      ∫ point in domains index, max (function point - levels index) 0 ^ 2 ∂measure := by
    have hlevelMem : MemLp (fun point => max (function point - levels index) 0) 2 measure :=
      (hfunction.sub (memLp_const (levels index))).pos_part
    have hsame : (∫ point in inner, max (function point - limit) 0 ^ 2 ∂measure) ≤
        ∫ point in inner, max (function point - levels index) 0 ^ 2 ∂measure := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hlevelMem.integrable_sq.mono_measure (Measure.restrict_le_self (s := inner)))
      filter_upwards [] with point
      apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
      exact max_le_max (by linarith [hlevels index]) le_rfl
    exact hsame.trans (setIntegral_mono_set
      (hlevelMem.integrable_sq.mono_measure (Measure.restrict_le_self (s := domains index)))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (hdomains index)))
  have hzero : (∫ point in inner, max (function point - limit) 0 ^ 2 ∂measure) = 0 :=
    le_antisymm (ge_of_tendsto' henergy hbound) (integral_nonneg fun _ => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun point => sq_nonneg (max (function point - limit) 0))
    (htruncated.integrable_sq.mono_measure (Measure.restrict_le_self (s := inner)))).mp hzero
  filter_upwards [hae] with point hpoint
  have hmax : max (function point - limit) 0 = 0 := sq_eq_zero_iff.mp hpoint
  linarith [le_max_left (function point - limit) 0]

theorem exists_uniform_small_energy_essential_upper_bound
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ threshold > (0 : ℝ), ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ∀ (graph : H1amb region), graph ∈ W12 region →
      ∀ (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region)),
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 region,
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) →
      MemLp forcing 6 (volume.restrict region) →
      (eLpNorm forcing 6 (volume.restrict region)).toReal ≤ 1 →
      ∀ base : ℝ,
        (∫ point in ball center outerRadius,
          max (graph 0 point - base) 0 ^ 2 ∂volume.restrict region) ≤ threshold →
        ∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ base + 1 := by
  obtain ⟨cutoffBound, hcutoffBound, hcutoffExists⟩ := exists_ball_test_gradient_bound
  let radiusGap := outerRadius - innerRadius
  have hradiusGap : 0 < radiusGap := sub_pos.mpr hradii
  let pdeConstant := 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
    ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) +
      (2 / ellipticity * (1 / ellipticity + 1)))
  have hpdeConstant : 0 ≤ pdeConstant := by dsimp only [pdeConstant]; positivity
  let constant := max 1 (pdeConstant * 16 * ((cutoffBound / radiusGap) ^ 2 + 4))
  have hconstantOne : 1 ≤ constant := le_max_left _ _
  have hconstant : 0 < constant := zero_lt_one.trans_le hconstantOne
  let threshold := constant ^ (-1 / (1 / 3 : ℝ)) * (16 : ℝ) ^ (-1 / (1 / 3 : ℝ) ^ 2)
  have hthreshold : 0 < threshold := mul_pos (Real.rpow_pos_of_pos hconstant _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨threshold, hthreshold, ?_⟩
  intro coefficient graph hgraph flux forcing hcoercive hbound hflux hweak hforcing hforcingBound base hinitial
  let radii := dyadicRadius innerRadius outerRadius
  let levels := dyadicLevel base
  let energy : ℕ → ℝ := fun index => ∫ point in ball center (radii index),
    max (graph 0 point - levels index) 0 ^ 2 ∂volume.restrict region
  have henergy : ∀ index, 0 ≤ energy index := fun index => integral_nonneg fun _ => sq_nonneg _
  have henergyInitial : energy 0 ≤ threshold := by
    simpa only [energy, radii, levels, dyadicRadius_zero, dyadicLevel_zero] using hinitial
  have hstep : ∀ index, energy index ≤ 1 → energy (index + 1) ≤
      constant * (16 : ℝ) ^ index * energy index ^ (1 + (1 / 3 : ℝ)) := by
    intro index hsmall
    have hradiusBounds := dyadicRadius_bounds hradii index
    have hnextBounds := dyadicRadius_bounds hradii (index + 1)
    have hradiusStep : radii (index + 1) < radii index := by
      have hgap := dyadicRadius_gap innerRadius outerRadius index
      have hpositive := mul_pos hradiusGap (dyadicTail_pos (index + 1))
      dsimp only [radiusGap] at hpositive
      dsimp only [radii]
      linarith
    obtain ⟨cutoff, hcutoff, hcutoffValues, hcutoffOne, hgradient⟩ :=
      hcutoffExists center (hinnerRadius.trans hnextBounds.1.le) hradiusStep
    have hcutoffRegion := hcutoff.mono ((ball_subset_ball hradiusBounds.2).trans hball)
    let lower := levels index
    let higher := levels (index + 1)
    let middle := (lower + higher) / 2
    have hlevels : lower < higher := dyadicLevel_lt base index
    have hfirst : lower < middle := by dsimp only [middle]; linarith
    have hsecond : middle < higher := by dsimp only [middle]; linarith
    have hgradientNonnegative : 0 ≤ cutoffBound / (radii index - radii (index + 1)) :=
      div_nonneg hcutoffBound (sub_pos.mpr hradiusStep).le
    have hrecurrence := intermediate_level_energy_recurrence hregion graph hgraph coefficient
      flux forcing ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound
      hflux hweak hforcing lower middle higher hfirst hsecond hcutoffRegion
      (ball center (radii index)) (ball center (radii (index + 1)))
      measurableSet_ball measurableSet_ball (ball_subset_ball hradiusStep.le) hcutoff.tsupport_subset
      hcutoffValues (fun point hpoint => hcutoffOne (ball_subset_closedBall hpoint))
      (cutoffBound / (radii index - radii (index + 1))) hgradientNonnegative hgradient
    have hfirstGap : middle - lower = dyadicTail (index + 1) / 2 := by
      have hgap := dyadicLevel_gap base index
      dsimp only [middle, lower, higher, levels]
      linarith
    have hsecondGap : higher - lower = dyadicTail (index + 1) := dyadicLevel_gap base index
    have hfirstSmall : middle - lower ≤ 1 := by
      rw [hfirstGap]
      linarith [dyadicTail_le_one (index + 1)]
    have hsecondSmall : higher - lower ≤ 1 := by
      rw [hsecondGap]
      exact dyadicTail_le_one _
    have hsmallRecurrence := level_recurrence_below_one (henergy index) hsmall hpdeConstant
      ENNReal.toReal_nonneg hforcingBound hgradientNonnegative (sub_pos.mpr hfirst) hfirstSmall
      (sub_pos.mpr hlevels) hsecondSmall hrecurrence
    have hradiusGapFormula : radii index - radii (index + 1) =
        radiusGap * dyadicTail (index + 1) := dyadicRadius_gap innerRadius outerRadius index
    rw [hfirstGap, hsecondGap, hradiusGapFormula,
      dyadic_energy_coefficient hradiusGap index] at hsmallRecurrence
    have hcoefficient : pdeConstant * 16 * ((cutoffBound / radiusGap) ^ 2 + 4) ≤ constant :=
      le_max_right _ _
    have hfinal := mul_le_mul_of_nonneg_right hcoefficient
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) index)
        (Real.rpow_nonneg (henergy index) (4 / 3 : ℝ)))
    change energy (index + 1) ≤ pdeConstant *
      (16 * ((cutoffBound / radiusGap) ^ 2 + 4) * (16 : ℝ) ^ index) *
        energy index ^ (4 / 3 : ℝ) at hsmallRecurrence
    have hresult : energy (index + 1) ≤ constant * (16 : ℝ) ^ index *
        energy index ^ (4 / 3 : ℝ) :=
      hsmallRecurrence.trans (by nlinarith only [hfinal])
    convert hresult using 1 <;> norm_num
  have hiteration := conditional_geometric_superlinear_iteration henergy hconstant
    (by norm_num : (1 : ℝ) < 16) (by norm_num : (0 : ℝ) < 1 / 3)
    (dyadic_iteration_threshold_le_one hconstantOne) henergyInitial hstep
  have hpointwise := ae_le_of_vanishing_truncation_energy (graph 0) (Lp.memLp (graph 0))
    (fun index => ball center (radii index)) (ball center innerRadius) measurableSet_ball
    (fun index => ball_subset_ball (dyadicRadius_bounds hradii index).1.le)
    levels (base + 1) (dyadicLevel_le_limit base) hiteration.2
  rw [Measure.restrict_restrict_of_subset ((ball_subset_ball hradii.le).trans hball)] at hpointwise
  exact hpointwise


theorem exists_small_energy_essential_upper_bound
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ threshold > (0 : ℝ), ∀ (graph : H1amb region), graph ∈ W12 region →
      ∀ (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region)),
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 region,
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0) →
      MemLp forcing 6 (volume.restrict region) →
      (eLpNorm forcing 6 (volume.restrict region)).toReal ≤ 1 →
      ∀ base : ℝ,
        (∫ point in ball center outerRadius,
          max (graph 0 point - base) 0 ^ 2 ∂volume.restrict region) ≤ threshold →
        ∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ base + 1 := by
  obtain ⟨threshold, hthreshold, hestimate⟩ := exists_uniform_small_energy_essential_upper_bound
    hregion ellipticity coefficientBound hellipticity hcoefficientBound center innerRadius outerRadius
    hinnerRadius hradii hball
  exact ⟨threshold, hthreshold, hestimate coefficient⟩

end

end JSPPenrose.DeGiorgi
