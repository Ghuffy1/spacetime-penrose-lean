/-
The coordinate truncation transport adapts
EllipticPdes/Sobolev/H01Lattice.lean,
copyright (c) 2026 Alejandro Soto Franco, Apache 2.0,
at revision c47acceaf985f59e1cf3257ffea077a73ea99dae.
-/

module

public import JSPPenrose.WeakMaximumTransportPort
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Weak comparison for continuous representatives of actual H1 solutions.
The boundary order produces the required H01 truncations. The differential
equation initially holds against smooth compactly supported tests and extends
to H01 by the existing continuous-linear-functional density theorem.

Every C1 weak solution satisfying these hypotheses is covered. The proof uses
continuity of the representative and its H1 weak equation.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

/-- Positive truncation of a coordinate H01 element, transported from the
proved graph-space truncation theorem. -/
theorem exists_posPart_sub_const_H01 (hregion : IsOpen region)
    (value : H01 region) {level : ℝ} (hlevel : 0 ≤ level) :
    ∃ truncated : H01 region,
      ((truncated : H1amb region) 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region]
          fun point => max (((value : H1amb region) 0 point : ℝ) - level) 0 := by
  obtain ⟨truncated, htruncated, hfunction, -⟩ :=
    EllipticPdes.H1Graph.exists_mem_H01_posPart_sub_const hregion
      (EllipticPdes.H1Graph.h01Equiv region value).2 hlevel
  let result : H01 region :=
    (EllipticPdes.H1Graph.h01Equiv region).symm ⟨truncated, htruncated⟩
  have hresult : EllipticPdes.H1Graph.h01Equiv region result =
      (⟨truncated, htruncated⟩ : EllipticPdes.H1Graph.H01 volume region) :=
    LinearIsometryEquiv.apply_symm_apply _ _
  refine ⟨result, ?_⟩
  filter_upwards [hfunction, EllipticPdes.DivForm.ae_fnL_h01Equiv region value,
    EllipticPdes.DivForm.ae_fnL_h01Equiv region result] with point hfirst hvalue hsecond
  rw [hresult] at hsecond
  rw [← hsecond, hfirst, hvalue]

/-- A boundary upper bound yields an H01 truncation at every strictly larger
nonnegative level. Compactness and continuity put that superlevel set inside
the domain, where a smooth cutoff is one. -/
theorem exists_boundary_truncation_H01
    (hregion : IsOpen region) (hbounded : Bornology.IsBounded region)
    {value : H1amb region} (hvalue : value ∈ W12 region)
    {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hrepresentative : (value 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] function)
    (hcontinuous : ContinuousOn function (closure region))
    {boundaryLevel level : ℝ}
    (hboundary : ∀ point ∈ frontier region, function point ≤ boundaryLevel)
    (hstrict : boundaryLevel < level) (hlevel : 0 ≤ level) :
    ∃ truncated : H01 region,
      ((truncated : H1amb region) 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] fun point => max (function point - level) 0 := by
  classical
  let superlevel : Set (EuclideanSpace ℝ (Fin dimension)) :=
    closure region ∩ function ⁻¹' Ici level
  have hcompact : IsCompact superlevel :=
    hcontinuous.upperSemicontinuousOn.isCompact_inter_preimage_Ici
      hbounded.isCompact_closure level
  have hinside : superlevel ⊆ region := by
    intro point hpoint
    by_contra houtside
    have hfrontier : point ∈ frontier region := by
      rw [frontier, hregion.interior_eq]
      exact ⟨hpoint.1, houtside⟩
    have hbound := hboundary point hfrontier
    have hlower : level ≤ function point := hpoint.2
    linarith
  obtain ⟨cutoff, hcutoffSmooth, hcutoffCompact, hcutoffSupport,
      hcutoffOne, hcutoffRange⟩ :=
    EllipticPdes.exists_contDiff_one_on_compact hcompact hregion hinside
  let cutoffTest : IsTestFn region cutoff :=
    ⟨hcutoffSmooth, hcutoffCompact, hcutoffSupport⟩
  let cutValue : H01 region :=
    ⟨cutoffMul cutoffTest value, cutoffMul_mem_H01_of_mem_W12 hregion cutoffTest hvalue⟩
  obtain ⟨truncated, htruncated⟩ :=
    exists_posPart_sub_const_H01 hregion cutValue hlevel
  refine ⟨truncated, ?_⟩
  filter_upwards [htruncated, cutoffMul_zero_ae cutoffTest value, hrepresentative,
    ae_restrict_mem hregion.measurableSet] with point hfirst hsecond hthird hpoint
  change ((truncated : H1amb region) 0 point : ℝ) = _
  rw [hfirst]
  change max (((cutoffMul cutoffTest value) 0 point : ℝ) - level) 0 = _
  rw [hsecond, hthird]
  by_cases hhigh : level ≤ function point
  · rw [hcutoffOne point ⟨subset_closure hpoint, hhigh⟩, one_mul]
  · have hlow : function point ≤ level := (lt_of_not_ge hhigh).le
    have hproduct : cutoff point * function point ≤ level := by
      by_cases hnonnegative : 0 ≤ function point
      · calc
          cutoff point * function point ≤ 1 * function point :=
            mul_le_mul_of_nonneg_right (hcutoffRange point).2 hnonnegative
          _ ≤ level := by simpa using hlow
      · exact (mul_nonpos_of_nonneg_of_nonpos (hcutoffRange point).1
          (le_of_not_ge hnonnegative)).trans hlevel
    rw [max_eq_right (sub_nonpos.mpr hproduct), max_eq_right (sub_nonpos.mpr hlow)]

/-- An a.e. upper bound for a continuous representative holds throughout an
open Euclidean domain, since every nonempty open set has positive volume. -/
theorem le_on_open_of_ae_le
    (hregion : IsOpen region) {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hcontinuous : ContinuousOn function region) {level : ℝ}
    (hbound : ∀ᵐ point ∂volume.restrict region, function point ≤ level) :
    ∀ point ∈ region, function point ≤ level := by
  have hzero : (fun point => max (function point - level) 0)
      =ᵐ[volume.restrict region] (fun _ => (0 : ℝ)) := by
    filter_upwards [hbound] with point hpoint
    exact max_eq_right (sub_nonpos.mpr hpoint)
  have hmaxContinuous : ContinuousOn (fun point => max (function point - level) 0) region :=
    (hcontinuous.sub continuousOn_const).sup continuousOn_const
  have hequal := Measure.eqOn_open_of_ae_eq hzero hregion
    hmaxContinuous continuousOn_const
  intro point hpoint
  have hvalue := hequal hpoint
  change max (function point - level) 0 = 0 at hvalue
  have hle := le_max_left (function point - level) 0
  rw [hvalue] at hle
  linarith

/-- Smooth-test weak solutions with nonpositive L2 forcing satisfy the full
H01 subsolution inequality. Density is provided by the proved weak-form theorem. -/
theorem subsolution_on_H01_of_source_nonpos
    {operator : FullEllipticOp dimension} {value : H1amb region} {source : L2D region}
    (hsolution : IsLocalWeakSolution operator region value source)
    (hsource : ∀ᵐ point ∂volume.restrict region, (source point : ℝ) ≤ 0)
    (test : H01 region)
    (htest : ∀ᵐ point ∂volume.restrict region, 0 ≤ ((test : H1amb region) 0 point : ℝ)) :
    pairL operator region value (test : H1amb region) ≤ 0 := by
  rw [hsolution.weakForm test.2]
  apply integral_nonpos_of_ae
  filter_upwards [hsource, htest] with point hfirst hsecond
  exact mul_nonpos_of_nonpos_of_nonneg hfirst hsecond

/-- Weak maximum principle for a continuous H1 representative on a bounded
open set. The transport field is only required to have the measurable bounded
coefficients recorded by FullEllipticOp. -/
theorem continuous_weak_maximum
    (hdimension : 2 ≤ dimension)
    (hregion : IsOpen region) (hbounded : Bornology.IsBounded region)
    (operator : FullEllipticOp dimension)
    (hpotential : ∀ᵐ point ∂volume, 0 ≤ operator.c point)
    {value : H1amb region} {source : L2D region}
    (hsolution : IsLocalWeakSolution operator region value source)
    (hsource : ∀ᵐ point ∂volume.restrict region, (source point : ℝ) ≤ 0)
    {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hrepresentative : (value 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] function)
    (hcontinuous : ContinuousOn function (closure region))
    {boundaryLevel : ℝ} (hboundaryLevel : 0 ≤ boundaryLevel)
    (hboundary : ∀ point ∈ frontier region, function point ≤ boundaryLevel) :
    ∀ point ∈ region, function point ≤ boundaryLevel := by
  intro point hpoint
  by_contra hfailure
  have hstrict : boundaryLevel < function point := lt_of_not_ge hfailure
  let level : ℝ := (boundaryLevel + function point) / 2
  have hlevelStrict : boundaryLevel < level := by dsimp [level]; linarith
  have hlevelNonnegative : 0 ≤ level := hboundaryLevel.trans hlevelStrict.le
  obtain ⟨truncated, htruncated⟩ := exists_boundary_truncation_H01 hregion hbounded
    hsolution.1 hrepresentative hcontinuous hboundary hlevelStrict hlevelNonnegative
  have htruncatedClass :
      ((truncated : H1amb region) 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] fun location => max ((value 0 location : ℝ) - level) 0 := by
    filter_upwards [htruncated, hrepresentative] with location hfirst hsecond
    rw [hfirst, hsecond]
  have hclassBound := EllipticPdes.Sobolev.weak_maximum_principle_transport
    hdimension hregion hbounded operator hpotential hsolution.1
    (fun test htest => by
      simpa only [pairL_apply] using
        subsolution_on_H01_of_source_nonpos hsolution hsource test htest)
    hlevelNonnegative ⟨truncated, htruncatedClass⟩
  have hfunctionBound : ∀ᵐ location ∂volume.restrict region, function location ≤ level := by
    filter_upwards [hclassBound, hrepresentative] with location hfirst hsecond
    rwa [hsecond] at hfirst
  have hbound := le_on_open_of_ae_le hregion
    (hcontinuous.mono subset_closure) hfunctionBound point hpoint
  dsimp [level] at hbound
  linarith

/-- The full form is additive in its solution argument. -/
theorem pairL_sub_left (operator : FullEllipticOp dimension)
    (first second test : H1amb region) :
    pairL operator region (first - second) test =
      pairL operator region first test - pairL operator region second test := by
  simp only [pairL_apply, PiLp.sub_apply, map_sub, inner_sub_left, Finset.sum_sub_distrib]
  ring

/-- Subtracting two actual local weak solutions subtracts their L2 data. -/
theorem isLocalWeakSolution_sub
    {operator : FullEllipticOp dimension}
    {first second : H1amb region} {firstSource secondSource : L2D region}
    (hfirst : IsLocalWeakSolution operator region first firstSource)
    (hsecond : IsLocalWeakSolution operator region second secondSource) :
    IsLocalWeakSolution operator region (first - second) (firstSource - secondSource) := by
  refine ⟨(W12 region).sub_mem hfirst.1 hsecond.1, fun test htest => ?_⟩
  rw [pairL_sub_left, hfirst.2 test htest, hsecond.2 test htest]
  rw [← integral_sub
    (integrable_L2D_mul (g := firstSource) htest.continuous htest.hasCompactSupport)
    (integrable_L2D_mul (g := secondSource) htest.continuous htest.hasCompactSupport)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub firstSource secondSource] with point hpoint
  rw [hpoint]
  change firstSource point * test point - secondSource point * test point =
    (firstSource point - secondSource point) * test point
  ring

/-- Comparison of continuous H1 representatives with ordered L2 source and
boundary values, for bounded measurable transport and nonnegative potential. -/
theorem continuous_weak_comparison
    (hdimension : 2 ≤ dimension)
    (hregion : IsOpen region) (hbounded : Bornology.IsBounded region)
    (operator : FullEllipticOp dimension)
    (hpotential : ∀ᵐ point ∂volume, 0 ≤ operator.c point)
    {first second : H1amb region} {firstSource secondSource : L2D region}
    (hfirst : IsLocalWeakSolution operator region first firstSource)
    (hsecond : IsLocalWeakSolution operator region second secondSource)
    (hsource : ∀ᵐ point ∂volume.restrict region,
      (firstSource point : ℝ) ≤ secondSource point)
    {firstFunction secondFunction : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hfirstRepresentative : (first 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] firstFunction)
    (hsecondRepresentative : (second 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict region] secondFunction)
    (hfirstContinuous : ContinuousOn firstFunction (closure region))
    (hsecondContinuous : ContinuousOn secondFunction (closure region))
    (hboundary : ∀ point ∈ frontier region, firstFunction point ≤ secondFunction point) :
    ∀ point ∈ region, firstFunction point ≤ secondFunction point := by
  have hsourceDifference : ∀ᵐ point ∂volume.restrict region,
      ((firstSource - secondSource) point : ℝ) ≤ 0 := by
    filter_upwards [hsource, Lp.coeFn_sub firstSource secondSource] with point hfirst hsecond
    rw [hsecond]
    exact sub_nonpos.mpr hfirst
  have hrepresentative :
      ((first - second) 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict region] fun point => firstFunction point - secondFunction point := by
    filter_upwards [hfirstRepresentative, hsecondRepresentative,
      Lp.coeFn_sub (first 0) (second 0)] with point hfirst hsecond hthird
    change ((first 0 - second 0) point : ℝ) = _
    rw [hthird]
    change (first 0 point : ℝ) - second 0 point = _
    rw [hfirst, hsecond]
  have hbound := continuous_weak_maximum hdimension hregion hbounded operator hpotential
    (isLocalWeakSolution_sub hfirst hsecond) hsourceDifference hrepresentative
    (hfirstContinuous.sub hsecondContinuous) (le_refl (0 : ℝ))
    (fun point hpoint => sub_nonpos.mpr (hboundary point hpoint))
  intro point hpoint
  exact sub_nonpos.mp (hbound point hpoint)

/-- Comparison on a ball with the boundary order given on its sphere. -/
theorem continuous_weak_comparison_ball
    (hdimension : 2 ≤ dimension)
    (center : EuclideanSpace ℝ (Fin dimension)) {radius : ℝ} (hradius : 0 < radius)
    (operator : FullEllipticOp dimension)
    (hpotential : ∀ᵐ point ∂volume, 0 ≤ operator.c point)
    {first second : H1amb (Metric.ball center radius)}
    {firstSource secondSource : L2D (Metric.ball center radius)}
    (hfirst : IsLocalWeakSolution operator (Metric.ball center radius) first firstSource)
    (hsecond : IsLocalWeakSolution operator (Metric.ball center radius) second secondSource)
    (hsource : ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      (firstSource point : ℝ) ≤ secondSource point)
    {firstFunction secondFunction : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hfirstRepresentative : (first 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] firstFunction)
    (hsecondRepresentative : (second 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] secondFunction)
    (hfirstContinuous : ContinuousOn firstFunction (Metric.closedBall center radius))
    (hsecondContinuous : ContinuousOn secondFunction (Metric.closedBall center radius))
    (hboundary : ∀ point ∈ Metric.sphere center radius,
      firstFunction point ≤ secondFunction point) :
    ∀ point ∈ Metric.ball center radius, firstFunction point ≤ secondFunction point := by
  apply continuous_weak_comparison hdimension Metric.isOpen_ball Metric.isBounded_ball
    operator hpotential hfirst hsecond hsource hfirstRepresentative hsecondRepresentative
  · simpa only [closure_ball center hradius.ne'] using hfirstContinuous
  · simpa only [closure_ball center hradius.ne'] using hsecondContinuous
  · intro point hpoint
    exact hboundary point (Metric.frontier_ball_subset_sphere hpoint)

/-- Comparison on an annulus with the boundary order given on both spheres. -/
theorem continuous_weak_comparison_annulus
    (hdimension : 2 ≤ dimension)
    (center : EuclideanSpace ℝ (Fin dimension)) {outerRadius innerRadius : ℝ}
    (houter : 0 < outerRadius) (hinner : 0 < innerRadius)
    (operator : FullEllipticOp dimension)
    (hpotential : ∀ᵐ point ∂volume, 0 ≤ operator.c point)
    {first second : H1amb (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)}
    {firstSource secondSource : L2D
      (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)}
    (hfirst : IsLocalWeakSolution operator
      (Metric.ball center outerRadius \ Metric.closedBall center innerRadius) first firstSource)
    (hsecond : IsLocalWeakSolution operator
      (Metric.ball center outerRadius \ Metric.closedBall center innerRadius) second secondSource)
    (hsource : ∀ᵐ point ∂volume.restrict
      (Metric.ball center outerRadius \ Metric.closedBall center innerRadius),
      (firstSource point : ℝ) ≤ secondSource point)
    {firstFunction secondFunction : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hfirstRepresentative : (first 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)]
        firstFunction)
    (hsecondRepresentative : (second 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)]
        secondFunction)
    (hfirstContinuous : ContinuousOn firstFunction (Metric.closedBall center outerRadius))
    (hsecondContinuous : ContinuousOn secondFunction (Metric.closedBall center outerRadius))
    (hboundary : ∀ point ∈ Metric.sphere center outerRadius ∪ Metric.sphere center innerRadius,
      firstFunction point ≤ secondFunction point) :
    ∀ point ∈ Metric.ball center outerRadius \ Metric.closedBall center innerRadius,
      firstFunction point ≤ secondFunction point := by
  have hclosure : closure (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)
      ⊆ Metric.closedBall center outerRadius := by
    calc
      closure (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)
          ⊆ closure (Metric.ball center outerRadius) := closure_mono sdiff_subset
      _ = Metric.closedBall center outerRadius := closure_ball center houter.ne'
  apply continuous_weak_comparison hdimension
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
    (Metric.isBounded_ball.subset sdiff_subset) operator hpotential
    hfirst hsecond hsource hfirstRepresentative hsecondRepresentative
    (hfirstContinuous.mono hclosure) (hsecondContinuous.mono hclosure)
  have hfrontier : frontier (Metric.ball center outerRadius \ Metric.closedBall center innerRadius)
      ⊆ Metric.sphere center outerRadius ∪ Metric.sphere center innerRadius := by
    rw [sdiff_eq]
    refine (frontier_inter_subset _ _).trans ?_
    rw [frontier_compl, frontier_ball center houter.ne',
      frontier_closedBall center hinner.ne']
    exact union_subset_union inter_subset_left inter_subset_right
  intro point hpoint
  exact hboundary point (hfrontier hpoint)

end JSPPenrose.WeakComparison
