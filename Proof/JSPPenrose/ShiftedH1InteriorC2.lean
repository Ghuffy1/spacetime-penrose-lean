module

public import JSPPenrose.H1SemilinearInteriorC2
public import JSPPenrose.SmoothWeakBarrier
public import EllipticPdes.Regularity.MulIterated

/-!
Interior C2 regularity for an H1 solution whose regularized source uses
its weak gradient plus the classical gradient of a fixed smooth lift.
The sum with the lift solves the unshifted equation with the lift's
divergence-form source added to its forcing.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

namespace JSPPenrose.WeakComparison

theorem pairL_add_left {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (operator : FullEllipticOp dimension) (first second test : H1amb region) :
    pairL operator region (first + second) test =
      pairL operator region first test + pairL operator region second test := by
  simp only [pairL_apply, PiLp.add_apply, map_add, inner_add_left, Finset.sum_add_distrib]
  ring

theorem isLocalWeakSolution_add
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {operator : FullEllipticOp dimension}
    {first second : H1amb region} {firstSource secondSource : L2D region}
    (hfirst : IsLocalWeakSolution operator region first firstSource)
    (hsecond : IsLocalWeakSolution operator region second secondSource) :
    IsLocalWeakSolution operator region (first + second) (firstSource + secondSource) := by
  refine ⟨(W12 region).add_mem hfirst.1 hsecond.1, fun test htest => ?_⟩
  rw [pairL_add_left, hfirst.2 test htest, hsecond.2 test htest]
  rw [← integral_add
    (integrable_L2D_mul (g := firstSource) htest.continuous htest.hasCompactSupport)
    (integrable_L2D_mul (g := secondSource) htest.continuous htest.hasCompactSupport)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add firstSource secondSource] with point hpoint
  rw [hpoint]
  change firstSource point * test point + secondSource point * test point =
    (firstSource point + secondSource point) * test point
  ring

end JSPPenrose.WeakComparison

namespace JSPPenrose.WeakRegularizedSource

def smoothLiftSource (operator : FullEllipticOp 3) (lift : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  fun point => -(∑ row, ∑ column,
    (coeffDa operator.toEllipticCoeff column row column point * partialD row lift point +
      operator.a point row column * partialD column (partialD row lift) point))

theorem smoothLiftSource_contDiffAt_two
    (operator : FullEllipticOp 3) (hprincipal : IsCkCoeff operator.toEllipticCoeff 3)
    (lift : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlift : ContDiffAt ℝ 4 lift point) :
    ContDiffAt ℝ 2 (smoothLiftSource operator lift) point := by
  have hfirst (index : SpatialIndex) : ContDiffAt ℝ 3 (partialD index lift) point :=
    (hlift.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const
  have hsecond (first second : SpatialIndex) :
      ContDiffAt ℝ 2 (partialD first (partialD second lift)) point :=
    ((hfirst second).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro column _
  have hcoefficient : ContDiffAt ℝ 3 (fun other => operator.a other row column) point :=
    (hprincipal.contDiff row column).contDiffAt
  have hderivative : ContDiffAt ℝ 2
      (coeffDa operator.toEllipticCoeff column row column) point :=
    (hcoefficient.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact (hderivative.mul ((hfirst row).of_le (by norm_num))).add
    ((hcoefficient.of_le (by norm_num)).mul (hsecond column row))

theorem exists_C2_representative_of_shifted_regularized_H1_solution
    (operator : FullEllipticOp 3) (hprincipal : IsCkCoeff operator.toEllipticCoeff 3)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing lift : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 forcing point)
    (hlift : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 4 lift point)
    (hsymmetric : ∀ point ∈ closedBall base outerRadius,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base outerRadius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (function source : L2D (ball base outerRadius))
    (derivative : SpatialIndex → L2D (ball base outerRadius))
    (hderivative : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (derivative index))
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)]
      fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => derivative index point) + gradient lift point)
        (regularizer point) + forcing point)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => derivative index)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 2 representative (ball base (radius / 64)) ∧
      representative =ᵐ[volume.restrict (ball base (radius / 64))] function ∧
      ∀ index, (fun point => partialD index representative point)
        =ᵐ[volume.restrict (ball base (radius / 64))] derivative index := by
  classical
  let region := ball base outerRadius
  let compact := closedBall base outerRadius
  have hliftOn : ContDiffOn ℝ 2 lift region := fun point hp =>
    ((hlift point (ball_subset_closedBall hp)).of_le (by norm_num)).contDiffWithinAt
  have hliftMem : MemLp lift 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (fun point hp => (hlift point hp).continuousAt.continuousWithinAt) 2
  have hpartialMem (index : SpatialIndex) : MemLp (partialD index lift) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (fun point hp =>
        (((hlift point hp).fderiv_right (m := 3) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt.continuousWithinAt) 2
  have hsecondMem (first second : SpatialIndex) :
      MemLp (partialD first (partialD second lift)) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (fun point hp =>
        (((((hlift point hp).fderiv_right (m := 3) (by norm_num)).clm_apply
          contDiffAt_const).fderiv_right (m := 2) (by norm_num)).clm_apply
            contDiffAt_const).continuousAt.continuousWithinAt) 2
  let liftValue := hliftMem.toLp lift
  let liftDerivative (index : SpatialIndex) := (hpartialMem index).toLp (partialD index lift)
  let originalGraph : H1amb region := WithLp.toLp 2 (Fin.cons function derivative)
  let liftGraph : H1amb region := WithLp.toLp 2 (Fin.cons liftValue liftDerivative)
  have hsame (value : L2D region) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hweak : HasWeakGradOn region function (fun index => derivative index) := by
    intro test htest hsupport hsubset index
    exact hderivative index test htest hsupport hsubset
  have horiginal : IsLocalWeakSolution operator region originalGraph source := by
    simpa only [hsame] using isLocalWeakSolution_of_localWeakSol operator
      (Lp.memLp function) (fun index => Lp.memLp (derivative index)) (Lp.memLp source) hweak hsolution
  obtain ⟨liftSource, hliftSource, hliftSolution⟩ :=
    WeakComparison.exists_smooth_weak_realization isOpen_ball operator
      (hprincipal.toIsC1Coeff (by norm_num)).toIsLipCoeff lift hliftOn
      hliftMem hpartialMem hsecondMem
  have hliftSourceEq : (liftSource : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      smoothLiftSource operator lift := by
    change (liftSource : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (fun point => -(∑ row, ∑ column,
        (coeffDa operator.toEllipticCoeff column row column point * partialD row lift point +
          operator.a point row column * partialD column (partialD row lift) point)))
    filter_upwards [hliftSource] with point hpoint
    simpa only [htransport, hzeroth, zero_mul, Finset.sum_const_zero, add_zero] using hpoint
  have htotal := WeakComparison.isLocalWeakSolution_add horiginal hliftSolution
  let totalValue : L2D region := function + liftValue
  let totalDerivative (index : SpatialIndex) : L2D region := derivative index + liftDerivative index
  have htotalValue : ((originalGraph + liftGraph) 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] totalValue := Filter.EventuallyEq.rfl
  have htotalGradient (index : SpatialIndex) :
      ((originalGraph + liftGraph) index.succ : SpatialPoint → ℝ)
        =ᵐ[volume.restrict region] totalDerivative index := Filter.EventuallyEq.rfl
  have htotalPlain : LocalWeakSol region operator.a operator.b operator.c
      (source + liftSource : L2D region) totalValue (fun index => totalDerivative index) :=
    (isLocalWeakSolution_iff_localWeakSol operator htotal.1 htotalValue htotalGradient
      Filter.EventuallyEq.rfl).mp htotal
  have htotalFirst (index : SpatialIndex) :
      HasWeakDerivOn region index totalValue (totalDerivative index) :=
    (hderivative index).add (WeakComparison.hasWeakDerivOn_of_contDiffOn isOpen_ball
      (hliftOn.of_le (by norm_num)) index hliftMem (hpartialMem index))
  have htotalSource : (source + liftSource : L2D region) =ᵐ[volume.restrict region]
      fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => totalDerivative index point)) (regularizer point) +
          (forcing point + smoothLiftSource operator lift point) := by
    filter_upwards [hsource, hliftSourceEq, Lp.coeFn_add source liftSource,
      ae_all_iff.mpr (fun index => Lp.coeFn_add (derivative index) (liftDerivative index)),
      ae_all_iff.mpr (fun index => (hpartialMem index).coeFn_toLp)]
      with point hs hl hadd hgradient hpartial
    have hpartialValue (index : SpatialIndex) :
        liftDerivative index point = partialD index lift point := hpartial index
    have hvector : WithLp.toLp 2 (fun index => totalDerivative index point) =
        WithLp.toLp 2 (fun index => derivative index point) + gradient lift point := by
      ext index
      change totalDerivative index point = derivative index point + gradient lift point index
      simpa only [Pi.add_apply, hpartialValue index, gradient_coordinate_apply,
        partialD, partialDerivative, spatialDirection] using hgradient index
    rw [hadd, Pi.add_apply, hs, hl, hvector]
    ring
  have hforcingTotal (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 2 (fun other => forcing other + smoothLiftSource operator lift other) point :=
    (hforcing point hp).add (smoothLiftSource_contDiffAt_two operator hprincipal lift (hlift point hp))
  obtain ⟨totalRepresentative, htotalC2, htotalRep, htotalPartial⟩ :=
    exists_C2_representative_of_regularized_H1_solution operator hprincipal htransport hzeroth
      base hradius hradii coefficient weight regularizer
      (fun point => forcing point + smoothLiftSource operator lift point)
      hcoefficient hweight hregularizer hforcingTotal hsymmetric hpositive hregularizerNonzero
      totalValue (source + liftSource) totalDerivative htotalFirst htotalSource htotalPlain
  have hfinalOuter : ball base (radius / 64) ⊆ region := ball_subset_ball (by linarith)
  have hfinalCompact : ball base (radius / 64) ⊆ compact := hfinalOuter.trans ball_subset_closedBall
  refine ⟨fun point => totalRepresentative point - lift point, ?_, ?_, ?_⟩
  · exact htotalC2.sub (fun point hp =>
      ((hlift point (hfinalCompact hp)).of_le (by norm_num)).contDiffWithinAt)
  · filter_upwards [htotalRep,
      ae_restrict_of_ae_restrict_of_subset hfinalOuter (Lp.coeFn_add function liftValue),
      ae_restrict_of_ae_restrict_of_subset hfinalOuter hliftMem.coeFn_toLp] with point hrep hadd hlift
    have hliftValue : liftValue point = lift point := hlift
    rw [hrep, hadd, Pi.add_apply, hliftValue]
    ring
  · intro index
    filter_upwards [htotalPartial index,
      ae_restrict_of_ae_restrict_of_subset hfinalOuter
        (Lp.coeFn_add (derivative index) (liftDerivative index)),
      ae_restrict_of_ae_restrict_of_subset hfinalOuter (hpartialMem index).coeFn_toLp,
      ae_restrict_mem isOpen_ball.measurableSet] with point hrep hadd hpartial hp
    have hpartialValue : liftDerivative index point = partialD index lift point := hpartial
    have htotalDifferentiable := (htotalC2.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt
      (by norm_num)
    have hliftDifferentiable := (hlift point (hfinalCompact hp)).differentiableAt (by norm_num)
    change fderiv ℝ (fun other => totalRepresentative other - lift other) point
      (EuclideanSpace.single index (1 : ℝ)) = derivative index point
    rw [fderiv_fun_sub htotalDifferentiable hliftDifferentiable]
    change partialD index totalRepresentative point - partialD index lift point = derivative index point
    rw [hrep, hadd, Pi.add_apply, hpartialValue]
    ring

end JSPPenrose.WeakRegularizedSource
