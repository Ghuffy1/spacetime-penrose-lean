module

public import JSPPenrose.H1SemilinearInteriorC1
public import JSPPenrose.InteriorC1ToC2

/-!
The H1 weak scalar solution has a C2 representative on an interior ball.
The C1 representative is first obtained from the H2/source-H1/H3 chain,
then used in the existing H4 bootstrap. The nonzero regularizer is fixed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_C2_representative_of_regularized_H1_solution
    (operator : FullEllipticOp 3) (hprincipal : IsCkCoeff operator.toEllipticCoeff 3)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 forcing point)
    (hsymmetric : ∀ point ∈ closedBall base outerRadius,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base outerRadius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (function source : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)]
      fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => gradient index point)) (regularizer point) + forcing point)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 2 representative (ball base (radius / 64)) ∧
      representative =ᵐ[volume.restrict (ball base (radius / 64))] function ∧
      ∀ index, (fun point => partialD index representative point)
        =ᵐ[volume.restrict (ball base (radius / 64))] gradient index := by
  have hsourceRadius : 7 * radius / 8 < outerRadius := by linarith
  have hclosedSource : closedBall base (7 * radius / 8) ⊆ closedBall base outerRadius :=
    closedBall_subset_closedBall hsourceRadius.le
  let initialCoefficients := firstJetCoefficients_of_isCkCoeff operator hprincipal base (3 * radius / 4)
  obtain ⟨representative, hC1, hfunctionRep, hgradientRep⟩ :=
    exists_C1_representative_of_regularized_H1_solution operator
      (hprincipal.toIsC1Coeff (by norm_num)).toIsLipCoeff htransport hzeroth base
      (show 0 < radius / 2 by positivity) (show radius / 2 < 5 * radius / 8 by linarith)
      (show 5 * radius / 8 < 3 * radius / 4 by linarith)
      (show 3 * radius / 4 < 7 * radius / 8 by linarith) hsourceRadius initialCoefficients
      coefficient weight regularizer forcing
      (fun point hp => (hcoefficient point (hclosedSource hp)).of_le (by norm_num))
      (fun point hp => (hweight point (hclosedSource hp)).of_le (by norm_num))
      (fun point hp => (hregularizer point (hclosedSource hp)).of_le (by norm_num))
      (fun point hp => (hforcing point (hclosedSource hp)).of_le (by norm_num))
      (fun point hp => hsymmetric point (hclosedSource hp))
      (fun point hp => hpositive point (hclosedSource hp))
      (fun point hp => hregularizerNonzero point (hclosedSource hp)) function source gradient hgradient
      hsource hsolution
  let smaller := ball base (radius / 4)
  have hsmallerOuter : smaller ⊆ ball base outerRadius := ball_subset_ball (by linarith)
  have hsmallerC1 : smaller ⊆ ball base (radius / 2) := ball_subset_ball (by linarith)
  have hclosedSmaller : closedBall base (radius / 4) ⊆ ball base (radius / 2) :=
    closedBall_subset_ball (by linarith)
  have hclosedOuter : closedBall base (radius / 4) ⊆ closedBall base outerRadius :=
    closedBall_subset_closedBall (by linarith)
  have hvectorRep : (fun point => WithLp.toLp 2 (fun index => gradient index point))
      =ᵐ[volume.restrict smaller] _root_.gradient representative := by
    filter_upwards [ae_all_iff.2 (fun index =>
      ae_restrict_of_ae_restrict_of_subset hsmallerC1 (hgradientRep index))] with point hp
    ext index
    exact (hp index).symm.trans (gradient_coordinate_apply representative point index).symm
  have hsourceRep : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict smaller]
      RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing representative 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsmallerOuter hsource, hvectorRep] with point hs hv
    rw [hs, hv]
    simp only [RegularizedNorm.weightedCoordinateSource, one_mul]
  have hfunctionLocal : representative =ᵐ[volume.restrict smaller] (function : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsmallerC1 hfunctionRep
  have hgradientLocal (index : SpatialIndex) :
      (fun point => partialD index representative point) =ᵐ[volume.restrict smaller]
        (gradient index : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsmallerC1 (hgradientRep index)
  have hsmallerSolution : LocalWeakSol smaller operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing representative 1)
      representative (fun index => partialD index representative) :=
    localWeakSol_congr_representatives operator hfunctionLocal.symm hsourceRep
      (fun index => (hgradientLocal index).symm)
      (WeakComparison.localWeakSol_restrict hsmallerOuter hsolution)
  have hnonnegative (point : SpatialPoint) (hp : point ∈ closedBall base (radius / 4))
      (vector : SpatialPoint) : 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫ := by
    by_cases hzero : vector = 0
    · simp only [hzero, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpositive point (hclosedOuter hp) vector hzero).le
  let finalCoefficients := firstJetCoefficients_of_isCkCoeff operator hprincipal base (7 * (radius / 8) / 8)
  have hC2 : ContDiffOn ℝ 2 representative (ball base (radius / 64)) := by
    have h := contDiffOn_two_of_C1_semilinear_interior_weak_solution operator
      (hprincipal.toIsC1Coeff (by norm_num)) hprincipal.toIsWkInftyCoeff
      (zeroLowerCoefficients operator htransport hzeroth 2) htransport hzeroth base
      (show 0 < radius / 8 by positivity) (show radius / 8 < radius / 4 by linarith)
      finalCoefficients coefficient weight regularizer forcing representative
      (fun point hp => hcoefficient point (hclosedOuter hp))
      (fun point hp => hweight point (hclosedOuter hp))
      (fun point hp => hregularizer point (hclosedOuter hp))
      (fun point hp => hforcing point (hclosedOuter hp))
      (fun point hp => hC1.contDiffAt (isOpen_ball.mem_nhds (hclosedSmaller hp)))
      hnonnegative (fun point hp => hregularizerNonzero point (hclosedOuter hp)) 1 one_ne_zero hsmallerSolution
    have hradiusIdentity : radius / 8 / 8 = radius / 64 := by ring
    simpa only [hradiusIdentity] using h
  have hfinalC1 : ball base (radius / 64) ⊆ ball base (radius / 2) := ball_subset_ball (by linarith)
  exact ⟨representative, hC2, ae_restrict_of_ae_restrict_of_subset hfinalC1 hfunctionRep,
    fun index => ae_restrict_of_ae_restrict_of_subset hfinalC1 (hgradientRep index)⟩

end JSPPenrose.WeakRegularizedSource
