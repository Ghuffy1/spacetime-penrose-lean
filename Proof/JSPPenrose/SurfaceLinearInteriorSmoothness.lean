module

public import JSPPenrose.SurfaceSmoothSourceJets
public import EllipticPdes.Regularity.Local.HigherInterior

/-!
All-order interior regularity for a genuine two-dimensional full linear
elliptic weak solution. Every finite weak gain applies to the same continuous
representative and therefore gives its smoothness on the original open ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem surface_full_linear_interior_gain (order : ℕ) (operator : FullEllipticOp 2)
    (hprincipal : IsC1Coeff operator.toEllipticCoeff)
    (hprincipalOrder : IsWkInftyCoeff operator.toEllipticCoeff (order + 1))
    (hlowerOrder : IsWkInftyLower operator order)
    (base : SurfacePoint) {radius sourceRadius outerRadius : ℝ}
    (hinner : radius < sourceRadius) (houter : sourceRadius ≤ outerRadius)
    (graph : H1amb (ball base outerRadius)) (source : L2D (ball base outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball base outerRadius) graph source)
    (sourceFunction : SurfacePoint → ℝ)
    (hsource : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ order sourceFunction point)
    (hsourceRepresentative : (source : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base outerRadius)] sourceFunction) :
    ∃ (value : L2D (ball base radius)) (family : HasIteratedWeakDerivOn
      (ball base radius) (order + 2) value),
      (value : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        (graph 0 : SurfacePoint → ℝ) := by
  have hsourceSubset : ball base sourceRadius ⊆ ball base outerRadius := ball_subset_ball houter
  obtain ⟨sourceGraph, sourceClass, hsourceValue, hsourceClass, hsourceSolution⟩ :=
    WeakComparison.exists_restricted_weak_solution hsourceSubset hsolution
  obtain ⟨hmem, sourceFamily, sourceBound, _hsourceBound, hsourceFamilyBound⟩ :=
    exists_surface_smooth_source_jets order base sourceRadius sourceFunction hsource
  have hsourceEquality : sourceClass = hmem.toLp sourceFunction := by
    apply Lp.ext
    have hsourceRestricted : (source : SurfacePoint → ℝ)
        =ᵐ[volume.restrict (ball base sourceRadius)] sourceFunction :=
      ae_restrict_of_ae_restrict_of_subset hsourceSubset hsourceRepresentative
    exact Filter.EventuallyEq.trans
      (Filter.EventuallyEq.trans hsourceClass hsourceRestricted) hmem.coeFn_toLp.symm
  rw [hsourceEquality] at hsourceSolution
  obtain ⟨_constant, _hconstant, hestimate⟩ := higher_interior_regularity_W12 (n := 1)
    operator isOpen_ball.measurableSet isOpen_ball hprincipal order hprincipalOrder hlowerOrder
    (isCompact_closedBall base radius) (closedBall_subset_ball hinner)
  obtain ⟨closedFamily, _hclosedBound⟩ :=
    hestimate sourceGraph (hmem.toLp sourceFunction) sourceBound sourceFamily
      hsourceFamilyBound hsourceSolution
  let closedValue := restrictL2 (Ω := closedBall base radius)
    (extendL2 isOpen_ball.measurableSet (sourceGraph 0))
  let value := restrictL2 (Ω := ball base radius) (extendL2 isClosed_closedBall.measurableSet closedValue)
  have hinnerSubset : ball base radius ⊆ ball base sourceRadius := ball_subset_ball hinner.le
  have hclosedToOpen : (value : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (closedValue : SurfacePoint → ℝ) :=
    coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet isOpen_ball.measurableSet
      ball_subset_closedBall closedValue
  have hclosedToSource : (closedValue : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (sourceGraph 0 : SurfacePoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
        (closedBall_subset_ball hinner) (sourceGraph 0))
  have hsourceToOriginal : (sourceGraph 0 : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (graph 0 : SurfacePoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hinnerSubset hsourceValue
  have hvalue : (value : SurfacePoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      (graph 0 : SurfacePoint → ℝ) :=
    Filter.EventuallyEq.trans hclosedToOpen (Filter.EventuallyEq.trans hclosedToSource hsourceToOriginal)
  exact ⟨value, closedFamily.restrict isClosed_closedBall.measurableSet isOpen_ball.measurableSet
    ball_subset_closedBall, hvalue⟩

theorem contDiffOn_infty_of_surface_full_linear_weak_solution (operator : FullEllipticOp 2)
    (hprincipal : IsC1Coeff operator.toEllipticCoeff)
    (hprincipalOrder : ∀ order : ℕ, IsWkInftyCoeff operator.toEllipticCoeff (order + 1))
    (hlowerOrder : ∀ order : ℕ, IsWkInftyLower operator order)
    (base : SurfacePoint) (outerRadius : ℝ)
    (graph : H1amb (ball base outerRadius)) (source : L2D (ball base outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball base outerRadius) graph source)
    (sourceFunction : SurfacePoint → ℝ)
    (hsource : ∀ point ∈ ball base outerRadius, ContDiffAt ℝ ∞ sourceFunction point)
    (hsourceRepresentative : (source : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base outerRadius)] sourceFunction)
    (function : SurfacePoint → ℝ) (hcontinuous : ContinuousOn function (ball base outerRadius))
    (hrepresentative : (graph 0 : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base outerRadius)] function) :
    ContDiffOn ℝ ∞ function (ball base outerRadius) := by
  apply contDiffOn_infty_of_local_iterated_weak_derivatives base function hcontinuous
  intro order radius hradius hradii
  let sourceRadius := (radius + outerRadius) / 2
  have hinner : radius < sourceRadius := by dsimp [sourceRadius]; linarith
  have houter : sourceRadius < outerRadius := by dsimp [sourceRadius]; linarith
  obtain ⟨value, family, hvalue⟩ := surface_full_linear_interior_gain order operator hprincipal
    (hprincipalOrder order) (hlowerOrder order) base hinner houter.le graph source hsolution
    sourceFunction (fun point hpoint =>
      (hsource point ((closedBall_subset_ball houter) hpoint)).of_le (by simp)) hsourceRepresentative
  have hrepresentativeRestricted : (graph 0 : SurfacePoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] function :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le) hrepresentative
  exact ⟨value, family, Filter.EventuallyEq.trans hvalue hrepresentativeRestricted⟩

end

end JSPPenrose.SurfaceCalculus
