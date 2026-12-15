module

public import JSPPenrose.ReflectedForcingC1

/-! The Dirichlet source estimate retains the actual local Holder gradient. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_holder_gradient_neighborhood_of_dirichlet_reflected_forcing
    (normal : SpatialIndex) (center : SpatialPoint) (hcenter : center normal = 0) (radius : ℝ)
    (point : SpatialPoint) (hpoint : point ∈ ball center radius)
    (scalar : SpatialPoint → ℝ) (hscalar : ContinuousOn scalar (ball center radius))
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center radius)] scalar)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hforcing : forcing =ᵐ[volume.restrict (ball center radius)]
      CompactFlatHessian.dirichletReflectedVector normal source)
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0)
    (hsymmetric : ∀ point ∈ ball center radius,
      (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hcoercive : ∀ point ∈ ball center radius, ∃ ellipticity > (0 : ℝ),
      ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (coefficientConstant sourceConstant exponent : ℝ≥0) (hexponent : 0 < exponent)
    (hcoefficientHolder : HolderOnWith coefficientConstant exponent coefficient (ball center radius))
    (hsourceHolder : HolderOnWith sourceConstant exponent source
      (ball center radius ∩ {point : SpatialPoint | 0 ≤ point normal})) :
    ∃ neighborhood : Set SpatialPoint, IsOpen neighborhood ∧ point ∈ neighborhood ∧
      neighborhood ⊆ ball center radius ∧ ContDiffOn ℝ 1 scalar neighborhood ∧
      ∃ constant holderExponent : ℝ≥0, 0 < holderExponent ∧
        HolderOnWith constant holderExponent (gradient scalar) neighborhood := by
  obtain ⟨ellipticity, hellipticity, hpositive⟩ := hcoercive point hpoint
  apply exists_holder_gradient_neighborhood_of_reference_approximation center radius point hpoint
    scalar hscalar graph hgraph hvalue coefficient flux forcing hflux hweak hsymmetric
    ellipticity hellipticity hpositive coefficientConstant sourceConstant exponent hexponent hcoefficientHolder
  intro current hcurrent currentRadius _hcurrentRadius
  apply CompactFlatHessian.reflected_local_holder_forcing_has_domain_reference normal center hcenter radius
    source sourceConstant exponent sourceConstant.coe_nonneg exponent.coe_nonneg
    (fun first hfirst hfirstNormal second hsecond hsecondNormal => by
      simpa only [dist_eq_norm] using hsourceHolder.dist_le ⟨hfirst, hfirstNormal⟩ ⟨hsecond, hsecondNormal⟩)
    forcing hforcing current hcurrent currentRadius


end

end JSPPenrose.NonlinearEvans
