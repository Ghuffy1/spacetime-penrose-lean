module

public import JSPPenrose.EvenRepresentativeGradient
public import JSPPenrose.ScalarEnergyEstimate
public import EllipticPdes.Sobolev.Basic

/-!
The actual first partials of a C1 representative of an almost-everywhere
even scalar have the expected normal and tangential reflection parity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NeumannReflection

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open EllipticPdes.Sobolev

theorem partial_comp_reflection_of_ae_even
    (normal direction : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : SpatialPoint → ℝ)
    (hC1 : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw) :
    EqOn ((partialD direction representative) ∘ reflection normal)
      (fun point => reflectionSign normal direction * partialD direction representative point)
      (ball base radius) := by
  intro point hpoint
  have hgradient := gradient_reflection_of_ae_even normal base hbase radius
    representative raw hC1 hvalue hpoint
  have hcomponent := congrArg (fun vector : SpatialPoint => vector direction) hgradient
  simpa only [Function.comp_apply, reflection_apply, gradient_coordinate_apply,
    JSPPenrose.partialDerivative, spatialDirection, partialD] using hcomponent

theorem normal_partial_odd_of_ae_even
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : SpatialPoint → ℝ)
    (hC1 : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw) :
    (partialD normal representative) ∘ reflection normal
      =ᵐ[volume.restrict (ball base radius)] fun point => -partialD normal representative point := by
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
  simpa [Function.comp_apply, reflectionSign] using
    partial_comp_reflection_of_ae_even normal normal base hbase radius
      representative raw hC1 hvalue hpoint

theorem tangential_partial_even_of_ae_even
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (representative raw : SpatialPoint → ℝ)
    (hC1 : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalue : representative =ᵐ[volume.restrict (ball base radius)] evenExtension normal raw) :
    (partialD direction representative) ∘ reflection normal
      =ᵐ[volume.restrict (ball base radius)] partialD direction representative := by
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hpoint
  simpa only [Function.comp_apply, reflectionSign, if_neg hdirection, one_mul] using
    partial_comp_reflection_of_ae_even normal direction base hbase radius
      representative raw hC1 hvalue hpoint

end

end JSPPenrose.NeumannReflection
