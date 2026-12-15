module

public import JSPPenrose.BoundedL2Multiplier
public import JSPPenrose.ChartLpTransfer

/-! A bounded intrinsic source and local value give the actual bounded coordinate forcing. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem exists_bounded_coordinate_forcing
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (parameter inverse : SpatialPoint → X) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse parameter region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • measure)
    (density : SpatialPoint → ℝ) (hdensity : Continuous density)
    (densityBound : ℝ) (hdensityBound : 0 ≤ densityBound)
    (hdensityAt : ∀ point, |density point| ≤ densityBound)
    (source : Lp ℝ 2 measure) (sourceBound : ℝ)
    (hsource : ∀ᵐ point ∂measure, |source point| ≤ sourceBound)
    (value : Lp ℝ 2 (volume.restrict region)) (heightBound capillarity : ℝ)
    (hvalue : ∀ᵐ point ∂volume.restrict region, |value point| ≤ heightBound) :
    ∃ forcing : Lp ℝ 2 (volume.restrict region),
      (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        (fun point => density point * (source (parameter point) - capillarity * value point)) ∧
      ∀ᵐ point ∂volume.restrict region,
        |forcing point| ≤ densityBound * (sourceBound + |capillarity| * heightBound) := by
  let pulled := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  let forcing := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable densityBound
    (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityAt point)
    (pulled - capillarity • value)
  have hpulled := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) measure :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hforcing : (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (fun point => density point * (source (parameter point) - capillarity * value point)) := by
    filter_upwards [BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityBound
        (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityAt point)
        (pulled - capillarity • value), Lp.coeFn_sub pulled (capillarity • value),
      Lp.coeFn_smul capillarity value, hpulled, ae_restrict_mem hregion]
      with point hproduct hsub hsmul hpull hpoint
    change forcing point = _
    rw [hproduct, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hpull, hinverseEq hpoint]
  refine ⟨forcing, hforcing, ?_⟩
  filter_upwards [hforcing, hquasi.ae hsource, hvalue, ae_restrict_mem hregion]
    with point hforcingAt hsourceAt hvalueAt hpoint
  rw [hforcingAt, abs_mul]
  have hsourceParameter : |source (parameter point)| ≤ sourceBound := by
    change |source (inverse point)| ≤ sourceBound at hsourceAt
    rwa [hinverseEq hpoint] at hsourceAt
  apply mul_le_mul (hdensityAt point) _ (abs_nonneg _) hdensityBound
  exact (abs_sub _ _).trans (add_le_add hsourceParameter
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvalueAt (abs_nonneg capillarity)))

end

end JSPPenrose
