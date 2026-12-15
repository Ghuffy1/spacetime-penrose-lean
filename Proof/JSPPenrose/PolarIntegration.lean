module

public import JSPPenrose.RadialTest

/-!
Polar decomposition of spatial volume with the coordinate-sphere measure
used by the ADM flux definitions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

def polarPullback (integrand : SpatialPoint → ℝ)
    (point : SpatialUnitSphere × Ioi (0 : ℝ)) : ℝ :=
  integrand ((point.2 : ℝ) • (point.1 : SpatialPoint))

theorem spatial_polar_measurePreserving :
    MeasurePreserving (homeomorphUnitSphereProd SpatialPoint)
      ((volume : Measure SpatialPoint).comap Subtype.val)
      (unitSphereArea.prod (Measure.volumeIoiPow 2)) := by
  simpa only [unitSphereArea, SpatialPoint, finrank_euclideanSpace, Fintype.card_fin,
    Nat.reduceSub] using
    (volume : Measure SpatialPoint).measurePreserving_homeomorphUnitSphereProd

theorem polarPullback_comp (integrand : SpatialPoint → ℝ) :
    polarPullback integrand ∘ homeomorphUnitSphereProd SpatialPoint =
      integrand ∘ (Subtype.val : ({0}ᶜ : Set SpatialPoint) → SpatialPoint) := by
  funext x
  have h := congrArg (fun y : ({0}ᶜ : Set SpatialPoint) => integrand (y : SpatialPoint))
    ((homeomorphUnitSphereProd SpatialPoint).symm_apply_apply x)
  simpa only [Function.comp_apply, polarPullback, homeomorphUnitSphereProd_symm_apply_coe]
    using h

theorem integrable_polarPullback_iff (integrand : SpatialPoint → ℝ) :
    Integrable (polarPullback integrand) (unitSphereArea.prod (Measure.volumeIoiPow 2)) ↔
      Integrable integrand (volume : Measure SpatialPoint) := by
  calc
    _ ↔ Integrable (polarPullback integrand ∘ homeomorphUnitSphereProd SpatialPoint)
        ((volume : Measure SpatialPoint).comap Subtype.val) :=
      (spatial_polar_measurePreserving.integrable_comp_emb
        (homeomorphUnitSphereProd SpatialPoint).measurableEmbedding).symm
    _ ↔ Integrable (integrand ∘ (Subtype.val : ({0}ᶜ : Set SpatialPoint) → SpatialPoint))
        ((volume : Measure SpatialPoint).comap Subtype.val) := by rw [polarPullback_comp]
    _ ↔ IntegrableOn integrand ({0}ᶜ : Set SpatialPoint) (volume : Measure SpatialPoint) :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).symm
    _ ↔ Integrable integrand (volume : Measure SpatialPoint) := by
      rw [IntegrableOn, restrict_compl_singleton]

theorem integral_eq_integral_polarPullback (integrand : SpatialPoint → ℝ) :
    (∫ x : SpatialPoint, integrand x) =
      ∫ point, polarPullback integrand point ∂unitSphereArea.prod (Measure.volumeIoiPow 2) := by
  calc
    _ = ∫ x : ({0}ᶜ : Set SpatialPoint), integrand (x : SpatialPoint)
        ∂(volume : Measure SpatialPoint).comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set SpatialPoint),
        (polarPullback integrand ∘ homeomorphUnitSphereProd SpatialPoint) x
        ∂(volume : Measure SpatialPoint).comap Subtype.val := by
      rw [polarPullback_comp]
      rfl
    _ = _ := spatial_polar_measurePreserving.integral_comp
      (homeomorphUnitSphereProd SpatialPoint).measurableEmbedding (polarPullback integrand)

theorem integral_volumeIoiPow_two (integrand : ℝ → ℝ) :
    (∫ radius : Ioi (0 : ℝ), integrand radius ∂Measure.volumeIoiPow 2) =
      ∫ radius in Ioi (0 : ℝ), radius ^ 2 * integrand radius := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    (measurable_subtype_coe.pow_const 2).real_toNNReal]
  calc
    _ = ∫ radius : Ioi (0 : ℝ), (radius : ℝ) ^ 2 * integrand radius
        ∂(volume : Measure ℝ).comap Subtype.val := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun radius => by
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
    _ = _ := integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
      (fun radius : ℝ => radius ^ 2 * integrand radius)

theorem integrable_volumeIoiPow_two_iff (integrand : ℝ → ℝ) :
    Integrable (fun radius : Ioi (0 : ℝ) => integrand radius) (Measure.volumeIoiPow 2) ↔
      IntegrableOn (fun radius => radius ^ 2 * integrand radius) (Ioi (0 : ℝ)) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integrable_withDensity_iff_integrable_smul
    (measurable_subtype_coe.pow_const 2).real_toNNReal]
  have heq : (fun radius : Ioi (0 : ℝ) =>
        Real.toNNReal ((radius : ℝ) ^ 2) • integrand radius) =
      (fun radius : Ioi (0 : ℝ) => (radius : ℝ) ^ 2 * integrand radius) := by
    funext radius
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  rw [heq]
  exact (integrableOn_iff_comap_subtypeVal (μ := (volume : Measure ℝ))
    (f := fun radius : ℝ => radius ^ 2 * integrand radius) measurableSet_Ioi).symm

theorem integral_eq_integral_coordinateSphereIntegral {integrand : SpatialPoint → ℝ}
    (hintegrable : Integrable integrand (volume : Measure SpatialPoint)) :
    (∫ x, integrand x) = ∫ radius in Ioi (0 : ℝ), coordinateSphereIntegral radius integrand := by
  rw [integral_eq_integral_polarPullback]
  rw [integral_prod_symm (polarPullback integrand)
    ((integrable_polarPullback_iff integrand).mpr hintegrable)]
  exact integral_volumeIoiPow_two
    (fun radius => ∫ direction : SpatialUnitSphere,
      integrand (radius • (direction : SpatialPoint)) ∂unitSphereArea)

theorem integrable_coordinateSphereIntegral {integrand : SpatialPoint → ℝ}
    (hintegrable : Integrable integrand (volume : Measure SpatialPoint)) :
    IntegrableOn (fun radius => coordinateSphereIntegral radius integrand) (Ioi (0 : ℝ)) := by
  have h := ((integrable_polarPullback_iff integrand).mpr hintegrable).integral_prod_right
  exact (integrable_volumeIoiPow_two_iff
    (fun radius => ∫ direction : SpatialUnitSphere,
      integrand (radius • (direction : SpatialPoint)) ∂unitSphereArea)).mp h

end

end JSPPenrose
