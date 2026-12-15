module

public import JSPPenrose.RadialFluxIdentity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Regularity in the radius of the coordinate-sphere integral. The sphere measure
is transported to ambient space to apply the compact parametric-integral theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

def unitSphereAreaInSpace : Measure SpatialPoint := Measure.map Subtype.val unitSphereArea

local instance : IsFiniteMeasure unitSphereAreaInSpace := by
  unfold unitSphereAreaInSpace
  infer_instance

theorem integral_unitSphereAreaInSpace (integrand : SpatialPoint → ℝ) :
    (∫ x in Metric.sphere (0 : SpatialPoint) 1, integrand x ∂unitSphereAreaInSpace) =
      ∫ direction : SpatialUnitSphere, integrand direction ∂unitSphereArea := by
  rw [← integral_indicator (Metric.isClosed_sphere (x := (0 : SpatialPoint)) (ε := 1)).measurableSet]
  change (∫ x, (Metric.sphere (0 : SpatialPoint) 1).indicator integrand x
    ∂Measure.map (Subtype.val : SpatialUnitSphere → SpatialPoint) unitSphereArea) = _
  rw [(MeasurableEmbedding.subtype_coe
    (Metric.isClosed_sphere (x := (0 : SpatialPoint)) (ε := 1)).measurableSet).integral_map]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun direction => by simp

theorem contDiffOn_coordinateSphereIntegral {integrand : SpatialPoint → ℝ} {radius : ℝ}
    (hradius : 0 ≤ radius)
    (hregular : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ integrand x) :
    ContDiffOn ℝ ∞ (fun r => coordinateSphereIntegral r integrand) (Ioi radius) := by
  have hproduct : ContDiffOn ℝ ∞
      (fun p : ℝ × SpatialPoint => integrand (p.1 • p.2))
      (Ioi radius ×ˢ Metric.sphere (0 : SpatialPoint) 1) := by
    intro p hp
    have hpositive : 0 ≤ p.1 := hradius.trans hp.1.le
    have hunit : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    have hout : radius < ‖p.1 • p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hpositive, hunit, mul_one]
      exact hp.1
    exact ((hregular _ hout).comp p (contDiffAt_fst.smul contDiffAt_snd)).contDiffWithinAt
  have hIntegral := ContDiffOn.parametric_integral (μ := unitSphereAreaInSpace)
    (f := fun r x => integrand (r • x)) isOpen_Ioi (isCompact_sphere (0 : SpatialPoint) 1)
    (Subset.refl _) hproduct (measure_ne_top _ _)
  have hSphere : ContDiffOn ℝ ∞
      (fun r => ∫ direction : SpatialUnitSphere,
        integrand (r • (direction : SpatialPoint)) ∂unitSphereArea) (Ioi radius) := by
    convert hIntegral using 1
    funext r
    exact (integral_unitSphereAreaInSpace (fun x => integrand (r • x))).symm
  change ContDiffOn ℝ ∞
    (fun r => r ^ 2 * ∫ direction : SpatialUnitSphere,
      integrand (r • (direction : SpatialPoint)) ∂unitSphereArea) (Ioi radius)
  exact (contDiff_id.pow 2).contDiffOn.mul hSphere

theorem contDiffAt_radialContraction {field : SpatialPoint → CartesianPoint}
    {x : SpatialPoint} (hfield : ContDiffAt ℝ ∞ field x) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (radialContraction field) x := by
  apply ContDiffAt.sum
  intro i _
  have hcomponent := (contDiff_apply ℝ (fun _ : SpatialIndex => ℝ) i).contDiffAt.comp x hfield
  have hcoordinate : ContDiffAt ℝ ∞ (fun y : SpatialPoint => y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : SpatialIndex => ℝ) i).contDiff.contDiffAt
  exact hcomponent.mul (hcoordinate.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.mpr hx))

theorem contDiffAt_spatialDivergence {field : SpatialPoint → CartesianPoint}
    {x : SpatialPoint} (hfield : ContDiffAt ℝ ∞ field x) :
    ContDiffAt ℝ ∞ (spatialDivergence field) x := by
  apply ContDiffAt.sum
  intro i _
  exact (contDiff_apply ℝ (fun _ : SpatialIndex => ℝ) i).contDiffAt.comp x
    ((hfield.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem contDiffOn_coordinateFlux {field : SpatialPoint → CartesianPoint} {radius : ℝ}
    (hradius : 0 ≤ radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x) :
    ContDiffOn ℝ ∞ (fun r => coordinateSphereIntegral r (radialContraction field)) (Ioi radius) :=
  contDiffOn_coordinateSphereIntegral hradius fun x hx =>
    contDiffAt_radialContraction (hfield x hx) (norm_pos_iff.mp (hradius.trans_lt hx))

theorem contDiffOn_coordinateDivergence {field : SpatialPoint → CartesianPoint} {radius : ℝ}
    (hradius : 0 ≤ radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x) :
    ContDiffOn ℝ ∞ (fun r => coordinateSphereIntegral r (spatialDivergence field)) (Ioi radius) :=
  contDiffOn_coordinateSphereIntegral hradius fun x hx =>
    contDiffAt_spatialDivergence (hfield x hx)

end

end JSPPenrose
