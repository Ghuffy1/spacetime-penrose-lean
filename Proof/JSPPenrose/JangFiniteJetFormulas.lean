module

public import JSPPenrose.FiniteJetCalculus
public import JSPPenrose.IntrinsicJangLinearizedHolder
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
The actual viscous Jang principal field and differentiated forcing are
smooth functions of the first coordinate jet. Their identities hold for
the same scalar and its actual Euclidean gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

namespace FiniteJetCalculus

def firstJetGradient (jet : Jet 1) : SpatialPoint :=
  WithLp.toLp 2 (fun direction => jet.2 (fun _ => direction))

theorem firstJetGradient_contDiff : ContDiff ℝ ∞ firstJetGradient := by
  apply (contDiff_piLp 2).mpr
  intro direction
  exact (contDiff_apply ℝ (fun _ : Word 1 => ℝ) (fun _ => direction)).comp
    contDiff_snd

@[simp] theorem firstJetGradient_jetOf (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    firstJetGradient (jetOf 1 scalar point) = gradient scalar point := by
  ext direction
  change wordPartial 1 (fun _ => direction) scalar point = gradient scalar point direction
  rw [wordPartial_one]
  simpa only [partialD, partialDerivative, spatialDirection] using
    (gradient_coordinate_apply scalar point direction).symm

end FiniteJetCalculus

namespace SmoothCoordinateChart

open FiniteJetCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def jangJetPrincipal (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (jet : Jet 1) : SpatialPoint →L[ℝ] SpatialPoint :=
  chart.jangCoordinatePrincipal data viscosity jet.1.1 (firstJetGradient jet)

def jangJetForcing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity parameter : ℝ) (direction : SpatialIndex) (jet : Jet 1) : SpatialPoint :=
  -(chart.jangCoordinateSpatialFlux data viscosity direction jet.1.1 (firstJetGradient jet) +
    (chart.volumeDensity data jet.1.1 *
      (-chart.jangCoordinateTensorSource data jet.1.1 (firstJetGradient jet) -
        parameter * jet.1.2)) • EuclideanSpace.single direction 1)

theorem jangJetPrincipal_contDiffOn (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity : ℝ) :
    ContDiffOn ℝ ∞ (chart.jangJetPrincipal data viscosity)
      (jetDomain 1 chart.chart.target) := by
  intro jet hjet
  have hpoint : jet.1.1 ∈ chart.chart.target := hjet
  have hposition : ContDiffAt ℝ ∞ (fun value : Jet 1 => value.1.1) jet :=
    contDiffAt_fst.fst
  have hpair := hposition.prodMk firstJetGradient_contDiff.contDiffAt
  exact ((chart.jangCoordinatePrincipal_contDiffAt data viscosity jet.1.1
    (firstJetGradient jet) hpoint).comp jet hpair).contDiffWithinAt

theorem jangJetForcing_contDiffOn (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity parameter : ℝ) (direction : SpatialIndex) :
    ContDiffOn ℝ ∞ (chart.jangJetForcing data viscosity parameter direction)
      (jetDomain 1 chart.chart.target) := by
  intro jet hjet
  have hpoint : jet.1.1 ∈ chart.chart.target := hjet
  have hposition : ContDiffAt ℝ ∞ (fun value : Jet 1 => value.1.1) jet :=
    contDiffAt_fst.fst
  have hvalue : ContDiffAt ℝ ∞ (fun value : Jet 1 => value.1.2) jet :=
    contDiffAt_fst.snd
  have hpair := hposition.prodMk firstJetGradient_contDiff.contDiffAt
  have hdensity := (chart.volumeDensity_contDiffAt data hpoint).comp jet hposition
  have htensor := (chart.jangCoordinateTensorSource_contDiffAt data jet.1.1
    (firstJetGradient jet) hpoint).comp jet hpair
  have hspatial := (chart.jangCoordinateSpatialFlux_contDiffAt data viscosity direction
    jet.1.1 (firstJetGradient jet) hpoint).comp jet hpair
  exact (hspatial.add
    ((hdensity.mul (htensor.neg.sub (contDiffAt_const.mul hvalue))).smul_const
      (EuclideanSpace.single direction 1))).neg.contDiffWithinAt

@[simp] theorem jangJetPrincipal_jetOf (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity : ℝ)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    chart.jangJetPrincipal data viscosity (jetOf 1 scalar point) =
      chart.jangCoordinatePrincipal data viscosity point (gradient scalar point) := by
  change chart.jangCoordinatePrincipal data viscosity point
    (firstJetGradient (jetOf 1 scalar point)) = _
  rw [firstJetGradient_jetOf]

@[simp] theorem jangJetForcing_jetOf (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity parameter : ℝ)
    (direction : SpatialIndex) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    chart.jangJetForcing data viscosity parameter direction (jetOf 1 scalar point) =
      chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction
        point (gradient scalar point) := by
  change -(chart.jangCoordinateSpatialFlux data viscosity direction point
      (firstJetGradient (jetOf 1 scalar point)) +
    (chart.volumeDensity data point *
      (-chart.jangCoordinateTensorSource data point (firstJetGradient (jetOf 1 scalar point)) -
        parameter * scalar point)) • EuclideanSpace.single direction 1) = _
  rw [firstJetGradient_jetOf]
  rfl

theorem jangJetPrincipal_comp_jetOf (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity : ℝ) (scalar : SpatialPoint → ℝ) :
    chart.jangJetPrincipal data viscosity ∘ jetOf 1 scalar =
      fun point => chart.jangCoordinatePrincipal data viscosity point (gradient scalar point) := by
  funext point
  exact chart.jangJetPrincipal_jetOf data viscosity scalar point

theorem jangJetForcing_comp_jetOf (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (viscosity parameter : ℝ)
    (direction : SpatialIndex) (scalar : SpatialPoint → ℝ) :
    chart.jangJetForcing data viscosity parameter direction ∘ jetOf 1 scalar =
      fun point => chart.jangCoordinateLinearizedForcing data viscosity parameter scalar direction
        point (gradient scalar point) := by
  funext point
  exact chart.jangJetForcing_jetOf data viscosity parameter direction scalar point

end SmoothCoordinateChart

end

end JSPPenrose
