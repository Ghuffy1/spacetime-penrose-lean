module

public import JSPPenrose.AsymptoticDecay
public import JSPPenrose.MassArea
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
ADM fluxes with Euclidean coordinate-sphere area measure. The spherical measure
comes from polar decomposition of Lebesgue measure and is normalized below.
An `ADMCharges` value includes proofs that these actual fluxes have the claimed
limits. `ADMEnergyExistence` and `ADMMomentumExistence` construct these charges
from the original asymptotic decay and integrable-constraint hypotheses.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

abbrev SpatialUnitSphere := Metric.sphere (0 : SpatialPoint) 1

def unitSphereArea : Measure SpatialUnitSphere :=
  (volume : Measure SpatialPoint).toSphere

theorem unitSphereArea_total : unitSphereArea Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [unitSphereArea, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  norm_num only [SpatialPoint, finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one,
    one_pow, one_mul]
  have hthree : (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) := by norm_num
  rw [hthree, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

theorem unitSphereArea_total_real : unitSphereArea.real Set.univ = 4 * Real.pi := by
  rw [Measure.real, unitSphereArea_total, ENNReal.toReal_ofReal]
  positivity

def coordinateSphereIntegral (radius : ℝ) (integrand : SpatialPoint → ℝ) : ℝ :=
  radius ^ 2 * ∫ direction : SpatialUnitSphere,
    integrand (radius • (direction : SpatialPoint)) ∂unitSphereArea

theorem coordinateSphereIntegral_const (radius value : ℝ) :
    coordinateSphereIntegral radius (fun _ => value) = 4 * Real.pi * radius ^ 2 * value := by
  simp only [coordinateSphereIntegral, integral_const, unitSphereArea_total_real, smul_eq_mul]
  ring

def energyFluxIntegrand (metric : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ i, ∑ j,
    (partialDerivative j (fun y => metric y i j) x -
      partialDerivative i (fun y => metric y j j) x) * (x i / ‖x‖)

def momentumFluxIntegrand (metric tensor : TensorField) (i : SpatialIndex)
    (x : SpatialPoint) : ℝ :=
  ∑ j, (tensor x i j - tensorTrace metric tensor x * metric x i j) * (x j / ‖x‖)

def admEnergyFlux (metric : TensorField) (radius : ℝ) : ℝ :=
  coordinateSphereIntegral radius (energyFluxIntegrand metric) / (16 * Real.pi)

def admMomentumFlux (metric tensor : TensorField) (i : SpatialIndex) (radius : ℝ) : ℝ :=
  coordinateSphereIntegral radius (momentumFluxIntegrand metric tensor i) / (8 * Real.pi)

@[simp] theorem energyFluxIntegrand_const (metric : CovariantTensor) (x : SpatialPoint) :
    energyFluxIntegrand (fun _ => metric) x = 0 := by
  simp [energyFluxIntegrand]

@[simp] theorem momentumFluxIntegrand_zero (metric : TensorField) (i : SpatialIndex)
    (x : SpatialPoint) : momentumFluxIntegrand metric zeroTensorField i x = 0 := by
  simp [momentumFluxIntegrand, zeroTensorField]

@[simp] theorem admEnergyFlux_const (metric : CovariantTensor) (radius : ℝ) :
    admEnergyFlux (fun _ => metric) radius = 0 := by
  simp [admEnergyFlux, coordinateSphereIntegral]

@[simp] theorem admMomentumFlux_zero (metric : TensorField) (i : SpatialIndex) (radius : ℝ) :
    admMomentumFlux metric zeroTensorField i radius = 0 := by
  simp [admMomentumFlux, coordinateSphereIntegral]

structure ADMCharges (metric tensor : TensorField) where
  energy : ℝ
  momentum : SpatialPoint
  energy_limit : Tendsto (admEnergyFlux metric) atTop (𝓝 energy)
  momentum_limit : ∀ i, Tendsto (admMomentumFlux metric tensor i) atTop (𝓝 (momentum i))

namespace ADMCharges

theorem energy_unique {metric tensor : TensorField} (first second : ADMCharges metric tensor) :
    first.energy = second.energy :=
  tendsto_nhds_unique first.energy_limit second.energy_limit

theorem momentum_unique {metric tensor : TensorField} (first second : ADMCharges metric tensor) :
    first.momentum = second.momentum := by
  ext i
  exact tendsto_nhds_unique (first.momentum_limit i) (second.momentum_limit i)

def mass {metric tensor : TensorField} (charges : ADMCharges metric tensor) : ℝ :=
  invariantMass charges.energy ‖charges.momentum‖

end ADMCharges

def flatADMCharges : ADMCharges (fun _ => 1) zeroTensorField where
  energy := 0
  momentum := 0
  energy_limit := by
    have hflux : admEnergyFlux (fun _ => 1) = fun _ : ℝ => 0 := by
      funext radius
      exact admEnergyFlux_const 1 radius
    rw [hflux]
    exact tendsto_const_nhds
  momentum_limit i := by
    have hflux : admMomentumFlux (fun _ => 1) zeroTensorField i = fun _ : ℝ => 0 := by
      funext radius
      exact admMomentumFlux_zero (fun _ => 1) i radius
    rw [hflux]
    simp

theorem flatADMCharges_mass : flatADMCharges.mass = 0 := by
  simp [ADMCharges.mass, flatADMCharges, invariantMass]

end

end JSPPenrose
