import JSPPenrose.HorizonJet

/-! Derive the signed first jet of the Killing norm from stationarity and the surface gravity law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

open ContinuousLinearMap
variable {K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ}

def StationaryAt (D : Patch S) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ)
    (z : SpatialPoint) : Prop :=
  ∀ v w, lieDerivative D.G D.X z v w + 2 * D.u z * K z v w = 0

structure HorizonLaw (D : Patch S) (K : SpatialPoint → SpatialPoint → SpatialPoint → ℝ)
    (m : ℝ) (future : Bool) (z ν : SpatialPoint) : Prop where
  normal : D.FaceNormal z ν
  shift : D.X z = (sign future * D.u z) • ν
  gravity : fderiv ℝ D.u z ν + sign future * D.u z * K z ν ν = kappa m

variable {ν : SpatialPoint}

lemma HorizonLaw.zero (H : D.HorizonLaw K m future z ν) : D.N z = 0 := by
  simp only [N,H.shift,map_smul,smul_apply,H.normal.length,smul_eq_mul]
  cases future <;> simp [sign] <;> ring

lemma HorizonLaw.normal_rate (H : D.HorizonLaw K m future z ν) (hs : D.StationaryAt K z)
    (hu : DifferentiableAt ℝ D.u z) (hG : DifferentiableAt ℝ D.G z)
    (hX : DifferentiableAt ℝ D.X z) : fderiv ℝ D.N z ν = 2 * D.u z * kappa m := by
  have he := hs ν ν
  rw [lieDerivative,Change.value_rate hG,H.shift,map_smul,smul_apply,smul_apply] at he
  simp only [smul_eq_mul] at he
  rw [derivative_N hu hG hX,H.shift,← H.gravity]
  simp only [map_smul,smul_apply,smul_eq_mul]
  linear_combination -(sign future * D.u z) * he

theorem HorizonLaw.jet (H : D.HorizonLaw K m future z ν) (hs : D.StationaryAt K z)
    (hz : D.A.t z = 0) (h0 : ∀ᶠ y in 𝓝 z, D.A.t y = 0 → D.N y = 0)
    (hu : DifferentiableAt ℝ D.u z) (hG : DifferentiableAt ℝ D.G z)
    (hX : DifferentiableAt ℝ D.X z) (hN : DifferentiableAt ℝ D.N z) :
    fderiv ℝ D.N z = (2 * kappa m * sign future) • D.G z (D.X z) := by
  have ht (v) (hv : D.A.t v = 0) := differential_tangent hz hN h0 hv
  ext v
  rw [face_linear H.normal.pointsIn ht v,H.normal_rate hs hu hG hX,H.shift,map_smul,
    smul_apply,smul_apply,H.normal.value]
  simp only [smul_eq_mul]
  cases future <;> simp [sign] <;> ring

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
