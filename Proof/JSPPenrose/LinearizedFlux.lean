import JSPPenrose.ConstraintIntegrals
import JSPPenrose.WholeSpaceFlux

/-! The flux of the linear constraints and the normalization of ADM energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {A H : Field} {σ : ℝ}

def fluxRows (H : Field) (i : I) (z : E) : CartesianPoint := fun j => traceChange 1 H i j z

def scalarRows (A : Field) (z : E) : CartesianPoint := fun i => linearMomentum A i z

theorem fluxRows_smooth (h : Regular H) (i : I) : ContDiff ℝ ∞ (fluxRows H i) :=
  contDiff_pi.mpr fun j => h.trace 1 i j

theorem scalarRows_smooth (h : Regular A) : ContDiff ℝ ∞ (scalarRows A) :=
  contDiff_pi.mpr (regular_linearMomentum h)

theorem divergence_rows {F : E → CartesianPoint} (hf : ContDiff ℝ ∞ F) (z : E) :
    spatialDivergence F z = ∑ i, ∂ₑ i (fun y => F y i) z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDerivative,fderiv_apply (hf.differentiable (by simp) z) i]
  rfl

theorem div_fluxRows (h : Regular H) (i : I) :
    spatialDivergence (fluxRows H i) = linearMomentum H i :=
  funext (divergence_rows (fluxRows_smooth h i))

theorem div_scalarRows (h : Regular A) :
    spatialDivergence (scalarRows A) = linearScalar A := by
  funext z
  rw [divergence_rows (scalarRows_smooth h),linearScalar,doubleDiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact part_sum (s := Finset.univ) (F := fun j => ∂ₑ j (traceChange 1 A i j))
    (fun j => smooth_partial (h.trace 1 i j) j) i z

theorem radial_scalarRows (h : Regular A) :
    radialContraction (scalarRows A) = energyFluxIntegrand (toTensor A) := by
  funext z
  rw [energyFluxIntegrand_eq_vector]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : scalarRows A z i = energyFluxVector (toTensor A) z i := by
    change linearMomentum A i z = ∑ j, (∂ₑ j (A i j) z - ∂ₑ i (A j j) z)
    rw [flat_linear_vector h,Finset.sum_sub_distrib]
    exact congrArg ((∑ j, ∂ₑ j (A i j) z) - ·)
      (part_sum (s := Finset.univ) (F := fun j => A j j) (fun j => h j j) i z)
  rw [he]

theorem fluxRows_limit (h : Regular H) (i : I) (hi : Integrable (linearMomentum H i)) :
    Tendsto (fun r => coordinateSphereIntegral r (radialContraction (fluxRows H i)))
      atTop (𝓝 (∫ x, linearMomentum H i x)) := by
  rw [← div_fluxRows h] at hi ⊢
  exact whole_space_flux (fluxRows_smooth h i) hi

theorem energy_integral_limit (h : Regular A) (hi : Integrable (linearScalar A)) :
    Tendsto (admEnergyFlux (toTensor (restore A))) atTop
      (𝓝 ((∫ x, linearScalar A x) / (16 * Real.pi))) := by
  have e := (div_scalarRows (restored_regular h)).trans (scalar_restored h)
  rw [← e] at hi
  have ht := whole_space_flux (scalarRows_smooth (restored_regular h)) hi
  rw [radial_scalarRows (restored_regular h),e] at ht
  exact ht.div_const _

end JSPPenrose.RestCorrection
