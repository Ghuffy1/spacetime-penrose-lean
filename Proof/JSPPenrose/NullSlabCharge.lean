import JSPPenrose.NullSlabForm
import JSPPenrose.NullSlabTrace

/-! The total linear momentum constraint gives the ADM component paired with the chosen direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

variable {ρ σ : ℝ} {j : E → ℝ}

open Robinson Robinson.EndJet ContinuousLinearMap
open scoped Matrix.Norms.Elementwise
local notation "𝕂" => E → (E →L[ℝ] E →L[ℝ] ℝ)
variable {K : 𝕂} {H : Field}

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2300000

variable {G : Field} {p : E} {m : ℝ}

theorem charged_integral (h : Charged G H m p) (w : E) :
    Integrable (sumDiag (field H) w) ∧
    (∫ x, sumDiag (field H) w x) = ⟪w,p⟫ * (8 * Real.pi) := by
  obtain ⟨_,hc⟩ := h.flat
  have hr := hc.tensor
  have he : sumDiag (field H) w = fun x => ∑ i, w i * linearMomentum H i x := by
    funext x
    rw [split_direction (field_reg hr)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sumDiag,link_momentum hr]
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun x => w i * linearMomentum H i x) :=
    (h.total_vector i).1.const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,dot_components,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,(h.total_vector i).2]
  ring

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
