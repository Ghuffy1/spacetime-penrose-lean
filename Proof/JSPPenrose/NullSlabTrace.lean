import JSPPenrose.NullSlabCorrection

/-! The scalar divergence in a fixed direction is independent of the orthonormal frame used to contract it. -/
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

def sumDiag (K : 𝕂) (w x : E) : ℝ := ∑ i, diagonal K w (spatialDirection i) x

lemma standard (a : E) : ∑ i, a i • spatialDirection i = a := by
  ext i
  simp [spatialDirection,Finset.sum_apply,Pi.single_apply]

lemma standard_dot (i : I) (a : E) : ⟪spatialDirection i,a⟫ = a i := by
  simp [dot_components,spatialDirection]

lemma trace_basis (hk : ContDiff ℝ ∞ K) (w x : E) (B : OrthonormalBasis I ℝ E) :
    sumDiag K w x = ∑ i, diagonal K w (B i) x := by
  let T := D K x
  let Q := fun a b : E => T a b w - T w a b
  have hd (a : E) : diagonal K w a x = Q a a := by
    rw [diagonal,along_entry hk,along_entry hk]
  have he (a : E) : Q a a = ∑ j, ⟪B j,a⟫ * Q (B j) a := by
    calc
      _ = Q (∑ j, ⟪B j,a⟫ • B j) a := by rw [B.sum_repr' a]
      _ = _ := by
        simp only [Q,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  have hf (a : E) : Q a a = ∑ j, ⟪a,spatialDirection j⟫ * Q a (spatialDirection j) := by
    calc
      _ = Q a (∑ j, a j • spatialDirection j) := by rw [standard]
      _ = _ := by
        simp only [Q,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
          real_inner_comm _ a,standard_dot]
  unfold sumDiag
  simp_rw [hd]
  conv_lhs => enter [2,i]; rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (hf _).symm)

lemma split_direction (hk : ContDiff ℝ ∞ K) (w x : E) :
    sumDiag K w x = ∑ i, w i * sumDiag K (spatialDirection i) x := by
  simp only [sumDiag,diagonal,along_entry hk,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← standard w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
