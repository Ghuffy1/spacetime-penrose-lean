import JSPPenrose.NullSlabRates
import JSPPenrose.FlatLinearIdentities
import JSPPenrose.NearFlatFields

/-! The extended tensor reproduces the linear momentum constraint on the full coordinate space. -/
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

def field (H : Field) : 𝕂 := matrixForm ∘ toTensor H

lemma field_reg (h : Regular H) : ContDiff ℝ ∞ (field H) := matrixForm.contDiff.comp h.tensor

lemma field_entry (H : Field) (i j : I) :
    entry (field H) (spatialDirection j) (spatialDirection i) = H i j := by
  funext y
  change ⟪Elliptic.matrixCLM (toTensor H y) (spatialDirection j),spatialDirection i⟫ = _
  rw [real_inner_comm,Matrix.inner_toEuclideanCLM]
  simp [spatialDirection,Matrix.mulVec,dotProduct,toTensor]

lemma link_momentum (h : Regular H) (i : I) (x : E) :
    (∑ j, diagonal (field H) (spatialDirection i) (spatialDirection j) x) =
      linearMomentum H i x := by
  simp only [diagonal,field_entry,Finset.sum_sub_distrib]
  rw [flat_linear_vector h]
  unfold traceFlat
  rw [part_sum (s:=Finset.univ) (F := fun j => H j j)
    (fun j => h j j) i x]
  rfl

lemma choose_frame (hw : ‖w‖ = 1) : ∃ B : OrthonormalBasis I ℝ E, B 0 = w := by
  let S : Set I := {0}
  let v : I → E := fun _ => w
  have ho : Orthonormal ℝ (S.domRestrict v) := by
    refine ⟨fun _ => hw,fun i j hij => ?_⟩
    exact (hij (Subtype.ext ((mem_singleton_iff.mp i.property).trans
      (mem_singleton_iff.mp j.property).symm))).elim
  obtain ⟨B,hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [SpatialPoint])
  exact ⟨B,hB 0 rfl⟩

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
