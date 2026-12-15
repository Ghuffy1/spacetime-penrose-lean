import JSPPenrose.JetPrimitive

/-! Solution of the linear integral equation by inversion near the constant coefficient zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

def volterra (a : C(I,A)) : C(I,A) →L[ℝ] C(I,A) :=
  ContinuousLinearMap.id ℝ C(I,A) - primitive.comp (ContinuousLinearMap.mul ℝ C(I,A) a)

def fundamental (a : C(I,A)) : C(I,A) := (volterra a).inverse 1

lemma volterra_apply (a f : C(I,A)) (s : I) :
    volterra a f s = f s - prim (a*f) s := rfl

omit [CompleteSpace A] in
lemma parameter_smooth (L : A →L[ℝ] A) :
    ContDiff ℝ ∞ (fun z : A =>
      ContinuousLinearMap.id ℝ A - L.comp (ContinuousLinearMap.mul ℝ A z)) :=
  contDiff_const.sub (contDiff_const.clm_comp (ContinuousLinearMap.mul ℝ A).contDiff)

lemma volterra_smooth : ContDiff ℝ ∞ (volterra (A := A)) :=
  parameter_smooth (A := C(I,A)) primitive

lemma volterra_zero : volterra (0 : C(I,A)) = ContinuousLinearMap.id ℝ _ := by
  ext f
  simp [volterra]

lemma volterra_good : (volterra (0 : C(I,A))).IsInvertible := by
  rw [volterra_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

lemma volterra_open : IsOpen {a : C(I,A) | (volterra a).IsInvertible} :=
  (ContinuousLinearMap.isOpen_setOfPred_isInvertible (E := C(I,A)) (F := C(I,A)) (𝕜 := ℝ)).preimage
    (volterra_smooth (A := A)).continuous

lemma fundamental_smooth {a : C(I,A)} (h : (volterra a).IsInvertible) :
    ContDiffAt ℝ ∞ fundamental a :=
  (h.contDiffAt_map_inverse.comp a (volterra_smooth (A := A)).contDiffAt).clm_apply contDiffAt_const

lemma fundamental_zero : fundamental (0 : C(I,A)) = 1 := by
  rw [fundamental,volterra_zero,inverse_id,id_apply]

lemma equation {a : C(I,A)} (h : (volterra a).IsInvertible) (s : I) :
    fundamental a s = 1 + prim (a * fundamental a) s := by
  have hk : (1 : C(I,A)) = volterra a (fundamental a) :=
    h.inverse_apply_eq.mp rfl
  have he := DFunLike.congr_fun hk s
  rw [volterra_apply,ContinuousMap.one_apply] at he
  exact (eq_sub_iff_add_eq.mp he).symm

lemma initial {a : C(I,A)} (h : (volterra a).IsInvertible) :
    fundamental a ⟨0,le_rfl,zero_le_one⟩ = 1 := by
  rw [equation h]
  simp [prim]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
