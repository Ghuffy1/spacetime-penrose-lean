import JSPPenrose.VariationIntegrability

/-! The integration operator on continuous paths and its derivative at interior times. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def path (f : C(I,F)) (s : ℝ) := f (π₁ s)

omit [NormedSpace ℝ F] [CompleteSpace F] in
lemma path_cont (f : C(I,F)) : Continuous (path f) :=
  f.continuous.comp continuous_projIcc

omit [NormedSpace ℝ F] [CompleteSpace F] in
lemma path_apply (f : C(I,F)) (t : I) : path f t = f t := by
  simp [path]

def prim (f : C(I,F)) (s : ℝ) := ∫ t in (0:ℝ)..s, path f t

lemma prim_deriv (f : C(I,F)) (s : ℝ) : HasDerivAt (prim f) (path f s) s :=
  intervalIntegral.integral_hasDerivAt_right ((path_cont f).intervalIntegrable 0 s)
    (path_cont f).stronglyMeasurable.stronglyMeasurableAtFilter (path_cont f).continuousAt

def primitiveL : C(I,F) →ₗ[ℝ] C(I,F) where
  toFun f := ⟨fun t => prim f t, (continuous_iff_continuousAt.mpr
    (fun t => (prim_deriv f t).continuousAt)).comp continuous_subtype_val⟩
  map_add' := by
    intro f g
    ext t
    change prim (f+g) t = prim f t + prim g t
    exact intervalIntegral.integral_add ((path_cont f).intervalIntegrable 0 t)
      ((path_cont g).intervalIntegrable 0 t)
  map_smul' := by
    intro c f
    ext t
    change prim (c • f) t = c • prim f t
    exact intervalIntegral.integral_smul c (path f)

def primitive : C(I,F) →L[ℝ] C(I,F) := by
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := C(I,F)) (F := C(I,F)) primitiveL 1 ?_
  intro f
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  change ‖∫ s in (0:ℝ)..t.val, path f s‖ ≤ ‖f‖
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const (f := path f)
    (a := 0) (b := t.val) (C := ‖f‖) (fun _ _ => f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at ht
  exact ht.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

lemma primitive_apply (f : C(I,F)) (s : I) : primitive f s = prim f s := rfl

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
