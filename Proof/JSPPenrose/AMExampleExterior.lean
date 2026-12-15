import JSPPenrose.AMExamplePlane
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The retained exterior is a smooth manifold with boundary. The Euclidean position is a proper smooth embedding with nonsingular differential through the unit sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Solid

open WallExterior

def radiusTest (v : V) : ℝ := ‖v‖^2 - 1

lemma test_reg : ContDiff ℝ ∞ radiusTest := (contDiff_norm_sq ℝ).sub contDiff_const

lemma test_zero (v : V) : radiusTest v = 0 ↔ ‖v‖ = 1 := by
  unfold radiusTest
  constructor
  · intro h
    nlinarith [norm_nonneg v]
  · intro h
    rw [h]
    norm_num

lemma test_nonneg (v : V) : 0 ≤ radiusTest v ↔ 1 ≤ ‖v‖ := by
  unfold radiusTest
  constructor <;> intro h <;> nlinarith [norm_nonneg v]

lemma test_pos (v : V) : 0 < radiusTest v ↔ 1 < ‖v‖ := by
  unfold radiusTest
  constructor <;> intro h <;> nlinarith [norm_nonneg v]

def f := radiusTest ∘ plane

lemma smooth_f : ContMDiff I₃ I₁ ∞ f := test_reg.contMDiff.comp plane.contMDiff

lemma side_f : Side f :=
  ⟨fun p _ => inside p.val,fun p h => (h (inside p.val)).elim⟩

lemma plane_diff (p : Plane) : (δ plane p).IsInvertible :=
  plane.isInvertible_mfderiv (by simp)

lemma reg_f (p : Plane) (hz : f p = 0) : δ f p ≠ 0 := by
  have h₁ := (test_zero (plane p)).mp hz
  obtain ⟨v,hv⟩ := (plane_diff p).surjective (plane p)
  intro h
  have ha := DFunLike.congr_fun h v
  change δ (radiusTest ∘ plane) p v = 0 at ha
  rw [mvfderiv_comp_apply p (test_reg.contMDiff.mdifferentiable (by simp) _)
    (plane.contMDiff.mdifferentiable (by simp) _),mvfderiv_eq_fderiv] at ha
  change fderiv ℝ radiusTest (plane p) (δ plane p v) = 0 at ha
  unfold radiusTest at ha
  rw [hv,fderiv_sub_const,fderiv_norm_sq_apply] at ha
  norm_num [ContinuousLinearMap.smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,h₁] at ha

abbrev Exterior := Retained f

instance charts : ChartedSpace H₃ Exterior := chartedSpace f smooth_f side_f reg_f
instance smoothManifold : IsManifold I₃ ∞ Exterior := WallExterior.isManifold f smooth_f side_f reg_f

def pos (x : Exterior) : V := plane x.val

lemma regular : ContMDiff I₃ Iₑ ∞ pos :=
  plane.contMDiff.comp (inclusion_smooth f smooth_f side_f reg_f)

lemma immersion (x : Exterior) : Function.Injective (δ pos x) := by
  change Function.Injective (mfderiv I₃ Iₑ (plane ∘ (Subtype.val : Exterior → Plane)) x)
  rw [mfderiv_comp x (plane.contMDiff.mdifferentiable (by simp) _)
    ((inclusion_smooth f smooth_f side_f reg_f).mdifferentiable (by simp) _)]
  exact (plane_diff x.val).injective.comp (inclusion_differential_injective f smooth_f side_f reg_f x)

lemma closed : Topology.IsClosedEmbedding pos :=
  plane.toHomeomorph.isClosedEmbedding.comp
    (isClosed_le continuous_const smooth_f.continuous).isClosedEmbedding_subtypeVal

lemma unit_le (x : Exterior) : 1 ≤ ‖pos x‖ := (test_nonneg _).mp x.property

lemma image_pos : range pos = {v : V | 1 ≤ ‖v‖} := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact unit_le x
  intro hv
  have hf : 0 ≤ f (plane.symm v) := by
    rw [f,Function.comp_apply,plane.apply_symm_apply]
    exact (test_nonneg v).mpr hv
  exact ⟨⟨plane.symm v,hf⟩,plane.apply_symm_apply v⟩

lemma bd (x : Exterior) : (I₃).IsBoundaryPoint x ↔ ‖pos x‖ = 1 :=
  (isBoundaryPoint_iff f smooth_f side_f reg_f x).trans (test_zero _)

lemma compact_bd : IsCompact ((I₃).boundary Exterior) := by
  have he : (I₃).boundary Exterior = pos ⁻¹' sphere 0 1 := by
    ext x
    rw [mem_preimage,mem_sphere,dist_zero_right]
    exact bd x
  rw [he]
  exact closed.isProperMap.isCompact_preimage (isCompact_sphere _ _)

end Solid

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
