import JSPPenrose.NullSlabLimit
import JSPPenrose.EndJetForms

/-! Directional derivatives of the moment correction. -/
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

def entry (K : 𝕂) (a b x : E) := K x a b
def linear (a x : E) := ⟪a,x⟫

lemma entry_reg (h : ContDiff ℝ ∞ K) (a b : E) : ContDiff ℝ ∞ (entry K a b) :=
  (h.clm_apply contDiff_const).clm_apply contDiff_const

lemma linear_reg (a : E) : ContDiff ℝ ∞ (linear a) := (innerSL ℝ a).contDiff

lemma along_entry (h : ContDiff ℝ ∞ K) (a b c x : E) :
    along a (entry K b c) x = D K x a b c := by
  have hd := h.differentiable (by simp) x
  unfold along entry
  rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const b)) (differentiableAt_const c),
    fderiv_clm_apply hd (differentiableAt_const b)]
  simp

lemma along_linear (a b x : E) : along a (linear b) x = ⟪b,a⟫ := by
  change D (innerSL ℝ b) x a = _
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma along_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a x : E) :
    along a (fun z => f z * g z) x = along a f x * g x + f x * along a g x := by
  unfold along
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

lemma along_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a x : E) :
    along a (fun z => f z - g z) x = along a f x - along a g x := by
  unfold along
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma along_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a x : E) :
    along a (fun z => f z + g z) x = along a f x + along a g x := by
  unfold along
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma commute (hf : ContDiff ℝ ∞ f) (a b x : E) :
    along a (along b f) x = along b (along a f) x := by
  have hd := (hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  unfold along
  rw [fderiv_clm_apply hd (differentiableAt_const _),fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
