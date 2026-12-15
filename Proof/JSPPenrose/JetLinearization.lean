import JSPPenrose.JetOrder

/-! A linear choice of extension of the derivative from smooth tests. Only its restriction to smooth tests enters the system. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


def testFunctions (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {g | ContDiff ℝ ∞ g}
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : E => (0:ℝ))
    exact contDiff_const
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => c • f x)
    exact hf.const_smul c

def differential (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    testFunctions E →ₗ[ℝ] (E → E →L[ℝ] ℝ) where
  toFun g := D g.val
  map_add' := by
    intro f g
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hg : ContDiff ℝ ∞ g.val := g.property
    funext y
    exact ((hf.differentiable (by simp) y).hasFDerivAt.add
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv
  map_smul' := by
    intro c f
    have hf : ContDiff ℝ ∞ f.val := f.property
    funext y
    exact ((hf.differentiable (by simp) y).hasFDerivAt.const_smul c).fderiv

def derivL (v : E) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun g y := (differential E).exists_extend.choose g y v
  map_add' := by intros;funext;simp [map_add]
  map_smul' := by intros;funext;simp [map_smul]

lemma derivL_apply (v : E) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
    derivL v g = fun y => D g y v := by
  have he : (differential E).exists_extend.choose g = D g :=
    DFunLike.congr_fun (differential E).exists_extend.choose_spec (⟨g,hg⟩ : testFunctions E)
  funext y
  exact DFunLike.congr_fun (congrFun he y) v

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
