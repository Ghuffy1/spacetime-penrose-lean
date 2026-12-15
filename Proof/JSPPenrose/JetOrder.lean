import JSPPenrose.JetMixed

/-! Compact first jets control the distribution and allow smooth differentiation under its action. -/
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


abbrev Fibre (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := F × (E →L[ℝ] F)

namespace Instances
scoped instance fibreGroup : NormedAddCommGroup (Fibre E F) := inferInstance
scoped instance fibreSpace : NormedSpace ℝ (Fibre E F) := inferInstance
scoped instance sectionGroup : NormedAddCommGroup C(K, Fibre E F) := inferInstance
scoped instance sectionSpace : NormedSpace ℝ C(K, Fibre E F) := inferInstance
end Instances
open scoped Instances

def readJet (p : C(K,E)) {f : E → F} (hf : ContDiff ℝ ∞ f) : C(K,Fibre E F) :=
  ⟨fun y => (f (p y),D f (p y)), (hf.continuous.comp p.continuous).prodMk
    ((hf.continuous_fderiv (by simp)).comp p.continuous)⟩

structure Action (p : C(K,E)) (S : (E → F) → ℝ) where
  L : C(K,Fibre E F) →L[ℝ] ℝ
  spec : ∀ {f : E → F} (hf : ContDiff ℝ ∞ f), S f = L (readJet p hf)

variable {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S) {u : G × E → F}

include A

omit [CompactSpace K] in
lemma Action.sub {f g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    S (fun y => f y - g y) = S f - S g := by
  rw [A.spec (hf.sub hg), A.spec hf, A.spec hg, ← A.L.map_sub]
  apply congrArg A.L
  ext y
  · rfl
  · change D (f - g) (p y) _ = _
    rw [((hf.differentiable (by simp) (p y)).hasFDerivAt.sub
      (hg.differentiable (by simp) (p y)).hasFDerivAt).fderiv]
    rfl

omit [CompactSpace K] in
lemma Action.smul (c : ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    S (fun y => c • f y) = c * S f := by
  rw [A.spec (hf.const_smul c), A.spec hf, ← smul_eq_mul, ← map_smul]
  apply congrArg A.L
  ext y
  · rfl
  · change D (c • f) (p y) _ = _
    rw [((hf.differentiable (by simp) (p y)).hasFDerivAt.const_smul c).fderiv]
    rfl

omit [CompactSpace K] in
lemma Action.family_eq (hu : ContDiff ℝ ∞ u) :
    (fun g => S (fun y => u (g,y))) = A.L ∘ family p (valueJet_smooth hu).continuous := by
  funext g
  have hs : ContDiff ℝ ∞ (fun y => u (g,y)) := hu.comp (contDiff_const.prodMk contDiff_id)
  rw [A.spec hs]
  apply congrArg A.L
  ext y
  · rfl
  · simp [readJet,family_apply,valueJet,second_eval hu]

theorem Action.regular (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun g => S (fun y => u (g,y))) := by
  rw [A.family_eq hu]
  exact A.L.contDiff.comp (family_smooth p (valueJet_smooth hu))

lemma Action.partial (hu : ContDiff ℝ ∞ u) (g v : G) :
    D (fun x => S (fun y => u (x,y))) g v = S (parameter u g v) := by
  rw [A.family_eq hu, (A.L.hasFDerivAt.comp g
    (family_deriv p (valueJet_smooth hu) g)).fderiv,comp_apply,
    A.spec (parameter_smooth_test hu g v)]
  apply congrArg A.L
  ext y
  · simp [switch_apply, family_apply, mixed hu,readJet]
  · simp [switch_apply, family_apply, mixed hu,readJet]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
