import JSPPenrose.JetOrder

/-! Assembly of scalar first jet actions into a finite system. -/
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


open scoped Instances
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : C(K,E)} {Ω : Set E} {R : ι → (E → ℝ) →ₗ[ℝ] ℝ}

def extract (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (l : F →L[ℝ] ℝ) :
    Fibre E F →L[ℝ] Fibre E ℝ :=
  (l.comp (fst ℝ F (E →L[ℝ] F))).prod
    ((compL ℝ E F ℝ l).comp (snd ℝ F (E →L[ℝ] F)))

def Action.pull {S : (E → ℝ) → ℝ} (A : Action p S) (l : F →L[ℝ] ℝ) :
    Action p (fun f => S (fun x => l (f x))) where
  L := A.L.comp ((extract E l).compLeftContinuous ℝ K)
  spec := by
    intro f hf
    have hs : ContDiff ℝ ∞ (fun x => l (f x)) := l.contDiff.comp hf
    rw [A.spec hs,comp_apply]
    apply congrArg A.L
    apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · rfl
    · exact (l.hasFDerivAt.comp (p t) (hf.differentiable (by simp) (p t)).hasFDerivAt).fderiv

def component (i : ι) : (ι → ℝ) →L[ℝ] ℝ := proj i

def assemble (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (f : E → ι → ℝ) :=
  ∑ i, R i (fun y => f y i)

def joint (A : ∀ i, Action p (R i)) : Action p (assemble R) where
  L := ∑ i, ((A i).pull (component i)).L
  spec := by
    intro f hf
    rw [assemble,_root_.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => ((A i).pull (component i)).spec hf)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma assembly_single [DecidableEq ι] (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (g : E → ℝ) (i : ι) :
    assemble R (fun y => g y • Pi.single i (1:ℝ)) = R i g := by
  unfold assemble
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
    exact map_zero (R j)
  · simp

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
