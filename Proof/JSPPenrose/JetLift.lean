import JSPPenrose.JetFinite
import JSPPenrose.JetLinearization

/-! The first-jet lift of an order zero system is controlled by compact test jets. -/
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

variable {e : κ → E} {l : κ → E →L[ℝ] ℝ} {C : ι → κ → ι → E → ℝ}

variable {i : ι} {j k : κ} {a : E}

structure ValueAction (p : C(K,E)) (L : (E → ℝ) →ₗ[ℝ] ℝ) where
  value : C(K,ℝ) →L[ℝ] ℝ
  spec : ∀ g : E → ℝ, ∀ hg : ContDiff ℝ ∞ g, L g = value (⟨g ∘ p,hg.continuous.comp p.continuous⟩ : C(K,ℝ))

def lift (e : κ → E) (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (i : ι × Option κ) :
    (E → ℝ) →ₗ[ℝ] ℝ :=
  match i.2 with
  | none => R i.1
  | some k => (R i.1).comp (derivL (e k))

omit [Fintype ι] [Fintype κ] in
lemma lift_none (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (e : κ → E) (i : ι) :
    lift e R (i,none) = R i := rfl

omit [Fintype ι] [Fintype κ] in
lemma lift_some {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (e : κ → E)
    (R : ι → (E → ℝ) →ₗ[ℝ] ℝ) (i : ι) (k : κ) :
    lift e R (i,some k) g = R i (fun y => D g y (e k)) := by
  change R i (derivL (e k) g) = _
  rw [derivL_apply _ hg]

def lifted (e : κ → E) (h : ∀ i, ValueAction p (R i)) :
    ∀ i, Action p (lift e R i) := by
  rintro ⟨i,_ | k⟩
  · let l : Fibre E ℝ →L[ℝ] ℝ := fst _ _ _
    refine ⟨(h i).value.comp (l.compLeftContinuous ℝ K),?_⟩
    intro g hg
    exact (h i).spec g hg
  · let l : Fibre E ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (snd _ _ _)
    refine ⟨(h i).value.comp (l.compLeftContinuous ℝ K),?_⟩
    intro g hg
    rw [lift_some hg]
    exact (h i).spec _ ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
