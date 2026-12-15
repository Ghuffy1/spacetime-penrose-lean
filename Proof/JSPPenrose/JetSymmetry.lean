import JSPPenrose.JetDifferentiate
import JSPPenrose.JetLocalSystem

/-! The differentiated symmetric shift equation controls every second component derivative. -/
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

variable {a : E} {g h : E → ℝ} {U V W : (E → ℝ) → ℝ} {c : ℝ}

variable {T : Option κ → (E → ℝ) →ₗ[ℝ] ℝ}


def SymmetricLaw (e : κ → E) (T : Option κ → (E → ℝ) →ₗ[ℝ] ℝ) (a : E) (Ω : Set E) : Prop :=
  ∀ i j, Lower T a Ω (fun g =>
    T (some i) (diff (e j) g) + T (some j) (diff (e i) g))

def HessianLaw (e : κ → E) (T : Option κ → (E → ℝ) →ₗ[ℝ] ℝ) (a : E) (Ω : Set E) : Prop :=
  ∀ j k, Lower (lift e T) a Ω (fun g => T none (diff (e j) (diff (e k) g)))

lemma SymmetricLaw.all_second (h : SymmetricLaw e T a Ω) (i j k : κ) :
    Lower (lift e T) a Ω (fun g => T (some i) (diff (e j) (diff (e k) g))) := by
  have ha := (h i j).differentiate e k
  have hb := (h i k).differentiate e j
  have hc := (h j k).differentiate e i
  apply (((ha.add hb).sub hc).scale (1/2)).congr
  refine Eventually.of_forall fun r g hg => ?_
  rw [diff_comm (e k) (e j) hg.reg,diff_comm (e k) (e i) hg.reg,diff_comm (e j) (e i) hg.reg]
  ring

lemma first_law (h : SymmetricLaw e T a Ω) (H : HessianLaw e T a Ω)
    (i : Option κ × Option κ) (k : κ) :
    Lower (lift e T) a Ω (fun g => lift e T i (fun y => D g y (e k))) := by
  rcases i with ⟨i,_ | j⟩
  · apply (Lower.entry (lift e T) a Ω (i,some k)).congr
    exact Eventually.of_forall fun r g hg => lift_some hg.reg e T i k
  · have hu : Lower (lift e T) a Ω (fun g => T i (diff (e j) (diff (e k) g))) := by
      cases i with
      | none => exact H j k
      | some l => exact h.all_second l j k
    apply hu.congr
    exact Eventually.of_forall fun r g hg => (lift_some (diff_reg (e k) hg.reg) e T i j).symm

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem symmetric_regularity (A : ∀ i, ValueAction p (T i)) (h : SymmetricLaw e T a Ω)
    (H : HessianLaw e T a Ω) (he : ∀ v, (∑ k, l k v • e k) = v)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (ha : a ∈ closure Ω) :
    SmoothActions T a Ω := by
  obtain ⟨r,hr,hg⟩ := local_system (lifted e A) (first_law h H) he ho hc ha
  exact ⟨r,hr,fun i => hg (i,none)⟩

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
