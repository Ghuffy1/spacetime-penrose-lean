import JSPPenrose.JetLower
import JSPPenrose.JetLift

/-! Smooth compact test derivatives, symmetry, and product rules for the lifted components. -/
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

def diff (v : E) (g : E → ℝ) (y : E) := D g y v

lemma diff_reg (v : E) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (diff v g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma Test.diff (hg : Test Ω g) (v : E) : Test Ω (diff v g) :=
  ⟨diff_reg v hg.reg,hg.compact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_apply_subset ℝ v),(tsupport_fderiv_apply_subset ℝ v).trans hg.supp⟩

lemma diff_mul (v : E) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    diff v (fun y => g y * h y) = fun y => diff v g y * h y + g y * diff v h y := by
  funext y
  simp only [diff]
  change D (g * h) y v = _
  rw [fderiv_mul (hg.differentiable (by simp) y) (hh.differentiable (by simp) y)]
  simp [mul_comm,add_comm]

lemma diff_comm (v w : E) (hg : ContDiff ℝ ∞ g) :
    diff v (diff w g) = diff w (diff v g) := by
  funext y
  have hd := (hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).differentiable
    (by simp) y
  unfold diff
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hg.contDiffAt.isSymmSndFDerivAt (x := y) (by simp) v w

lemma Lower.zero : Lower R a Ω (fun _ => 0) := by
  refine Eventually.of_forall fun r => ⟨fun _ _ => 0,fun i => contDiff_const,?_⟩
  intro g _
  symm
  apply Finset.sum_eq_zero
  intro i _
  simp
  exact map_zero (R i)

lemma Lower.sum {α : Type*} (s : Finset α) {f : α → (E → ℝ) → ℝ}
    (h : ∀ i ∈ s, Lower R a Ω (f i)) : Lower R a Ω (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lower.zero (R := R) (a := a) (Ω := Ω))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
