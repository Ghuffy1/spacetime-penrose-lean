import JSPPenrose.SeamDivision
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Normal jets of a smooth function on a closed linear half-space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow.Face.Jets
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Face E) {f g : E → F} {x : E}


def half : Set E := {x | 0 ≤ A.t x}
def proj : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.t.smulRight A.e
def normal (f : E → F) (x : E) := fderivWithin ℝ f (half A) x A.e
def jet (f : E → F) (n : ℕ) := (normal A)^[n] f
def Flat (f : E → F) : Prop := ∀ n : ℕ, ∀ x : E, A.t x = 0 → jet A f n x = 0

lemma conv : Convex ℝ (half A) := convex_halfSpace_ge A.t.isLinear 0

lemma interior_ne : (interior (half A)).Nonempty := by
  have h : 0 < A.t A.e := by rw [A.unit]; exact one_pos
  exact ⟨A.e,mem_interior_iff_mem_nhds.mpr
    ((A.t.continuous.continuousAt.eventually_const_lt h).mono (fun _ hz => hz.le))⟩

lemma unique : UniqueDiffOn ℝ (half A) := uniqueDiffOn_convex (conv A) (interior_ne A)

lemma close (hx : x ∈ half A) : x ∈ closure (interior (half A)) := by
  rw [(conv A).closure_interior_eq_closure_of_nonempty_interior (interior_ne A)]
  exact subset_closure hx

lemma on (hx : A.t x = 0) : x ∈ half A := hx.ge

lemma proj_eq (x : E) : proj A x = x - A.t x • A.e := rfl

lemma proj_zero (x : E) : A.t (proj A x) = 0 := by simp [proj_eq,A.unit]

lemma proj_mem (x : E) : proj A x ∈ half A := on A (proj_zero A x)

lemma proj_fix (hx : A.t x = 0) : proj A x = x := by simp [proj_eq,hx]

lemma derivative_smooth (hf : ContDiffOn ℝ ∞ f (half A)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ f (half A)) (half A) :=
  hf.fderivWithin (unique A) (by simp)

lemma normal_smooth (hf : ContDiffOn ℝ ∞ f (half A)) :
    ContDiffOn ℝ ∞ (normal A f) (half A) :=
  (derivative_smooth A hf).clm_apply contDiffOn_const

lemma jet_zero (f : E → F) : jet A f 0 = f := rfl

lemma jet_succ (f : E → F) (n : ℕ) : jet A f (n+1) = normal A (jet A f n) :=
  Function.iterate_succ_apply' _ _ _

lemma jet_next (f : E → F) (n : ℕ) : jet A f (n+1) = jet A (normal A f) n :=
  Function.iterate_succ_apply _ _ _

lemma jet_smooth (hf : ContDiffOn ℝ ∞ f (half A)) (n : ℕ) :
    ContDiffOn ℝ ∞ (jet A f n) (half A) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [jet_succ]; exact normal_smooth A ih

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
