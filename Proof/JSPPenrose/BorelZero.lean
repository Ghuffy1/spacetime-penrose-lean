import JSPPenrose.BorelFlat

/-! Extension by zero of a smooth function with flat normal jet along the boundary. -/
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


def outside (f : E → F) (x : E) := if 0 ≤ A.t x then f x else 0

omit [NormedSpace ℝ F] in
lemma outside_eq (f : E → F) (hx : x ∈ half A) : outside A f x = f x := ite_eq_left hx

lemma outside_zero (h : Flat A f) (hx : A.t x ≤ 0) : outside A f x = 0 := by
  rcases hx.eq_or_lt with e|e
  · exact (outside_eq A f (on A e)).trans (h 0 x e)
  exact ite_eq_right e.not_ge

lemma outside_derivative (hf : ContDiffOn ℝ ∞ f (half A)) (h : Flat A f) (x : E) :
    HasFDerivAt (outside A f) (outside A (fderivWithin ℝ f (half A)) x) x := by
  have hp (hx : 0 ≤ A.t x) :
      HasFDerivWithinAt (outside A f) (outside A (fderivWithin ℝ f (half A)) x) (half A) x := by
    rw [outside_eq A _ (show x ∈ half A from hx)]
    exact (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt.congr'
      (fun _ hz => outside_eq A _ hz) hx
  have hn (hx : A.t x ≤ 0) :
      HasFDerivWithinAt (outside A f) (outside A (fderivWithin ℝ f (half A)) x)
        {y | A.t y ≤ 0} x := by
    rw [outside_zero A (flat_derivative A hf h) hx]
    exact (hasFDerivWithinAt_const (0 : F) x _).congr' (fun _ hz => outside_zero A h hz) hx
  rcases lt_trichotomy (A.t x) 0 with ht|ht|ht
  · exact (hn ht.le).hasFDerivAt
      ((A.t.continuous.continuousAt.eventually_lt_const ht).mono fun _ hy => hy.le)
  · have he : half A ∪ {y | A.t y ≤ 0} = univ := eq_univ_of_forall fun y => le_total 0 (A.t y)
    have hh := (hp ht.ge).union (hn ht.le)
    rwa [he,hasFDerivWithinAt_univ] at hh
  exact (hp ht.le).hasFDerivAt
    ((A.t.continuous.continuousAt.eventually_const_lt ht).mono fun _ hy => hy.le)

theorem outside_smooth (hf : ContDiffOn ℝ ∞ f (half A)) (h : Flat A f) :
    ContDiff ℝ ∞ (outside A f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (outside_derivative A hf h x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,ih (derivative_smooth A hf) (flat_derivative A hf h),outside_derivative A hf h⟩

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
