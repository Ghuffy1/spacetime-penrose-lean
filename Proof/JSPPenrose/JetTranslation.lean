import JSPPenrose.JetShort
import JSPPenrose.JetMixed

/-! Transported test functions satisfy the first order equation along constant translations. -/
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


variable {B : E → E →L[ℝ] F →L[ℝ] F} {a : E} (T : Transport B a)
  {f : E → F} {x y v : E} {t : ℝ}

def moved (T : Transport B a) (v : E) (f : E → F) (p : ℝ × E) : F :=
  T.W (p.2 - p.1 • v,p.1 • v) (f (p.2 - p.1 • v))

lemma moved_reg (v : E) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (moved T v f) := by
  unfold moved
  have hw := T.reg
  fun_prop

lemma moved_line (hx : tsupport f ⊆ ball a T.r) (hv : v ∈ ball (0:E) T.r)
    (ht : t ∈ Ioo (0:ℝ) 1) (x : E) :
    HasDerivAt (fun s : ℝ => moved T v f (s,x + s • v))
      (B (x + t • v) v (moved T v f (t,x + t • v))) t := by
  simp only [moved,add_sub_cancel_right]
  by_cases h : x ∈ tsupport f
  · simpa only [map_zero,add_zero] using!
      (T.rule x (hx h) v hv t ht).clm_apply (hasDerivAt_const t (f x))
  · simp only [image_eq_zero_of_notMem_tsupport h,map_zero]
    exact hasDerivAt_const _ _

lemma split_line {u : ℝ × E → F} (hu : ContDiff ℝ ∞ u) (v x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (s,x + s • v))
      (parameter u t 1 (x+t • v) + D (fun z => u (t,z)) (x+t • v) v) t := by
  have ha : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  rw [second_eval hu]
  have he := (hu.differentiable (by simp) (t,x+t • v)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk ha)
  have hv : (1,v) = (1, (0:E)) + ((0:ℝ),v) := by simp
  rw [hv,map_add] at he
  exact he

theorem moved_rule (hf : ContDiff ℝ ∞ f) (hx : tsupport f ⊆ ball a T.r)
    (hv : v ∈ ball (0:E) T.r) (ht : t ∈ Ioo (0:ℝ) 1) :
    parameter (moved T v f) t 1 = fun y =>
      B y v (moved T v f (t,y)) - D (fun z => moved T v f (t,z)) y v := by
  funext y
  apply eq_sub_of_add_eq
  have he := (split_line (moved_reg T v hf) v (y - t • v) t).unique
    (moved_line T hx hv ht (y - t • v))
  simpa only [sub_add_cancel] using he

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
