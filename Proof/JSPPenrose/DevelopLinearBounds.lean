import JSPPenrose.DevelopDifferentiate

/-! Coercivity of the target metric gives an operator norm bound for the first differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def euclidean (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Form E := innerSL ℝ

lemma form_le (G : Form E) (v : E) : G v v ≤ ‖G‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖G v v‖ := Real.le_norm_self _
    _ ≤ ‖G v‖ * ‖v‖ := (G v).le_opNorm v
    _ ≤ ‖G‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (G.le_opNorm v) (norm_nonneg v)
    _ = _ := by ring

lemma form_lower {B : Form E} (hb : ‖euclidean E - B‖ ≤ (1:ℝ)/2) (u : E) :
    ‖u‖^2 ≤ 2 * B u u := by
  have h := (form_le (euclidean E - B) u).trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  rw [sub_apply,sub_apply,show euclidean E u u = ‖u‖^2 from real_inner_self_eq_norm_sq u] at h
  linarith

lemma lin_control {G B : Form E} {A : Lin E} (he : Preserves G B A)
    (hb : ‖euclidean E - B‖ ≤ (1:ℝ)/2) : ‖A‖ ≤ Real.sqrt (2 * ‖G‖) := by
  refine A.opNorm_le_bound (by positivity) fun v => ?_
  have h := form_lower hb (A v)
  rw [← he v v] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact h.trans (by gcongr; exact form_le G v)

lemma lin_eventual {I : Type*} {l : Filter I} {g b : I → Form E} {a : I → Lin E}
    {G : Form E} (hg : Tendsto g l (𝓝 G)) (hb : Tendsto b l (𝓝 (euclidean E)))
    (he : ∀ᶠ i in l, Preserves (g i) (b i) (a i)) :
    ∃ C, 0 < C ∧ ∀ᶠ i in l, ‖a i‖ ≤ C := by
  have ht := (hg.norm.const_mul 2).sqrt
  refine ⟨Real.sqrt (2 * ‖G‖) + 1, by positivity,?_⟩
  filter_upwards [he,ht.eventually_le_const (lt_add_one _),
    Metric.tendsto_nhds.mp hb (1/2) (by norm_num)] with i hi hu hd
  refine (lin_control hi ?_).trans hu
  rw [← dist_eq_norm,dist_comm]
  exact hd.le

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
