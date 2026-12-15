import JSPPenrose.CutFamily

/-! A continuous weight strictly orders distinct nested scalar cuts without assuming that their volumes are finite. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


open Filter Topology

namespace Index

variable {s t : family d W}


lemma mass_eq (t : family d W) (n : ℕ) :
    ‖t.val n‖ = ∫ x in W n, flag (set t) x ∂d.volume := by
  have he := congrFun (eq_record t) n
  rw [← he,record,L1.norm_of_fun_eq_integral_norm]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    Real.norm_of_nonneg (flag_unit _ x).1)

def term (n : ℕ) (t : family d W) : ℝ :=
  (1/2:ℝ)^n * (‖t.val n‖ / (‖t.val n‖ + 1))

def score (t : family d W) := ∑' n, term n t

lemma term_bound (n : ℕ) (t : family d W) :
    ‖term n t‖ ≤ (1/2:ℝ)^n := by
  unfold term
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))

lemma score_continuous (d : SmoothInitialData X) (W : CompactExhaustion X) :
    Continuous (score (d:=d) (W:=W)) := by
  refine continuous_tsum (f:=fun n => term n) ?_
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) term_bound
  intro n
  have hc : Continuous (fun t : family d W => ‖t.val n‖) :=
    ((continuous_apply n).comp continuous_subtype_val).norm
  have hn (t : family d W) : ‖t.val n‖ + 1 ≠ 0 := (add_pos_of_nonneg_of_pos
    (norm_nonneg _) one_pos).ne'
  exact continuous_const.mul (hc.div (hc.add continuous_const) hn)

lemma summable_term (t : family d W) : Summable (fun n => term n t) :=
  Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun n => term_bound n t)

lemma distance_eq (h : ∀ᵐ x ∂d.volume, flag (set s) x ≤ flag (set t) x) (n : ℕ) :
    dist (t.val n) (s.val n) = ‖t.val n‖ - ‖s.val n‖ := by
  rw [mass_eq,mass_eq,← integral_sub (integrable_flag d (W.isCompact n) (meas t))
    (integrable_flag d (W.isCompact n) (meas s))]
  conv_lhs => rw [← congrFun (eq_record t) n,← congrFun (eq_record s) n,record_distance]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with y hy
  exact abs_of_nonneg (sub_nonneg.mpr hy)

theorem score_strict (h : ∀ᵐ x ∂d.volume, flag (set s) x ≤ flag (set t) x)
    (hne : s ≠ t) : score s < score t := by
  have hm (n : ℕ) : ‖s.val n‖ ≤ ‖t.val n‖ :=
    sub_nonneg.mp (by rw [← distance_eq h n]; exact dist_nonneg)
  obtain ⟨k,hk⟩ : ∃ k, s.val k ≠ t.val k := by
    by_contra! ha
    exact hne (Subtype.ext (funext ha))
  have hlt : ‖s.val k‖ < ‖t.val k‖ := by
    have ha := dist_pos.mpr (Ne.symm hk)
    rwa [distance_eq h k,sub_pos] at ha
  refine (summable_term s).tsum_lt_tsum (i:=k) ?_ ?_ (summable_term t)
  · intro n
    unfold term
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm n]
  unfold term
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hlt]

end Index


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
