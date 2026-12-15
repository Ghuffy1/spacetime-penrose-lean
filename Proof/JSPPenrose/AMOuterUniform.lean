import JSPPenrose.AMOuterBernsteinTest
import JSPPenrose.AMOuterRatedChain

/-! Local C∞ estimates for a sequence from the scale-invariant differentiated equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T U : Set SpatialPoint} {φ : ℕ → ℕ} {A : CoeffSeq} {M r R c : ℝ}

def cutoff (R : ℝ) : Field := fun y => R^2 - ‖y‖^2

theorem cutoff_germ (R : ℝ) (p : SpatialPoint) : Germ (cutoff R) p :=
  Eventually.of_forall fun _ => contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)

theorem cutoff_rated (S : Scale) (h : ∀ᶠ n in atTop, x n ∈ closedBall 0 R) :
    Rated S x 2 2 (fun _ => cutoff R) := by
  have hh (i : I) := Rated.coordinate (S:=S) (q:=2) (k:=2) i (isCompact_closedBall 0 R) h
  refine ((Rated.fixed S x 2 2 (R^2)).sub
    (Rated.sum fun i => (hh i).pow 2)).congr ?_
  exact Eventually.of_forall fun n => Eventually.of_forall fun z => by
    simp [cutoff,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem cutoff_mem (hR : 0 < R) {p : SpatialPoint} :
    0 < cutoff R p ↔ p ∈ ball 0 R := by
  rw [cutoff,sub_pos,mem_ball,dist_zero_right]
  exact sq_lt_sq₀ (norm_nonneg _) hR.le

theorem cutoff_le (hR : 0 < R) (h1 : R ≤ 1) {p : SpatialPoint}
    (hp : p ∈ closedBall 0 R) : 0 ≤ cutoff R p ∧ cutoff R p ≤ 1 := by
  rw [mem_closedBall,dist_zero_right] at hp
  have ht := pow_le_pow_left₀ hR.le h1 2
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hp 2),
    (sub_le_self _ (sq_nonneg _)).trans (by simpa only [one_pow] using ht)⟩

theorem ratio_witness {f : Field} {K : ℝ} (hR : 0 < R) (h1 : R ≤ 1)
    (hf : ∀ y ∈ closedBall 0 R, Germ f y) (hK : 0 ≤ K)
    (hd : ∀ y ∈ closedBall 0 R, 1 ≤ M - energy (table k f) y)
    (hx : ∃ y ∈ closedBall 0 R, K < ratio (cutoff R) M (table k f) y) :
    ∃ y ∈ ball 0 R, IsLocalMax (ratio (cutoff R) M (table k f)) y ∧
      K < cutoff R y ^ 2 * energy (der (table k f)) y ∧
      K < energy (der (table k f)) y := by
  obtain ⟨z,hz,hz'⟩ := hx
  have hc : ContinuousOn (ratio (cutoff R) M (table k f)) (closedBall 0 R) := by
    intro y hy
    have hg := table_germ k (hf y hy)
    exact ((((cutoff_germ _ _).smooth.continuousAt.pow 2).mul
      (energy_germ (der_germ hg)).smooth.continuousAt).div
        (continuousAt_const.sub (energy_germ hg).smooth.continuousAt)
        (zero_lt_one.trans_le (hd y hy)).ne').continuousWithinAt
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨z,hz⟩ hc
  have hn := hz'.trans_le (hm hz)
  have hw := (lt_div_iff₀ (zero_lt_one.trans_le (hd y hy))).mp hn
  have hu := (le_mul_of_one_le_right hK (hd y hy)).trans_lt hw
  have hp := cutoff_le hR h1 hy
  have hpos : 0 < cutoff R y := by
    refine hp.1.lt_of_ne fun he => ?_
    rw [← he,zero_pow two_ne_zero,zero_mul] at hu
    exact hu.not_ge hK
  have hb := (cutoff_mem hR).mp hpos
  exact ⟨y,hb,hm.isLocalMax (closedBall_mem_nhds_of_mem hb),hu,
    hu.trans_le (mul_le_of_le_one_left (energy_nn _ _) (pow_le_one₀ hp.1 hp.2))⟩

theorem ratio_bound (h : Admissible F (closedBall 0 R) c) (hc : 0 < c)
    (hR : 0 < R) (h1 : R ≤ 1)
    (hr : ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 R, Germ (F n) y)
    (hu : Uniform F (q+2) (closedBall 0 R))
    (hd : ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 R,
      1 ≤ M - energy (table (q+2) (F n)) y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ y ∈ closedBall 0 R,
      ratio (cutoff R) M (table (q+2) (F n)) y ≤ K := by
  by_contra hno
  have hbad (n : ℕ) : ∃ j ≥ n, ∃ y ∈ ball 0 R,
      IsLocalMax (ratio (cutoff R) M (table (q+2) (F j))) y ∧
      (n:ℝ) < cutoff R y^2 * energy (der (table (q+2) (F j))) y ∧
      (n:ℝ) < energy (der (table (q+2) (F j))) y := by
    have hh : ∃ᶠ j in atTop, ∃ y ∈ closedBall 0 R,
        (n:ℝ) < ratio (cutoff R) M (table (q+2) (F j)) y := by
      rw [Filter.Frequently]
      exact fun hn => hno ⟨n,by positivity,hn.mono fun j hj y hy =>
        le_of_not_gt fun h' => hj ⟨y,hy,h'⟩⟩
    obtain ⟨j,hj,hj',hr',hd'⟩ := (hh.and_eventually ((eventually_ge_atTop n).and
      (hr.and hd))).exists
    exact ⟨j,hj',ratio_witness hR h1 hr' (by positivity) hd' hj⟩
  choose φ hp x hx hm hy he using hbad
  have hφ := tendsto_atTop_mono hp tendsto_id
  have ht : ∀ᶠ n in atTop, x n ∈ closedBall 0 R :=
    Eventually.of_forall fun n => ball_subset_closedBall (hx n)
  exact no_blowup h hc hφ ht
    (((hφ.eventually hr).and ht).mono fun _ hn => hn.1 _ hn.2) hu
    (fun S => cutoff_rated S ht) (Eventually.of_forall fun n => (cutoff_mem hR).mpr (hx n))
    (((hφ.eventually hd).and ht).mono fun _ hn => hn.1 _ hn.2) (Eventually.of_forall hm)
    (tendsto_atTop_mono (fun n => (he n).le) tendsto_natCast_atTop_atTop)
    (tendsto_atTop_mono (fun n => (hy n).le) tendsto_natCast_atTop_atTop)

end Higher

end JSPPenrose.AMOuter.Curvature
