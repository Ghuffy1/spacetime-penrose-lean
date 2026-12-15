import JSPPenrose.AMOuterPinParallel

/-! Every neighboring level is trapped in a uniform thin tube around the selected panel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets
variable {p : SpatialPoint} {x y : ℕ → SpatialPoint}
    {e l : I} {r R s M : ℝ} {a b : Field} {A C F : Seq}
    {ν h η : ℕ → ℝ} {D : Background} {i : ℕ → ℕ}

theorem side_subsequence (a b : ℕ → ℝ) (hb : ∀ n, a n < |b n|) :
    ∃ (s : ℝ) (φ : ℕ → ℕ), |s| = 1 ∧ StrictMono φ ∧ ∀ n, a (φ n) < s*b (φ n) := by
  by_cases H : ∃ᶠ n in atTop, a n < b n
  · obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop H
    exact ⟨1,φ,abs_one,hφ,fun n => by rw [one_mul]; exact h n⟩
  have hh : ∀ᶠ n in atTop, a n < -b n := by
    filter_upwards [not_frequently.mp H] with n hn
    rcases lt_abs.mp (hb n) with h|h
    · exact (hn h).elim
    · linarith only [h]
  obtain ⟨φ,hφ,h⟩ := extraction_of_eventually_atTop hh
  exact ⟨-1,φ,by norm_num,hφ,fun n => by rw [neg_one_mul]; exact h n⟩

theorem approaching {Q : ℕ → SpatialPoint → Prop}
    (h : ¬ ∃ R > 0, ∀ᶠ n in atTop, ∀ y ∈ ball p R, Q n y) :
    ∃ (j : ℕ → ℕ) (y : ℕ → SpatialPoint), Tendsto j atTop atTop ∧ Tendsto y atTop (𝓝 p) ∧
      ∀ n, ¬ Q (j n) (y n) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have he : Lim ε 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  have H (n : ℕ) : ∃ j ≥ n, ∃ z ∈ ball p (ε n), ¬ Q j z := by
    by_contra! hh
    exact h ⟨ε n,by unfold ε; positivity,(eventually_ge_atTop n).mono fun j hj => hh j hj⟩
  choose j hj y hy h' using H
  exact ⟨j,y,tendsto_atTop_mono hj tendsto_id,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.mp (hy n)).le) he),h'⟩

theorem Net.tube (H : Net D p F ν h η M) (ht : Panels (levels F h 1) p)
    (P : Panel p (levels F h 0) i e r A a) (hi : Tendsto i atTop atTop) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ y ∈ ball p R, y ∈ levels F h 1 (i n) →
      |A n y| ≤ 100 * η (i n) := by
  by_contra hh
  obtain ⟨j,y,hj,hy,hbad⟩ := approaching hh
  have hb (n : ℕ) := not_imp.mp (hbad n)
  obtain ⟨s,φ,hs,hφ,hg⟩ := side_subsequence (fun n => 100 * η (i (j n)))
    (fun n => A (j n) (y n)) (fun n => lt_of_not_ge (hb n).2)
  have hφ' := hφ.tendsto_atTop
  obtain ⟨k,hk,l,R,C,b,Q,h0⟩ := ht ((hi.comp hj).comp hφ') (hy.comp hφ')
    (fun n => (hb (φ n)).1)
  have hk' := hk.tendsto_atTop
  exact H.no_gap (P.subseq ((hj.comp hφ').comp hk')) Q (((hi.comp hj).comp hφ').comp hk')
    ((hy.comp hφ').comp hk') h0 hs (Eventually.of_forall fun n => hg (k n))

end Pinning

end JSPPenrose.AMOuter.Curvature
