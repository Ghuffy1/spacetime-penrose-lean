import JSPPenrose.CollarSqueeze

/-! Control of the image of a finite collar under the compression, including its new inner face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


structure StripMap (B d κ : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤:ℕ∞) g
  increasing : StrictMono g
  moves : 0 < g (-B)
  right : ∀ x, d ≤ x → g x = x
  bound : ∀ x, deriv g x ∈ Ioc (0:ℝ) 1
  slow : ∀ x, x ≤ 0 → deriv g x ≤ κ

variable {d a B κ : ℝ} {g : ℝ → ℝ}

theorem StripMap.range (h : StripMap B d κ g) {x : ℝ} (hl : -B ≤ x) (hr : x ≤ d) :
    g x ∈ Ioc (0:ℝ) d :=
  ⟨h.moves.trans_le (h.increasing.monotone hl),
    (h.increasing.monotone hr).trans_eq (h.right d le_rfl)⟩

theorem squeeze_moves (hB : 0 < B) (hd : 0 < d) (ha : a ≤ 1/2) (hab : a*B < d/4) :
    0 < squeeze d a (-B) := by
  have h : EqOn (collarStep d) (fun _ => 1) (uIcc (-B) (d/2)) := by
    rw [uIcc_of_le (by linarith : -B ≤ d/2)]
    exact fun _ ht => collarStep_left hd ht.2
  have hc := (collarStep_smooth d).continuous
  have hv : 0 ≤ ∫ x in d/2..d, collarStep d x :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => (collarStep_range d t).1
  rw [squeeze,intervalIntegral.integral_symm,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-B) (d/2)) (hc.intervalIntegrable (d/2) d),
    intervalIntegral.integral_congr h,intervalIntegral.integral_const,smul_eq_mul]
  nlinarith only [hab,mul_nonneg (show 0 ≤ 1-a by linarith) hv,
    mul_le_mul_of_nonneg_right ha hd.le]

theorem strip_map_exists (hB : 0 < B) (hd : 0 < d) (hk : 0 < κ) :
    ∃ g, StripMap B d κ g := by
  obtain ⟨a,ha,hu⟩ := exists_between (lt_min hk
    (lt_min (by norm_num : (0:ℝ)<1/2) (by positivity : 0 < d/4/B)))
  obtain ⟨hak,hau⟩ := lt_min_iff.mp hu
  obtain ⟨ha',hab⟩ := lt_min_iff.mp hau
  have hb := squeeze_bounds ha (by linarith only [ha'])
  exact ⟨squeeze d a,squeeze_smooth _ _,strictMono_of_deriv_pos fun x => (hb d x).1,
    squeeze_moves hB hd ha'.le ((lt_div_iff₀ hB).mp hab),fun _ hx => squeeze_right hd hx,
    hb d,fun x hx => (squeeze_left hd a (hx.trans (half_pos hd).le)).trans_le hak.le⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
