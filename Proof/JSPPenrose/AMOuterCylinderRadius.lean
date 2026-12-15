import JSPPenrose.AMOuterCylinderEstimate

/-! A quantitative curvature radius for capillary strips. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

theorem cylinder_radius {D : Background} {p : SpatialPoint} {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε ≤ 1/2) (HD : Normalized D p) (K : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < C ∧ ∀ (f : Field) (ν m a : ℝ),
      OnCylinder D p K (2 * δ) a f ν m → m ≤ δ →
        ∀ x ∈ ball p δ, |f x-a| ≤ 1 → origCurv f x + origGrad f x ≤ C := by
  by_contra! H
  let e : ℕ → ℝ := fun n => ε * (1 / ((n:ℝ) + 1))
  let R : ℕ → ℝ := fun n => 2 * e n
  have he : Lim e 0 := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  have hl (n : ℕ) : e n ≤ ε := by
    exact mul_le_of_le_one_right hε.le (by rw [div_le_iff₀ (by positivity)]; simp)
  have hr (n : ℕ) : 0 < R n := mul_pos (by norm_num) (hp n)
  have hR : Lim R 0 := by
    have hu := he.const_mul (2:ℝ)
    rw [mul_zero] at hu
    exact hu
  have hc (n : ℕ) : 0 < threshold (R n) (e n) := by
    have h1 := ceil_pos (e n)
    have h2 := floor_pos (e n)
    have h3 := hr n
    have h4 := hp n
    unfold threshold
    positivity
  choose f ν m a hb hm z hz ha hs using fun n =>
    H (e n) (threshold (R n) (e n)) (hp n) (hl n) (hc n)
  have hml : Lim m 0 := squeeze_zero (fun n => (hb n).mass.le) hm he
  have hx (n : ℕ) : z n ∈ ball p (R n / 2) := by
    rw [show R n / 2 = e n by unfold R; ring]
    exact hz n
  have hR1 (n : ℕ) : R n ≤ 1 := by unfold R; linarith [hl n]
  exact no_cylinder_peaks (K:=K) (f:=f) (ν:=ν) (m:=m) HD hb hR hr hR1 he hp hml hx ha hs

end JSPPenrose.AMOuter.Curvature
