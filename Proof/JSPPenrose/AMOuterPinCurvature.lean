import JSPPenrose.AMOuterPinSequence

/-! Uniform curvature on a normalized chart for all sufficiently small pinning tensors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

theorem uniform_curvature {D : Background} {p : SpatialPoint} {ε : ℝ} (hε : 0 < ε)
    (HD : Normalized D p) {U : Set SpatialPoint} (hU : U ∈ 𝓝 p) (K : ℝ) :
    ∃ (δ C : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ ε ∧ 0 < C ∧ ∀ (B : I → I → Field) (f : Field) (ν m : ℝ),
      (∀ i j, ∀ z ∈ U, Germ (B i j) z) →
      (∀ i j, ∀ w : List I, w.length ≤ k → ∀ z ∈ U, |part w (B i j) z| ≤ δ) →
      OnBall {D with K := B} p K (2 * δ) f ν m → m ≤ δ →
        ∀ x ∈ ball p δ, origCurv f x + origGrad f x ≤ C := by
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
  choose B f ν m hreg hjet hb hm z hz hs using fun n =>
    H (e n) (threshold (R n) (e n)) n (hp n) (hl n) (hc n)
  have hml : Lim m 0 := squeeze_zero (fun n => (hb n).mass.le) hm he
  have hx (n : ℕ) : z n ∈ ball p (R n / 2) := by
    rw [show R n / 2 = e n by unfold R; ring]
    exact hz n
  let Ξ : Family := fun i j n => B n i j
  have hk : Null U Ξ := Null.of_damped (fun i j n => hreg n i j) he
    (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id) hjet
  exact no_blowup (K:=K) (f:=f) (ν:=ν) (m:=m) HD hk hU hb hR hr he hp hml hx hs

end Pinning

end JSPPenrose.AMOuter.Curvature
