import JSPPenrose.AMOuterRescaling

/-! Interior graph estimates for the regularized viscous Jang equation in three dimensions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

open Metric

/-- On a chart orthonormal at its centre, a bounded capillary height and capillary
gradient imply a single bound for the Euclidean second fundamental form and
tangential logarithmic angle gradient. Both bounds are uniform as the
capillarity parameter m tends to zero while 0 < ν ≤ m⁵. -/
theorem graph_curvature_estimate {D : Background} {p : SpatialPoint}
    (HD : Normalized D p) (K : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (f : Field) (ν m : ℝ),
      OnBall D p K (2 * δ) f ν m → m ≤ δ →
        ∀ x ∈ ball p δ, origCurv f x + origGrad f x ≤ C := by
  by_contra! H
  let e : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  let R : ℕ → ℝ := fun n => 2 * e n
  have he : Lim e 0 := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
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
  choose f ν m hb hm z hz hs using fun n =>
    H (e n) (threshold (R n) (e n)) (hp n) (hc n)
  have hml : Lim m 0 := squeeze_zero (fun n => (hb n).mass.le) hm he
  have hx (n : ℕ) : z n ∈ ball p (R n / 2) := by
    rw [show R n / 2 = e n by unfold R; ring]
    exact hz n
  exact no_peaks (K:=K) (f:=f) (ν:=ν) (m:=m) HD hb hR hr he hp hml hx hs

end JSPPenrose.AMOuter.Curvature
