import JSPPenrose.TraceProjectionLimit

/-! Pass the signed trace inequality to zero axial regularization and zero lapse ratio. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

attribute [local irreducible] tangentialValue covSquare

theorem tangential_le_limit {G K H : ℕ → CovariantTensor} {v : ℕ → CartesianPoint}
    {g k h : CovariantTensor} {w : CartesianPoint} {u a d r : ℕ → ℝ} {t A D : ℝ}
    (hg : Tendsto G atTop (𝓝 g)) (hv : Tendsto v atTop (𝓝 w))
    (hk : Tendsto K atTop (𝓝 k)) (hh : Tendsto H atTop (𝓝 h)) (hp : 0 < covSquare g w)
    (hu : Tendsto u atTop (𝓝 t)) (ha : Tendsto a atTop (𝓝 A))
    (hd : Tendsto d atTop (𝓝 D)) (hr : Tendsto r atTop (𝓝 0))
    (hi : ∀ i, ∃ e ∈ Icc 0 ((a i * r i)^2),
      tangentialValue (G i) (K i) (v i) (H i) e ((a i * r i)^2) ≤
        u i + (Real.sqrt (covSquare (G i) (v i) + (a i * r i)^2))⁻¹ * (|d i| * (r i)^2)) :
    tangentialValue g k w h 0 0 ≤ t := by
  choose e he he' using hi
  have hb : Tendsto (fun i => (a i * r i)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0)] using (ha.mul hr).pow 2
  have he₀ : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun i => (he i).1) (fun i => (he i).2)
  have hleft := tangential_limit hg hv hk hh he₀ hb hp
  have hright := hu.add ((root_inverse_limit hg hv hb hp).mul (hd.abs.mul (hr.pow 2)))
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    le_of_tendsto_of_tendsto' hleft hright he'

end JSPPenrose.FixedProfileJet.Exterior
