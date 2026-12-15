import JSPPenrose.AMOuterGradCritical
import JSPPenrose.AMOuterGradAlgebra

/-! Bound for m times the graph weight where the cutoff equals one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

variable {B C : ℝ} {s : Set M}

theorem at_maximum (hb : Bounds D χ C p)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (hp : (𝓡∂ 3).IsInteriorPoint p)
    (hmx : IsLocalMax (score D u χ (100 * C ^ 2)) p)
    (hx : χ p ∈ Icc 0 1) (hν : 0 ≤ ν) (hm : 0 < m) (hm1 : m ≤ 1)
    (hval : |m * u p| ≤ C)
    (heq : ∀ᶠ x in 𝓝 p, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0) :
    m * χ p ^ 2 * D.jangWeight u p < 1000 * C ^ 2 := by
  have h := second_balance hu hχ hp hmx hx.1 hν heq.self_of_nhds
  rw [energy_value] at h
  obtain ⟨hh, hy, hT⟩ := hb.cutoff u hν
  exact critical_estimate (weight_one D u p) hx.1 hx.2 hb.one hν hm hm1 (weight_sq D u p)
    hval rfl (hb.velocity hu hχ hp hmx hx.1 (by positivity)) hh hy (hb.force_bound hval) hT
    (hb.energy_lower (mem_interiorSmoothCoordinateChart_source hp) hu hν hval heq) h

private theorem transfer {x W Z v t : ℝ} (_hw : 0 < W) (hz : 0 < Z) (hC : 1 ≤ C)
    (hm : 0 < m) (hm1 : m ≤ 1) (hv : |m * v| ≤ C)
    (h : m * x ^ 2 * Z ≤ 1000 * C ^ 2)
    (hmax : (W ^ 2 - 1) / 2 + 100 * C ^ 2 * t ^ 2 ≤
      x ^ 4 * ((Z ^ 2 - 1) / 2) + 100 * C ^ 2 * v ^ 2) :
    m * W ≤ 2000 * C ^ 2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at h1
  have h2 := pow_le_pow_left₀ (show 0 ≤ m * x ^ 2 * Z by positivity) h 2
  have h3 : m ^ 2 ≤ C ^ 4 := by
    have h4 := one_le_pow₀ hC (n := 4)
    nlinarith only [h4, hm1,hm]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h2, h3, mul_le_mul_of_nonneg_left hmax (sq_nonneg m),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg C), show 0 ≤ m ^ 2 * x ^ 4 by positivity,
    show 0 ≤ C ^ 2 * m ^ 2 * t ^ 2 by positivity, show 0 ≤ C ^ 4 by positivity]

theorem compact_gradient (hs : IsCompact s)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ)
    (hb : ∀ x ∈ s, Bounds D χ C x)
    (hi : ∀ x ∈ s, (𝓡∂ 3).IsInteriorPoint x)
    (hx : ∀ x ∈ s, χ x ∈ Icc 0 1) (hxs : ∀ x, x ∉ s → χ x = 0)
    (hν : 0 ≤ ν) (hm : 0 < m) (hm1 : m ≤ 1)
    (hval : ∀ x ∈ s, |m * u x| ≤ C)
    (heq : ∀ x ∈ s, D.regularizedJang D.secondFundamentalForm m u x +
      ν * D.laplacian u x = 0)
    (hp : p ∈ s) (hone : χ p = 1) :
    m * D.jangWeight u p ≤ 2000 * C ^ 2 := by
  obtain ⟨y,hy,hymax⟩ := hs.exists_isMaxOn ⟨p, hp⟩
    (score_smooth D (100 * C ^ 2) hu hχ).continuous.continuousOn
  have hb' : m * χ y ^ 2 * D.jangWeight u y ≤ 1000 * C ^ 2 := by
    by_cases hz : χ y = 0
    · rw [hz]
      simp
      <;> positivity
    have hys : s ∈ 𝓝 y := by
      filter_upwards [hχ.continuous.continuousAt.eventually_ne hz] with z hz'
      exact by_contra fun h => hz' (hxs z h)
    have he : ∀ᶠ x in 𝓝 y, D.regularizedJang D.secondFundamentalForm m u x +
        ν * D.laplacian u x = 0 := by
      filter_upwards [hys] with z hz'
      exact heq z hz'
    exact (at_maximum (hb y hy) hu hχ (hi y hy) (hymax.isLocalMax hys)
      (hx y hy) hν hm hm1 (hval y hy) he).le
  apply transfer (t := u p) (D.jangWeight_pos u p) (D.jangWeight_pos u y) (hb y hy).one
    hm hm1 (hval y hy) hb'
  have h : score D u χ (100 * C ^ 2) p ≤ score D u χ (100 * C ^ 2) y := hymax hp
  simpa only [score, energy_value, hone, one_pow, one_mul, weight_sq, add_sub_cancel_left] using h

end JSPPenrose.AMOuter.Gradient
