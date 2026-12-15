import JSPPenrose.AMOuterRoom

/-! An increasing sequence of smooth interior approximants between interlaced support levels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {ν m z ε δ L : ℝ} {n : ℕ}

structure Approximation (data : SmoothInitialData M) (s l k : ℝ) (I O H : Set M) where
  room : Room data s l k I O H
  error : ℕ → ℝ
  positive : ∀ n, 0 < error n
  upper : ∀ n, error n ≤ 1/8
  gap : ∀ n, l ≤ k - 8 * error n
  step : ∀ n, error (n+1) = error n / 8
  vanishes : Tendsto error atTop (𝓝 0)
  f : ℕ → M → ℝ
  ν : ℕ → ℝ
  m : ℕ → ℝ
  z : ℕ → ℝ
  layer : ∀ n, Layer data s k I O (supportRegion data s (k-8*error n) H) H
    (f n) (ν n) (m n) (z n) n (error n) (error n) n

theorem Room.approximate [SigmaCompactSpace M] (h : Room data s l k I O H) :
    Nonempty (Approximation data s l k I O H) := by
  let a := min (1/8) ((k-l)/8)
  have ha : 0 < a := lt_min (by norm_num) (div_pos (sub_pos.mpr h.gap) (by norm_num))
  let e : ℕ → ℝ := fun n => a * (1/8)^n
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have heu (n : ℕ) : e n ≤ a := mul_le_of_le_one_right ha.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hb (n : ℕ) : e n ≤ 1/8 := (heu n).trans (min_le_left _ _)
  have hl (n : ℕ) : l ≤ k - 8*e n := by
    have := (heu n).trans (min_le_right _ _ : a ≤ (k-l)/8)
    linarith
  have hstep (n : ℕ) : e (n+1) = e n / 8 := by simp only [e,pow_succ]; ring
  have hv : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=a)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num))
  have Hn (n : ℕ) : ∃ f ν m z, Layer data s k I O (supportRegion data s (k-8*e n) H) H
      f ν m z n (e n) (e n) n := by
    have ht : k-8*e n ≤ k := by linarith [he n]
    exact (h.shell (hl n) ht).approx_sigma (h.compact ht) (supportRegion_bound _ _ _ _)
      h.wall n (he n) (hb n) (by linarith [he n]) (he n) n
  choose f ν m z hf using Hn
  exact ⟨h,e,he,hb,hl,hstep,hv,f,ν,m,z,hf⟩

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
