import JSPPenrose.BrayHalfDistortion

/-! Consequences of asymptotic metric distortion for test functions. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfCompareMeas : MeasurableSpace M := borel M
local instance BrayHalfCompareBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


namespace Distortion

variable {d : ℝ} {z : SpatialPoint} (h : Distortion D c d z) (hd : 0 ≤ d)
  (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) f (c.chart.symm z))

include h hd hf

omit [T2Space M] in
theorem variation_upper : c.volumeDensity D z * speed D f (c.chart.symm z) ≤
    d * ‖fderiv ℝ (f ∘ c.chart.symm) z‖ := by
  apply (sq_le_sq₀ (mul_nonneg (c.volumeDensity_nonneg D z) (speed_nonneg _ _ _))
    (mul_nonneg hd (norm_nonneg _))).mp
  rw [mul_pow,mul_pow]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (speed_distortion D h.target hf).2 (sq_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.upper (sq_nonneg _)

omit [T2Space M] in
theorem variation_lower : ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ≤
    (d * c.volumeDensity D z) * speed D f (c.chart.symm z) := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hd (c.volumeDensity_nonneg D z))
    (speed_nonneg _ _ _))).mp
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (speed_distortion D h.target hf).1 (sq_nonneg _))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h.lower

omit [T2Space M] in
theorem dirichlet_lower : ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ^ 2 ≤
    (d * c.volumeDensity D z) * speed D f (c.chart.symm z) ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (speed_distortion D h.target hf).1
    (mul_nonneg hd (c.volumeDensity_nonneg D z)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h.energy

end Distortion

omit [T2Space M] in
theorem distortion_tail {d : ℝ} (h : EndOfHalf Ω c) (hq : 0 < q)
    (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) (hd : 1 < d) :
    ∃ R > (0:ℝ), (∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z) ∧
      chartOuterTail c R ⊆ Ω ∧
      ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R := by
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp (eventually_distortion h.target hq hg hd)
  obtain ⟨r,hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨a,ha⟩ := h.tail
  obtain ⟨b,hb⟩ := h.proper
  let R := max (max 1 r) (max a b)
  exact ⟨R,zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _)),
    fun z hz => hsub (fun h => hz.not_ge ((hr z h).trans
      ((le_max_right _ _).trans (le_max_left _ _)))),
    (tail_mono c ((le_max_left _ _).trans (le_max_right _ _))).trans ha,
    fun x hx => (hb _ hx).mono fun _ hn ht => hn (tail_mono c
      ((le_max_right _ _).trans (le_max_right _ _)) ht)⟩
end Diffuse

end JSPPenrose.BrayHalf

