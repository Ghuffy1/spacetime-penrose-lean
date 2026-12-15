import JSPPenrose.BrayHalfShellIntegral

/-! Sharp coordinate sphere tests for the final weighted area. -/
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

local instance BrayHalfSphereTestMeas : MeasurableSpace M := borel M
local instance BrayHalfSphereTestBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {d : ℝ} {G : SpatialPoint → ℝ}

theorem sphere_test (h : EndOfHalf Ω c)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hd : 0 < d) (hR : 0 < R)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (ho : chartOuterTail c R ⊆ Ω)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R)
    (hu : Continuous U) (hG : Continuous G) (hb : ∀ z, G z ∈ Icc (0:ℝ) 1)
    (hdom : ∀ z : SpatialPoint, R < ‖z‖ → U (c.chart.symm z) ^ 4 ≤ G z) :
    ∀ r > R, area D Ω U ≤ d * coordinateSphereIntegral r G := by
  intro r hr
  by_contra! hn
  obtain ⟨S,hS,hS'⟩ := exists_between ((lt_div_iff₀' hd).mpr hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((sphere_continuous hG hb).continuousAt.eventually (gt_mem_nhds hS))
  have hnear (s : ℝ) (hs : s ∈ Icc r (r+δ/2)) : coordinateSphereIntegral s G ≤ S := by
    apply le_of_lt
    apply hball
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith only [hs.2,hδ]
  have hf := radialTest_transition h ho hout hR hr (half_pos hδ)
  have hu' := radial_variation hi hd.le hR hg hout hu hG (fun x => (hb x).1)
    hdom hr (half_pos hδ) hf
  have hrad := radialWeight_bound hG hb (hR.trans hr) (half_pos hδ) hnear
  exact ((lt_div_iff₀' hd).mp hS').not_ge
    ((area_le D U hf).trans (hu'.trans (mul_le_mul_of_nonneg_left hrad hd.le)))
end Diffuse

end JSPPenrose.BrayHalf

