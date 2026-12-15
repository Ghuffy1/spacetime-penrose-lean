import JSPPenrose.BrayHalfFactor

/-! Minimal support inequalities are invariant under a constant metric rescaling. -/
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

local instance BrayHalfScaleBarrierMeas : MeasurableSpace M := borel M
local instance BrayHalfScaleBarrierBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {z : SpatialPoint} {φ : SpatialPoint → ℝ}

theorem chart_scale [SigmaCompactSpace M] (D : SmoothInitialData M) (ha : 0 < a)
    (hz : z ∈ c.chart.target) (hφ : ContDiffAt ℝ 2 φ z) (hv : grad φ z ≠ 0) :
    chartExpansion (D.conformal (fun _ => a) contMDiff_const (fun _ => ha)) c 0 φ z =
      (a^2)⁻¹ * chartExpansion D c 0 φ z := by
  let G := D.conformal (fun _ => a) contMDiff_const (fun _ => ha)
  have hl (d : SmoothInitialData M) : Tendsto (fun t => chartExpansion d c 0 (Jet.lower φ z t) z)
      (𝓝[>] 0) (𝓝 (chartExpansion d c 0 φ z)) :=
    Jet.lower_limit hφ (c.metricInCoordinates_posDef d hz) (c.tensorInCoordinates d) 0 hv
  apply tendsto_nhds_unique (hl G)
  apply ((hl D).const_mul ((a^2)⁻¹)).congr'
  refine Eventually.of_forall fun t => ?_
  obtain ⟨f,hf,he⟩ := extend_chart (c.chart.map_target hz) (Jet.lower_smooth φ z t)
  have hs : ContDiffAt ℝ 2 (Jet.lower φ z t) z :=
    (Jet.lower_smooth φ z t).contDiffAt.of_le (by simp)
  have hr := (Jet.lower_grad hφ t).trans_ne hv
  obtain ⟨h₁,_,h₂⟩ := intrinsic_chart_leaf D 0 hz hs hr
  obtain ⟨h₃,_,h₄⟩ := intrinsic_chart_leaf G 0 hz hs hr
  dsimp only
  rw [← h₂,← h₄,zero_mul,zero_mul,add_zero,add_zero,
    ← mean_germ D he h₁,← mean_germ G he h₃]
  exact (mean_flat D contMDiff_const (fun _ => ha) (mvfderiv_const a) hf).symm

theorem expansion_scale [SigmaCompactSpace M] (D : SmoothInitialData M) (ha : 0 < a) :
    ExpansionBound (D.conformal (fun _ => a) contMDiff_const (fun _ => ha)) 0 0 K ↔
      ExpansionBound D 0 0 K := by
  constructor
  · intro h b y hy hm φ hφ hv h₀ hs
    have ht := h b y hy hm φ hφ hv h₀ hs
    rw [chart_scale D ha hy hφ hv] at ht
    exact nonpos_of_mul_nonpos_right ht (by positivity)
  intro h b y hy hm φ hφ hv h₀ hs
  rw [chart_scale D ha hy hφ hv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h b y hy hm φ hφ hv h₀ hs)

theorem normalized_expansion [SigmaCompactSpace M] (h : Source D Ω c q a F) (ha : 0 < a)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hu : SuperharmonicFactor D Ω (normalizedFactor a F)) :
    ExpansionBound (D.conformal (normalizedFactor a F) hu.smooth hu.positive) 0 0 K ↔
      ExpansionBound (h.physical ha) 0 0 K := by
  let G := D.conformal (normalizedFactor a F) hu.smooth hu.positive
  have he (b : SmoothCoordinateChart M) :
      b.metricInCoordinates (h.normalized ha) = b.metricInCoordinates G := by
    ext z i j
    change a⁻¹ ^ 4 * (factor F (b.chart.symm z) ^ 4 * b.metricInCoordinates D z i j) =
      (a⁻¹ * factor F (b.chart.symm z)) ^ 4 * b.metricInCoordinates D z i j
    rw [mul_pow,mul_assoc]
  have h₁ : ∀ x, (h.normalized ha).secondFundamentalForm x = 0 :=
    conformal_zero (h.zero ha hz) _ _
  have h₂ : ∀ x, G.secondFundamentalForm x = 0 := conformal_zero hz _ _
  rw [← expansion_scale (h.physical ha) (inv_pos.mpr ha)]
  exact ⟨fun hb => change_metric hb h₂ h₁ (fun b _ _ _ => EventuallyEq.of_eq (he b).symm),
    fun hb => change_metric hb h₁ h₂ (fun b _ _ _ => EventuallyEq.of_eq (he b))⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

