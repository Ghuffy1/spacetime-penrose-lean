import JSPPenrose.BrayHalfCompare
import JSPPenrose.BrayHalfLift
import JSPPenrose.BrayHalfSobolev

/-! A uniform squared-defect bound for bounded-variation tests on the asymptotic end. -/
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

local instance BrayHalfDefectMeas : MeasurableSpace M := borel M
local instance BrayHalfDefectBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {d : ℝ} (hd : 0 ≤ d)
  (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
  (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
  (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hk : HasCompactSupport w)
  (hs : tsupport w ⊆ chartOuterTail c R)

include hi hg hw hk hs hd in
theorem chartLift_variation :
    (∫⁻ z, ‖fderiv ℝ (chartLift c w) z‖ₑ) ≤
      ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (speed D w x) ∂D.volume := by
  have hsub : tsupport w ⊆ c.chart.source := fun _ hx => (hs hx).1
  obtain ⟨hI,hsub'⟩ := chartLift_support c hk hsub
  have hm := (isClosed_tsupport w).measurableSet
  have h₀ : ∀ z ∉ c.chart '' tsupport w, ‖fderiv ℝ (chartLift c w) z‖ₑ = 0 := by
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hz (hsub' ht)),← ofReal_norm,norm_zero,ENNReal.ofReal_zero]
  have hm' : Continuous (fun x => ENNReal.ofReal (speed D w x)) :=
    ENNReal.continuous_ofReal.comp (D.defining_gradient_norm_continuous _ hw)
  rw [lintegral_support hI.isClosed.measurableSet h₀]
  refine le_trans ?_ (mul_le_mul_right
    (setLIntegral_le_lintegral (tsupport w) (fun x => ENNReal.ofReal (speed D w x))) _)
  rw [Slice.volume_chart_lintegral D (c:=c) (fun _ _ => hi _) hm hsub hm',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hI.isClosed.measurableSet
  rintro _ ⟨x,hx,rfl⟩
  have h := hg (c.chart x) (hs hx).2
  have hb := h.variation_lower hd (hw.mdifferentiable (by simp) _)
  rw [(chartLift_target w h.target).fderiv_eq,← ofReal_norm,← mul_assoc,
    ← ENNReal.ofReal_mul hd,← ENNReal.ofReal_mul (mul_nonneg hd (c.volumeDensity_nonneg _ _))]
  exact ENNReal.ofReal_le_ofReal hb

include hi hg hw hk hs in
theorem chartLift_mass :
    (∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂D.volume) ≤
      ENNReal.ofReal d * ∫⁻ z, ENNReal.ofReal (chartLift c w z ^ 2) := by
  have hsub : tsupport w ⊆ c.chart.source := fun _ hx => (hs hx).1
  have hI := (chartLift_support c hk hsub).1
  have hm := (isClosed_tsupport w).measurableSet
  have h₀ : ∀ x ∉ tsupport w, ENNReal.ofReal (w x ^ 2) = 0 := by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hm' : Continuous (fun x => ENNReal.ofReal (w x ^ 2)) :=
    ENNReal.continuous_ofReal.comp (hw.continuous.pow 2)
  rw [lintegral_support hm h₀,Slice.volume_chart_lintegral D (c:=c)
    (fun _ _ => hi _) hm hsub hm']
  refine le_trans ?_ (mul_le_mul_right
    (setLIntegral_le_lintegral (c.chart '' tsupport w)
      (fun z => ENNReal.ofReal (chartLift c w z ^ 2))) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hI.isClosed.measurableSet
  rintro _ ⟨x,hx,rfl⟩
  have h := hg (c.chart x) (hs hx).2
  rw [(chartLift_target w h.target).eq_of_nhds]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h.density) _
end Diffuse

end JSPPenrose.BrayHalf

