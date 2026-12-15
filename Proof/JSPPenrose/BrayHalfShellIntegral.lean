import JSPPenrose.BrayHalfSphere
import JSPPenrose.BrayHalfLift

/-! Compare weighted variation of a radial transition with its Euclidean shell average. -/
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

local instance BrayHalfShellIntegralMeas : MeasurableSpace M := borel M
local instance BrayHalfShellIntegralBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {d t : ℝ} {G : SpatialPoint → ℝ} {z : SpatialPoint}

omit [T2Space M] in
theorem radial_deriv (hz : z ∈ c.chart.target) (hp : 0 < ‖z‖) (r : ℝ) (ht : 0 < t) :
    ‖fderiv ℝ (radialTest c r t ∘ c.chart.symm) z‖ = deriv (rise r t) ‖z‖ := by
  have he : (radialTest c r t ∘ c.chart.symm) =ᶠ[𝓝 z]
      (rise r t ∘ (fun y : SpatialPoint => ‖y‖)) := by
    filter_upwards [c.chart.open_target.mem_nhds hz] with y hy
    rw [comp_apply,radialTest,
      (extendEnd_source _ _ _ (c.chart.map_target hy)).eq_of_nhds,comp_apply,c.chart.right_inv hy]
    rfl
  have hn : DifferentiableAt ℝ (fun y => ‖y‖) z :=
    (contDiffAt_norm ℝ (n:=∞) (norm_pos_iff.mp hp)).differentiableAt (by simp)
  have hd := ((rise_smooth r t).differentiable (by simp) ‖z‖).hasDerivAt
  rw [he.fderiv_eq,(hd.comp_hasFDerivAt z hn.hasFDerivAt).fderiv,
    norm_smul,Real.norm_of_nonneg (rise_deriv_nonneg _ ht _),norm_fderiv_norm hn,mul_one]

omit [T2Space M] in
theorem radial_density (h : Distortion D c d z) (hd : 0 ≤ d) (hp : 0 < ‖z‖) (ht : 0 < t)
    (hf : Transition Ω (radialTest c r t)) (hg : U (c.chart.symm z) ^ 4 ≤ G z) :
    c.volumeDensity D z * (U (c.chart.symm z) ^ 4 *
      speed D (radialTest c r t) (c.chart.symm z)) ≤ d * radialWeight r t G z := by
  have hc := h.variation_upper hd (hf.smooth.mdifferentiable (by simp) _)
  rw [radial_deriv h.target hp r ht] at hc
  rw [radialWeight,← mul_assoc,mul_comm _ (U _ ^ 4),mul_assoc,← mul_assoc d,mul_comm _ (G z)]
  exact mul_le_mul hg hc
    (mul_nonneg (c.volumeDensity_nonneg _ _) (speed_nonneg _ _ _))
    ((show 0 ≤ U (c.chart.symm z) ^ 4 by positivity).trans hg)

theorem radial_variation (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hd : 0 ≤ d) (hR : 0 < R)
    (h : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (ho : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R)
    (hu : Continuous U) (hG : Continuous G) (hb : ∀ z, 0 ≤ G z)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → U (c.chart.symm z) ^ 4 ≤ G z)
    (hr : R < r) (ht : 0 < t)
    (hf : Transition Ω (radialTest c r t)) :
    cost D U (radialTest c r t) ≤ d * ∫ z, radialWeight r t G z := by
  let f := radialTest c r t
  let W := chartOuterTail c R
  have hm : MeasurableSet W := (tail_open c R).measurableSet
  have hs : W ⊆ c.chart.source := fun _ hx => hx.1
  have he : ∀ x ∉ W, ENNReal.ofReal (U x ^ 4 * speed D f x) = 0 := by
    intro x hx
    have hn : x ∉ tsupport f := fun hz => hx (radialTest_support hr ht ho hz)
    rw [speed_zero D (a:=0) (notMem_tsupport_iff_eventuallyEq.mp hn),mul_zero,ENNReal.ofReal_zero]
  have hn (z : SpatialPoint) : 0 ≤ radialWeight r t G z :=
    mul_nonneg (rise_deriv_nonneg _ ht _) (hb z)
  have hc : Continuous (fun x => ENNReal.ofReal (U x ^ 4 * speed D f x)) :=
    ENNReal.continuous_ofReal.comp ((hu.pow 4).mul
      (D.defining_gradient_norm_continuous _ hf.smooth))
  have h₁ : Integrable (fun x => U x ^ 4 * speed D f x) D.volume := integrable_speed D hf (w:=fun x => U x ^ 4) (hu.pow 4)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hd (integral_nonneg hn))).mp
  change ENNReal.ofReal (∫ x, U x ^ 4 * speed D f x ∂D.volume) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal h₁
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (speed_nonneg _ _ _)),
    ENNReal.ofReal_mul hd,ofReal_integral_eq_lintegral_ofReal (radialWeight_integrable hG r ht)
      (Eventually.of_forall hn),lintegral_support hm he,
    Slice.volume_chart_lintegral D (fun _ _ => hi _) hm hs hc]
  refine le_trans ?_ (mul_le_mul_right
    (setLIntegral_le_lintegral (c.chart '' W) (fun z => ENNReal.ofReal (radialWeight r t G z))) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (Slice.measurable_image hm hs)
  rintro _ ⟨x,hx,rfl⟩
  rw [← ENNReal.ofReal_mul (c.volumeDensity_nonneg _ _),← ENNReal.ofReal_mul hd]
  exact ENNReal.ofReal_le_ofReal (radial_density (h _ hx.2) hd (hR.trans hx.2) ht hf (hg _ hx.2))
end Diffuse

end JSPPenrose.BrayHalf

