import JSPPenrose.BrayHalfPath

/-! Transfer exact sublevel energy to an arbitrary asymptotic chart. -/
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

local instance BrayHalfChartEnergyMeas : MeasurableSpace M := borel M
local instance BrayHalfChartEnergyBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {d t : ℝ} {z : SpatialPoint} {W : Set M}

theorem chart_energy_bound
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z) (hd : 0 ≤ d)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hW : MeasurableSet W)
    (hsub : W ⊆ chartOuterTail c R) :
    (∫⁻ z in c.chart '' W, ENNReal.ofReal (‖fderiv ℝ (f ∘ c.chart.symm) z‖ ^ 2)) ≤
      ENNReal.ofReal d * ∫⁻ x in W, ENNReal.ofReal (speed D f x ^ 2) ∂D.volume := by
  have hs : W ⊆ c.chart.source := fun _ hx => (hsub hx).1
  have hc : Continuous (fun x => ENNReal.ofReal (speed D f x ^ 2)) :=
    ENNReal.continuous_ofReal.comp ((D.defining_gradient_norm_continuous _ hf).pow 2)
  rw [Slice.volume_chart_lintegral D (fun _ _ => hi _) hW hs hc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (Slice.measurable_image hW hs)
  rintro _ ⟨x,hx,rfl⟩
  have h := hg (c.chart x) (hsub hx).2
  rw [← mul_assoc,← ENNReal.ofReal_mul hd,← ENNReal.ofReal_mul
    (mul_nonneg hd (c.volumeDensity_nonneg _ _))]
  exact ENNReal.ofReal_le_ofReal (h.dirichlet_lower hd (hf.mdifferentiable (by simp) _))

theorem chart_energy [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z) (hd : 0 ≤ d)
    (hf : EndCutoff Ω f) (hs : Subharmonic D f) (ht : 0 < t) :
    ∃ G : SpatialPoint → ℝ, Integrable G ∧ (∀ z, 0 ≤ G z) ∧
      (∀ z, R < ‖z‖ → 1 - f (c.chart.symm z) ≤ t →
        ‖fderiv ℝ (f ∘ c.chart.symm) z‖^2 ≤ G z) ∧
      (∫ z, G z) ≤ d * (t * charge D f) := by
  let W := chartOuterTail c R ∩ {x | 1-f x ≤ t}
  let S := c.chart '' W
  let F := fun z => ‖fderiv ℝ (f ∘ c.chart.symm) z‖^2
  have hm : MeasurableSet W := (tail_open c R).measurableSet.inter
    (isClosed_le (continuous_const.sub hf.smooth.continuous) continuous_const).measurableSet
  have hsub : W ⊆ chartOuterTail c R := inter_subset_left
  have hm' : MeasurableSet S := Slice.measurable_image hm (fun _ hx => hx.1.1)
  have hcn : ContinuousOn F S := by
    rintro _ ⟨x,hx,rfl⟩
    have h := c.scalar_contDiffAt f hf.smooth (c.chart.map_source hx.1.1)
    exact ((h.continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt
  have hbound := (chart_energy_bound hi hg hd hf.smooth hm hsub).trans
    (mul_le_mul_right (level_energy hi ho hf hs ht hm (fun _ hx => hx.2)) _)
  rw [← ENNReal.ofReal_mul hd] at hbound
  have hn (z : SpatialPoint) : 0 ≤ F z := sq_nonneg _
  have hI : IntegrableOn F S := ⟨(hcn.aestronglyMeasurable hm'),
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hG : Integrable (S.indicator F) := (integrable_indicator_iff hm').mpr hI
  refine ⟨_,hG,fun _ => indicator_nonneg (fun _ _ => hn _) _,fun z hz hl => ?_,?_⟩
  · have hy := (hg z hz).target
    have hzx : c.chart (c.chart.symm z) = z := c.chart.right_inv hy
    have hmem : z ∈ S := ⟨c.chart.symm z,⟨⟨c.chart.map_target hy,(show R < ‖c.chart (c.chart.symm z)‖ by rwa [hzx])⟩,hl⟩,hzx⟩
    exact (indicator_of_mem hmem F).ge
  rw [integral_indicator hm']
  have hpos : 0 ≤ charge D f := integral_nonneg hs.sign
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ d * (t * charge D f))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)]
  exact hbound
end Diffuse

end JSPPenrose.BrayHalf

