import JSPPenrose.ConeChartMaps

/-! Decay of the target metric and its first coordinate derivative under dilations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

variable {i : Index M}

lemma target_smooth (h : J.Ready c i y) : ContDiffAt ℝ ∞ (J.target c i) y :=
  (form_smooth J.chart D.g (J.chart.chart.map_source h.2.2)).comp y (J.raw_smooth c h)

def coeff (i : Index M) (y : SpatialPoint) :=
  growth i • fderiv ℝ (form J.chart D.g) (J.raw c i y)

lemma target_diff (h : J.Ready c i y) :
    fderiv ℝ (J.target c i) y = (J.coeff c i y).comp (fderiv ℝ (J.rescale c i) y) := by
  have hd : DifferentiableAt ℝ (form J.chart D.g) (J.raw c i y) :=
    (form_smooth J.chart D.g (J.chart.chart.map_source h.2.2)).differentiableAt (by simp)
  rw [target, fderiv_comp y hd ((J.raw_smooth c h).differentiableAt (by simp)),
    J.rescale_diff c h,coeff]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul,inv_smul_smul₀ (growth_pos i).ne']

lemma coordinate_escape (D : Cone M) (hy : y ∈ c.chart.target) :
    Tendsto (fun z : Index M × SpatialPoint => D.family z.1 (c.chart.symm z.2))
      (atTop ×ˢ 𝓝 y) (comap D.R atTop) := by
  have h : Tendsto (fun z : Index M × SpatialPoint => (z.1,c.chart.symm z.2))
      (atTop ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 (c.chart.symm y)) :=
    tendsto_fst.prodMk ((c.chart.continuousAt_symm hy).tendsto.comp tendsto_snd)
  exact (escape_filter D _).comp h

lemma flat (hy : y ∈ c.chart.target) :
    Tendsto (fun z : Index M × SpatialPoint => J.target c z.1 z.2)
      (atTop ×ˢ 𝓝 y) (𝓝 (Develop.euclidean SpatialPoint)) :=
  J.metric.comp (coordinate_escape c D hy)

lemma coeff_decay (hy : y ∈ c.chart.target) :
    Tendsto (fun z : Index M × SpatialPoint => J.coeff c z.1 z.2) (atTop ×ˢ 𝓝 y) (𝓝 0) := by
  have ht : Tendsto (fun z : Index M × SpatialPoint => (D.R (c.chart.symm z.2))⁻¹)
      (atTop ×ˢ 𝓝 y) (𝓝 (D.R (c.chart.symm y))⁻¹) :=
    (D.smooth.continuous.continuousAt.tendsto.comp
      ((c.chart.continuousAt_symm hy).tendsto.comp tendsto_snd)).inv₀
        (D.base.trans_lt (D.lt _)).ne'
  have he := ht.smul (J.first.comp (coordinate_escape c D hy))
  have h0 : (D.R (c.chart.symm y))⁻¹ • (0 : Develop.Triple SpatialPoint) = 0 := by
    ext u v w
    simp only [smul_apply,zero_apply,smul_eq_mul,mul_zero]
  rw [h0] at he
  refine he.congr' ?_
  filter_upwards [J.ready_near c hy] with z hz
  ext u v w
  simp only [Function.comp_apply,coeff,raw,smul_apply,smul_eq_mul,← mul_assoc]
  rw [show D.R (D.family z.1 (c.chart.symm z.2)) = growth z.1 * D.R (c.chart.symm z.2)
    from hz.2.1.2.1]
  have hn := D.base.trans_lt (D.lt (c.chart.symm z.2))
  field_simp

lemma linear_bound (hy : y ∈ c.chart.target) :
    ∃ C, 0 < C ∧ ∀ᶠ z in (atTop : Filter (Index M)) ×ˢ 𝓝 y,
      ‖fderiv ℝ (J.rescale c z.1) z.2‖ ≤ C :=
  Develop.lin_eventual ((form_smooth c D.g hy).continuousAt.tendsto.comp tendsto_snd)
    (J.flat c hy) ((J.ready_near c hy).mono fun _ h => J.preserves c h)

theorem decay (hy : y ∈ c.chart.target) :
    Tendsto (fun z : Index M × SpatialPoint => fderiv ℝ (J.target c z.1) z.2)
      (atTop ×ˢ 𝓝 y) (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := J.linear_bound c hy
  have ht := (J.coeff_decay c hy).norm.mul_const C
  rw [norm_zero,zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [hb,J.ready_near c hy] with z hz hr
  rw [J.target_diff c hr]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
