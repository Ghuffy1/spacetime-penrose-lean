import JSPPenrose.EndConformalDerivative

/-! Euclidean chart control is preserved by the static conformal factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



namespace Static
open ContinuousLinearMap Develop
variable {l : Filter M} (E : EndData P m l)
namespace EndData

lemma scale_limit :
    Tendsto (fun x => P.scale (E.c.chart.symm (E.c.chart x))) l (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add E.lapse).div_const 2
  norm_num at ht
  apply ht.congr'
  filter_upwards [E.covers] with x hx
  rw [E.c.chart.left_inv hx,scale]

lemma flat_metric :
    Tendsto (fun x => form E.c P.flat (E.c.chart x)) l (𝓝 (euclidean SpatialPoint)) := by
  have ht := (E.scale_limit.pow 4).smul E.metric
  rw [one_pow,one_smul] at ht
  exact ht.congr' (Eventually.of_forall fun x => (P.flat_chart E.c _).symm)

lemma small :
    Tendsto (fun x => lengthAt E.c x • fderiv ℝ (P.L ∘ E.c.chart.symm) (E.c.chart x)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (E.gradient.div_atTop E.radius).congr'
  filter_upwards [E.positive] with x hx
  rw [norm_smul,Real.norm_of_nonneg hx.le]
  field_simp

lemma scaled_lapse :
    Tendsto (fun x => (2 * P.scale (E.c.chart.symm (E.c.chart x))^3) •
      (lengthAt E.c x • fderiv ℝ (P.L ∘ E.c.chart.symm) (E.c.chart x))) l (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := (2:ℝ))).mul (E.scale_limit.pow 3)).smul E.small
  rw [smul_zero] at ht
  exact ht

lemma product :
    Tendsto (fun x => smulRight ((2 * P.scale (E.c.chart.symm (E.c.chart x))^3) •
      (lengthAt E.c x • fderiv ℝ (P.L ∘ E.c.chart.symm) (E.c.chart x)))
      (form E.c P.h (E.c.chart x))) l (𝓝 0) := by
  let A := smulRightL ℝ SpatialPoint (Form SpatialPoint)
  have hc : Continuous (fun z : Dual SpatialPoint × Form SpatialPoint => A z.1 z.2) :=
    (A.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := hc.continuousAt.tendsto.comp (E.scaled_lapse.prodMk_nhds E.metric)
  have he : A 0 (euclidean SpatialPoint) = 0 := by rw [map_zero,zero_apply]
  rw [he] at ht
  exact ht

lemma scaled_form :
    Tendsto (fun x => lengthAt E.c x • fderiv ℝ (form E.c P.flat) (E.c.chart x)) l (𝓝 0) := by
  have ht := ((E.scale_limit.pow 4).smul E.first).add E.product
  have hz : (1 : ℝ)^4 • (0 : Triple SpatialPoint) + 0 = 0 := by
    rw [add_zero]
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,zero_apply,smul_zero]
  rw [hz] at ht
  exact ht.congr' (E.covers.mono fun x hx =>
    (P.flat_deriv E.c (E.c.chart.map_source hx) (lengthAt E.c x)).symm)

end EndData
end Static
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
