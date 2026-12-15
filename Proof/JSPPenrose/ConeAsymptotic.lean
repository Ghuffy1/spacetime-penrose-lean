import JSPPenrose.DevelopLimits
import JSPPenrose.DevelopJet

/-! One asymptotically Euclidean chart and the dilated maps into this chart. -/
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

/-- The end exhausts all large radii. Metric error is measured in operator norm. -/
structure EuclideanEnd (D : Cone M) where
  chart : SmoothCoordinateChart M
  covers : ∀ᶠ p in comap D.R atTop, p ∈ chart.chart.source
  radius : Tendsto (fun p => ‖chart.chart p‖ / D.R p) (comap D.R atTop) (𝓝 1)
  metric : Tendsto (fun p => form chart D.g (chart.chart p)) (comap D.R atTop)
    (𝓝 (innerSL ℝ : SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ))
  first : Tendsto (fun p => D.R p • fderiv ℝ (form chart D.g) (chart.chart p))
    (comap D.R atTop) (𝓝 0)

namespace EuclideanEnd

variable {D} (J : EuclideanEnd D)

def point (i : Index M) (p : M) := (growth i)⁻¹ • J.chart.chart (D.family i p)

def limit (p : M) : SpatialPoint :=
  limUnder (Ultrafilter.of (atTop : Filter (Index M)) : Filter (Index M)) (fun i => J.point i p)

lemma escape_filter (D : Cone M) (p : M) :
    Tendsto (fun z : Index M × M => D.family z.1 z.2)
      (atTop ×ˢ 𝓝 p) (comap D.R atTop) :=
  tendsto_comap_iff.mpr (D.escape p)

lemma valid (p : M) : ∀ᶠ z in (atTop : Filter (Index M)) ×ˢ 𝓝 p,
    D.Scales (D.family z.1) (time z.1) z.2 ∧ D.family z.1 z.2 ∈ J.chart.chart.source :=
  (D.family_near p).and ((escape_filter D p).eventually J.covers)

lemma norm_tendsto (p : M) :
    Tendsto (fun z : Index M × M => ‖J.point z.1 z.2‖) (atTop ×ˢ 𝓝 p) (𝓝 (D.R p)) := by
  have h := J.radius.comp (escape_filter D p)
  have hc : Tendsto (fun z : Index M × M => D.R z.2) (atTop ×ˢ 𝓝 p) (𝓝 (D.R p)) :=
    D.smooth.continuous.continuousAt.tendsto.comp tendsto_snd
  have ht := h.mul hc
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [D.family_near p] with z hz
  change ‖J.chart.chart (D.family z.1 z.2)‖ / D.R (D.family z.1 z.2) * D.R z.2 = _
  have hp := D.base.trans_lt (D.lt z.2)
  have hi := growth_pos z.1
  rw [show D.R (D.family z.1 z.2) = growth z.1 * D.R z.2 from hz.2.1,
    point,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hi).le]
  field_simp

lemma norm_fixed (p : M) :
    Tendsto (fun i => ‖J.point i p‖) (Ultrafilter.of atTop : Ultrafilter (Index M))
      (𝓝 (D.R p)) := by
  have ht := (J.norm_tendsto p).comp
    ((show Tendsto id (Ultrafilter.of atTop : Ultrafilter (Index M)) atTop from Ultrafilter.of_le _).prodMk
      (tendsto_const_nhds (x := p)))
  exact ht

lemma point_tendsto (p : M) :
    Tendsto (fun i => J.point i p) (Ultrafilter.of atTop : Ultrafilter (Index M))
      (𝓝 (J.limit p)) :=
  Develop.ultra_limit _ (fun i => J.point i p)
    ((J.norm_fixed p).eventually_le_const (lt_add_one (D.R p)))

theorem norm_limit (p : M) : ‖J.limit p‖ = D.R p :=
  tendsto_nhds_unique (J.point_tendsto p).norm (J.norm_fixed p)

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
