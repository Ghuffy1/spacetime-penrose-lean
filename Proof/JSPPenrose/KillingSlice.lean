import JSPPenrose.KillingChart
import JSPPenrose.SchwarzschildSignedHorizon

/-! Intrinsic stationary data on the positive region and the closedness condition for the normalized shift. -/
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

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


/-- Intrinsic stationary identities on the positive region. -/
structure Slice {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (P : Static M) where
  g : SmoothInitialData M
  u : M → ℝ
  X : SpatialVectorField M
  regular : Regular X
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u
  positive : ∀ x, 0 < u x
  lapse : ∀ x, P.s x = (u x)^2 - g.metric.inner x (X x) (X x)
  quotient : ∀ x (v w : SpatialTangent x), P.h.metric.inner x v w =
    g.metric.inner x v w + g.metric.inner x (X x) v * g.metric.inner x (X x) w / P.s x
  stationary : ∀ x (v w : SpatialTangent x), g.metric.inner x (g.connection X x v) w +
    g.metric.inner x v (g.connection X x w) + 2 * u x * g.secondFundamentalForm x v w = 0

namespace Slice
variable (S : Slice P) (c : SmoothCoordinateChart M) {y : SpatialPoint}

def twistFree : Prop :=
  ∀ x (v w : SpatialTangent x),
    P.s x * (S.g.metric.inner x (S.g.connection S.X x v) w -
      S.g.metric.inner x (S.g.connection S.X x w) v) =
      mvfderiv (I := 𝓡∂ 3) P.s x v * S.g.metric.inner x (S.X x) w -
      mvfderiv (I := 𝓡∂ 3) P.s x w * S.g.metric.inner x (S.X x) v

def metric := form c S.g
def curvature (y v w : SpatialPoint) : ℝ :=
  S.g.secondFundamentalForm (c.chart.symm y) (c.inverseDifferential y v) (c.inverseDifferential y w)
def lapseC := S.u ∘ c.chart.symm
def shift := c.vectorInCoordinates S.X
def normalized (y : SpatialPoint) := (P.s (c.chart.symm y))⁻¹ • dual c S.g S.X y

lemma stationary_chart (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    fderiv ℝ (fun z => S.metric c z v w) y (S.shift c y) +
      S.metric c y (fderiv ℝ (S.shift c) y v) w + S.metric c y v (fderiv ℝ (S.shift c) y w) +
      2 * S.lapseC c y * S.curvature c y v w = 0 := by
  have hp := c.chart.map_target hy
  have ht := S.g.connection_metricDerivative_zero (S.X (c.chart.symm y))
    ((frame_reg c v hp).mdifferentiableAt (by simp))
    ((frame_reg c w hp).mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at ht
  rw [frame_shift c S.g S.regular hy v,frame_shift c S.g S.regular hy w,
    frame_at c v hy,frame_at c w hy,map_sub,sub_apply,map_sub] at ht
  unfold metric shift lapseC curvature
  rw [form_scalar c S.g hy,form_deriv c S.g hy,form_at,form_at,Function.comp_apply]
  linarith only [ht,S.stationary (c.chart.symm y) (c.inverseDifferential y v)
    (c.inverseDifferential y w)]

lemma base_lapse (hy : y ∈ c.chart.target) :
    P.s (c.chart.symm y) = S.lapseC c y ^ 2 - S.metric c y (S.shift c y) (S.shift c y) := by
  rw [metric,shift,form_at,c.inverseDifferential_vectorInCoordinates S.X hy]
  exact S.lapse _

lemma base_metric (hy : y ∈ c.chart.target) (v w : SpatialPoint) :
    form c P.h y v w = S.metric c y v w +
      S.metric c y (S.shift c y) v * S.metric c y (S.shift c y) w / P.s (c.chart.symm y) := by
  unfold metric shift
  rw [form_at,form_at,form_at,form_at,c.inverseDifferential_vectorInCoordinates S.X hy]
  exact S.quotient _ _ _

lemma normalized_smooth (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (S.normalized c) y := by
  have hs : ContDiffAt ℝ ∞ (P.s ∘ c.chart.symm) y := contMDiffAt_iff_contDiffAt.mp
    ((P.s_smooth _).comp y (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)))
  exact (hs.inv (P.bounds _).1.ne').smul (dual_smooth c S.g S.regular hy)

end Slice
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
