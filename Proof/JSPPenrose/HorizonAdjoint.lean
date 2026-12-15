import JSPPenrose.SurfaceDriftAdjoint
import JSPPenrose.SurfaceStrongMaximum

/-! The signed boundary diffeomorphism tests determine a pointwise adjoint equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.FaceTest
open EmbeddedSurface

variable {X T : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
    [IsManifold (𝓡 2) ∞ T] [CompactSpace T]

local instance faceSurfaceMeasurable : MeasurableSpace T := borel T
local instance faceSurfaceBorel : BorelSpace T := ⟨rfl⟩

variable {Y : EmbeddedSurface X T} {d : SmoothInitialData X}
    {a b u : T → ℝ} {V : SurfaceVectorField T}

def Regular (V : SurfaceVectorField T) :=
  ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun p => TotalSpace.mk' SurfacePoint p (V p))

omit [T2Space X] [T2Space T] [CompactSpace T] in
lemma drift_smooth (Y : EmbeddedSurface X T) (d : SmoothInitialData X)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hV : Regular V)
    (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Y.surfaceDriftOperator d a V u) := by
  unfold Regular at hV
  have hl : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Y.surfaceLaplacian d u) :=
    fun _ => Y.surfaceLaplacian_smoothAt d hu.contMDiffAt
  have hp : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y =>
      Y.inducedMetric d y (V y) (Y.surfaceGradient d u y)) := fun _ =>
    Y.contMDiffAt_inducedMetric_apply d hV.contMDiffAt (Y.surfaceGradient_smoothAt d hu.contMDiffAt)
  have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (Y.surfaceDivergence d V) :=
    fun _ => Y.surfaceDivergence_smoothAt d hV.contMDiffAt
  have hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => Y.inducedMetric d y (V y) (V y)) :=
    fun _ => Y.contMDiffAt_inducedMetric_apply d hV.contMDiffAt hV.contMDiffAt
  exact (hl.neg.add (contMDiff_const.mul hp)).add (((ha.add hd).sub hn).mul hu)

lemma weak_unique (Y : EmbeddedSurface X T) (d : SmoothInitialData X)
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b)
    (h : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
      (∫ y, f y * a y ∂Y.inducedAreaMeasure d) = ∫ y, f y * b y ∂Y.inducedAreaMeasure d) :
    a = b := by
  let : Measure.IsOpenPosMeasure (Y.inducedAreaMeasure d) :=
    Y.inducedAreaMeasure_isOpenPosMeasure d
  have hg := ha.sub hb
  have he := h _ hg
  have hi := Y.continuous_integrable_inducedArea d (hg.continuous.mul ha.continuous)
  have hj := Y.continuous_integrable_inducedArea d (hg.continuous.mul hb.continuous)
  have hz : (∫ y, (a-b) y * (a-b) y ∂Y.inducedAreaMeasure d) = 0 := by
    have h1 := (integral_sub hi hj).trans (sub_eq_zero.mpr he)
    simpa only [Pi.sub_apply,Pi.mul_apply,mul_sub] using h1
  funext x
  by_contra hn
  have hp : 0 < ∫ y, (a-b) y * (a-b) y ∂Y.inducedAreaMeasure d :=
    integral_pos_of_integrable_nonneg_ne_zero (hg.continuous.mul hg.continuous)
      (Y.continuous_integrable_inducedArea d (hg.continuous.mul hg.continuous))
      (fun y => mul_self_nonneg _) (mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hn))
  exact hp.ne' hz

structure Tests (Y : EmbeddedSurface X T) (d : SmoothInitialData X) (u : T → ℝ)
    (a : T → ℝ) (V : SurfaceVectorField T) (b : T → ℝ) : Prop where
  lapse : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u
  field : Regular V
  potential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a
  rhs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b
  nonnegative : ∀ y, 0 ≤ u y
  forcing : ∀ y, 0 ≤ b y
  identity : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
    (∫ y, u y * Y.surfaceDriftOperator d a V f y ∂Y.inducedAreaMeasure d) =
    ∫ y, f y * b y ∂Y.inducedAreaMeasure d

lemma Tests.adjoint (h : Tests Y d u a V b) : Y.surfaceDriftOperator d a (-V) u = b := by
  have hv := h.field
  unfold Regular at hv
  apply weak_unique Y d (drift_smooth Y d h.potential hv.neg_section h.lapse) h.rhs
  intro f hf
  exact (Y.integral_surfaceDriftOperator_adjoint d a V u f h.potential.continuous hv
    h.lapse hf).symm.trans (h.identity f hf)

end Robinson.FaceTest

end JSPPenrose.FixedProfileJet.ExhaustionData
