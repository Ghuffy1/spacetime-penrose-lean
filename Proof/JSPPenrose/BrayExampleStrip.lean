import JSPPenrose.BrayExampleMeridian
import JSPPenrose.SchwarzExampleChart
import JSPPenrose.ManifoldSurfaceArea

/-! Immersed longitude-height coordinates on each round sphere.
Negative r selects the antipodal chart for the missing meridian. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


open Archimedes
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] [T2Space X]

namespace Base
variable (B : Base X) {r : ℝ}
variable {t : W}

def roundPatch (r : ℝ) : W → X := B.e.chart.symm ∘ (r • Archimedes.chart)

theorem round_target (hr : 1 < |r|) (ht : t ∈ strip) :
    r • Archimedes.chart t ∈ B.e.chart.target := by
  rw [B.inTarget,norm_smul,chart_norm ht,Real.norm_eq_abs,mul_one]
  exact hr

theorem round_inverse (hr : 1 < |r|) (ht : t ∈ strip) :
    B.x (B.roundPatch r t) = r • Archimedes.chart t :=
  B.invX (B.round_target hr ht)

theorem round_patch_smooth (hr : 1 < |r|) (ht : t ∈ strip) :
    ContMDiffAt 𝓘(ℝ,W) I₃ 1 (B.roundPatch r) t := by
  have hc : ContDiffAt ℝ 1 (r • Archimedes.chart) t := (chart_smooth ht).const_smul r
  exact ((B.e.inverse_smooth.contMDiffAt
    (B.e.chart.open_target.mem_nhds (B.round_target hr ht))).of_le (by simp)).comp t hc.contMDiffAt

theorem round_patch_injective (hr : 1 < |r|) : InjOn (B.roundPatch r) strip := by
  intro t ht u hu h
  have hh := congrArg B.x h
  rw [B.round_inverse hr ht,B.round_inverse hr hu] at hh
  exact chart_injective ht hu
    (smul_right_injective V (abs_pos.mp (zero_lt_one.trans hr)) hh)

theorem round_tangent (hr : 1 < |r|) (ht : t ∈ strip) (v : W) :
    δ B.x (B.roundPatch r t) (mfderiv 𝓘(ℝ,W) I₃ (B.roundPatch r) t v) =
      r • fderiv ℝ Archimedes.chart t v := by
  have hs := B.e.chart_differentiable.mdifferentiableAt_symm (B.round_target hr ht)
  have h := ((chart_smooth ht).differentiableAt one_ne_zero).hasFDerivAt.const_smul r
  rw [roundPatch,mfderiv_comp (f := r • Archimedes.chart) t hs h.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,h.fderiv]
  exact B.xDerivative (B.round_target hr ht) _

theorem round_immersion (hr : 1 < |r|) (ht : t ∈ strip) :
    Function.Injective (mfderiv 𝓘(ℝ,W) I₃ (B.roundPatch r) t) := by
  have hi : Function.Injective (fderiv ℝ Archimedes.chart t) := by
    apply ((fderiv ℝ Archimedes.chart t).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
    rw [chart_jacobian ht]
    exact one_ne_zero
  intro v w he
  apply hi
  apply smul_right_injective V (abs_pos.mp (zero_lt_one.trans hr))
  exact (B.round_tangent hr ht v).symm.trans
    ((congrArg (δ B.x (B.roundPatch r t)) he).trans (B.round_tangent hr ht w))

theorem round_inner (hr : 1 < |r|) (ht : t ∈ strip) (v w : W) :
    B.d.metric.inner (B.roundPatch r t)
      (mfderiv 𝓘(ℝ,W) I₃ (B.roundPatch r) t v)
      (mfderiv 𝓘(ℝ,W) I₃ (B.roundPatch r) t w) =
      (1+|r|⁻¹)^4 * r^2 *
        ⟪fderiv ℝ Archimedes.chart t v, fderiv ℝ Archimedes.chart t w⟫ := by
  have hp : B.roundPatch r t ∈ B.C := B.invC (B.round_target hr ht)
  rw [B.metric hp,B.round_tangent hr ht,B.round_tangent hr ht,
    real_inner_smul_left,real_inner_smul_right,u,B.round_inverse hr ht,
    norm_smul,chart_norm ht,Real.norm_eq_abs,mul_one]
  ring

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
