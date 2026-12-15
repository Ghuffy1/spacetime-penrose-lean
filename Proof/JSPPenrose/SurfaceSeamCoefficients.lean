module

public import JSPPenrose.SurfaceStabilityGap
public import JSPPenrose.SurfaceMomentumRow

/-!
The signed tangential trace and mixed covector of an actual surface define
the collar's prescribed initial coefficient and field. Their values give
the normal-row matching identities for trace-reversed momentum.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def seamInitialCoefficient (normal : surface.UnitNormalField data) (sign : HorizonSign) (point : S) : ℝ :=
  -(sign.factor * surface.tangentialTrace data point (normal.value point)) / 2

theorem tangentialTrace_smooth (normal : surface.UnitNormalField data) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => surface.tangentialTrace data point (normal.value point)) := by
  intro point
  have htrace : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (data.intrinsicTrace data.secondFundamentalForm) (surface.map point) :=
    data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt
  have hnormal := normal.extension_smooth point
  have hnormalTensor := SmoothInitialData.tensorEvaluation_smoothAt
    data.tensor_smooth.contMDiffAt hnormal hnormal
  have hsmooth := (htrace.sub hnormalTensor).comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [normal.extension_agrees point] with other hother
  simp only [surface.tangentialTrace_eq, Function.comp_apply, hother]

theorem seamInitialCoefficient_smooth (normal : surface.UnitNormalField data) (sign : HorizonSign) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (normal.seamInitialCoefficient sign) := by
  have hsign : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => sign.factor) := contMDiff_const
  have hhalf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => (2 : ℝ)⁻¹) := contMDiff_const
  have hsmooth := (hsign.mul normal.tangentialTrace_smooth).neg.mul hhalf
  have hequal : normal.seamInitialCoefficient sign =
      (fun point => -(sign.factor * surface.tangentialTrace data point (normal.value point))) *
        (fun _ : S => (2 : ℝ)⁻¹) := by
    funext point
    simp only [seamInitialCoefficient, Pi.mul_apply, div_eq_mul_inv]
  rw [hequal]
  exact hsmooth

theorem seamInitialCoefficient_normal_row (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) :
    2 * sign.factor * normal.seamInitialCoefficient sign point =
      data.traceReversedData.secondFundamentalForm (surface.map point)
        (normal.value point) (normal.value point) := by
  rw [normal.traceReversed_normal_normal]
  cases sign <;> simp [seamInitialCoefficient, HorizonSign.factor] <;> ring

theorem signedStabilityDrift_normal_row (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (point : S) (tangent : SurfaceTangent point) :
    sign.factor * surface.inducedMetric data point (normal.signedStabilityDrift sign point) tangent =
      data.traceReversedData.secondFundamentalForm (surface.map point)
        (normal.value point) (surface.differential point tangent) := by
  rw [normal.traceReversed_normal_tangent]
  change sign.factor * surface.inducedMetric data point (sign.factor • normal.mixedTensorVector point)
    tangent = _
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [normal.mixedTensorVector_pairing]
  cases sign <;> simp [HorizonSign.factor]

theorem seam_mean_jump (normal : surface.UnitNormalField data) (sign : HorizonSign) (point : S) :
    2 * normal.seamInitialCoefficient sign point - normal.meanCurvature point =
      -normal.nullExpansion sign point := by
  simp only [seamInitialCoefficient, UnitNormalField.nullExpansion, JSPPenrose.nullExpansion]
  ring

theorem seam_mean_strict (normal : surface.UnitNormalField data) (sign : HorizonSign) (point : S)
    (htrapped : normal.nullExpansion sign point < 0) :
    normal.meanCurvature point < 2 * normal.seamInitialCoefficient sign point := by
  have h := normal.seam_mean_jump sign point
  linarith

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
