module

public import JSPPenrose.CollarTimeScaling

/-!
The complete differential of the fibrewise time change. Its tangential
time component is retained away from the zero leaf.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem timeScaling_differential (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) (point : S × ℝ)
    (vector : SurfaceTangent point.1 × ℝ) :
    mfderiv model model (timeScaling weight hweight hnonzero) point vector =
      (vector.1, weight point.1 * vector.2 +
        point.2 * mvfderiv (I := 𝓡 2) weight point.1 vector.1) := by
  have hweightAt : MDifferentiableAt model 𝓘(ℝ, ℝ)
      (fun pair : S × ℝ => weight pair.1) point :=
    (hweight.comp contMDiff_fst).contMDiffAt.mdifferentiableAt (by simp)
  have hproduct := (hasMFDerivAt_snd point).mul hweightAt.hasMFDerivAt
  have hweightDerivative := mfderiv_comp (I := model) (I' := 𝓡 2)
    (I'' := 𝓘(ℝ, ℝ)) (f := Prod.fst) (g := weight) point
    (hweight.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_fst
  rw [mfderiv_fst] at hweightDerivative
  have hweightValueDerivative := congrArg
    (fun derivative => (NormedSpace.fromTangentSpace (weight point.1)).toContinuousLinearMap.comp derivative)
    hweightDerivative
  change mvfderiv (I := model) (fun pair : S × ℝ => weight pair.1) point =
    (mvfderiv (I := 𝓡 2) weight point.1).comp
      (ContinuousLinearMap.fst ℝ (SurfaceTangent point.1) ℝ) at hweightValueDerivative
  change mfderiv model model (fun pair : S × ℝ => (pair.1, pair.2 * weight pair.1)) point vector = _
  erw [mfderiv_prodMk mdifferentiableAt_fst hproduct.mdifferentiableAt, mfderiv_fst, hproduct.mfderiv]
  apply Prod.ext
  · rfl
  · change point.2 * mvfderiv (I := model)
        (fun pair : S × ℝ => weight pair.1) point vector +
        weight point.1 * vector.2 = _
    rw [hweightValueDerivative]
    change point.2 * mvfderiv (I := 𝓡 2) weight point.1 vector.1 +
        weight point.1 * vector.2 = _
    ring

end

end JSPPenrose.ProductCollar
