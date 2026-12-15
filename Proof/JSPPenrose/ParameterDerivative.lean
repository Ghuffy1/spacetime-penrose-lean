module

public import JSPPenrose.GlobalInitialData
public import JSPPenrose.EmbeddedSurface
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
Differentiation in the real parameter of a jointly smooth function on
real time times a surface. The derivative is the action of the actual
manifold differential on the smooth time-direction vector field.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def timeDirection (pair : ℝ × S) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) pair := (1, 0)

theorem timeDirection_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)).tangent ∞
      (fun pair : ℝ × S => TotalSpace.mk' (ℝ × SurfacePoint) pair (timeDirection pair)) := by
  have htime : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun time : ℝ => TotalSpace.mk' ℝ time (1 : TangentSpace 𝓘(ℝ, ℝ) time)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hspace : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (zeroSection SurfacePoint (SurfaceTangent : S → Type _)) :=
    contMDiff_zeroSection _ _
  simpa +instances only [timeDirection, equivTangentBundleProd,
    Equiv.coe_fn_symm_mk, Function.comp_apply, zeroSection] using!
    ((contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (M := ℝ) (M' := S) (n := ∞)).comp
        ((htime.comp contMDiff_fst).prodMk (hspace.comp contMDiff_snd)))

def parameterDerivative (function : ℝ × S → ℝ) (pair : ℝ × S) : ℝ :=
  mvfderiv (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) function pair (timeDirection pair)

theorem parameterDerivative_hasDerivAt (function : ℝ × S → ℝ) (pair : ℝ × S)
    (hfunction : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) function pair) :
    HasDerivAt (fun time => function (time, pair.2)) (parameterDerivative function pair) pair.1 := by
  have hpath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun time : ℝ => (time, pair.2)) pair.1
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SurfaceTangent pair.2)) :=
    (hasMFDerivAt_id pair.1).prodMk (hasMFDerivAt_const pair.2 pair.1)
  have h := (hfunction.hasMFDerivAt.comp pair.1 hpath).hasFDerivAt.hasDerivAt
  simpa +instances only [parameterDerivative, timeDirection, mvfderiv, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] using! h

theorem parameterDerivative_smoothOn (function : ℝ × S → ℝ) (domain : Set (ℝ × S))
    (hdomain : IsOpen domain)
    (hfunction : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ function domain) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (parameterDerivative function) domain := by
  intro pair hpair
  exact (((hfunction pair hpair).contMDiffAt (hdomain.mem_nhds hpair)).mvfderiv
    timeDirection_smooth.contMDiffAt (by simp)).contMDiffWithinAt

end

end JSPPenrose
