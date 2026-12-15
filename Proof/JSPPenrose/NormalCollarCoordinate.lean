module

public import JSPPenrose.NormalCoordinateGradient
public import JSPPenrose.NormalFamilyDifferential

/-!
The time coordinate of an actual smooth normal collar is a regular
local defining function. Its first derivative and unit gradient are
computed from the inverse identity of the collar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def collarTime (collar : OpenPartialHomeomorph (ℝ × S) M) (ambient : M) : ℝ :=
  (collar.symm ambient).1

theorem collarTime_smooth (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (collarTime collar) collar.target := by
  intro ambient hambient
  exact (contMDiffAt_fst.comp ambient
    ((hinverse ambient hambient).contMDiffAt (collar.open_target.mem_nhds hambient))).contMDiffWithinAt

theorem collarTime_apply (collar : OpenPartialHomeomorph (ℝ × S) M)
    {pair : ℝ × S} (hpair : pair ∈ collar.source) :
    collarTime collar (collar pair) = pair.1 :=
  congrArg Prod.fst (collar.left_inv hpair)

theorem collarTime_mvfderiv_comp (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    {pair : ℝ × S} (hpair : pair ∈ collar.source)
    (vector : ℝ × SurfaceTangent pair.2) :
    mvfderiv (I := 𝓡∂ 3) (collarTime collar) (collar pair)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar pair vector) = vector.1 := by
  have htime : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (collarTime collar) (collar pair) :=
    (((collarTime_smooth collar hinverse) (collar pair) (collar.map_source hpair)).contMDiffAt
      (collar.open_target.mem_nhds (collar.map_source hpair))).mdifferentiableAt (by simp)
  have hcollar : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar pair :=
    ((hforward pair hpair).contMDiffAt (collar.open_source.mem_nhds hpair)).mdifferentiableAt (by simp)
  have hequal : (collarTime collar ∘ collar) =ᶠ[𝓝 pair] Prod.fst := by
    filter_upwards [collar.open_source.mem_nhds hpair] with other hother
    exact collarTime_apply collar hother
  rw [← mvfderiv_comp_apply pair htime hcollar vector]
  change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ)
    (collarTime collar ∘ collar) pair vector = vector.1
  rw [hequal.mfderiv_eq, mfderiv_fst]
  rfl

theorem collarTime_gradient_at_zero (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M) (speed : S → ℝ)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)))
    (point : S) (hpoint : ((0 : ℝ), point) ∈ collar.source) (hspeed : 0 < speed point) :
    collarTime collar (surface.map point) = 0 ∧
      mvfderiv (I := 𝓡∂ 3) (collarTime collar) (surface.map point) ≠ 0 ∧
      data.gradient (collarTime collar) (surface.map point) = (speed point)⁻¹ • normal.value point ∧
      data.unitGradient (collarTime collar) (surface.map point) = normal.value point := by
  have hsmooth := ((hforward (0, point) hpoint).contMDiffAt
    (collar.open_source.mem_nhds hpoint)).mdifferentiableAt (by simp)
  let derivative := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) collar (0, point)
  have htimePath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun parameter : ℝ => (parameter, point)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] SurfaceTangent point)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const point (0 : ℝ))
  have htimeDerivative : derivative (1, 0) = speed point • normal.value point := by
    have hequal := hasMFDerivAt_unique (hsmooth.hasMFDerivAt.comp 0 htimePath) (hvelocity point)
    have h := congrArg (fun linear : ℝ →L[ℝ] SpatialTangent (surface.map point) => linear (1 : ℝ)) hequal
    change derivative (1, 0) = (1 : ℝ) • (speed point • normal.value point) at h
    simpa only [one_smul] using h
  have hspacePath : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun other : S => ((0 : ℝ), other)) point
      ((0 : SurfaceTangent point →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (SurfaceTangent point))) :=
    (hasMFDerivAt_const (0 : ℝ) point).prodMk (hasMFDerivAt_id point)
  have hspaceChain := hsmooth.hasMFDerivAt.comp point hspacePath
  change HasMFDerivAt (𝓡 2) (𝓡∂ 3) (fun other : S => collar (0, other)) point
    (derivative.comp ((0 : SurfaceTangent point →L[ℝ] ℝ).prod
      (ContinuousLinearMap.id ℝ (SurfaceTangent point)))) at hspaceChain
  have hzeroFunction : (fun other : S => collar (0, other)) = surface.map := funext hzero
  rw [hzeroFunction] at hspaceChain
  have hspaceDerivative (vector : SurfaceTangent point) :
      derivative (0, vector) = surface.differential point vector := by
    have hequal := hasMFDerivAt_unique hspaceChain
      (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp) |>.hasMFDerivAt)
    have h := congrArg (fun linear : SurfaceTangent point →L[ℝ] SpatialTangent (surface.map point) =>
      linear vector) hequal
    change derivative (0, vector) = surface.differential point vector at h
    exact h
  have htime : mvfderiv (I := 𝓡∂ 3) (collarTime collar) (surface.map point)
      (speed point • normal.value point) = 1 := by
    have h := collarTime_mvfderiv_comp collar hforward hinverse hpoint (1, 0)
    change mvfderiv (I := 𝓡∂ 3) (collarTime collar) (collar (0, point)) (derivative (1, 0)) = 1 at h
    rwa [htimeDerivative, hzero] at h
  have htangent (vector : SurfaceTangent point) :
      mvfderiv (I := 𝓡∂ 3) (collarTime collar) (surface.map point)
        (surface.differential point vector) = 0 := by
    have h := collarTime_mvfderiv_comp collar hforward hinverse hpoint (0, vector)
    change mvfderiv (I := 𝓡∂ 3) (collarTime collar) (collar (0, point)) (derivative (0, vector)) = 0 at h
    rwa [hspaceDerivative, hzero] at h
  refine ⟨?_, normal.coordinate_regular_of_normal_rate (collarTime collar) point _ htime,
    normal.gradient_eq_inverse_speed_of_pairings (collarTime collar) point _ hspeed.ne' htime htangent,
    normal.unitGradient_eq_of_positive_speed_pairings (collarTime collar) point _ hspeed htime htangent⟩
  rw [← hzero point]
  exact collarTime_apply collar hpoint

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
