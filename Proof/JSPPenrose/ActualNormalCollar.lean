module

public import JSPPenrose.MovingEmbeddedSurface
public import JSPPenrose.NormalFamilyDifferential
public import JSPPenrose.TransverseLocalInverse
public import JSPPenrose.SmoothCompactTransverseChart

/-!
A smooth nonzero normal speed on a compact interior surface is realized
by a single actual smooth collar. The slices are embedded, the zero
slice is the given surface, and the initial velocity is the prescribed
normal field.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_smooth_normal_collar (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (hspeedNonzero : ∀ point, speed point ≠ 0) :
    ∃ radius > (0 : ℝ), ∃ collar : OpenPartialHomeomorph (ℝ × S) M,
      collar.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (∀ point, collar (0, point) = surface.map point) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target ∧
      collar.target ⊆ (𝓡∂ 3).interior M ∧
      (∀ parameter, |parameter| < radius →
        IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun point => collar (parameter, point))) ∧
      ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => collar (parameter, point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
  classical
  obtain ⟨outerRadius, houterRadius, family, hsmooth, hzero, hslices, hvelocity⟩ :=
    normal.exists_moving_embedded_surfaces hinterior speed hspeed
  let domain : Set (ℝ × S) := Ioo (-outerRadius) outerRadius ×ˢ univ
  have hdomain : IsOpen domain := isOpen_Ioo.prod isOpen_univ
  have hzeroDomain (point : S) : ((0 : ℝ), point) ∈ domain :=
    ⟨⟨neg_lt_zero.mpr houterRadius, houterRadius⟩, mem_univ point⟩
  have hlocal (point : S) : ∃ chart : OpenPartialHomeomorph (ℝ × S) M,
      ((0 : ℝ), point) ∈ chart.source ∧ chart.source ⊆ domain ∧
      EqOn family chart chart.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ chart chart.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ chart.symm chart.target := by
    have hfamilyAt := (hsmooth (0, point) (hzeroDomain point)).contMDiffAt
      (hdomain.mem_nhds (hzeroDomain point))
    have hregular := normal.normal_family_differential_isInvertible family speed hzero point
      (hspeedNonzero point) (hfamilyAt.mdifferentiableAt (by simp)) (hvelocity point)
    apply exists_transverse_local_inverse family domain hdomain hsmooth point (hzeroDomain point)
      (by rw [hzero]; exact hinterior point) hregular
  choose localChart hlocalPoint hlocalDomain hlocalFormula hlocalForward hlocalBackward using hlocal
  have hinjectiveZero : Function.Injective (fun point => family (0, point)) := by
    intro first second hequal
    apply surface.smoothEmbedding.isEmbedding.injective
    simpa only [hzero] using hequal
  obtain ⟨radius, hradius, collar, hsource, hformula, hcovered, hforward, hbackward⟩ :=
    exists_smooth_compact_transverse_chart family localChart hinjectiveZero hlocalPoint
      hlocalFormula hlocalForward hlocalBackward
  have hsourceDomain : collar.source ⊆ domain := by
    intro pair hpair
    obtain ⟨point, hlocal⟩ := mem_iUnion.mp (hcovered hpair)
    exact hlocalDomain point hlocal
  have hparameter {parameter : ℝ} (hparameter : |parameter| < radius) :
      |parameter| < outerRadius := by
    let point : S := Classical.arbitrary S
    have hpair : (parameter, point) ∈ collar.source := by
      rw [hsource]
      exact ⟨abs_lt.mp hparameter, mem_univ point⟩
    exact abs_lt.mpr (hsourceDomain hpair).1
  refine ⟨radius, hradius, collar, hsource, ?_, hforward, hbackward, ?_, ?_, ?_⟩
  · intro point
    rw [hformula, hzero]
  · intro image himage
    have hpreimage := hsourceDomain (collar.map_target himage)
    have hcurrent : (𝓡∂ 3).IsInteriorPoint (family (collar.symm image)) :=
      (hslices (collar.symm image).1 (abs_lt.mpr hpreimage.1)).2 (collar.symm image).2
    rw [← hformula, collar.right_inv himage] at hcurrent
    exact hcurrent
  · intro parameter hsmall
    simpa only [hformula] using (hslices parameter (hparameter hsmall)).1
  · intro point
    have hslice : (fun parameter => collar (parameter, point)) =
        (fun parameter => family (parameter, point)) :=
      congrArg (fun map : ℝ × S → M => fun parameter => map (parameter, point)) hformula
    rw [hslice]
    exact hvelocity point

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
