module

public import JSPPenrose.NormalCollarCoordinate
public import JSPPenrose.CompactScalarLocalization

/-!
The actual collar time has a globally smooth compactly supported
representative equal to it on a common neighborhood of the zero slice.
The same function defines every slice in a smaller uniform strip.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_global_collar_defining_function (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M) (radius : ℝ) (hradius : 0 < radius)
    (hsource : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S))
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (speed : S → ℝ) (hspeed : ∀ point, 0 < speed point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧ HasCompactSupport function ∧
      ∃ innerRadius > (0 : ℝ), innerRadius ≤ radius ∧
      (∀ parameter, |parameter| < innerRadius → ∀ point, function (collar (parameter, point)) = parameter) ∧
      (∀ point, function (surface.map point) = 0 ∧
        mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0 ∧
        data.gradient function (surface.map point) = (speed point)⁻¹ • normal.value point ∧
        data.unitGradient function (surface.map point) = normal.value point) := by
  have hpointSource (point : S) : ((0 : ℝ), point) ∈ collar.source := by
    rw [hsource]
    exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ point⟩
  have hinside : range surface.map ⊆ collar.target := by
    rintro _ ⟨point, rfl⟩
    rw [← hzero point]
    exact collar.map_source (hpointSource point)
  obtain ⟨function, hfunction, hcompact, neighborhood, hopen, hsurface, htarget, hagrees⟩ :=
    exists_compact_smooth_scalar_localization (range surface.map) collar.target surface.compact_range
      collar.open_target hinside (collarTime collar) (collarTime_smooth collar hinverse)
  have hnear : ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ point : S, collar (parameter, point) ∈ neighborhood := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun parameter point => collar (parameter, point) ∈ neighborhood) ?_
    · simpa only [mem_univ, forall_const] using h
    · intro point _
      apply (collar.continuousAt (hpointSource point)).preimage_mem_nhds
      apply hopen.mem_nhds
      rw [hzero]
      exact hsurface (mem_range_self point)
  obtain ⟨timeRadius, htimeRadius, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let innerRadius := min radius timeRadius
  have hinner : 0 < innerRadius := lt_min hradius htimeRadius
  refine ⟨function, hfunction, hcompact, innerRadius, hinner, min_le_left _ _, ?_, ?_⟩
  · intro parameter hparameter point
    have hnearby : collar (parameter, point) ∈ neighborhood :=
      hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        hparameter.trans_le (min_le_right _ _)) point
    rw [hagrees hnearby]
    apply collarTime_apply
    rw [hsource]
    exact ⟨abs_lt.mp (hparameter.trans_le (min_le_left _ _)), mem_univ point⟩
  · intro point
    have hpoint := hsurface (mem_range_self point)
    have hgerm : function =ᶠ[𝓝 (surface.map point)] collarTime collar :=
      hagrees.eventuallyEq_of_mem (hopen.mem_nhds hpoint)
    have hderivative : mvfderiv (I := 𝓡∂ 3) function (surface.map point) =
        mvfderiv (I := 𝓡∂ 3) (collarTime collar) (surface.map point) := by
      ext vector
      exact congrArg (fun derivative : SpatialTangent (surface.map point) →L[ℝ] ℝ => derivative vector)
        (hgerm.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)))
    have hgradient : data.gradient function (surface.map point) =
        data.gradient (collarTime collar) (surface.map point) := by
      unfold SmoothInitialData.gradient
      rw [hderivative]
    have hunit : data.unitGradient function (surface.map point) =
        data.unitGradient (collarTime collar) (surface.map point) := by
      unfold SmoothInitialData.unitGradient
      rw [hgradient]
    have hcoordinate := normal.collarTime_gradient_at_zero collar speed hzero hforward hinverse hvelocity
      point (hpointSource point) (hspeed point)
    have hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0 := by
      rw [hderivative]
      exact hcoordinate.2.1
    exact ⟨(hagrees hpoint).trans hcoordinate.1, hregular,
      hgradient.trans hcoordinate.2.2.1, hunit.trans hcoordinate.2.2.2⟩

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
