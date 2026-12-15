module

public import JSPPenrose.GlobalSurfaceNormalMotion
public import JSPPenrose.InteriorSmoothEmbedding

/-!
The common ambient normal motion yields actual smooth embedded surface
slices for one uniform two-sided interval. Compactness keeps every slice
inside the manifold interior.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_moving_embedded_surfaces (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed) :
    ∃ radius > (0 : ℝ), ∃ deformation : ℝ × S → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ deformation
        (Ioo (-radius) radius ×ˢ univ) ∧
      (∀ point, deformation (0, point) = surface.map point) ∧
      (∀ parameter, |parameter| < radius →
        IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun point => deformation (parameter, point)) ∧
        ∀ point, (𝓡∂ 3).IsInteriorPoint (deformation (parameter, point))) ∧
      ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun parameter => deformation (parameter, point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
  obtain ⟨outerRadius, motionSet, family, houterRadius, hmotionCompact,
      hzero, hjoint, hregular, hfixed, hvelocity⟩ :=
    normal.exists_global_normal_motion hinterior speed hspeed
  let deformation : ℝ × S → M := fun pair => family pair.1 (surface.map pair.2)
  have hdeformation : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ deformation
      (Ioo (-outerRadius) outerRadius ×ˢ univ) :=
    hjoint.comp (contMDiffOn_fst.prodMk
      (surface.smoothEmbedding.contMDiff.comp_contMDiffOn contMDiffOn_snd))
      (fun _ hpair => ⟨hpair.1, mem_univ _⟩)
  have hdeformationZero (point : S) : deformation (0, point) = surface.map point := by
    change family 0 (surface.map point) = surface.map point
    exact congrFun hzero (surface.map point)
  have hnear : ∀ᶠ parameter in 𝓝 (0 : ℝ),
      ∀ point : S, (𝓡∂ 3).IsInteriorPoint (deformation (parameter, point)) := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun parameter point => (𝓡∂ 3).IsInteriorPoint (deformation (parameter, point))) ?_
    · simpa only [mem_univ, forall_const] using h
    · intro point _
      have hbase : (0, point) ∈ Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S) :=
        ⟨⟨neg_lt_zero.mpr houterRadius, houterRadius⟩, mem_univ point⟩
      have hcontinuous := (hdeformation (0, point) hbase).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hbase) |>.continuousAt
      have hpointInterior : (𝓡∂ 3).IsInteriorPoint (deformation (0, point)) := by
        rw [hdeformationZero]
        exact hinterior point
      exact hcontinuous.eventually
        (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hpointInterior)
  obtain ⟨innerRadius, hinnerRadius, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let radius := min outerRadius innerRadius
  have hradius : 0 < radius := lt_min houterRadius hinnerRadius
  refine ⟨radius, hradius, deformation,
    hdeformation.mono (fun _ hpair => ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hpair.1.1,
      hpair.1.2.trans_le (min_le_left _ _)⟩, hpair.2⟩), hdeformationZero, ?_, hvelocity⟩
  intro parameter hparameter
  have houter : |parameter| < outerRadius := hparameter.trans_le (min_le_left _ _)
  have hinteriorNow : ∀ point : S, (𝓡∂ 3).IsInteriorPoint (deformation (parameter, point)) :=
    hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      hparameter.trans_le (min_le_right _ _))
  have hcurrent := hregular parameter houter
  have hfamilySmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (family parameter) := by
    intro point
    have hbase : (parameter, point) ∈ Ioo (-outerRadius) outerRadius ×ˢ (univ : Set M) :=
      ⟨abs_lt.mp houter, mem_univ point⟩
    have hlocal := (hjoint (parameter, point) hbase).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hbase)
    exact hlocal.comp point (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨isSmoothEmbedding_of_interior (fun point => deformation (parameter, point))
    (hfamilySmooth.comp surface.smoothEmbedding.contMDiff)
    (hcurrent.1.isEmbedding.comp surface.smoothEmbedding.isEmbedding) ?_ hinteriorNow, hinteriorNow⟩
  intro point
  change Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (family parameter ∘ surface.map) point)
  rw [mfderiv_comp point (hfamilySmooth.mdifferentiableAt (by simp))
    (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))]
  exact (hcurrent.2 (surface.map point)).comp (surface.differential_injective point)

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
