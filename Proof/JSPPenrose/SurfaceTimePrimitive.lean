module

public import JSPPenrose.CollarPrimitive
public import JSPPenrose.CollarProfileExtension
public import JSPPenrose.SurfaceConnection

/-!
A genuinely joint smooth time primitive for a smooth scalar family on a
surface. Local chart extensions are needed only on a compact time interval.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology Interval

variable {S : Type*} [TopologicalSpace S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def surfaceTimePrimitive (integrand : ℝ × S → ℝ) (time : ℝ) (point : S) : ℝ :=
  ∫ parameter in (0 : ℝ)..time, integrand (parameter, point)

theorem surfaceTimePrimitive_zero (integrand : ℝ × S → ℝ) (point : S) :
    surfaceTimePrimitive integrand 0 point = 0 := by
  simp only [surfaceTimePrimitive, intervalIntegral.integral_same]

theorem surfaceTimePrimitive_joint_smooth (integrand : ℝ × S → ℝ)
    (hsmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ integrand) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun pair : ℝ × S => surfaceTimePrimitive integrand pair.1 pair.2) := by
  intro pair
  let chart := extChartAt (𝓡 2) pair.2
  let bound := |pair.1| + 1
  let parameters := Icc (-bound) bound
  let profile : ℝ → SurfacePoint → ℝ := fun time coordinate => integrand (time, chart.symm coordinate)
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have htime : pair.1 ∈ Ioo (-bound) bound := by
    dsimp only [bound]
    constructor <;> linarith only [neg_abs_le pair.1, le_abs_self pair.1]
  have hbase : chart pair.2 ∈ chart.target := mem_extChartAt_target pair.2
  have hinside : parameters ×ˢ {chart pair.2} ⊆ (univ : Set ℝ) ×ˢ chart.target := by
    rintro ⟨time, coordinate⟩ ⟨_, hcoordinate⟩
    refine ⟨mem_univ _, ?_⟩
    rw [mem_singleton_iff.mp hcoordinate]
    exact hbase
  have hprofile (entry : ℝ × SurfacePoint)
      (hentry : entry ∈ (univ : Set ℝ) ×ˢ chart.target) :
      ContDiffAt ℝ ∞ (Function.uncurry profile) entry := by
    have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞ chart.symm entry.2 :=
      (contMDiffOn_extChartAt_symm pair.2).contMDiffAt
        ((isOpen_extChartAt_target pair.2).mem_nhds hentry.2)
    have hmap : ContMDiffAt 𝓘(ℝ, ℝ × SurfacePoint) ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ∞
        (fun other : ℝ × SurfacePoint => (other.1, chart.symm other.2)) entry := by
      have hleft : ContMDiffAt 𝓘(ℝ, ℝ × SurfacePoint) 𝓘(ℝ, ℝ) ∞
          (@Prod.fst ℝ SurfacePoint) entry := contDiffAt_fst.contMDiffAt
      have hright := hinverse.comp entry
        (contDiffAt_snd : ContDiffAt ℝ ∞ (@Prod.snd ℝ SurfacePoint) entry).contMDiffAt
      exact hleft.prodMk hright
    exact (hsmooth.contMDiffAt.comp entry hmap).contDiffAt
  obtain ⟨extension, neighborhood, hextension, hopen, hcontains, _hsubset, hequal⟩ :=
    CollarConstraint.exists_profile_extension_near_compact profile
      (isCompact_Icc : IsCompact parameters) isCompact_singleton
      (isOpen_univ.prod (isOpen_extChartAt_target pair.2)) hinside hprofile
  obtain ⟨parameterOpen, spatialOpen, _hparameterOpen, hspatialOpen,
      hparameterContains, hspatialContains, htube⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact parameters)
      (isCompact_singleton : IsCompact ({chart pair.2} : Set SurfacePoint)) hopen hcontains
  have hextendedPrimitive : ContDiff ℝ ∞
      (fun other : ℝ × SurfacePoint => CollarConstraint.timePrimitive extension other.1 other.2) :=
    CollarConstraint.timePrimitive_smooth extension hextension
  have hchart : ContinuousAt (fun other : ℝ × S => chart other.2) pair :=
    (continuousAt_extChartAt (I := 𝓡 2) pair.2).comp continuousAt_snd
  have hnear : (fun other : ℝ × S => surfaceTimePrimitive integrand other.1 other.2)
      =ᶠ[𝓝 pair] (fun other : ℝ × S =>
        CollarConstraint.timePrimitive extension other.1 (chart other.2)) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds htime),
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) pair.2),
      hchart.preimage_mem_nhds
        (hspatialOpen.mem_nhds (hspatialContains (mem_singleton (chart pair.2))))]
      with other hotherTime hsource hspatial
    apply intervalIntegral.integral_congr
    intro parameter hparameter
    have hparameterBound : parameter ∈ parameters := by
      change min (0 : ℝ) other.1 ≤ parameter ∧ parameter ≤ max (0 : ℝ) other.1 at hparameter
      refine ⟨?_, ?_⟩
      · exact (le_min (by linarith only [hbound]) hotherTime.1.le).trans hparameter.1
      · exact hparameter.2.trans (max_le hbound.le hotherTime.2.le)
    have hmembership : (parameter, chart other.2) ∈ parameterOpen ×ˢ spatialOpen :=
      ⟨hparameterContains hparameterBound, hspatial⟩
    have h := hequal (htube hmembership)
    change extension parameter (chart other.2) = integrand (parameter, chart.symm (chart other.2)) at h
    rw [chart.left_inv hsource] at h
    exact h.symm
  have hmap : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ × SurfacePoint) ∞
      (fun other : ℝ × S => (other.1, chart other.2)) pair := by
    apply (contMDiffAt_prod_module_iff _).mpr
    constructor
    · change ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2))
        𝓘(ℝ, ℝ) ∞ (@Prod.fst ℝ S) pair
      exact contMDiff_fst.contMDiffAt
    · change ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2))
        𝓘(ℝ, SurfacePoint) ∞ ((extChartAt (𝓡 2) pair.2) ∘ (@Prod.snd ℝ S)) pair
      exact (contMDiffAt_extChartAt (I := 𝓡 2) (x := pair.2)).comp pair
        (contMDiff_snd.contMDiffAt : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓡 2))
          (𝓡 2) ∞ (@Prod.snd ℝ S) pair)
  exact (hextendedPrimitive.comp_contMDiffAt hmap).congr_of_eventuallyEq hnear

theorem surfaceTimePrimitive_hasDerivAt (integrand : ℝ × S → ℝ)
    (hsmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ integrand)
    (time : ℝ) (point : S) :
    HasDerivAt (fun other => surfaceTimePrimitive integrand other point) (integrand (time, point)) time := by
  have hcontinuous : Continuous (fun other : ℝ => integrand (other, point)) :=
    hsmooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcontinuous.intervalIntegrable 0 time)
    hcontinuous.stronglyMeasurable.stronglyMeasurableAtFilter hcontinuous.continuousAt

end

end JSPPenrose.EmbeddedSurface
