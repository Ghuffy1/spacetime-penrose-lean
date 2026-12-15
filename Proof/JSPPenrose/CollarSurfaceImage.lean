import JSPPenrose.SmoothClosedSurface

/-! Transport of an embedded compact surface to a second manifold requires smoothness, injectivity and a nonsingular differential only on the surface. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N}
  {Ω D U : Set M} {F : M → N} {L : ℝ≥0}


variable [T2Space N]

def surfaceTransfer (surface : SmoothClosedSurface M) (map : M → N)
    (hsmooth : ∀ p ∈ surface.carrier, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ map p)
    (hinj : InjOn map surface.carrier)
    (hderivative : ∀ p ∈ surface.carrier, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) map p)) :
    SmoothClosedSurface N := by
  let e := Equiv.Set.imageOfInjOn map surface.carrier hinj
  have hcomposition' : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (map ∘ (Subtype.val : surface.carrier → M)) :=
    fun p => (hsmooth _ p.property).comp p (surface.inclusion_smooth p)
  have ce : Continuous e := hcomposition'.continuous.subtype_mk (fun p => mem_image_of_mem map p.2)
  let equiv := e.toHomeomorphOfContinuousClosed ce ce.isClosedMap
  let equivalence := equiv.symm
  letI := SurfaceChartTransport.chartedSpace equivalence
  letI := SurfaceChartTransport.isManifold equivalence
  let changeCoordinates := SurfaceChartTransport.diffeomorph equivalence
  let inclusion := (map ∘ (Subtype.val : surface.carrier → M)) ∘ equivalence
  have hinclusion : inclusion = (Subtype.val : map '' surface.carrier → N) := by
    funext point
    exact congrArg Subtype.val (equiv.apply_symm_apply point)
  have hcomposition : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ inclusion :=
    hcomposition'.comp changeCoordinates.contMDiff
  have hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) inclusion point) := by
    intro point
    have hequivalence := changeCoordinates.mdifferentiable (by simp) point
    have hsource := surface.inclusion_smooth.mdifferentiable (by simp) (equivalence point)
    have hmap := (hsmooth _ (equivalence point).property).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3)
      ((map ∘ (Subtype.val : surface.carrier → M)) ∘ equivalence) point)
    rw [mfderiv_comp point (hmap.comp _ hsource) hequivalence,
      mfderiv_comp (equivalence point) hmap hsource]
    exact (hderivative _ (equivalence point).property).comp
      ((surface.differential_injective (equivalence point)).comp
        (changeCoordinates.isInvertible_mfderiv (by simp)).injective)
  exact {
    carrier := map '' surface.carrier
    inclusion_smooth := by simpa only [hinclusion] using hcomposition
    differential_injective := by
      intro point
      rw [← hinclusion]
      exact hinjective point
    isCompact := surface.isCompact.image_of_continuousOn
      (fun p hp => (hsmooth p hp).continuousAt.continuousWithinAt)
  }

theorem surfaceTransfer_carrier (surface : SmoothClosedSurface M) (f : M → N)
    (hs : ∀ p ∈ surface.carrier, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ f p)
    (hi : InjOn f surface.carrier)
    (hd : ∀ p ∈ surface.carrier, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p)) :
    (surfaceTransfer surface f hs hi hd).carrier = f '' surface.carrier := rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
