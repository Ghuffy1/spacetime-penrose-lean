module

public import JSPPenrose.BoundaryNormal

/-!
Local defining functions for smooth embedded surfaces. The zero set is
the actual surface near the point, and the differential is nonzero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem realComplement_immersionAt (surface : EmbeddedSurface M S) (point : S) :
    IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point := by
  let immersion := surface.smoothEmbedding.isImmersion.isImmersionAt point
  let complement := immersion.complement
  let himmersion := immersion.isImmersionAtOfComplement_complement
  let injection : complement →ₗ[ℝ] SpatialPoint :=
    himmersion.equiv.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ SurfacePoint complement)
  have hinjective : Function.Injective injection :=
    himmersion.equiv.injective.comp (Prod.mk_right_injective 0)
  let : FiniteDimensional ℝ complement := FiniteDimensional.of_injective injection hinjective
  have hdimension : Module.finrank ℝ complement = 1 := by
    have hproduct := himmersion.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod] at hproduct
    change Module.finrank ℝ SurfacePoint + Module.finrank ℝ complement =
      Module.finrank ℝ SpatialPoint at hproduct
    have hsource : Module.finrank ℝ SurfacePoint = 2 := by simp [SurfacePoint]
    have htarget : Module.finrank ℝ SpatialPoint = 3 := by simp [SpatialPoint]
    rw [hsource, htarget] at hproduct
    omega
  let equivalence : complement ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdimension)
  exact himmersion.trans_F equivalence

variable {surface : EmbeddedSurface M S} {point : S}

def definingFunction
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (x : M) : ℝ :=
  (immersion.equiv.symm (immersion.codChart.extend (𝓡∂ 3) x)).2

theorem definingFunction_smoothAt
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    {x : M} (hx : x ∈ immersion.codChart.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (definingFunction immersion) x := by
  let projection : SpatialPoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ SurfacePoint ℝ).comp immersion.equiv.symm.toContinuousLinearMap
  exact projection.contDiff.contMDiff.contMDiffAt.comp x
    (immersion.codChart.contMDiffAt_extend immersion.codChart_mem_maximalAtlas hx)

theorem definingFunction_on_surface
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    {other : S} (hother : other ∈ immersion.domChart.source) :
    definingFunction immersion (surface.map other) = 0 := by
  have htarget : immersion.domChart.extend (𝓡 2) other ∈
      (immersion.domChart.extend (𝓡 2)).target :=
    (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using hother)
  have hnormal := immersion.writtenInCharts htarget
  simp only [Function.comp_apply] at hnormal
  rw [immersion.domChart.extend_left_inv hother] at hnormal
  change (immersion.equiv.symm (immersion.codChart.extend (𝓡∂ 3) (surface.map other))).2 = 0
  rw [hnormal, ContinuousLinearEquiv.symm_apply_apply]

theorem definingFunction_derivative
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    {x : M} (hx : x ∈ immersion.codChart.source) (vector : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (definingFunction immersion) x vector =
      (immersion.equiv.symm (show SpatialPoint from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (immersion.codChart.extend (𝓡∂ 3)) x vector)).2 := by
  let projection : SpatialPoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ SurfacePoint ℝ).comp immersion.equiv.symm.toContinuousLinearMap
  have hcomposition := mvfderiv_comp_apply x projection.differentiableAt.mdifferentiableAt
    ((immersion.codChart.contMDiffAt_extend immersion.codChart_mem_maximalAtlas hx).mdifferentiableAt
      (by simp)) vector
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcomposition
  exact hcomposition

theorem definingFunction_regular
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    {x : M} (hx : x ∈ immersion.codChart.source) :
    mvfderiv (I := 𝓡∂ 3) (definingFunction immersion) x ≠ 0 := by
  let derivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (immersion.codChart.extend (𝓡∂ 3)) x
  have hinvertible : derivative.IsInvertible := isInvertible_mfderiv_extend
    (IsManifold.maximalAtlas_subset_of_le (by simp) immersion.codChart_mem_maximalAtlas) hx
  let vector := derivative.inverse (immersion.equiv (0, 1))
  have hvector : derivative vector = immersion.equiv (0, 1) := hinvertible.self_apply_inverse _
  intro hzero
  have hvalue := definingFunction_derivative immersion hx vector
  rw [hzero, zero_apply, hvector, ContinuousLinearEquiv.symm_apply_apply] at hvalue
  norm_num at hvalue

theorem definingFunction_local_zeroSet
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ∀ᶠ x in 𝓝 (surface.map point),
      definingFunction immersion x = 0 ↔ x ∈ range surface.map := by
  obtain ⟨neighborhood, hopen, hpreimage⟩ :=
    surface.smoothEmbedding.isEmbedding.isInducing.isOpen_iff.mp immersion.domChart.open_source
  have hpoint : surface.map point ∈ neighborhood := by
    change point ∈ surface.map ⁻¹' neighborhood
    rw [hpreimage]
    exact immersion.mem_domChart_source
  let projection : SpatialPoint →L[ℝ] SurfacePoint :=
    (ContinuousLinearMap.fst ℝ SurfacePoint ℝ).comp immersion.equiv.symm.toContinuousLinearMap
  have hcoordinate : projection (immersion.codChart.extend (𝓡∂ 3) (surface.map point)) =
      immersion.domChart.extend (𝓡 2) point := by
    have hnormal := immersion.writtenInCharts
      ((immersion.domChart.extend (𝓡 2)).map_source
        (by simpa only [OpenPartialHomeomorph.extend_source] using immersion.mem_domChart_source))
    simp only [Function.comp_apply] at hnormal
    rw [immersion.domChart.extend_left_inv immersion.mem_domChart_source] at hnormal
    rw [hnormal]
    simp only [projection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hbase : projection (immersion.codChart.extend (𝓡∂ 3) (surface.map point)) ∈
      (immersion.domChart.extend (𝓡 2)).target := by
    rw [hcoordinate]
    exact (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using immersion.mem_domChart_source)
  have hcontinuous := projection.continuous.continuousAt.comp
    (immersion.codChart.continuousAt_extend (I := 𝓡∂ 3) immersion.mem_codChart_source)
  have hprojected := hcontinuous.preimage_mem_nhds
    ((immersion.domChart.isOpen_extend_target (I := 𝓡 2)).mem_nhds hbase)
  filter_upwards [hopen.mem_nhds hpoint,
    immersion.codChart.open_source.mem_nhds immersion.mem_codChart_source, hprojected]
    with x hxneighborhood hxsource hxprojection
  constructor
  · intro hzero
    let other := (immersion.domChart.extend (𝓡 2)).symm
      (projection (immersion.codChart.extend (𝓡∂ 3) x))
    have hother : other ∈ immersion.domChart.source := by
      simpa only [other, Function.comp_apply, OpenPartialHomeomorph.extend_source] using
        (immersion.domChart.extend (𝓡 2)).map_target hxprojection
    have hnormal := immersion.writtenInCharts hxprojection
    simp only [Function.comp_apply] at hnormal
    change immersion.codChart.extend (𝓡∂ 3) (surface.map other) =
      immersion.equiv (projection (immersion.codChart.extend (𝓡∂ 3) x), 0) at hnormal
    have hsplit : immersion.equiv.symm (immersion.codChart.extend (𝓡∂ 3) x) =
        (projection (immersion.codChart.extend (𝓡∂ 3) x), 0) :=
      Prod.ext rfl hzero
    have htarget : immersion.codChart.extend (𝓡∂ 3) (surface.map other) =
        immersion.codChart.extend (𝓡∂ 3) x :=
      hnormal.trans ((congrArg immersion.equiv hsplit).symm.trans
        (immersion.equiv.apply_symm_apply _))
    have hequal : surface.map other = x := by
      apply (immersion.codChart.extend (𝓡∂ 3)).injOn _ _ htarget
      · simpa only [OpenPartialHomeomorph.extend_source, mem_preimage] using
          immersion.source_subset_preimage_source hother
      · simpa only [OpenPartialHomeomorph.extend_source] using hxsource
    exact ⟨other, hequal⟩
  · rintro ⟨other, rfl⟩
    apply definingFunction_on_surface immersion
    rw [← hpreimage]
    exact hxneighborhood

theorem exists_local_definingFunction (surface : EmbeddedSurface M S) (point : S) :
    ∃ function : M → ℝ, ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function x ∧
      mvfderiv (I := 𝓡∂ 3) function x ≠ 0 ∧
      (function x = 0 ↔ x ∈ range surface.map) := by
  let immersion := surface.realComplement_immersionAt point
  refine ⟨definingFunction immersion, ?_⟩
  filter_upwards [immersion.codChart.open_source.mem_nhds immersion.mem_codChart_source,
    definingFunction_local_zeroSet immersion] with x hxsource hzero
  exact ⟨definingFunction_smoothAt immersion hxsource,
    definingFunction_regular immersion hxsource, hzero⟩

theorem exists_local_unitNormal (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S) :
    ∃ normal : SpatialVectorField M,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => TotalSpace.mk' SpatialPoint x (normal x)) (surface.map point) ∧
      ∀ᶠ other in 𝓝 point, surface.IsUnitNormalAt data other (normal (surface.map other)) := by
  obtain ⟨function, hlocal⟩ := surface.exists_local_definingFunction point
  obtain ⟨neighborhood, hsubset, hopen, hpoint⟩ := mem_nhds_iff.mp hlocal
  refine ⟨data.unitGradient function,
    data.unitGradient_smooth (hsubset hpoint).1 (hsubset hpoint).2.1, ?_⟩
  filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hpoint)] with other hother
  have hproperties := hsubset hother
  apply data.unitGradient_isUnitNormalAt surface other hproperties.1 hproperties.2.1
  rw [hproperties.2.2.mpr (mem_range_self other)]
  filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds hother)] with next hnext
  exact (hsubset hnext).2.2.mpr (mem_range_self next)

end

end JSPPenrose.EmbeddedSurface
