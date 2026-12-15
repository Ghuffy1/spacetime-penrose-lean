module

public import JSPPenrose.DefiningFunctionOrientation

/-!
The outward unit-normal field of a regular region whose complete frontier
is a represented interior surface. Local defining functions glue because
their positive sides agree.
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

def outwardDefiningFunction (surface : EmbeddedSurface M S) (region : Set M)
    (hregular : closure (interior region) = region) (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S) : M → ℝ :=
  Classical.choose (surface.exists_local_outward_definingFunction hregular hfrontier.le point
    (by rw [hfrontier]; exact mem_range_self point) (hinterior point))

theorem outwardDefiningFunction_spec (surface : EmbeddedSurface M S) (region : Set M)
    (hregular : closure (interior region) = region) (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S) :
    let function := surface.outwardDefiningFunction region hregular hfrontier hinterior point
    ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function x ∧
      mvfderiv (I := 𝓡∂ 3) function x ≠ 0 ∧
      (x ∈ region ↔ function x ≤ 0) ∧ (x ∈ range surface.map ↔ function x = 0) :=
  Classical.choose_spec (surface.exists_local_outward_definingFunction hregular hfrontier.le point
    (by rw [hfrontier]; exact mem_range_self point) (hinterior point))

def outwardUnitNormal (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region) (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    surface.UnitNormalField data where
  value point := data.unitGradient
    (surface.outwardDefiningFunction region hregular hfrontier hinterior point) (surface.map point)
  isUnitNormal point := by
    let function := surface.outwardDefiningFunction region hregular hfrontier hinterior point
    have hlocal := surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point
    have hpoint := hlocal.self_of_nhds
    apply data.unitGradient_isUnitNormalAt surface point hpoint.1 hpoint.2.1
    have hzero := hpoint.2.2.2.mp (mem_range_self point)
    filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hlocal]
      with other hother
    exact (hother.2.2.2.mp (mem_range_self other)).trans hzero.symm
  exists_extension point := by
    let function := surface.outwardDefiningFunction region hregular hfrontier hinterior point
    have hlocal := surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point
    have hpoint := hlocal.self_of_nhds
    refine ⟨data.unitGradient function, data.unitGradient_smooth hpoint.1 hpoint.2.1, ?_⟩
    obtain ⟨neighborhood, hsubset, hopen, hmember⟩ := mem_nhds_iff.mp hlocal
    filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hmember)] with other hother
    apply surface.unitGradient_eq_of_local_outward_functions data region other (hinterior other)
    · exact Filter.eventually_of_mem (hopen.mem_nhds hother) hsubset
    · exact surface.outwardDefiningFunction_spec region hregular hfrontier hinterior other

theorem outwardUnitNormal_value (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S) :
    (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point =
      data.unitGradient (surface.outwardDefiningFunction region hregular hfrontier hinterior point)
        (surface.map point) := rfl

theorem outwardUnitNormal_value_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S)
    {function : M → ℝ}
    (hfunction : ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function x ∧ mvfderiv (I := 𝓡∂ 3) function x ≠ 0 ∧
      (x ∈ region ↔ function x ≤ 0) ∧ (x ∈ range surface.map ↔ function x = 0)) :
    (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point =
      data.unitGradient function (surface.map point) :=
  surface.unitGradient_eq_of_local_outward_functions data region point (hinterior point)
    (surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point) hfunction

theorem outwardUnitNormal_derivative_pos (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S)
    {function : M → ℝ}
    (hfunction : ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function x ∧ mvfderiv (I := 𝓡∂ 3) function x ≠ 0 ∧
      (x ∈ region ↔ function x ≤ 0) ∧ (x ∈ range surface.map ↔ function x = 0)) :
    0 < mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      ((surface.outwardUnitNormal data region hregular hfrontier hinterior).value point) := by
  rw [surface.outwardUnitNormal_value_eq data region hregular hfrontier hinterior point hfunction]
  exact data.unitGradient_derivative_pos hfunction.self_of_nhds.2.1

end

end JSPPenrose.EmbeddedSurface
