module

public import JSPPenrose.EnclosureEndComponent

/-!
An outward unit normal enters the complementary side of its defining region.
When that complement is connected, its short outward rays can be joined there
to any specified point of the asymptotic end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem eventually_pos_of_hasDerivAt_pos {function : ℝ → ℝ} {derivative : ℝ}
    (hderivative : HasDerivAt function derivative 0) (hzero : function 0 = 0)
    (hpositive : 0 < derivative) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ), 0 < function parameter := by
  have hslope : Tendsto (fun parameter => parameter⁻¹ * function parameter)
      (𝓝[>] (0 : ℝ)) (𝓝 derivative) := by
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      hderivative.tendsto_slope_zero_right
  filter_upwards [hslope.eventually (isOpen_Ioi.mem_nhds hpositive),
    self_mem_nhdsWithin] with parameter hslope hparameter
  exact pos_of_mul_pos_right hslope (inv_nonneg.mpr hparameter.le)

namespace EmbeddedSurface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem outwardUnitNormal_enters_complement (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) (point : S) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ),
      chartRay (surface.map point)
        ((surface.outwardUnitNormal data region hregular hfrontier hinterior).value point)
        parameter ∈ regionᶜ := by
  let function := surface.outwardDefiningFunction region hregular hfrontier hinterior point
  let normal := (surface.outwardUnitNormal data region hregular hfrontier hinterior).value point
  have hlocal := surface.outwardDefiningFunction_spec region hregular hfrontier hinterior point
  have hpoint := hlocal.self_of_nhds
  have hzero : (function ∘ chartRay (surface.map point) normal) 0 = 0 := by
    rw [Function.comp_apply, chartRay_zero]
    exact hpoint.2.2.2.mp (mem_range_self point)
  have hderivative := chartRay_comp_hasDerivAt (surface.map point) normal (hinterior point)
    (hpoint.1.mdifferentiableAt (by simp))
  have hpositive := surface.outwardUnitNormal_derivative_pos data region hregular hfrontier
    hinterior point hlocal
  have hvalues := eventually_pos_of_hasDerivAt_pos hderivative hzero hpositive
  have hnear := (chartRay_continuousAt_zero (surface.map point) normal (hinterior point)).eventually
    (by simpa only [chartRay_zero] using hlocal)
  filter_upwards [hvalues, hnear.filter_mono nhdsWithin_le_nhds] with parameter hvalue hregion
  intro hinside
  exact hvalue.not_ge (hregion.2.2.1.mp hinside)

theorem outwardUnitNormal_joins_complement_point (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (region : Set M)
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = range surface.map)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (hconnected : IsConnected regionᶜ) (point : S) (outsidePoint : M)
    (houtside : outsidePoint ∈ regionᶜ) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ), JoinedIn regionᶜ
      (chartRay (surface.map point)
        ((surface.outwardUnitNormal data region hregular hfrontier hinterior).value point) parameter)
      outsidePoint := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have hclosed : IsClosed region := by
    rw [← hregular]
    exact isClosed_closure
  have hpaths := hclosed.isOpen_compl.isConnected_iff_isPathConnected.mp hconnected
  filter_upwards [surface.outwardUnitNormal_enters_complement data region hregular hfrontier
    hinterior point] with parameter hparameter
  exact hpaths.joinedIn _ hparameter outsidePoint houtside

end EmbeddedSurface

end

end JSPPenrose
