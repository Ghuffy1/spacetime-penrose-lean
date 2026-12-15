module

public import JSPPenrose.SurfaceEndDirection

/-!
Local smooth sublevel descriptions characterize the regular enclosing
regions used in the boundary conditions. Nonzero derivatives supply points
on both sides of the surface and interior points approaching its boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem eventually_neg_of_hasDerivAt_neg {function : ℝ → ℝ} {derivative : ℝ}
    (hderivative : HasDerivAt function derivative 0) (hzero : function 0 = 0)
    (hnegative : derivative < 0) :
    ∀ᶠ parameter in 𝓝[>] (0 : ℝ), function parameter < 0 := by
  have hpositive := eventually_pos_of_hasDerivAt_pos hderivative.neg
    (by simp only [Pi.neg_apply, hzero, neg_zero]) (neg_pos.mpr hnegative)
  simpa only [Pi.neg_apply, neg_pos] using hpositive

theorem derivative_nonneg_of_eventually_nonneg_right {function : ℝ → ℝ} {derivative : ℝ}
    (hderivative : HasDerivAt function derivative 0) (hzero : function 0 = 0)
    (hvalues : ∀ᶠ parameter in 𝓝[>] (0 : ℝ), 0 ≤ function parameter) :
    0 ≤ derivative := by
  have hslope : Tendsto (fun parameter => parameter⁻¹ * function parameter)
      (𝓝[>] (0 : ℝ)) (𝓝 derivative) := by
    simpa only [zero_add, hzero, sub_zero, smul_eq_mul] using
      hderivative.tendsto_slope_zero_right
  apply ge_of_tendsto hslope
  filter_upwards [hvalues, self_mem_nhdsWithin] with parameter hvalue hparameter
  exact mul_nonneg (inv_nonneg.mpr hparameter.le) hvalue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem local_sublevel_mem_closure_interior_and_frontier (data : SmoothInitialData M)
    {region : Set M} {function : M → ℝ} {point : M}
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hzero : function point = 0)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (hlocal : ∀ᶠ other in 𝓝 point,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function other ∧
      (other ∈ region ↔ function other ≤ 0)) :
    point ∈ closure (interior region) ∧ point ∈ frontier region := by
  let normal := data.unitGradient function point
  have hpositive : 0 < mvfderiv (I := 𝓡∂ 3) function point normal :=
    data.unitGradient_derivative_pos hregular
  have hdifferentiable := hlocal.self_of_nhds.1.mdifferentiableAt (by simp)
  have hplusDerivative := chartRay_comp_hasDerivAt point normal hinterior hdifferentiable
  have hminusDerivative := chartRay_comp_hasDerivAt point (-normal) hinterior hdifferentiable
  have hplusZero : (function ∘ chartRay point normal) 0 = 0 := by
    rw [Function.comp_apply, chartRay_zero, hzero]
  have hminusZero : (function ∘ chartRay point (-normal)) 0 = 0 := by
    rw [Function.comp_apply, chartRay_zero, hzero]
  have hplus := eventually_pos_of_hasDerivAt_pos hplusDerivative hplusZero hpositive
  have hminus := eventually_neg_of_hasDerivAt_neg hminusDerivative hminusZero
    (by simpa only [map_neg, neg_lt_zero] using hpositive)
  have hlimit (vector : SpatialTangent point) :
      Tendsto (chartRay point vector) (𝓝[>] (0 : ℝ)) (𝓝 point) := by
    simpa only [chartRay_zero] using
      (chartRay_continuousAt_zero point vector hinterior).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨neighborhood, hsubset, hopen, hpoint⟩ := mem_nhds_iff.mp hlocal
  have hnegativeInterior {other : M} (hother : other ∈ neighborhood)
      (hnegative : function other < 0) : other ∈ interior region := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hopen.mem_nhds hother,
      (hsubset hother).1.continuousAt.eventually (isOpen_Iio.mem_nhds hnegative)]
      with nearby hnearby hvalue
    exact (hsubset hnearby).2.mpr hvalue.le
  have hclosureInterior : point ∈ closure (interior region) := by
    apply mem_closure_of_tendsto (hlimit (-normal))
    filter_upwards [hminus, (hlimit (-normal)).eventually (hopen.mem_nhds hpoint)]
      with parameter hvalue hnearby
    exact hnegativeInterior hnearby hvalue
  have hclosureComplement : point ∈ closure regionᶜ := by
    apply mem_closure_of_tendsto (hlimit normal)
    filter_upwards [hplus, (hlimit normal).eventually (hopen.mem_nhds hpoint)]
      with parameter hvalue hnearby
    intro hregion
    exact hvalue.not_ge ((hsubset hnearby).2.mp hregion)
  have hregion : point ∈ region := (hsubset hpoint).2.mpr (by simp only [hzero, le_refl])
  refine ⟨hclosureInterior, (mem_frontier_iff_notMem_interior hregion).mpr ?_⟩
  simpa only [closure_compl, Set.mem_compl_iff] using hclosureComplement

namespace ClosedSurface

def HasLocalBoundaryFunctions (surface : ClosedSurface M) (region : Set M) : Prop :=
  ∀ point : surface.carrier, ∃ function : M → ℝ, ∀ᶠ other in 𝓝 (point : M),
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function other ∧
    mvfderiv (I := 𝓡∂ 3) function other ≠ 0 ∧
    (other ∈ region ↔ function other ≤ 0) ∧
    (other ∈ surface.carrier ↔ function other = 0)

theorem hasLocalBoundaryFunctions_of_regular (surface : ClosedSurface M) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region = surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    surface.HasLocalBoundaryFunctions region := by
  intro point
  simpa only [ClosedSurface.embedded, Subtype.range_coe] using
    surface.embedded.exists_local_outward_definingFunction hregular
      (by simpa only [surface.range_embedded] using hfrontier.le) point
      (by rw [hfrontier]; exact point.property) (hinterior point)

end ClosedSurface

namespace CompactEnclosure

variable [T2Space M] {surface : ClosedSurface M} {boundary : Set M}

theorem localBoundaryFunctions_iff (enclosure : CompactEnclosure surface boundary)
    (data : SmoothInitialData M)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    surface.HasLocalBoundaryFunctions enclosure.region ↔
      closure (interior enclosure.region) = enclosure.region ∧
      frontier enclosure.region = surface.carrier := by
  constructor
  · intro hlocal
    have hsurface (point : surface.carrier) :
        point.val ∈ closure (interior enclosure.region) ∧ point.val ∈ frontier enclosure.region := by
      obtain ⟨function, hfunction⟩ := hlocal point
      have hpoint := hfunction.self_of_nhds
      exact local_sublevel_mem_closure_interior_and_frontier data (hinterior point)
        (hpoint.2.2.2.mp point.property) hpoint.2.1
        (hfunction.mono fun _ hother => ⟨hother.1, hother.2.2.1⟩)
    constructor
    · apply Subset.antisymm
      · exact enclosure.isClosed.closure_subset_iff.mpr interior_subset
      · intro point hpoint
        by_cases hinside : point ∈ interior enclosure.region
        · exact subset_closure hinside
        · have hfrontier := (mem_frontier_iff_notMem_interior hpoint).mpr hinside
          exact (hsurface ⟨point, enclosure.frontier_subset hfrontier⟩).1
    · exact Subset.antisymm enclosure.frontier_subset (fun point hpoint => (hsurface ⟨point, hpoint⟩).2)
  · rintro ⟨hregular, hfrontier⟩
    exact surface.hasLocalBoundaryFunctions_of_regular hregular hfrontier hinterior

end CompactEnclosure

end

end JSPPenrose
