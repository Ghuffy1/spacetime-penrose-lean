module

public import JSPPenrose.ActualNormalCollar
public import JSPPenrose.CompactScalarLocalization

/-!
A smooth function on a compact embedded surface extends through a
fixed actual collar by a fixed ambient cutoff. The extension depends
linearly on the surface function and agrees with it on the zero slice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Function Manifold Set
open scoped BigOperators Classical ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

structure CollarScalarExtension (surface : EmbeddedSurface M S) where
  collar : OpenPartialHomeomorph (ℝ × S) M
  radius : ℝ
  radius_pos : 0 < radius
  source_eq : collar.source = Ioo (-radius) radius ×ˢ (univ : Set S)
  zero_slice : ∀ point, collar (0, point) = surface.map point
  interior_target : collar.target ⊆ (𝓡∂ 3).interior M
  inverse_smooth : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target
  cutoff : M → ℝ
  cutoff_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff
  cutoff_nonnegative : ∀ point, 0 ≤ cutoff point
  cutoff_le_one : ∀ point, cutoff point ≤ 1
  cutoff_compact : HasCompactSupport cutoff
  cutoff_support : tsupport cutoff ⊆ collar.target
  cutoff_one : ∀ point : S, cutoff (surface.map point) = 1

namespace CollarScalarExtension

variable {surface : EmbeddedSurface M S}

def extend (extension : CollarScalarExtension surface) (function : S → ℝ) : M → ℝ :=
  fun point => extension.cutoff point * function (extension.collar.symm point).2

theorem extend_smooth (extension : CollarScalarExtension surface) {function : S → ℝ}
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (extension.extend function) := by
  apply contMDiff_of_tsupport
  intro point hpoint
  have hsupport : tsupport (extension.extend function) ⊆ tsupport extension.cutoff :=
    tsupport_mul_subset_left
  have htarget := extension.cutoff_support (hsupport hpoint)
  exact (extension.cutoff_smooth point).mul
    (hfunction.contMDiffAt.comp point
      ((extension.inverse_smooth point htarget).contMDiffAt
        (extension.collar.open_target.mem_nhds htarget)).snd)

theorem extend_hasCompactSupport (extension : CollarScalarExtension surface) (function : S → ℝ) :
    HasCompactSupport (extension.extend function) :=
  extension.cutoff_compact.mul_right

theorem extend_zero_slice (extension : CollarScalarExtension surface) (function : S → ℝ) (point : S) :
    extension.extend function (surface.map point) = function point := by
  have hsource : ((0 : ℝ), point) ∈ extension.collar.source := by
    rw [extension.source_eq]
    exact ⟨⟨neg_lt_zero.mpr extension.radius_pos, extension.radius_pos⟩, mem_univ point⟩
  unfold extend
  rw [extension.cutoff_one, one_mul, ← extension.zero_slice point, extension.collar.left_inv hsource]

theorem extend_add (extension : CollarScalarExtension surface) (first second : S → ℝ) :
    extension.extend (first + second) = extension.extend first + extension.extend second := by
  funext point
  simp only [extend, Pi.add_apply, mul_add]

theorem extend_const_mul (extension : CollarScalarExtension surface) (scalar : ℝ) (function : S → ℝ) :
    extension.extend (fun point => scalar * function point) =
      fun point => scalar * extension.extend function point := by
  funext point
  unfold extend
  ring

theorem extend_norm_le (extension : CollarScalarExtension surface) (function : S → ℝ)
    {bound : ℝ} (hbound : 0 ≤ bound) (hfunction : ∀ point, |function point| ≤ bound) (point : M) :
    |extension.extend function point| ≤ bound := by
  rw [extend, abs_mul, abs_of_nonneg (extension.cutoff_nonnegative point)]
  calc
    _ ≤ extension.cutoff point * bound :=
      mul_le_mul_of_nonneg_left (hfunction _) (extension.cutoff_nonnegative point)
    _ ≤ 1 * bound := mul_le_mul_of_nonneg_right (extension.cutoff_le_one point) hbound
    _ = bound := one_mul _

end CollarScalarExtension

theorem EmbeddedSurface.UnitNormalField.exists_collarScalarExtension
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M} [Nonempty S]
    (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    Nonempty (CollarScalarExtension surface) := by
  obtain ⟨radius, hradius, collar, hsource, hzero, _hforward, hinverse,
      htargetInterior, _hslices, _hvelocity⟩ :=
    normal.exists_smooth_normal_collar hinterior (fun _ => 1) contMDiff_const (fun _ => one_ne_zero)
  have htarget : range surface.map ⊆ collar.target := by
    rintro _ ⟨point, rfl⟩
    rw [← hzero point]
    apply collar.map_source
    rw [hsource]
    exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ point⟩
  letI : LocallyCompactSpace (EuclideanHalfSpace 3) := by
    change LocallyCompactSpace {point : SpatialPoint // 0 ≤ point 0}
    exact (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  obtain ⟨container, hcontainer, hinside, hcontainerTarget⟩ :=
    exists_compact_between surface.compact_range collar.open_target htarget
  obtain ⟨cutoff, hone, hcutoffZero, hbounds⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
      surface.compact_range.isClosed hinside (n := (⊤ : ℕ∞))
  have hsupport : tsupport cutoff ⊆ container := by
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (hcutoffZero point houtside)
  refine ⟨{
    collar := collar
    radius := radius
    radius_pos := hradius
    source_eq := hsource
    zero_slice := hzero
    interior_target := htargetInterior
    inverse_smooth := hinverse
    cutoff := cutoff
    cutoff_smooth := cutoff.contMDiff
    cutoff_nonnegative := fun point => (hbounds point).1
    cutoff_le_one := fun point => (hbounds point).2
    cutoff_compact := hcontainer.of_isClosed_subset isClosed_closure hsupport
    cutoff_support := hsupport.trans hcontainerTarget
    cutoff_one := ?_
  }⟩
  intro point
  exact hone.self_of_nhdsSet (surface.map point) (mem_range_self point)

end

end JSPPenrose
