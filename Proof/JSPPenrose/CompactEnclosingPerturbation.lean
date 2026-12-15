module

public import JSPPenrose.EnclosingSurfacePerturbation
public import JSPPenrose.RegularLevelSurface
public import JSPPenrose.SmoothRegionBoundary

/-!
Actual compact enclosing regions and closed surfaces obtained from
small collar perturbations. The new boundary meets the prescribed
embedded surface with a regular restricted defining function.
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

theorem regular_sublevel_region (data : SmoothInitialData M) {function : M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (hinterior : ∀ point, function point = 0 → (𝓡∂ 3).IsInteriorPoint point) :
    frontier {point | function point ≤ 0} = {point | function point = 0} ∧
      closure (interior {point | function point ≤ 0}) = {point | function point ≤ 0} := by
  have hclosed : IsClosed {point | function point ≤ 0} :=
    isClosed_le hfunction.continuous continuous_const
  have hzero (point : M) (hpoint : function point = 0) :
      point ∈ closure (interior {other | function other ≤ 0}) ∧
        point ∈ frontier {other | function other ≤ 0} :=
    local_sublevel_mem_closure_interior_and_frontier data (hinterior point hpoint)
      hpoint (hregular point hpoint)
      (Eventually.of_forall (fun other => ⟨hfunction other, Iff.rfl⟩))
  refine ⟨Subset.antisymm (frontier_le_subset_eq hfunction.continuous continuous_const)
    (fun point hpoint => (hzero point hpoint).2), ?_⟩
  apply Subset.antisymm hclosed.closure_interior_subset
  intro point hpoint
  change function point ≤ 0 at hpoint
  rcases lt_or_eq_of_le hpoint with hnegative | hzeroValue
  · apply subset_closure
    exact ((isOpen_lt hfunction.continuous continuous_const).subset_interior_iff.mpr
      (fun _ hvalue => hvalue.le)) hnegative
  · exact (hzero point hzeroValue).1

theorem EmbeddedSurface.exists_small_enclosing_function
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (extension : CollarScalarExtension surface) {function : M → ℝ}
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (hinterior : ∀ point, function point = 0 → (𝓡∂ 3).IsInteriorPoint point)
    {size : ℝ} (hsize : 0 < size) :
    ∃ perturbed : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbed ∧
      (∀ point, perturbed point ≤ function point) ∧
      (∀ point, |perturbed point - function point| < size) ∧
      (∀ point ∉ tsupport extension.cutoff, perturbed point = function point) ∧
      (∀ point, perturbed point = 0 → mvfderiv (I := 𝓡∂ 3) perturbed point ≠ 0) ∧
      (∀ point, perturbed (surface.map point) = 0 →
        mvfderiv (I := 𝓡 2) (perturbed ∘ surface.map) point ≠ 0) ∧
      (∀ point, perturbed point = 0 → (𝓡∂ 3).IsInteriorPoint point) := by
  choose patch hpatch hsupport using fun point : S =>
    SurfaceAffineCutoff.exists_chartCore (point := point) isOpen_univ (mem_univ point)
  have hcover : (univ : Set S) ⊆ ⋃ point : S, interior (patch point).core := by
    intro point _
    exact mem_iUnion.mpr ⟨point, hpatch point⟩
  obtain ⟨indices, hindices⟩ := isCompact_univ.elim_finite_subcover
    (fun point : S => interior (patch point).core) (fun _ => isOpen_interior) hcover
  let finitePatch : indices → SurfaceAffineCutoff.ChartCore (S := S) := fun index => patch index.val
  have hfiniteCover : (univ : Set S) ⊆ ⋃ index : indices, (finitePatch index).core := by
    intro point hpoint
    obtain ⟨index, hindex, hcore⟩ := mem_iUnion₂.mp (hindices hpoint)
    exact mem_iUnion.mpr ⟨⟨index, hindex⟩, interior_subset hcore⟩
  obtain ⟨bias, parameters, _hbias, _hbiasSize, _hparameters, hle, hsmall,
      hregularPerturbed, hrestriction, hinteriorPerturbed⟩ :=
    SurfaceAffineCutoff.exists_small_enclosing_regular_perturbation surface data extension
      finitePatch hfiniteCover hfunction hregular hinterior hsize
  refine ⟨SurfaceAffineCutoff.collarPerturbation extension finitePatch function bias parameters,
    SurfaceAffineCutoff.collarPerturbation_smooth extension finitePatch hfunction bias parameters,
    hle, hsmall, ?_, hregularPerturbed, hrestriction, hinteriorPerturbed⟩
  intro point hpoint
  exact SurfaceAffineCutoff.collarPerturbation_eq_of_notMem_support extension finitePatch
    function bias parameters hpoint

theorem EmbeddedSurface.exists_small_regular_enclosing_surface
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : surface.UnitNormalField data)
    (hsurfaceInterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    {function : M → ℝ} (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
    (hinterior : ∀ point, function point = 0 → (𝓡∂ 3).IsInteriorPoint point)
    {compact : Set M} (hcompact : IsCompact compact)
    (houtside : ∀ point ∉ compact, function point = 1)
    {size : ℝ} (hsize : 0 < size) :
    ∃ perturbed : M → ℝ, ∃ enclosingSurface : ClosedSurface M,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbed ∧
      (∀ point, perturbed point ≤ function point) ∧
      (∀ point, |perturbed point - function point| < size) ∧
      IsCompact {point | perturbed point ≤ 0} ∧
      closure (interior {point | perturbed point ≤ 0}) = {point | perturbed point ≤ 0} ∧
      frontier {point | perturbed point ≤ 0} = enclosingSurface.carrier ∧
      enclosingSurface.carrier = {point | perturbed point = 0} ∧
      {point | function point ≤ 0} ⊆ {point | perturbed point ≤ 0} ∧
      enclosingSurface.Encloses {point | function point ≤ 0} ∧
      (∀ point, perturbed point = 0 → mvfderiv (I := 𝓡∂ 3) perturbed point ≠ 0) ∧
      (∀ point, perturbed (surface.map point) = 0 →
        mvfderiv (I := 𝓡 2) (perturbed ∘ surface.map) point ≠ 0) ∧
      (∀ point, perturbed point = 0 → (𝓡∂ 3).IsInteriorPoint point) ∧
      ∃ support : Set M, IsCompact support ∧ support ⊆ (𝓡∂ 3).interior M ∧
        ∀ point ∉ support, perturbed point = function point := by
  classical
  have hcompactResult {perturbed : M → ℝ}
      (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ perturbed)
      (hle : ∀ point, perturbed point ≤ function point)
      (hsmall : ∀ point, |perturbed point - function point| < size)
      (hregularNew : ∀ point, perturbed point = 0 → mvfderiv (I := 𝓡∂ 3) perturbed point ≠ 0)
      (hrestriction : ∀ point, perturbed (surface.map point) = 0 →
        mvfderiv (I := 𝓡 2) (perturbed ∘ surface.map) point ≠ 0)
      (hinteriorNew : ∀ point, perturbed point = 0 → (𝓡∂ 3).IsInteriorPoint point)
      (support : Set M) (hsupport : IsCompact support)
      (hsupportInterior : support ⊆ (𝓡∂ 3).interior M)
      (hequal : ∀ point ∉ support, perturbed point = function point) :
      ∃ enclosingSurface : ClosedSurface M,
        IsCompact {point | perturbed point ≤ 0} ∧
        closure (interior {point | perturbed point ≤ 0}) = {point | perturbed point ≤ 0} ∧
        frontier {point | perturbed point ≤ 0} = enclosingSurface.carrier ∧
        enclosingSurface.carrier = {point | perturbed point = 0} ∧
        {point | function point ≤ 0} ⊆ {point | perturbed point ≤ 0} ∧
        enclosingSurface.Encloses {point | function point ≤ 0} := by
    have hregionCompact : IsCompact {point | perturbed point ≤ 0} := by
      apply (hcompact.union hsupport).of_isClosed_subset (isClosed_le hsmooth.continuous continuous_const)
      intro point hpoint
      by_contra hnot
      have hfirst : point ∉ compact := fun hmem => hnot (Or.inl hmem)
      have hsecond : point ∉ support := fun hmem => hnot (Or.inr hmem)
      have hvalue : perturbed point = 1 := (hequal point hsecond).trans (houtside point hfirst)
      have : (1 : ℝ) ≤ 0 := hvalue ▸ hpoint
      norm_num at this
    have hzeroCompact : IsCompact {point | perturbed point = 0} :=
      hregionCompact.of_isClosed_subset (isClosed_eq hsmooth.continuous continuous_const)
        (fun _ hzero => hzero.le)
    let enclosingSurface := RegularLevelSurface.closedSurface perturbed hsmooth
      hinteriorNew hregularNew hzeroCompact
    have hcarrier : enclosingSurface.carrier = {point | perturbed point = 0} := rfl
    obtain ⟨hfrontier, hclosure⟩ := regular_sublevel_region data hsmooth hregularNew hinteriorNew
    have henclosure : {point | function point ≤ 0} ⊆ {point | perturbed point ≤ 0} :=
      fun point hpoint => (hle point).trans hpoint
    refine ⟨enclosingSurface, hregionCompact, hclosure, hfrontier.trans hcarrier.symm,
      hcarrier, henclosure, ?_⟩
    exact ⟨⟨{point | perturbed point ≤ 0}, hregionCompact, henclosure,
      (fun _ hzero => hzero.le), (hfrontier.trans hcarrier.symm).le⟩⟩
  by_cases hnonempty : Nonempty S
  · letI := hnonempty
    obtain ⟨extension⟩ := normal.exists_collarScalarExtension hsurfaceInterior
    obtain ⟨perturbed, hsmooth, hle, hsmall, hequal, hregularNew, hrestriction, hinteriorNew⟩ :=
      surface.exists_small_enclosing_function data extension hfunction hregular hinterior hsize
    obtain ⟨enclosingSurface, hregionCompact, hclosure, hfrontier, hcarrier,
        henclosure, hencloses⟩ := hcompactResult hsmooth hle hsmall hregularNew hrestriction
      hinteriorNew (tsupport extension.cutoff) extension.cutoff_compact
        (extension.cutoff_support.trans extension.interior_target) hequal
    exact ⟨perturbed, enclosingSurface, hsmooth, hle, hsmall, hregionCompact, hclosure,
      hfrontier, hcarrier, henclosure, hencloses, hregularNew, hrestriction,
      hinteriorNew, tsupport extension.cutoff, extension.cutoff_compact,
      extension.cutoff_support.trans extension.interior_target, hequal⟩
  · letI : IsEmpty S := not_nonempty_iff.mp hnonempty
    have hsmall : ∀ point, |function point - function point| < size := by
      intro point
      simpa only [sub_self, abs_zero] using hsize
    have hrestriction : ∀ point, function (surface.map point) = 0 →
        mvfderiv (I := 𝓡 2) (function ∘ surface.map) point ≠ 0 := by
      intro point
      exact isEmptyElim point
    obtain ⟨enclosingSurface, hregionCompact, hclosure, hfrontier, hcarrier,
        henclosure, hencloses⟩ := hcompactResult hfunction (fun _ => le_rfl) hsmall
      hregular hrestriction hinterior ∅ isCompact_empty (empty_subset _) (fun _ _ => rfl)
    exact ⟨function, enclosingSurface, hfunction, (fun _ => le_rfl), hsmall,
      hregionCompact, hclosure, hfrontier, hcarrier, henclosure, hencloses,
      hregular, hrestriction, hinterior, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩

end

end JSPPenrose
