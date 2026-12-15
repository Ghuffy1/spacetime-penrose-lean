import JSPPenrose.ActualNormalCollar
import JSPPenrose.NormalCollarCoordinate
import JSPPenrose.NormalizedSeamMeanCurvature
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
Time-first Euclidean charts of an actual smooth normal collar.
The time coordinate is the collar parameter and the zero slice is
the original embedded surface.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NormalCollarChart

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def timeFirst : (ℝ × SurfacePoint) ≃L[ℝ] SpatialPoint :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ SurfacePoint).trans BoundaryModel.split

def productChart (center : S) : OpenPartialHomeomorph (ℝ × S) SpatialPoint :=
  ((OpenPartialHomeomorph.refl ℝ).prod (chartAt SurfacePoint center)).trans
    timeFirst.toHomeomorph.toOpenPartialHomeomorph

omit [IsManifold (𝓡 2) ∞ S] in
theorem productChart_apply (center point : S) (time : ℝ) :
    productChart center (time, point) =
      CollarCoordinates.leafInclusion time (chartAt SurfacePoint center point) := by
  ext index
  refine Fin.cases ?_ (fun index => ?_) index <;>
    simp [productChart, timeFirst, CollarCoordinates.leafInclusion,
      BoundaryModel.inclusion, BoundaryModel.split, BoundaryModel.splitLinearEquiv,
      spatialDirection]

omit [IsManifold (𝓡 2) ∞ S] in
theorem productChart_symm_time (center : S) (coordinate : SpatialPoint) :
    ((productChart center).symm coordinate).1 = coordinate 0 := by
  simp [productChart, timeFirst, BoundaryModel.split, BoundaryModel.splitLinearEquiv]

omit [IsManifold (𝓡 2) ∞ S] in
theorem productChart_source (center : S) :
    (productChart center).source = (univ : Set ℝ) ×ˢ (chartAt SurfacePoint center).source := by
  simp only [productChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source]

theorem productChart_smooth (center : S) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, SpatialPoint) ∞
      (productChart center) (productChart center).source := by
  have hproduct := ((contMDiff_id (I := 𝓘(ℝ, ℝ)) (n := ∞)).contMDiffOn (s := (univ : Set ℝ))).prodMap
    (contMDiffOn_chart (I := 𝓡 2) (x := center) (n := ∞))
  intro pair hpair
  have hsource : pair ∈ (univ : Set ℝ) ×ˢ (chartAt SurfacePoint center).source := by
    rwa [productChart_source] at hpair
  have htime : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 2)) 𝓘(ℝ,SpatialPoint) ∞ timeFirst := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact timeFirst.contDiff.contMDiff
  have h := htime.contMDiffAt.comp_contMDiffWithinAt pair (hproduct pair hsource)
  rw [productChart_source]
  exact h

theorem productChart_inverse_smooth (center : S) :
    ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (productChart center).symm (productChart center).target := by
  have hproduct := ((contMDiff_id (I := 𝓘(ℝ, ℝ)) (n := ∞)).contMDiffOn (s := (univ : Set ℝ))).prodMap
    (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞))
  have htime : ContMDiff 𝓘(ℝ,SpatialPoint) (𝓘(ℝ,ℝ).prod (𝓡 2)) ∞ timeFirst.symm := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact timeFirst.symm.contDiff.contMDiff
  have h := hproduct.comp htime.contMDiffOn
    (s := (productChart center).target) (fun coordinate hcoordinate => by
      simpa only [productChart, OpenPartialHomeomorph.trans_target,
        Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_univ,
        true_and, mem_preimage, OpenPartialHomeomorph.prod_target,
        OpenPartialHomeomorph.refl_target,
        Homeomorph.toOpenPartialHomeomorph_symm_apply] using! hcoordinate)
  exact h

def chart (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (center : S) : SmoothCoordinateChart M where
  chart := collar.symm.trans (productChart center)
  chart_smooth := by
    exact (productChart_smooth center).comp (hinverse.mono inter_subset_left)
      (fun _ hpoint => hpoint.2)
  inverse_smooth := by
    exact hforward.comp ((productChart_inverse_smooth center).mono inter_subset_left)
      (fun _ hpoint => hpoint.2)

omit [T2Space M] in
theorem chart_at_zero
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (center point : S) (hpoint : point ∈ (chartAt SurfacePoint center).source)
    (hzero : ((0 : ℝ), point) ∈ collar.source) :
    collar (0, point) ∈ (chart collar hforward hinverse center).chart.source ∧
      (chart collar hforward hinverse center).chart (collar (0, point)) =
        CollarCoordinates.leafInclusion 0 (chartAt SurfacePoint center point) := by
  have hproduct : ((0 : ℝ), point) ∈ (productChart center).source := by
    rw [productChart_source]
    exact ⟨mem_univ _, hpoint⟩
  constructor
  · change collar (0, point) ∈ collar.target ∩
      collar.symm ⁻¹' (productChart center).source
    exact ⟨collar.map_source hzero, by simpa only [mem_preimage, collar.left_inv hzero] using hproduct⟩
  · change productChart center (collar.symm (collar (0, point))) = _
    rw [collar.left_inv hzero, productChart_apply]

omit [T2Space M] in
theorem chart_time
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hinverse : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (center : S) {coordinate : SpatialPoint}
    (hcoordinate : coordinate ∈ (chart collar hforward hinverse center).chart.target) :
    EmbeddedSurface.UnitNormalField.collarTime collar
      ((chart collar hforward hinverse center).chart.symm coordinate) = coordinate 0 := by
  have hsource : (productChart center).symm coordinate ∈ collar.source := hcoordinate.2
  change (collar.symm (collar ((productChart center).symm coordinate))).1 = coordinate 0
  rw [collar.left_inv hsource, productChart_symm_time]

end

end JSPPenrose.NormalCollarChart
