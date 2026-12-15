module

public import JSPPenrose.BoundaryPushComposition
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
The coordinate pushes depend smoothly on their nonnegative parameter, including
at zero. This joint regularity is preserved by finite composition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem boundaryChartMap_joint_contMDiffOn (center : M)
    (coordinateMap : ℝ → SpatialPoint → SpatialPoint)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry coordinateMap))
    (parameters : Set ℝ)
    (hmaps : ∀ parameter ∈ parameters,
      MapsTo (coordinateMap parameter) (extChartAt (𝓡∂ 3) center).target
        (extChartAt (𝓡∂ 3) center).target)
    {motionSet : Set M} (hcompact : IsCompact motionSet)
    (hsource : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source)
    (hfixed : ∀ parameter point, point ∈ (extChartAt (𝓡∂ 3) center).source →
      point ∉ motionSet →
      coordinateMap parameter ((extChartAt (𝓡∂ 3) center) point) =
        (extChartAt (𝓡∂ 3) center) point) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => boundaryChartMap center (coordinateMap pair.1) pair.2)
      (parameters ×ˢ univ) := by
  let chart := extendedChart center
  have hchart : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart chart.source := by
    change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ (extChartAt (𝓡∂ 3) center)
      (extChartAt (𝓡∂ 3) center).source
    simpa +instances only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡∂ 3) (x := center) (n := ∞))
  have hcoordinates : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3))
      𝓘(ℝ, ℝ × SpatialPoint) ∞ (fun pair : ℝ × M => (pair.1, chart pair.2))
      (parameters ×ˢ chart.source) :=
    contMDiffOn_fst.prodMk_space (hchart.comp contMDiffOn_snd (fun _ hpair => hpair.2))
  have hcomposition : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => chart.symm (coordinateMap pair.1 (chart pair.2)))
      (parameters ×ˢ chart.source) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center).comp
      (hsmooth.contMDiff.comp_contMDiffOn hcoordinates)
      (fun _ hpair => hmaps _ hpair.1 (chart.map_source hpair.2))
  have hlocal : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => boundaryChartMap center (coordinateMap pair.1) pair.2)
      (parameters ×ˢ chart.source) :=
    hcomposition.congr (fun pair hpair =>
      ChartLocalization.localize_of_mem chart (coordinateMap pair.1) hpair.2)
  have hopen : IsOpen chart.source := by
    simpa only [chart, extendedChart, extChartAt_source] using
      (chartAt (EuclideanHalfSpace 3) center).open_source
  intro pair hpair
  by_cases hpoint : pair.2 ∈ chart.source
  · apply (hlocal pair ⟨hpair.1, hpoint⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hopen.preimage continuous_snd).mem_nhds hpoint)]
      with other hother hsource
    exact ⟨hother.1, hsource⟩
  · have houtside : pair.2 ∉ motionSet := fun hmember => hpoint (hsource hmember)
    apply contMDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hpair
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hcompact.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds houtside)]
      with other hother
    exact boundaryChartMap_eq_self_off center (coordinateMap other.1)
      (hfixed other.1) hother

namespace BoundaryLocalPush

theorem map_joint_contMDiffOn {center : M} (push : BoundaryLocalPush center) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => push.map pair.1 pair.2)
      (Ico (0 : ℝ) push.radius ×ˢ univ) := by
  apply boundaryChartMap_joint_contMDiffOn center (BoundaryModel.inwardPush push.cutoff)
    (BoundaryModel.inwardPush_joint_contDiff push.cutoff_smooth)
    (Ico (0 : ℝ) push.radius)
    (fun parameter hparameter => push.maps_target parameter hparameter.1 hparameter.2)
    push.motionSet_compact push.motionSet_source
  intro parameter point hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off point hsource houtside)

end BoundaryLocalPush

namespace BoundaryPushFamily

theorem compose_joint_contMDiffOn (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => compose pushes points pair.1 pair.2)
      (Ico (0 : ℝ) (radius pushes points) ×ˢ univ) := by
  induction points with
  | nil => exact contMDiffOn_snd
  | cons center rest ih =>
      have hrest : ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
          (fun pair : ℝ × M => compose pushes rest pair.1 pair.2)
          (Ico (0 : ℝ) (radius pushes (center :: rest)) ×ˢ univ) :=
        ih.mono (fun _ hpair => ⟨⟨hpair.1.1,
          hpair.1.2.trans_le (min_le_right _ _)⟩, mem_univ _⟩)
      exact (pushes center).map_joint_contMDiffOn.comp
        (contMDiffOn_fst.prodMk hrest)
        (fun _ hpair => ⟨⟨hpair.1.1,
          hpair.1.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)

theorem compose_derivative_contMDiffWithinAt
    (pushes : ∀ point : M, BoundaryLocalPush point) (points : List M)
    {base : ℝ × M} (hbase : base.1 ∈ Ico (0 : ℝ) (radius pushes points)) :
    ContMDiffWithinAt ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3))
      𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint) ∞
      (inTangentCoordinates (𝓡∂ 3) (𝓡∂ 3) Prod.snd
        (fun pair : ℝ × M => compose pushes points pair.1 pair.2)
        (fun pair : ℝ × M => mfderiv (𝓡∂ 3) (𝓡∂ 3)
          (compose pushes points pair.1) pair.2) base)
      (Ico (0 : ℝ) (radius pushes points) ×ˢ univ) base := by
  have hprojection : ContMDiffOn (((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)).prod (𝓡∂ 3))
      ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) ∞
      (fun pair : (ℝ × M) × M => (pair.1.1, pair.2))
      ((Ico (0 : ℝ) (radius pushes points) ×ˢ univ) ×ˢ univ) :=
    (contMDiff_fst.fst.prodMk contMDiff_snd).contMDiffOn
  have hfamily := (compose_joint_contMDiffOn pushes points).comp hprojection
    (fun _ hpair => ⟨hpair.1.1, mem_univ _⟩)
  have hf : ContMDiffWithinAt (((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (Function.uncurry (fun pair : ℝ × M => compose pushes points pair.1))
      ((Ico (0 : ℝ) (radius pushes points) ×ˢ univ) ×ˢ univ) (base, base.2) :=
    hfamily (base, base.2) ⟨⟨hbase, mem_univ _⟩, mem_univ _⟩
  have hregular := hf.mfderivWithin
    (f := fun pair : ℝ × M => compose pushes points pair.1) (g := Prod.snd)
    (m := ∞) contMDiffWithinAt_snd ⟨hbase, mem_univ _⟩
    (mapsTo_univ _ _) (by simp) uniqueMDiffOn_univ
  simpa only [mfderivWithin_univ] using hregular

omit [T2Space M] in
theorem compose_derivative_zero (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) (point : M) :
    inTangentCoordinates (𝓡∂ 3) (𝓡∂ 3) Prod.snd
      (fun pair : ℝ × M => compose pushes points pair.1 pair.2)
      (fun pair : ℝ × M => mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (compose pushes points pair.1) pair.2) (0, point) (0, point) =
      ContinuousLinearMap.id ℝ SpatialPoint := by
  have hderivative : mfderiv (𝓡∂ 3) (𝓡∂ 3) (compose pushes points 0) point =
      ContinuousLinearMap.id ℝ SpatialPoint := by
    rw [compose_zero]
    exact mfderiv_id
  rw [inTangentCoordinates_eq _ _ _ (mem_chart_source (EuclideanHalfSpace 3) point)
    (by simpa only [compose_zero, id_eq] using mem_chart_source (EuclideanHalfSpace 3) point)]
  simp only [compose_zero, id_eq]
  rw [hderivative]
  apply ContinuousLinearMap.ext
  intro vector
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [(tangentBundleCore (𝓡∂ 3) M).coordChange_self _ point
    (mem_achart_source (EuclideanHalfSpace 3) point)]
  exact (tangentBundleCore (𝓡∂ 3) M).coordChange_self _ point
    (mem_achart_source (EuclideanHalfSpace 3) point) vector

theorem compose_derivative_tendsto (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) (point : M) :
    Tendsto (inTangentCoordinates (𝓡∂ 3) (𝓡∂ 3) Prod.snd
      (fun pair : ℝ × M => compose pushes points pair.1 pair.2)
      (fun pair : ℝ × M => mfderiv (𝓡∂ 3) (𝓡∂ 3)
        (compose pushes points pair.1) pair.2) (0, point))
      (𝓝[Ico (0 : ℝ) (radius pushes points) ×ˢ univ] (0, point))
      (𝓝 (ContinuousLinearMap.id ℝ SpatialPoint)) := by
  have hcontinuous := (compose_derivative_contMDiffWithinAt pushes points
    (base := (0, point)) ⟨le_rfl, radius_pos pushes points⟩).continuousWithinAt
  simpa only [ContinuousWithinAt, compose_derivative_zero] using hcontinuous

theorem compose_tendsto (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) (point : M) :
    Tendsto (fun pair : ℝ × M => compose pushes points pair.1 pair.2)
      (𝓝[Ico (0 : ℝ) (radius pushes points) ×ˢ univ] (0, point)) (𝓝 point) := by
  have hcontinuous := (compose_joint_contMDiffOn pushes points
    (0, point) ⟨⟨le_rfl, radius_pos pushes points⟩, mem_univ _⟩).continuousWithinAt
  simpa only [ContinuousWithinAt, compose_zero, id_eq] using hcontinuous

end BoundaryPushFamily

namespace SmoothInitialData

theorem exists_global_inward_deformation (data : SmoothInitialData M) :
    ∃ (radius : ℝ) (motionSet : Set M) (deformation : ℝ → M → M),
      0 < radius ∧ IsCompact motionSet ∧ deformation 0 = id ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
        (Function.uncurry deformation) (Ico (0 : ℝ) radius ×ˢ univ) ∧
      (∀ parameter, 0 ≤ parameter → parameter < radius →
        IsClosedEmbedding (deformation parameter)) ∧
      (∀ parameter, 0 < parameter → parameter < radius →
        ∀ point, (𝓡∂ 3).IsInteriorPoint (deformation parameter point)) ∧
      (∀ parameter point, point ∉ motionSet → deformation parameter point = point) := by
  classical
  let pushes : ∀ point : M, BoundaryLocalPush point := fun point =>
    Classical.choice (exists_boundaryLocalPush point)
  obtain ⟨cover, hcover⟩ := data.compact_boundary.elim_finite_subcover
    (fun point => (pushes point).activeSet) (fun point => (pushes point).activeSet_isOpen) (by
      intro point _
      exact mem_iUnion.mpr ⟨point, (pushes point).center_mem_activeSet⟩)
  let points := cover.toList
  refine ⟨BoundaryPushFamily.radius pushes points, BoundaryPushFamily.motionSet pushes points,
    BoundaryPushFamily.compose pushes points, BoundaryPushFamily.radius_pos pushes points,
    BoundaryPushFamily.motionSet_compact pushes points, BoundaryPushFamily.compose_zero pushes points,
    BoundaryPushFamily.compose_joint_contMDiffOn pushes points, ?_, ?_, ?_⟩
  · intro parameter hparameter hsmall
    exact BoundaryPushFamily.compose_isClosedEmbedding pushes points hparameter hsmall
  · intro parameter hparameter hsmall point
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hinterior | hboundary
    · exact BoundaryPushFamily.compose_preserves_interior pushes points hparameter.le hsmall hinterior
    · have hmember := hcover hboundary
      obtain ⟨center, hmember⟩ := mem_iUnion.mp hmember
      obtain ⟨hcenter, hactive⟩ := mem_iUnion.mp hmember
      exact BoundaryPushFamily.compose_active_isInterior pushes points hparameter hsmall
        (by simpa only [points, Finset.mem_toList] using hcenter) hactive
  · intro parameter point hpoint
    exact BoundaryPushFamily.compose_eq_self_off pushes points parameter hpoint

end SmoothInitialData

end

end JSPPenrose
