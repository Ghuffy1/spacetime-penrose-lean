module

public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.CoordinateFrame
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
A smooth map from the product of time and a surface has a genuine local
inverse near an interior image point whenever its tangent differential
is invertible. Both the source and target are actual open neighborhoods.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_transverse_local_inverse (family : ℝ × S → M)
    (domain : Set (ℝ × S)) (hdomain : IsOpen domain)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ family domain)
    (point : S) (hpoint : ((0 : ℝ), point) ∈ domain)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (family (0, point)))
    (hregular : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) family (0, point)).IsInvertible) :
    ∃ chart : OpenPartialHomeomorph (ℝ × S) M,
      ((0 : ℝ), point) ∈ chart.source ∧ chart.source ⊆ domain ∧
      EqOn family chart chart.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ chart chart.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ chart.symm chart.target := by
  let sourceChart : OpenPartialHomeomorph (ℝ × S) (ℝ × SurfacePoint) :=
    (OpenPartialHomeomorph.refl ℝ).prod (chartAt SurfacePoint point)
  let targetChart := interiorSmoothCoordinateChart (family (0, point))
  have hsourcePoint : ((0 : ℝ), point) ∈ sourceChart.source :=
    ⟨mem_univ _, mem_chart_source SurfacePoint point⟩
  have htargetPoint : family (0, point) ∈ targetChart.chart.source :=
    mem_interiorSmoothCoordinateChart_source hinterior
  have hsourceSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × SurfacePoint) ∞
      sourceChart sourceChart.source := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (show ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) Set.univ from
      contMDiffOn_id).prodMap (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := point))
  have hsourceInverse : ContMDiffOn 𝓘(ℝ, ℝ × SurfacePoint) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      sourceChart.symm sourceChart.target := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (show ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) Set.univ from
      contMDiffOn_id).prodMap (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := point))
  have hsourceDifferentiable : sourceChart.MDifferentiable
      (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × SurfacePoint) :=
    ⟨hsourceSmooth.mdifferentiableOn (by simp), hsourceInverse.mdifferentiableOn (by simp)⟩
  let allowed := sourceChart.source ∩ domain ∩ family ⁻¹' targetChart.chart.source
  have hallowedOpen : IsOpen allowed := by
    have hpreimage := hsmooth.continuousOn.isOpen_inter_preimage hdomain targetChart.chart.open_source
    simpa only [allowed, inter_assoc, inter_left_comm, inter_comm] using sourceChart.open_source.inter hpreimage
  have hallowedPoint : ((0 : ℝ), point) ∈ allowed := ⟨⟨hsourcePoint, hpoint⟩, htargetPoint⟩
  let coordinateDomain := sourceChart.target ∩ sourceChart.symm ⁻¹' allowed
  have hcoordinateOpen : IsOpen coordinateDomain := sourceChart.symm.isOpen_inter_preimage hallowedOpen
  let coordinate := sourceChart (0, point)
  have hcoordinatePoint : coordinate ∈ coordinateDomain := by
    refine ⟨sourceChart.map_source hsourcePoint, ?_⟩
    change sourceChart.symm (sourceChart (0, point)) ∈ allowed
    rw [sourceChart.left_inv hsourcePoint]
    exact hallowedPoint
  let coordinateFamily := targetChart.chart ∘ family ∘ sourceChart.symm
  have hcoordinateSmooth : ContDiffOn ℝ ∞ coordinateFamily coordinateDomain := by
    have hfamily : ContMDiffOn 𝓘(ℝ, ℝ × SurfacePoint) (𝓡∂ 3) ∞
        (family ∘ sourceChart.symm) coordinateDomain :=
      hsmooth.comp (hsourceInverse.mono inter_subset_left) (fun _ hmem => hmem.2.1.2)
    exact (targetChart.chart_smooth.comp hfamily (fun _ hmem => hmem.2.2)).contDiffOn
  have hsourceBack : sourceChart.symm coordinate = ((0 : ℝ), point) := sourceChart.left_inv hsourcePoint
  have hfamilyAt := (hsmooth (0, point) hpoint).contMDiffAt (hdomain.mem_nhds hpoint)
  have hcoordinateDerivative :
      (mfderiv 𝓘(ℝ, ℝ × SurfacePoint) 𝓘(ℝ, SpatialPoint) coordinateFamily coordinate).IsInvertible := by
    have hinverse := hsourceDifferentiable.mdifferentiableAt_symm (sourceChart.map_source hsourcePoint)
    have hfamilyInverse : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3)
        family (sourceChart.symm coordinate) := by
      rw [hsourceBack]
      exact hfamilyAt.mdifferentiableAt (by simp)
    have htarget := targetChart.chart_differentiable.mdifferentiableAt htargetPoint
    change (mfderiv _ _ (targetChart.chart ∘ (family ∘ sourceChart.symm)) coordinate).IsInvertible
    rw [mfderiv_comp coordinate (by simpa only [Function.comp_apply, hsourceBack] using htarget)
      (hfamilyInverse.comp coordinate hinverse), mfderiv_comp coordinate hfamilyInverse hinverse]
    have hfirst : (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) targetChart.chart
        (family (sourceChart.symm coordinate))).IsInvertible := by
      rw [hsourceBack]
      exact targetChart.chartDifferential_isInvertible htargetPoint
    have hsecond : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3)
        family (sourceChart.symm coordinate)).IsInvertible := by
      rw [hsourceBack]
      exact hregular
    have hthird : (mfderiv 𝓘(ℝ, ℝ × SurfacePoint) (𝓘(ℝ, ℝ).prod (𝓡 2))
        sourceChart.symm coordinate).IsInvertible :=
      ⟨hsourceDifferentiable.symm.mfderiv (sourceChart.map_source hsourcePoint), rfl⟩
    exact hfirst.comp (hsecond.comp hthird)
  have hcomparison : mvfderiv (I := 𝓘(ℝ, ℝ × SurfacePoint)) coordinateFamily coordinate =
      fderiv ℝ coordinateFamily coordinate := by
    have hident : (NormedSpace.fromTangentSpace (𝕜 := ℝ) coordinate).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (ℝ × SurfacePoint) := by
      apply ContinuousLinearMap.ext
      intro vector
      rfl
    simp +instances only [mvfderiv_eq_fderiv, hident]
    apply ContinuousLinearMap.ext
    intro vector
    rfl
  have hmanifoldComparison : mfderiv 𝓘(ℝ, ℝ × SurfacePoint) 𝓘(ℝ, SpatialPoint)
      coordinateFamily coordinate = fderiv ℝ coordinateFamily coordinate := by
    change mvfderiv (I := 𝓘(ℝ, ℝ × SurfacePoint)) coordinateFamily coordinate = _
    exact hcomparison
  have hfderivative : (fderiv ℝ coordinateFamily coordinate).IsInvertible := by
    rwa [hmanifoldComparison] at hcoordinateDerivative
  obtain ⟨linear, hlinear⟩ := hfderivative
  obtain ⟨inverseChart, hinversePoint, hinverseDomain, hinverseFormula, hinverseForward, hinverseBackward⟩ :=
    exists_smooth_local_inverse hcoordinateOpen hcoordinateSmooth hcoordinatePoint linear
      (by rw [hlinear]; exact ((hcoordinateSmooth coordinate hcoordinatePoint).contDiffAt
        (hcoordinateOpen.mem_nhds hcoordinatePoint)).differentiableAt (by simp) |>.hasFDerivAt)
  let chart := sourceChart.trans (inverseChart.trans targetChart.chart.symm)
  have hchartPoint : ((0 : ℝ), point) ∈ chart.source := by
    refine ⟨hsourcePoint, hinversePoint, ?_⟩
    simp only [OpenPartialHomeomorph.symm_symm]
    change inverseChart coordinate ∈ targetChart.chart.target
    rw [hinverseFormula]
    change targetChart.chart (family (sourceChart.symm coordinate)) ∈ targetChart.chart.target
    rw [hsourceBack]
    exact targetChart.chart.map_source htargetPoint
  have hchartDomain : chart.source ⊆ domain := by
    intro original horiginal
    have hsource := hinverseDomain horiginal.2.1
    have hallowed := hsource.2
    change sourceChart.symm (sourceChart original) ∈ allowed at hallowed
    rw [sourceChart.left_inv horiginal.1] at hallowed
    exact hallowed.1.2
  have hformula : EqOn family chart chart.source := by
    intro original horiginal
    have hallowed := (hinverseDomain horiginal.2.1).2
    change sourceChart.symm (sourceChart original) ∈ allowed at hallowed
    rw [sourceChart.left_inv horiginal.1] at hallowed
    change family original = targetChart.chart.symm (inverseChart (sourceChart original))
    rw [hinverseFormula]
    change family original = targetChart.chart.symm
      (targetChart.chart (family (sourceChart.symm (sourceChart original))))
    rw [sourceChart.left_inv horiginal.1, targetChart.chart.left_inv hallowed.2]
  refine ⟨chart, hchartPoint, hchartDomain, hformula, ?_, ?_⟩
  · intro original horiginal
    have hsourceAt := (hsourceSmooth original horiginal.1).contMDiffAt
      (sourceChart.open_source.mem_nhds horiginal.1)
    have hinverseAt := (hinverseForward (sourceChart original) horiginal.2.1).contDiffAt
      (inverseChart.open_source.mem_nhds horiginal.2.1)
    have htargetAt := (targetChart.inverse_smooth (inverseChart (sourceChart original))
      horiginal.2.2).contMDiffAt (targetChart.chart.open_target.mem_nhds horiginal.2.2)
    exact ((htargetAt.comp (sourceChart original) hinverseAt.contMDiffAt).comp
      original hsourceAt).contMDiffWithinAt
  · intro ambient hambient
    have htargetAt := (targetChart.chart_smooth ambient hambient.1.1).contMDiffAt
      (targetChart.chart.open_source.mem_nhds hambient.1.1)
    have hinverseAt := (hinverseBackward (targetChart.chart ambient) hambient.1.2).contDiffAt
      (inverseChart.open_target.mem_nhds hambient.1.2)
    have hsourceAt := (hsourceInverse (inverseChart.symm (targetChart.chart ambient))
      hambient.2).contMDiffAt (sourceChart.open_target.mem_nhds hambient.2)
    exact ((hsourceAt.comp (targetChart.chart ambient) hinverseAt.contMDiffAt).comp
      ambient htargetAt).contMDiffWithinAt

theorem exists_transverse_injective_product (family : ℝ × S → M)
    (domain : Set (ℝ × S)) (hdomain : IsOpen domain)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ family domain)
    (point : S) (hpoint : ((0 : ℝ), point) ∈ domain)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (family (0, point)))
    (hregular : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) family (0, point)).IsInvertible) :
    ∃ interval : Set ℝ, ∃ neighborhood : Set S,
      interval ∈ 𝓝 (0 : ℝ) ∧ IsOpen neighborhood ∧ point ∈ neighborhood ∧
      Set.InjOn family (interval ×ˢ neighborhood) := by
  obtain ⟨chart, hchartPoint, _hchartDomain, hformula, _hforward, _hbackward⟩ :=
    exists_transverse_local_inverse family domain hdomain hsmooth point hpoint hinterior hregular
  obtain ⟨interval, neighborhood, hintervalOpen, hintervalPoint,
      hneighborhoodOpen, hneighborhoodPoint, hproduct⟩ :=
    mem_nhds_prod_iff'.mp (chart.open_source.mem_nhds hchartPoint)
  refine ⟨interval, neighborhood, hintervalOpen.mem_nhds hintervalPoint,
    hneighborhoodOpen, hneighborhoodPoint, ?_⟩
  intro first hfirst second hsecond hequal
  apply chart.injOn (hproduct hfirst) (hproduct hsecond)
  rw [← hformula (hproduct hfirst), ← hformula (hproduct hsecond)]
  exact hequal

end

end JSPPenrose
