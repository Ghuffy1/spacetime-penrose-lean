module

public import JSPPenrose.NormalizedVolume

/-!
Metric-normalized charts have arbitrarily small local distortion at
boundary points as well as interior points. The inverse path estimate
uses the convex pulled-back model range and derivatives within that range.
-/

@[expose] public section

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

theorem normalizedInverse_contMDiffWithinAt (point : N) {coordinate : TangentSpace I point}
    (hcoordinate : chartLinearEquiv (I := I) point coordinate ∈ (extChartAt I point).target) :
    ContMDiffWithinAt 𝓘(ℝ, TangentSpace I point) I 1 (normalizedInverse (I := I) point)
      ((chartLinearEquiv (I := I) point) ⁻¹' range I) coordinate := by
  exact (contMDiffWithinAt_extChartAt_symm_range point hcoordinate).comp coordinate
    (chartLinearEquiv (I := I) point).contDiff.contMDiff.contMDiffAt.contMDiffWithinAt
    (fun _ hmember => hmember)

theorem normalizedInverse_mfderivWithin (point : N) {coordinate : TangentSpace I point}
    (hcoordinate : chartLinearEquiv (I := I) point coordinate ∈ (extChartAt I point).target) :
    mfderivWithin 𝓘(ℝ, TangentSpace I point) I (normalizedInverse (I := I) point)
        ((chartLinearEquiv (I := I) point) ⁻¹' range I) coordinate =
      (trivializationAt E (TangentSpace I) point).symmL ℝ
          (normalizedInverse (I := I) point coordinate) ∘L
        (trivializationAt E (TangentSpace I) point).continuousLinearMapAt ℝ point := by
  let linear := chartLinearEquiv (I := I) point
  let domain := linear ⁻¹' range I
  have hmember : coordinate ∈ domain := extChartAt_target_subset_range point hcoordinate
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, TangentSpace I point) domain coordinate :=
    (linear.uniqueDiffOn_preimage_iff.mpr I.uniqueDiffOn coordinate hmember).uniqueMDiffWithinAt
  have hlinear : mfderivWithin 𝓘(ℝ, TangentSpace I point) 𝓘(ℝ, E) linear domain coordinate =
      (linear : TangentSpace I point →L[ℝ] E) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact linear.hasFDerivAt.hasFDerivWithinAt.fderivWithin hunique.uniqueDiffWithinAt
  have hcomposition := mfderivWithin_comp coordinate
    (mdifferentiableWithinAt_extChartAt_symm hcoordinate)
    linear.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    (fun _ hpoint => hpoint) hunique
  have hsource : (extChartAt I point).symm (linear coordinate) ∈ (chartAt H point).source := by
    simpa only [extChartAt_source] using (extChartAt I point).map_target hcoordinate
  have hinverse := TangentBundle.symmL_trivializationAt (I := I) hsource
  rw [(extChartAt I point).right_inv hcoordinate] at hinverse
  rw [hlinear, ← hinverse] at hcomposition
  change mfderivWithin 𝓘(ℝ, TangentSpace I point) I
      ((extChartAt I point).symm ∘ linear) domain coordinate =
    (trivializationAt E (TangentSpace I) point).symmL ℝ
        ((extChartAt I point).symm (linear coordinate)) ∘L
      (trivializationAt E (TangentSpace I) point).continuousLinearMapAt ℝ point
  ext vector
  have hvalue := congrArg (fun derivative => derivative vector) hcomposition
  simpa +instances only [linear, domain, chartLinearEquiv_coe, ContinuousLinearMap.comp_apply,
    Function.comp_apply] using! hvalue

theorem normalizedInverse_lipschitzOn_convex (point : N)
    {domain : Set (TangentSpace I point)} {factor : ℝ≥0}
    (hconvex : Convex ℝ domain)
    (htarget : ∀ coordinate ∈ domain,
      chartLinearEquiv (I := I) point coordinate ∈ (extChartAt I point).target)
    (hbound : ∀ coordinate ∈ domain,
      ‖(trivializationAt E (TangentSpace I) point).symmL ℝ
          (normalizedInverse (I := I) point coordinate) ∘L
        (trivializationAt E (TangentSpace I) point).continuousLinearMapAt ℝ point‖ ≤
          (factor : ℝ)) :
    LipschitzOnWith factor (normalizedInverse (I := I) point) domain := by
  intro first hfirst second hsecond
  rw [IsRiemannianManifold.out (I := I)]
  let path := ContinuousAffineMap.lineMap (R := ℝ) first second
  let imagePath := normalizedInverse (I := I) point ∘ path
  let modelDomain := (chartLinearEquiv (I := I) point) ⁻¹' range I
  have hpathDomain : MapsTo path (Icc (0 : ℝ) 1) domain := by
    change Icc (0 : ℝ) 1 ⊆ path ⁻¹' domain
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact hconvex.segment_subset hfirst hsecond
  have hpathModel : MapsTo path (Icc (0 : ℝ) 1) modelDomain := by
    intro parameter hparameter
    exact extChartAt_target_subset_range point (htarget _ (hpathDomain hparameter))
  have hpathSmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I point) 1
      path (Icc (0 : ℝ) 1) := path.contDiff.contMDiff.contMDiffOn
  have hinverseSmooth : ContMDiffOn 𝓘(ℝ, TangentSpace I point) I 1
      (normalizedInverse (I := I) point) domain := by
    intro coordinate hcoordinate
    exact (normalizedInverse_contMDiffWithinAt point (htarget coordinate hcoordinate)).mono
      (fun other hother => extChartAt_target_subset_range point (htarget other hother))
  have hlength : riemannianEDist I
      (normalizedInverse (I := I) point first) (normalizedInverse (I := I) point second) ≤
      pathELength I imagePath 0 1 := by
    apply riemannianEDist_le_pathELength (hinverseSmooth.comp hpathSmooth hpathDomain)
      _ _ zero_le_one
    · simp [imagePath, path, ContinuousAffineMap.coe_lineMap_eq]
    · simp [imagePath, path, ContinuousAffineMap.coe_lineMap_eq]
  apply hlength.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro parameter hparameter
  have hchain : mfderivWithin 𝓘(ℝ, ℝ) I imagePath (Icc (0 : ℝ) 1) parameter =
      (mfderivWithin 𝓘(ℝ, TangentSpace I point) I (normalizedInverse (I := I) point)
        modelDomain (path parameter)) ∘L
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I point) path (Icc (0 : ℝ) 1) parameter) := by
    apply mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, TangentSpace I point)) (I'' := I)
    · exact (normalizedInverse_contMDiffWithinAt point
        (htarget _ (hpathDomain hparameter))).mdifferentiableWithinAt one_ne_zero
    · exact hpathSmooth.mdifferentiableOn one_ne_zero parameter hparameter
    · exact hpathModel
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one parameter hparameter
  have hvalue : (mfderivWithin 𝓘(ℝ, ℝ) I imagePath (Icc (0 : ℝ) 1) parameter) 1 =
      (mfderivWithin 𝓘(ℝ, TangentSpace I point) I (normalizedInverse (I := I) point)
        modelDomain (path parameter))
          ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I point) path
            (Icc (0 : ℝ) 1) parameter) 1) :=
    congrArg (fun derivative => derivative 1) hchain
  rw [hvalue]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · rw [normalizedInverse_mfderivWithin point (htarget _ (hpathDomain hparameter))]
    simp only [eNorm, nnNorm]
    exact_mod_cast hbound _ (hpathDomain hparameter)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

theorem normalizedChart_bilipschitz_nhds_all_points (point : N)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 point, neighborhood ⊆ (extChartAt I point).source ∧
      LipschitzOnWith factor (normalizedChart (I := I) point) neighborhood ∧
      LipschitzOnWith factor (normalizedInverse (I := I) point)
        ((normalizedChart (I := I) point) '' neighborhood) := by
  obtain ⟨forwardNeighborhood, hforwardNeighborhood, hforwardSource, hforward⟩ :=
    normalizedChart_lipschitzOn_nhds (I := I) point hfactor
  let center := normalizedChart (I := I) point point
  let linear := chartLinearEquiv (I := I) point
  let modelDomain := linear ⁻¹' range I
  have hcenterTarget : linear center ∈ (extChartAt I point).target := by
    simpa only [center, linear, normalizedChart, ContinuousLinearEquiv.apply_symm_apply]
      using mem_extChartAt_target point
  have hcenterModel : center ∈ modelDomain :=
    extChartAt_target_subset_range point hcenterTarget
  have hinverseContinuous : ContinuousWithinAt (normalizedInverse (I := I) point)
      modelDomain center :=
    (normalizedInverse_contMDiffWithinAt point hcenterTarget).continuousWithinAt
  have hcenterInverse : normalizedInverse (I := I) point center = point :=
    normalizedInverse_chart point (mem_extChartAt_source point)
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hbound := eventually_norm_symmL_trivializationAt_comp_self_lt
    E (TangentSpace I) point hfactorReal
  have hpull : ∀ᶠ coordinate in 𝓝[modelDomain] center,
      ‖(trivializationAt E (TangentSpace I) point).symmL ℝ
          (normalizedInverse (I := I) point coordinate) ∘L
        (trivializationAt E (TangentSpace I) point).continuousLinearMapAt ℝ point‖ <
          (factor : ℝ) := by
    have hlimit := hinverseContinuous.tendsto
    rw [hcenterInverse] at hlimit
    exact hlimit.eventually hbound
  have htargetNeighborhood : linear ⁻¹' (extChartAt I point).target ∈
      𝓝[modelDomain] center :=
    linear.continuous.continuousAt.continuousWithinAt.preimage_mem_nhdsWithin''
      (extChartAt_target_mem_nhdsWithin_of_mem hcenterTarget) rfl
  obtain ⟨radius, hradius, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem htargetNeighborhood hpull)
  let inverseDomain := ball center radius ∩ modelDomain
  have hinverse : LipschitzOnWith factor (normalizedInverse (I := I) point) inverseDomain :=
    normalizedInverse_lipschitzOn_convex point
      ((convex_ball center radius).inter (I.convex_range.linear_preimage linear.toLinearMap))
      (fun coordinate hcoordinate => (hsmall hcoordinate).1)
      (fun coordinate hcoordinate => (hsmall hcoordinate).2.le)
  have hpreimage : (normalizedChart (I := I) point) ⁻¹' ball center radius ∈ 𝓝 point :=
    (normalizedChart_smoothAt point (mem_extChartAt_source point)).continuousAt.preimage_mem_nhds
      (ball_mem_nhds center hradius)
  refine ⟨forwardNeighborhood ∩ (normalizedChart (I := I) point) ⁻¹' ball center radius,
    inter_mem hforwardNeighborhood hpreimage, inter_subset_left.trans hforwardSource,
    hforward.mono inter_subset_left, hinverse.mono ?_⟩
  rintro coordinate ⟨original, horiginal, rfl⟩
  refine ⟨horiginal.2, ?_⟩
  change linear (normalizedChart (I := I) point original) ∈ range I
  simp only [linear, normalizedChart, ContinuousLinearEquiv.apply_symm_apply]
  exact extChartAt_target_subset_range point
    ((extChartAt I point).map_source (hforwardSource horiginal.1))

variable [MeasurableSpace N] [BorelSpace N]

theorem normalizedChart_measure_comparison_all_points
    (dimension : ℕ) (point : N) {factor : ℝ≥0} (hfactor : 1 < factor) :
    letI : MeasurableSpace (TangentSpace I point) := borel _
    letI : BorelSpace (TangentSpace I point) := ⟨rfl⟩
    ∃ neighborhood ∈ 𝓝 point, neighborhood ⊆ (extChartAt I point).source ∧
      ∀ subset ⊆ neighborhood,
        GeometricMeasure.ofDimension dimension (TangentSpace I point)
            ((normalizedChart (I := I) point) '' subset) ≤
          (factor : ℝ≥0∞) ^ dimension * GeometricMeasure.ofDimension dimension N subset ∧
        GeometricMeasure.ofDimension dimension N subset ≤
          (factor : ℝ≥0∞) ^ dimension *
            GeometricMeasure.ofDimension dimension (TangentSpace I point)
              ((normalizedChart (I := I) point) '' subset) := by
  let : MeasurableSpace (TangentSpace I point) := borel _
  let : BorelSpace (TangentSpace I point) := ⟨rfl⟩
  obtain ⟨neighborhood, hneighborhood, hsource, hforward, hinverse⟩ :=
    normalizedChart_bilipschitz_nhds_all_points (I := I) point hfactor
  refine ⟨neighborhood, hneighborhood, hsource, ?_⟩
  intro subset hsubset
  have hfirst := GeometricMeasure.lipschitzOn_image_le dimension (hforward.mono hsubset)
  have hsecond := GeometricMeasure.lipschitzOn_image_le dimension
    (hinverse.mono (image_mono hsubset))
  rw [normalizedInverse_image_chart point (hsubset.trans hsource)] at hsecond
  simpa only [ENNReal.rpow_natCast] using And.intro hfirst hsecond

end

end JSPPenrose.RiemannianVolume
