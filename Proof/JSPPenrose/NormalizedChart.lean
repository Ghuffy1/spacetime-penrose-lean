/-
The convex-domain path estimate follows the argument in mathlib's
Geometry/Manifold/Riemannian/Basic.lean.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in that dependency's LICENSE.
-/
module

public import JSPPenrose.RiemannianLipschitz
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
Charts calibrated by the metric at their center. Their local metric distortion
can be made arbitrarily close to one, which is needed to identify the exact
volume density from the previously proved local volume bounds.
-/

@[expose] public section

namespace JSPPenrose.RiemannianVolume

noncomputable section

open Bundle FiberBundle Filter Manifold MeasureTheory Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

section ConvexDomain

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]

omit [IsManifold I 1 N] in
set_option backward.isDefEq.respectTransparency false in
/-- A bounded differential on a convex domain controls the image distance. -/
theorem map_lipschitzOn_convex {f : V → N} {s : Set V} {constant : ℝ≥0}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, ContMDiffAt 𝓘(ℝ, V) I 1 f x)
    (hbound : ∀ x ∈ s, ‖mfderiv 𝓘(ℝ, V) I f x‖ₑ ≤ constant) :
    LipschitzOnWith constant f s := by
  intro x hx y hy
  rw [IsRiemannianManifold.out (I := I)]
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  let γ := f ∘ η
  have hη : Icc (0 : ℝ) 1 ⊆ η ⁻¹' s := by
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap]
    exact hs.segment_subset hx hy
  have hηSmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) 1 η (Icc (0 : ℝ) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact η.contDiff.contDiffOn
  have hfOn : ContMDiffOn 𝓘(ℝ, V) I 1 f s :=
    fun z hz => (hf z hz).contMDiffWithinAt
  have hlength : riemannianEDist I (f x) (f y) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength (hfOn.comp hηSmooth hη) _ _ zero_le_one
    · simp [η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [η, ContinuousAffineMap.coe_lineMap_eq]
  apply hlength.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
  have hchain : mfderiv[Icc (0 : ℝ) 1] γ t =
      (mfderiv 𝓘(ℝ, V) I f (η t)) ∘L (mfderiv[Icc (0 : ℝ) 1] η t) := by
    apply mfderiv_comp_mfderivWithin
    · exact (hf _ (hη ht)).mdifferentiableAt one_ne_zero
    · exact hηSmooth.mdifferentiableOn one_ne_zero t ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hvalue : (mfderiv[Icc (0 : ℝ) 1] γ t) 1 =
      (mfderiv 𝓘(ℝ, V) I f (η t)) ((mfderiv[Icc (0 : ℝ) 1] η t) 1) :=
    congrArg (fun L => L 1) hchain
  rw [hvalue]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact hbound _ (hη ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_of_eq rfl

end ConvexDomain

section Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- The coordinate linear equivalence at the chart center, with the metric norm on its fiber. -/
def chartLinearEquiv (p : N) : TangentSpace I p ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ p
    (mem_baseSet_trivializationAt' p)

theorem chartLinearEquiv_coe (p : N) :
    (chartLinearEquiv (I := I) p : TangentSpace I p →L[ℝ] E) =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p :=
  Trivialization.coe_continuousLinearEquivAt_eq' _ _

theorem chartLinearEquiv_symm_coe (p : N) :
    ((chartLinearEquiv (I := I) p).symm : E →L[ℝ] TangentSpace I p) =
      (trivializationAt E (TangentSpace I) p).symmL ℝ p :=
  Trivialization.symm_continuousLinearEquivAt_eq' _ _

/-- The chart read in the fixed metric tangent space at its center. -/
def normalizedChart (p : N) (y : N) : TangentSpace I p :=
  (chartLinearEquiv (I := I) p).symm (extChartAt I p y)

/-- The inverse coordinate map from that fixed tangent space. -/
def normalizedInverse (p : N) (v : TangentSpace I p) : N :=
  (extChartAt I p).symm (chartLinearEquiv (I := I) p v)

theorem normalizedInverse_chart (p : N) {y : N} (hy : y ∈ (extChartAt I p).source) :
    normalizedInverse (I := I) p (normalizedChart (I := I) p y) = y := by
  simp only [normalizedInverse, normalizedChart, ContinuousLinearEquiv.apply_symm_apply]
  exact (extChartAt I p).left_inv hy

theorem normalizedChart_inverse (p : N) {v : TangentSpace I p}
    (hv : chartLinearEquiv (I := I) p v ∈ (extChartAt I p).target) :
    normalizedChart (I := I) p (normalizedInverse (I := I) p v) = v := by
  simp only [normalizedInverse, normalizedChart, (extChartAt I p).right_inv hv,
    ContinuousLinearEquiv.symm_apply_apply]

variable [RiemannianBundle (fun x : N => TangentSpace I x)]

theorem normalizedChart_smoothAt (p : N) {y : N} (hy : y ∈ (extChartAt I p).source) :
    ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 1 (normalizedChart (I := I) p) y := by
  exact (chartLinearEquiv (I := I) p).symm.contDiff.contMDiff.contMDiffAt.comp y
    (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hy))

set_option backward.isDefEq.respectTransparency false in
theorem normalizedChart_mfderiv (p : N) {y : N} (hy : y ∈ (extChartAt I p).source) :
    mfderiv I 𝓘(ℝ, TangentSpace I p) (normalizedChart (I := I) p) y =
      (trivializationAt E (TangentSpace I) p).symmL ℝ p ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y := by
  let L : E →L[ℝ] TangentSpace I p := (chartLinearEquiv (I := I) p).symm
  have hL : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) L (extChartAt I p y) :=
    L.differentiableAt.mdifferentiableAt
  have hchart := mdifferentiableAt_extChartAt
    (I := I) (by simpa only [extChartAt_source] using hy)
  have hcomp := mfderiv_comp y hL hchart
  have hlinear : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I p) L (extChartAt I p y) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  have hchartderiv : mfderiv I 𝓘(ℝ, E) (extChartAt I p) y =
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y :=
    (TangentBundle.continuousLinearMapAt_trivializationAt
      (I := I) (by simpa only [extChartAt_source] using hy)).symm
  rw [hlinear, hchartderiv] at hcomp
  convert! hcomp using 1
  simp only [L, normalizedChart, chartLinearEquiv_symm_coe]

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the normalized chart at its center is the identity on the metric fiber. -/
theorem normalizedChart_mfderiv_self (p : N) :
    mfderiv I 𝓘(ℝ, TangentSpace I p) (normalizedChart (I := I) p) p =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  rw [normalizedChart_mfderiv p (mem_extChartAt_source p),
    ← chartLinearEquiv_symm_coe p, ← chartLinearEquiv_coe p]
  ext v
  exact (chartLinearEquiv (I := I) p).symm_apply_apply v

theorem normalizedInverse_smoothAt (p : N) {v : TangentSpace I p}
    (hv : chartLinearEquiv (I := I) p v ∈ interior (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 (normalizedInverse (I := I) p) v := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm
      (chartLinearEquiv (I := I) p v) :=
    (contMDiffOn_extChartAt_symm p _ (interior_subset hv)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hv)
  exact hchart.comp v (chartLinearEquiv (I := I) p).contDiff.contMDiff.contMDiffAt

set_option backward.isDefEq.respectTransparency false in
theorem normalizedInverse_mfderiv (p : N) {v : TangentSpace I p}
    (hv : chartLinearEquiv (I := I) p v ∈ interior (extChartAt I p).target) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (normalizedInverse (I := I) p) v =
      (trivializationAt E (TangentSpace I) p).symmL ℝ (normalizedInverse (I := I) p v) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p := by
  let G : TangentSpace I p →L[ℝ] E := chartLinearEquiv (I := I) p
  have htarget : G v ∈ (extChartAt I p).target := interior_subset hv
  have hsource : (extChartAt I p).symm (G v) ∈ (chartAt H p).source := by
    simpa only [extChartAt_source] using (extChartAt I p).map_target htarget
  have hround : extChartAt I p ((extChartAt I p).symm (G v)) = G v :=
    (extChartAt I p).right_inv htarget
  have hrange : range I ∈ 𝓝 (G v) :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp hv) (extChartAt_target_subset_range p)
  have hchart : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (G v) :=
    ((contMDiffOn_extChartAt_symm p _ htarget).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hv)).mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp v hchart G.differentiableAt.mdifferentiableAt
  have hlinear : mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) G v = G := by
    rw [mfderiv_eq_fderiv]
    exact G.fderiv
  have hinverse := TangentBundle.symmL_trivializationAt (I := I) hsource
  rw [hround, mfderivWithin_of_mem_nhds hrange] at hinverse
  rw [hlinear, ← hinverse] at hcomp
  convert! hcomp using 1
  simp only [G, normalizedInverse, chartLinearEquiv_coe]
  rfl

end Normalization

section MetricNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [RiemannianBundle (fun x : N => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace I x)]
  [IsRiemannianManifold I N]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized chart has any prescribed local Lipschitz factor greater than one. -/
theorem normalizedChart_lipschitzOn_nhds (p : N) {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ u ∈ 𝓝 p, u ⊆ (extChartAt I p).source ∧
      LipschitzOnWith factor (normalizedChart (I := I) p) u := by
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hbound := eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) p hfactorReal
  let s := (extChartAt I p).source ∩
    {y | ‖(trivializationAt E (TangentSpace I) p).symmL ℝ p ∘L
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ y‖ < (factor : ℝ)}
  have hs : s ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds (I := I) p) hbound
  have hderiv : ∀ y ∈ s, ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
      (normalizedChart (I := I) p) y‖ₑ ≤ factor := by
    intro y hy
    rw [normalizedChart_mfderiv p hy.1]
    simp only [eNorm, nnNorm]
    exact_mod_cast hy.2.le
  obtain ⟨u, hu, hlip⟩ := exists_lipschitzOn_of_bound hs
    (fun y hy => normalizedChart_smoothAt p hy.1) hderiv
  exact ⟨u ∩ (extChartAt I p).source,
    inter_mem hu (extChartAt_source_mem_nhds (I := I) p), inter_subset_right,
    hlip.mono inter_subset_left⟩

set_option backward.isDefEq.respectTransparency false in
/-- At an interior point, the inverse normalized chart has arbitrarily small metric distortion. -/
theorem normalizedInverse_lipschitzOn_ball (p : N) (hp : I.IsInteriorPoint p)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ radius > (0 : ℝ),
      (∀ v ∈ ball (normalizedChart (I := I) p p) radius,
        chartLinearEquiv (I := I) p v ∈ interior (extChartAt I p).target) ∧
      LipschitzOnWith factor (normalizedInverse (I := I) p)
        (ball (normalizedChart (I := I) p p) radius) := by
  let center := normalizedChart (I := I) p p
  have hcenter : chartLinearEquiv (I := I) p center ∈
      interior (extChartAt I p).target := by
    simpa only [center, normalizedChart, ContinuousLinearEquiv.apply_symm_apply] using
      (I.isInteriorPoint_iff.mp hp)
  have hcontinuous : ContinuousAt (normalizedInverse (I := I) p) center :=
    (normalizedInverse_smoothAt p hcenter).continuousAt
  have hinvcenter : normalizedInverse (I := I) p center = p :=
    normalizedInverse_chart p (mem_extChartAt_source p)
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hbound := eventually_norm_symmL_trivializationAt_comp_self_lt
    E (TangentSpace I) p hfactorReal
  have hpull : ∀ᶠ v in 𝓝 center,
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ (normalizedInverse (I := I) p v) ∘L
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ < (factor : ℝ) := by
    have htendsto := hcontinuous.tendsto
    rw [hinvcenter] at htendsto
    exact htendsto.eventually hbound
  let s := (chartLinearEquiv (I := I) p) ⁻¹' interior (extChartAt I p).target ∩
    {v | ‖(trivializationAt E (TangentSpace I) p).symmL ℝ (normalizedInverse (I := I) p v) ∘L
      (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ p‖ < (factor : ℝ)}
  have hs : s ∈ 𝓝 center :=
    inter_mem ((chartLinearEquiv (I := I) p).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hcenter)) hpull
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨radius, hradius, (fun v hv => (hball hv).1),
    map_lipschitzOn_convex (I := I) (convex_ball _ _) ?_ ?_⟩
  · intro v hv
    exact normalizedInverse_smoothAt p (hball hv).1
  · intro v hv
    rw [normalizedInverse_mfderiv p (hball hv).1]
    simp only [eNorm, nnNorm]
    exact_mod_cast (hball hv).2.le

set_option backward.isDefEq.respectTransparency false in
/-- Both normalized chart directions have any prescribed local Lipschitz factor above one. -/
theorem normalizedChart_bilipschitz_nhds (p : N) (hp : I.IsInteriorPoint p)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ u ∈ 𝓝 p, u ⊆ (extChartAt I p).source ∧
      LipschitzOnWith factor (normalizedChart (I := I) p) u ∧
      LipschitzOnWith factor (normalizedInverse (I := I) p)
        ((normalizedChart (I := I) p) '' u) := by
  obtain ⟨u, hu, hsource, hforward⟩ := normalizedChart_lipschitzOn_nhds (I := I) p hfactor
  obtain ⟨radius, hradius, -, hinverse⟩ := normalizedInverse_lipschitzOn_ball p hp hfactor
  have hpreimage : (normalizedChart (I := I) p) ⁻¹'
      ball (normalizedChart (I := I) p p) radius ∈ 𝓝 p :=
    (normalizedChart_smoothAt p (mem_extChartAt_source p)).continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ hradius)
  refine ⟨u ∩ (normalizedChart (I := I) p) ⁻¹'
    ball (normalizedChart (I := I) p p) radius,
    inter_mem hu hpreimage, inter_subset_left.trans hsource,
    hforward.mono inter_subset_left, hinverse.mono ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact hy.2

end MetricNormalization

end

end JSPPenrose.RiemannianVolume
