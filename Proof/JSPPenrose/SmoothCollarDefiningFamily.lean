module

public import JSPPenrose.ActualNormalCollar
public import JSPPenrose.NormalCollarLocalization
public import JSPPenrose.GradientDecay

/-!
One globally smooth defining function and the same smooth normal collar
are valid on a common two-sided strip, where the defining function is
regular and equals the time parameter on every slice.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_smooth_regular_defining_family (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (hpositive : ∀ point, 0 < speed point) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧ HasCompactSupport function ∧
      ∃ radius > (0 : ℝ), ∃ collar : OpenPartialHomeomorph (ℝ × S) M,
      collar.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (∀ point, collar (0, point) = surface.map point) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target ∧
      collar.target ⊆ (𝓡∂ 3).interior M ∧
      (∀ ambient ∈ collar.target, mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0) ∧
      (∀ parameter, |parameter| < radius → ∀ point, function (collar (parameter, point)) = parameter) ∧
      (∀ parameter, |parameter| < radius →
        IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun point => collar (parameter, point))) ∧
      (∀ point, data.gradient function (surface.map point) = (speed point)⁻¹ • normal.value point ∧
        data.unitGradient function (surface.map point) = normal.value point) ∧
      ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => collar (parameter, point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
  obtain ⟨outerRadius, houter, original, hsource, hzero, hforward, hinverse,
      hinteriorTarget, hslices, hvelocity⟩ :=
    normal.exists_smooth_normal_collar hinterior speed hspeed (fun point => (hpositive point).ne')
  obtain ⟨function, hfunction, hcompact, middleRadius, hmiddle, hmiddleOuter, hlevel, hbase⟩ :=
    normal.exists_global_collar_defining_function original outerRadius houter hsource hzero
      hforward hinverse speed hpositive hvelocity
  have hcontinuous : Continuous (fun ambient => data.tangentNorm ambient (data.gradient function ambient)) :=
    data.gradientNorm_continuous function hfunction
  have hnearRegular : ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ point : S,
      mvfderiv (I := 𝓡∂ 3) function (original (parameter, point)) ≠ 0 := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ))
      (P := fun parameter point => mvfderiv (I := 𝓡∂ 3) function (original (parameter, point)) ≠ 0) ?_
    · simpa only [mem_univ, forall_const] using h
    · intro point _
      have hpointSource : ((0 : ℝ), point) ∈ original.source := by
        rw [hsource]
        exact ⟨⟨neg_lt_zero.mpr houter, houter⟩, mem_univ point⟩
      have hnormPos : 0 < data.tangentNorm (original (0, point)) (data.gradient function (original (0, point))) := by
        rw [hzero]
        exact data.gradient_norm_pos (hbase point).2.1
      have hnear := (hcontinuous.continuousAt.comp (original.continuousAt hpointSource)).eventually
        (lt_mem_nhds hnormPos)
      filter_upwards [hnear] with pair hnorm
      intro hzeroDerivative
      have hgradientZero := (data.gradient_eq_zero_iff function (original pair)).mpr hzeroDerivative
      change 0 < data.tangentNorm (original pair) (data.gradient function (original pair)) at hnorm
      rw [hgradientZero, data.tangentNorm_zero] at hnorm
      exact (lt_irrefl 0) hnorm
  obtain ⟨regularRadius, hregularRadius, hball⟩ := Metric.mem_nhds_iff.mp hnearRegular
  let radius := min middleRadius regularRadius
  have hradius : 0 < radius := lt_min hmiddle hregularRadius
  let domain : Set (ℝ × S) := Ioo (-radius) radius ×ˢ univ
  let collar := original.restrOpen domain (isOpen_Ioo.prod isOpen_univ)
  have hsubset : domain ⊆ original.source := by
    intro pair hpair
    rw [hsource]
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg ((min_le_left _ _).trans hmiddleOuter)) hpair.1.1,
      hpair.1.2.trans_le ((min_le_left _ _).trans hmiddleOuter)⟩, hpair.2⟩
  have hnewSource : collar.source = domain := by
    change original.source ∩ domain = domain
    exact inter_eq_right.mpr hsubset
  refine ⟨function, hfunction, hcompact, radius, hradius, collar, hnewSource, hzero,
    hforward.mono inter_subset_left, hinverse.mono (fun _ hmem => hmem.1),
    (fun ambient hmem => hinteriorTarget hmem.1), ?_, ?_, ?_, ?_, hvelocity⟩
  · intro ambient hambient
    have hpreimage := collar.map_target hambient
    rw [hnewSource] at hpreimage
    have hregular := hball (by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        (abs_lt.mpr hpreimage.1).trans_le (min_le_right _ _)) (collar.symm ambient).2
    change mvfderiv (I := 𝓡∂ 3) function (collar (collar.symm ambient)) ≠ 0 at hregular
    rwa [collar.right_inv hambient] at hregular
  · intro parameter hparameter
    exact hlevel parameter (hparameter.trans_le (min_le_left _ _))
  · intro parameter hparameter
    exact hslices parameter (hparameter.trans_le ((min_le_left _ _).trans hmiddleOuter))
  · intro point
    exact ⟨(hbase point).2.2.1, (hbase point).2.2.2⟩

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
