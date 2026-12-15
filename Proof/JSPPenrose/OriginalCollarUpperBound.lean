import JSPPenrose.ProductReferenceMetric
import Mathlib.Topology.Compactness.Compact

/-!
The original normal-collar metric has an arbitrarily close uniform
quadratic upper bound by the full product reference metric near the
initial surface. This controls the area cost of a nearby positive leaf.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem eventually_metric_le_of_eq
    (first reference : SmoothInitialData M) (base : M)
    (hequal : first.metric.inner base = reference.metric.inner base)
    (factor : ℝ) (hfactor : 1 < factor) :
    ∀ᶠ point in 𝓝 base, ∀ vector : SpatialTangent point,
      first.metric.inner point vector vector ≤ factor * reference.metric.inner point vector vector := by
  have hpositive : 0 < factor := zero_lt_one.trans hfactor
  have hlower := eventually_metric_ge_of_eq reference first base hequal.symm
    factor⁻¹ (inv_lt_one_of_one_lt₀ hfactor)
  filter_upwards [hlower] with point hpoint
  intro vector
  have hscaled := mul_le_mul_of_nonneg_left (hpoint vector) hpositive.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hpositive.ne', one_mul] using hscaled

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

theorem exists_original_collar_metric_upper_bound
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (hleft : left < 0) (hright : 0 < right)
    (factor : ℝ) (hfactor : 1 < factor) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let reference := ProductCollar.referenceData (left := left) (right := right) surface data
    ∃ radius : ℝ, 0 < radius ∧ left < -radius ∧ radius < right ∧
      ∀ point : S × Icc left right, |compactTime point| ≤ radius →
        ∀ vector : SpatialTangent point,
          original.metric.inner point vector vector ≤ factor * reference.metric.inner point vector vector := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let original := compactInitialData data collar hforward hbackward hcontained
  let reference := ProductCollar.referenceData (left := left) (right := right) surface data
  let parameterPoint (pair : ℝ × S) : S × Icc left right :=
    (pair.2, projIcc left right (Fact.out : left < right).le pair.1)
  have hparameter : Continuous parameterPoint := continuous_snd.prodMk
    (continuous_projIcc.comp continuous_fst)
  have hnear (point : S) : ∀ᶠ pair : ℝ × S in 𝓝 (0, point),
      ∀ vector : SpatialTangent (parameterPoint pair),
        original.metric.inner (parameterPoint pair) vector vector ≤
          factor * reference.metric.inner (parameterPoint pair) vector vector := by
    have hbase := SmoothInitialData.eventually_metric_le_of_eq original reference
      (point, ⟨0, hleft.le, hright.le⟩)
      (compact_original_metric_zero normal collar hforward hbackward hcontained hzero hvelocity
        hleft hright point) factor hfactor
    have hzeroValue : parameterPoint (0, point) = (point, ⟨0, hleft.le, hright.le⟩) := by
      dsimp only [parameterPoint]
      rw [projIcc_of_mem (Fact.out : left < right).le ⟨hleft.le, hright.le⟩]
    have hcontinuous : Tendsto parameterPoint (𝓝 (0, point))
        (𝓝 (point, ⟨0, hleft.le, hright.le⟩)) := by
      simpa only [hzeroValue] using hparameter.tendsto (0, point)
    exact hcontinuous hbase
  have huniform : ∀ᶠ time : ℝ in 𝓝 0, ∀ point : S,
      ∀ vector : SpatialTangent (parameterPoint (time, point)),
        original.metric.inner (parameterPoint (time, point)) vector vector ≤
          factor * reference.metric.inner (parameterPoint (time, point)) vector vector := by
    have h := (isCompact_univ : IsCompact (univ : Set S)).eventually_forall_of_forall_eventually
      (x₀:=(0:ℝ)) (P:=fun time point => ∀ vector : SpatialTangent (parameterPoint (time, point)),
        original.metric.inner (parameterPoint (time, point)) vector vector ≤
          factor * reference.metric.inner (parameterPoint (time, point)) vector vector)
      (fun point _ => hnear point)
    exact h.mono (fun time htime point => htime point (mem_univ point))
  obtain ⟨outerRadius, houterRadius, hball⟩ := Metric.mem_nhds_iff.mp huniform
  let radius := min outerRadius (min (-left) right) / 2
  have hminimum : 0 < min outerRadius (min (-left) right) :=
    lt_min houterRadius (lt_min (neg_pos.mpr hleft) hright)
  have hradius : 0 < radius := div_pos hminimum (by norm_num)
  have hsmall : radius < min outerRadius (min (-left) right) := by
    dsimp only [radius]
    linarith only [hminimum]
  have hradiusOuter := hsmall.trans_le (min_le_left _ _)
  have hradiusLeft := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hradiusRight := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨radius, hradius, by linarith only [hradiusLeft], hradiusRight, ?_⟩
  intro point hpoint
  have htime : point.2.val ∈ ball (0 : ℝ) outerRadius := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using! hpoint.trans_lt hradiusOuter
  have hvalue : parameterPoint (point.2.val, point.1) = point := by
    apply Prod.ext
    · rfl
    · exact projIcc_val (Fact.out : left < right).le point.2
  have h := hball htime point.1
  rw [hvalue] at h
  exact h

end

end JSPPenrose.NormalCollarData
