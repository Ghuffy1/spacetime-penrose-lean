module

public import JSPPenrose.MetricComparison
public import Mathlib.Topology.VectorBundle.Riemannian

/-!
Smooth positive metrics are uniformly comparable on compact subsets.
Equality off a compact subset then preserves metric completeness.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Bundle ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem eventually_tangentNorm_le (first second : SmoothInitialData M) (base : M) :
    ∃ bound > (0 : ℝ), ∀ᶠ point in 𝓝 base, ∀ vector : SpatialTangent point,
      first.tangentNorm point vector ≤ bound * second.tangentNorm point vector := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨second.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨second.metric.inner, second.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let chart := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
  let coordinates := fun point : M => ContinuousLinearMap.inCoordinates
    SpatialPoint (SpatialTangent : M → Type _)
    (SpatialPoint →L[ℝ] ℝ) (fun point : M => SpatialTangent point →L[ℝ] ℝ)
    base point base point (first.metric.inner point)
  have hcoordinates : ContinuousAt coordinates base := by
    have h := first.metric.contMDiff.continuous.continuousAt (x := base)
    simp only [continuousAt_hom_bundle] at h
    exact h.2
  let coefficientBound := ‖coordinates base‖ + 1
  have hcoefficientBound : 0 < coefficientBound := by
    dsimp only [coefficientBound]
    positivity
  have hcoefficients : ∀ᶠ point in 𝓝 base, ‖coordinates point‖ < coefficientBound :=
    hcoordinates.norm.tendsto.eventually
      (isOpen_Iio.mem_nhds (by dsimp only [coefficientBound]; exact lt_add_one _))
  obtain ⟨chartBound, hchartBound, hchart⟩ :=
    eventually_norm_trivializationAt_lt SpatialPoint (SpatialTangent : M → Type _) base
  let squareBound := coefficientBound * chartBound ^ 2
  have hsquareBound : 0 ≤ squareBound := by
    dsimp only [squareBound]
    positivity
  refine ⟨squareBound + 1, by positivity, ?_⟩
  filter_upwards [hcoefficients, hchart,
    chart.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' base)]
    with point hcoefficient hchartPoint hpoint
  intro vector
  let coordinateVector := chart.continuousLinearMapAt ℝ point vector
  have hmetric : first.metric.inner point vector vector =
      coordinates point coordinateVector coordinateVector := by
    rw [inCoordinates_apply_eq₂ hpoint hpoint (Set.mem_univ _)]
    change first.metric.inner point vector vector =
      (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ point
        (first.metric.inner point
          (chart.symm point (chart.linearMapAt ℝ point vector))
          (chart.symm point (chart.linearMapAt ℝ point vector)))
    rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply,
      chart.symm_linearMapAt (R := ℝ) hpoint vector]
  have hcoordinateNorm : ‖coordinateVector‖ ≤ chartBound * ‖vector‖ :=
    (chart.continuousLinearMapAt ℝ point).le_of_opNorm_le hchartPoint.le vector
  have hquadratic : first.metric.inner point vector vector ≤ squareBound * ‖vector‖ ^ 2 := by
    rw [hmetric]
    calc
      coordinates point coordinateVector coordinateVector ≤
          ‖coordinates point coordinateVector coordinateVector‖ := Real.le_norm_self _
      _ ≤ ‖coordinates point‖ * ‖coordinateVector‖ * ‖coordinateVector‖ :=
        ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ coefficientBound * (chartBound * ‖vector‖) * (chartBound * ‖vector‖) := by
        gcongr
      _ = squareBound * ‖vector‖ ^ 2 := by dsimp only [squareBound]; ring
  have hnormSquare : first.tangentNorm point vector ^ 2 ≤
      ((squareBound + 1) * second.tangentNorm point vector) ^ 2 := by
    rw [first.tangentNorm_sq, second.tangentNorm_eq_bundle_norm]
    calc
      first.metric.inner point vector vector ≤ squareBound * ‖vector‖ ^ 2 := hquadratic
      _ ≤ (squareBound + 1) ^ 2 * ‖vector‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg squareBound]) (sq_nonneg _)
      _ = ((squareBound + 1) * ‖vector‖) ^ 2 := by ring
  exact (sq_le_sq₀ (first.tangentNorm_nonneg point vector)
    (mul_nonneg (by positivity) (second.tangentNorm_nonneg point vector))).mp hnormSquare

theorem tangentNorm_le_on_compact (first second : SmoothInitialData M)
    {compactSet : Set M} (hcompact : IsCompact compactSet) :
    ∃ bound > (0 : ℝ), ∀ point ∈ compactSet, ∀ vector : SpatialTangent point,
      first.tangentNorm point vector ≤ bound * second.tangentNorm point vector := by
  classical
  choose localBound hlocalBound hlocal using first.eventually_tangentNorm_le second
  choose neighborhood hsubset hopen hcenter using
    fun point => mem_nhds_iff.mp (hlocal point)
  have hcover : compactSet ⊆ ⋃ point : M, neighborhood point := by
    intro point _
    exact mem_iUnion.mpr ⟨point, hcenter point⟩
  obtain ⟨centers, hcenters⟩ := hcompact.elim_finite_subcover neighborhood hopen hcover
  let bound := 1 + ∑ center ∈ centers, localBound center
  have hsum : 0 ≤ ∑ center ∈ centers, localBound center :=
    Finset.sum_nonneg fun center _ => (hlocalBound center).le
  refine ⟨bound, by dsimp only [bound]; linarith, ?_⟩
  intro point hpoint vector
  obtain ⟨center, hcenter, hneighborhood⟩ := mem_iUnion₂.mp (hcenters hpoint)
  have hlocalComparison := hsubset center hneighborhood vector
  have hle : localBound center ≤ bound := by
    have hsingle := Finset.single_le_sum
      (fun index _ => (hlocalBound index).le) hcenter
    dsimp only [bound]
    linarith
  exact hlocalComparison.trans
    (mul_le_mul_of_nonneg_right hle (second.tangentNorm_nonneg point vector))

theorem tangentNorm_le_of_eq_off_compact (first second : SmoothInitialData M)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hequal : ∀ point ∉ compactSet, first.metric.inner point = second.metric.inner point) :
    ∃ bound > (0 : ℝ), ∀ point, ∀ vector : SpatialTangent point,
      first.tangentNorm point vector ≤ bound * second.tangentNorm point vector := by
  obtain ⟨bound, hbound, hcomparison⟩ := first.tangentNorm_le_on_compact second hcompact
  refine ⟨max bound 1, lt_of_lt_of_le hbound (le_max_left _ _), ?_⟩
  intro point vector
  by_cases hpoint : point ∈ compactSet
  · exact (hcomparison point hpoint vector).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (second.tangentNorm_nonneg point vector))
  · have hnorm : first.tangentNorm point vector = second.tangentNorm point vector := by
      simp only [tangentNorm, hequal point hpoint]
    rw [hnorm]
    exact le_mul_of_one_le_left (second.tangentNorm_nonneg point vector) (le_max_right _ _)

variable [T2Space M]

theorem isComplete_of_eq_off_compact (first second : SmoothInitialData M)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hequal : ∀ point ∉ compactSet, first.metric.inner point = second.metric.inner point)
    (hcomplete : first.IsComplete) : second.IsComplete := by
  obtain ⟨bound, hbound, hcomparison⟩ := first.tangentNorm_le_of_eq_off_compact second hcompact hequal
  exact first.isComplete_of_riemannianEDist_le second bound hbound
    (first.riemannianEDist_le_mul_of_tangentNorm_le second bound hbound hcomparison) hcomplete

end

end JSPPenrose.SmoothInitialData
