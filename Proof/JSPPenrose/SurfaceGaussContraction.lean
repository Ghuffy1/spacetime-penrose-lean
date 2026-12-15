module

public import JSPPenrose.SurfaceGaussEquation
public import JSPPenrose.AmbientCurvatureSymmetry

/-!
The scalar contraction of the Gauss equation uses the actual intrinsic
ambient Ricci tensor, scalar curvature and surface second fundamental form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Matrix
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_normal_adapted_basis (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (point : S)
    (normal : SpatialTangent (surface.map point))
    (hnormal : surface.IsUnitNormalAt data point normal) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point),
      ∃ ambientBasis : OrthonormalBasis (Fin 3) ℝ (SpatialTangent (surface.map point)),
        ambientBasis 0 = normal ∧
          ambientBasis 1 = surface.differential point (tangentBasis 0) ∧
          ambientBasis 2 = surface.differential point (tangentBasis 1) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro tangentBasis
  let vectors : Fin 3 → SpatialTangent (surface.map point) :=
    ![normal, surface.differential point (tangentBasis 0), surface.differential point (tangentBasis 1)]
  have horthonormal : Orthonormal ℝ vectors := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    all_goals change data.metric.inner (surface.map point) _ _ = _
    · exact hnormal.1
    · exact hnormal.2 _
    · exact hnormal.2 _
    · rw [data.metric.symm]
      exact hnormal.2 _
    · change surface.inducedMetric data point (tangentBasis 0) (tangentBasis 0) = 1
      exact tangentBasis.inner_eq_one 0
    · change surface.inducedMetric data point (tangentBasis 0) (tangentBasis 1) = 0
      exact tangentBasis.inner_eq_zero (by decide)
    · rw [data.metric.symm]
      exact hnormal.2 _
    · change surface.inducedMetric data point (tangentBasis 1) (tangentBasis 0) = 0
      exact tangentBasis.inner_eq_zero (by decide)
    · change surface.inducedMetric data point (tangentBasis 1) (tangentBasis 1) = 1
      exact tangentBasis.inner_eq_one 1
  have hspan : Submodule.span ℝ (Set.range vectors) = ⊤ :=
    horthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by
      change Fintype.card (Fin 3) = Module.finrank ℝ SpatialPoint
      simp [SpatialPoint])
  refine ⟨OrthonormalBasis.mk horthonormal hspan.ge, ?_, ?_, ?_⟩
  all_goals rw [OrthonormalBasis.coe_mk]
  all_goals rfl

private theorem sectional_trace_contraction
    (sectional : Fin 3 → Fin 3 → ℝ)
    (hdiagonal : ∀ index, sectional index index = 0)
    (hsymmetric : ∀ first second, sectional first second = sectional second first) :
    (∑ second : Fin 3, ∑ first : Fin 3, sectional first second) -
      2 * (∑ first : Fin 3, sectional first 0) = 2 * sectional 1 2 := by
  simp only [Fin.sum_univ_three, hdiagonal, add_zero, zero_add]
  rw [hsymmetric 1 0, hsymmetric 2 0, hsymmetric 2 1]
  ring

theorem UnitNormalField.twice_gaussCurvature_eq_scalar_ricci_shape
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data) (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    2 * surface.gaussCurvature data point =
      data.scalarCurvature (surface.map point) -
        2 * data.ricciTensor (surface.map point) (normal.value point) (normal.value point) +
        (normal.meanCurvature point) ^ 2 -
        MetricContraction.normSq (normal.secondFundamentalForm point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let tangentBasis : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent point) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent point)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  obtain ⟨ambientBasis, hnormal, hfirst, hsecond⟩ :=
    surface.exists_normal_adapted_basis data point (normal.value point)
      (normal.isUnitNormal point) tangentBasis
  let sectional : Fin 3 → Fin 3 → ℝ := fun first second =>
    data.metric.inner (surface.map point) (ambientBasis first)
      (data.riemannTensor (surface.map point) (ambientBasis first) (ambientBasis second) (ambientBasis second))
  have hdiagonal (index : Fin 3) : sectional index index = 0 := by
    dsimp only [sectional]
    rw [data.riemannTensor_self, map_zero]
  have hswap (first second : Fin 3) : sectional first second = sectional second first :=
    data.sectional_pair_swap chart hpoint (ambientBasis first) (ambientBasis second)
  have hscalar : data.scalarCurvature (surface.map point) =
      ∑ second : Fin 3, ∑ first : Fin 3, sectional first second :=
    data.scalarCurvature_eq_sum (surface.map point) ambientBasis
  have hricci : data.ricciValue (surface.map point) (normal.value point) (normal.value point) =
      ∑ first : Fin 3, sectional first 0 := by
    simpa only [sectional, hnormal] using data.ricciValue_eq_sum (surface.map point)
      ambientBasis (normal.value point) (normal.value point)
  have htrace : data.scalarCurvature (surface.map point) -
      2 * data.ricciValue (surface.map point) (normal.value point) (normal.value point) =
      2 * sectional 1 2 := by
    rw [hscalar, hricci]
    exact sectional_trace_contraction sectional hdiagonal hswap
  let shape : Fin 2 → Fin 2 → ℝ := fun row column =>
    normal.secondFundamentalForm point (tangentBasis row) (tangentBasis column)
  have hgauss : surface.gaussCurvature data point =
      sectional 1 2 + shape 0 0 * shape 1 1 - (shape 0 1) ^ 2 := by
    simpa only [sectional, shape, hfirst, hsecond] using
      normal.gaussCurvature_eq_sectional_plus_secondFundamentalForm chart hpoint tangentBasis
  have hmean : normal.meanCurvature point = shape 0 0 + shape 1 1 := by
    simpa only [Fin.sum_univ_two, shape] using
      normal.meanCurvature_eq_secondFundamentalForm_sum point tangentBasis
  have hshapeSymmetry : shape 1 0 = shape 0 1 :=
    normal.secondFundamentalForm_symmetric chart hpoint (tangentBasis 1) (tangentBasis 0)
  have hnorm : MetricContraction.normSq (normal.secondFundamentalForm point) =
      (shape 0 0) ^ 2 + (shape 0 1) ^ 2 + ((shape 1 0) ^ 2 + (shape 1 1) ^ 2) := by
    simpa only [Fin.sum_univ_two, shape] using
      MetricContraction.normSq_eq_sum (normal.secondFundamentalForm point) tangentBasis
  rw [hshapeSymmetry] at hnorm
  change 2 * surface.gaussCurvature data point =
    data.scalarCurvature (surface.map point) -
      2 * data.ricciValue (surface.map point) (normal.value point) (normal.value point) +
      (normal.meanCurvature point) ^ 2 - MetricContraction.normSq (normal.secondFundamentalForm point)
  rw [htrace, hmean, hnorm, hgauss]
  ring

end

end JSPPenrose.EmbeddedSurface
