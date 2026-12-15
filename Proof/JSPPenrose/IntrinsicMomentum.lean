module

public import JSPPenrose.IntrinsicConnection
public import JSPPenrose.IntrinsicContractions

/-!
The momentum constraint as a covector on the original manifold. Its divergence
uses the Levi-Civita derivative of the actual second fundamental form and a
metric contraction. Coordinate correspondence remains a separate obligation.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle
open scoped BigOperators Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

/-- Contract the derivative direction against the first covariant slot of `k`. -/
def intrinsicDivergence (data : SmoothInitialData M) (x : M) :
    SpatialTangent x →L[ℝ] ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let flipInner := (ContinuousLinearMap.flipₗᵢ ℝ (SpatialTangent x)
    (SpatialTangent x) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  MetricContraction.traceMap.comp
    (flipInner.comp (data.secondFundamentalCovariantDerivative x)).flip

theorem intrinsicDivergence_eq_sum {ι : Type*} [Fintype ι]
    (data : SmoothInitialData M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ (basis : OrthonormalBasis ι ℝ (SpatialTangent x)) (w : SpatialTangent x),
      data.intrinsicDivergence x w =
        ∑ i, data.secondFundamentalDerivative x (basis i) (basis i) w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis w
  change MetricContraction.trace _ = _
  rw [MetricContraction.trace_eq_sum _ basis]
  rfl

/-- `J = div_g k - d(tr_g k)` with the metric and tensor belonging to `data`. -/
def momentumCovector (data : SmoothInitialData M) (x : M) :
    SpatialTangent x →L[ℝ] ℝ :=
  data.intrinsicDivergence x -
    mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x

theorem momentumCovector_apply (data : SmoothInitialData M) (x : M)
    (w : SpatialTangent x) :
    data.momentumCovector x w = data.intrinsicDivergence x w -
      mvfderiv (I := 𝓡∂ 3) (data.intrinsicTrace data.secondFundamentalForm) x w := rfl

/-- The dual metric norm of the momentum density. -/
def intrinsicMomentumNormSq (data : SmoothInitialData M) (x : M) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  ‖data.momentumCovector x‖ ^ 2

theorem intrinsicMomentumNormSq_nonneg (data : SmoothInitialData M) (x : M) :
    0 ≤ data.intrinsicMomentumNormSq x := by
  unfold intrinsicMomentumNormSq
  exact sq_nonneg _

theorem intrinsicMomentumNormSq_eq_sum {ι : Type*} [Fintype ι]
    (data : SmoothInitialData M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SpatialTangent x),
      data.intrinsicMomentumNormSq x = ∑ i, (data.momentumCovector x (basis i)) ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis
  exact basis.norm_dual (data.momentumCovector x)

end SmoothInitialData

end

end JSPPenrose
