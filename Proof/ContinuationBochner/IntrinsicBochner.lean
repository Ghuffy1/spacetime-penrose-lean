module

public import JSPPenrose.ConnectionTraceDerivative
public import JSPPenrose.JangFluxRealization

/-!
The Bochner identity for the original metric is obtained by applying
the connection trace derivative to the gradient. Hessian symmetry
identifies its acceleration with the gradient of half its squared norm.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def gradientEnergy (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  (1 / 2 : ℝ) * data.metric.inner point (data.gradient function point) (data.gradient function point)

theorem gradientEnergy_smooth (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.gradientEnergy function) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  intro point
  exact contMDiffAt_const.mul
    ((data.gradient_smooth (hfunction point)).inner_bundle (data.gradient_smooth (hfunction point)))

theorem gradientEnergy_derivative (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (data.gradientEnergy function) point direction =
      data.hessianTensor function point direction (data.gradient function point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := (data.gradient_smooth (hfunction point)).mdifferentiableAt (by simp)
  have hmetric := data.connection_metricDerivative_zero direction hgradient hgradient
  unfold tensorDerivativeOnFields at hmetric
  rw [data.metric.symm point (data.gradient function point)
    (data.connection (data.gradient function) point direction)] at hmetric
  have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => data.metric.inner other (data.gradient function other) (data.gradient function other))
      point := hgradient.inner_bundle hgradient
  unfold gradientEnergy
  rw [mvfderiv_fun_mul mdifferentiableAt_const hinner]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * _ = data.metric.inner point
    (data.connection (data.gradient function) point direction) (data.gradient function point)
  linarith

theorem gradientEnergy_gradient_in_chart (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    data.gradient (data.gradientEnergy function) point =
      data.covariantDerivative (data.gradient function) (data.gradient function) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro direction
  change data.metric.inner point (data.gradient (data.gradientEnergy function) point) direction =
    data.metric.inner point
      (data.connection (data.gradient function) point (data.gradient function point)) direction
  rw [data.gradient_pairing, data.gradientEnergy_derivative function hfunction]
  exact data.hessianTensor_symmetric_in_chart chart hpoint (hfunction point) direction
    (data.gradient function point)

theorem hessian_connection_square_trace (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    LinearMap.trace ℝ (SpatialTangent point)
        ((data.connection (data.gradient function) point).comp
          (data.connection (data.gradient function) point)).toLinearMap =
      data.intrinsicTensorNormSq (data.hessianTensor function) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hraise : MetricContraction.raiseIndex (data.hessianTensor function point) =
      data.connection (data.gradient function) point := by
    ext first
    apply ext_inner_right ℝ
    intro second
    rw [MetricContraction.raiseIndex_inner]
    rfl
  have hsymmetric : (data.connection (data.gradient function) point).IsSymmetric := by
    intro first second
    change data.metric.inner point (data.connection (data.gradient function) point first) second =
      data.metric.inner point first (data.connection (data.gradient function) point second)
    rw [data.metric.symm point first]
    exact data.hessianTensor_symmetric_in_chart chart hpoint (hfunction point) first second
  change _ = MetricContraction.normSq (data.hessianTensor function point)
  rw [MetricContraction.normSq, hraise, hsymmetric.clm_adjoint_eq]

theorem bochner_identity_in_chart (data : SmoothInitialData M)
    (chart : SmoothCoordinateChart M) {point : M} (hpoint : point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    data.laplacian (data.gradientEnergy function) point =
      data.intrinsicTensorNormSq (data.hessianTensor function) point +
        mvfderiv (I := 𝓡∂ 3) (data.laplacian function) point (data.gradient function point) +
        data.ricciValue point (data.gradient function point) (data.gradient function point) := by
  have hgradient := data.gradient_smooth (hfunction point)
  have henergy := data.gradientEnergy_smooth function hfunction
  have hequal : data.covariantDerivative (data.gradient function) (data.gradient function) =ᶠ[𝓝 point]
      data.gradient (data.gradientEnergy function) := by
    filter_upwards [chart.chart.open_source.mem_nhds hpoint] with other hother
    exact (data.gradientEnergy_gradient_in_chart chart hother function hfunction).symm
  have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((data.connection_apply_smooth hgradient hgradient).mdifferentiableAt (by simp))
    ((data.gradient_smooth (henergy point)).mdifferentiableAt (by simp)) (by simp) hequal
  have hdivergence : data.vectorDivergence
      (data.covariantDerivative (data.gradient function) (data.gradient function)) point =
        data.laplacian (data.gradientEnergy function) point := by
    unfold vectorDivergence covariantDerivative
    rw [hconnection]
    exact data.trace_connection_gradient (data.gradientEnergy function) point
  have htrace : data.vectorDivergence (data.gradient function) = data.laplacian function := by
    funext other
    exact data.trace_connection_gradient function other
  have hbochner := data.vectorDivergence_derivative_self hgradient
  rw [htrace, hdivergence, data.hessian_connection_square_trace chart hpoint function hfunction] at hbochner
  linarith

end

end JSPPenrose.SmoothInitialData
