module

public import JSPPenrose.RiemannTensor
public import JSPPenrose.IntrinsicMomentum

/-!
Ricci and scalar curvature obtained by tracing the intrinsic curvature tensor.
The energy density uses these traces and the metric norm of the actual second
fundamental form. Coordinate correspondence and integrability remain separate
proof obligations.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle
open scoped BigOperators Manifold ContDiff

namespace MetricContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def endomorphismTrace : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V →L[ℝ] V) (F' := ℝ)
    ((LinearMap.trace ℝ V).comp (ContinuousLinearMap.coeLM ℝ))

@[simp] theorem endomorphismTrace_apply (operator : V →L[ℝ] V) :
    endomorphismTrace operator = LinearMap.trace ℝ V operator.toLinearMap := rfl

end MetricContraction

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- `Ric(v,w)` is the trace of `u ↦ R(u,w)v`. -/
def ricciValue (data : SmoothInitialData M) (x : M) (v w : SpatialTangent x) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.endomorphismTrace (((data.riemannTensor x).flip w).flip v)

theorem ricciValue_add_first (data : SmoothInitialData M) (x : M)
    (v v' w : SpatialTangent x) :
    data.ricciValue x (v + v') w = data.ricciValue x v w + data.ricciValue x v' w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  simp only [ricciValue, map_add]

theorem ricciValue_smul_first (data : SmoothInitialData M) (x : M)
    (c : ℝ) (v w : SpatialTangent x) :
    data.ricciValue x (c • v) w = c • data.ricciValue x v w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  simp only [ricciValue, map_smul]

theorem ricciValue_add_second (data : SmoothInitialData M) (x : M)
    (v w w' : SpatialTangent x) :
    data.ricciValue x v (w + w') = data.ricciValue x v w + data.ricciValue x v w' := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  simp only [ricciValue, map_add, ContinuousLinearMap.flip_add, add_apply]

theorem ricciValue_smul_second (data : SmoothInitialData M) (x : M)
    (c : ℝ) (v w : SpatialTangent x) :
    data.ricciValue x v (c • w) = c • data.ricciValue x v w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  simp only [ricciValue, map_smul, ContinuousLinearMap.flip_smul, smul_apply]

def ricciTensor (data : SmoothInitialData M) (x : M) :
    SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let bilinear : IsBilinearMap ℝ (data.ricciValue x) := {
    add_left := data.ricciValue_add_first x
    smul_left := data.ricciValue_smul_first x
    add_right := data.ricciValue_add_second x
    smul_right := data.ricciValue_smul_second x
  }
  bilinear.toLinearMap.toContinuousBilinearMap

@[simp] theorem ricciTensor_apply (data : SmoothInitialData M) (x : M)
    (v w : SpatialTangent x) : data.ricciTensor x v w = data.ricciValue x v w := rfl

theorem ricciValue_eq_sum {ι : Type*} [Fintype ι]
    (data : SmoothInitialData M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ (basis : OrthonormalBasis ι ℝ (SpatialTangent x)) (v w : SpatialTangent x),
      data.ricciValue x v w = ∑ i, data.metric.inner x (basis i)
        (data.riemannTensor x (basis i) w v) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis v w
  change LinearMap.trace ℝ (SpatialTangent x) _ = _
  rw [LinearMap.trace_eq_sum_inner _ basis]
  rfl

def scalarCurvature (data : SmoothInitialData M) (x : M) : ℝ :=
  data.intrinsicTrace data.ricciTensor x

theorem scalarCurvature_eq_sum {ι : Type*} [Fintype ι]
    (data : SmoothInitialData M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SpatialTangent x),
      data.scalarCurvature x = ∑ j, ∑ i, data.metric.inner x (basis i)
        (data.riemannTensor x (basis i) (basis j) (basis j)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis
  rw [scalarCurvature, data.intrinsicTrace_eq_sum data.ricciTensor x basis]
  apply Finset.sum_congr rfl
  intro j _
  rw [ricciTensor_apply, data.ricciValue_eq_sum x basis]

/-- The intrinsic energy density from the Hamiltonian constraint. -/
def intrinsicEnergyDensity (data : SmoothInitialData M) (x : M) : ℝ :=
  (data.scalarCurvature x + (data.intrinsicTrace data.secondFundamentalForm x) ^ 2 -
    data.intrinsicTensorNormSq data.secondFundamentalForm x) / 2

def intrinsicDominantEnergyAt (data : SmoothInitialData M) (x : M) : Prop :=
  Real.sqrt (data.intrinsicMomentumNormSq x) ≤ data.intrinsicEnergyDensity x

def SatisfiesDominantEnergyCondition (data : SmoothInitialData M) : Prop :=
  ∀ x : M, data.intrinsicDominantEnergyAt x

theorem intrinsicEnergyDensity_nonneg (data : SmoothInitialData M) (x : M)
    (h : data.intrinsicDominantEnergyAt x) : 0 ≤ data.intrinsicEnergyDensity x :=
  (Real.sqrt_nonneg _).trans h

end SmoothInitialData

end

end JSPPenrose
