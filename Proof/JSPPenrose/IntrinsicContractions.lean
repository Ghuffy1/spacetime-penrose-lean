module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Metric contractions defined without selecting a frame. The orthonormal-basis
identities establish the usual trace and squared tensor-norm formulas.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle
open scoped BigOperators Manifold ContDiff

namespace MetricContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def raiseIndex (tensor : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  InnerProductSpace.continuousLinearMapOfBilin tensor

@[simp] theorem raiseIndex_inner (tensor : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    inner ℝ (raiseIndex tensor v) w = tensor v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply tensor v w

def trace (tensor : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V (raiseIndex tensor).toLinearMap

def normSq (tensor : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V ((raiseIndex tensor).adjoint.comp (raiseIndex tensor)).toLinearMap

theorem trace_eq_sum {ι : Type*} [Fintype ι]
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (basis : OrthonormalBasis ι ℝ V) :
    trace tensor = ∑ i, tensor (basis i) (basis i) := by
  rw [trace, LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  exact raiseIndex_inner tensor _ _

theorem normSq_eq_sum {ι : Type*} [Fintype ι]
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (basis : OrthonormalBasis ι ℝ V) :
    normSq tensor = ∑ i, ∑ j, (tensor (basis i) (basis j)) ^ 2 := by
  rw [normSq, LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (basis i) ((raiseIndex tensor).adjoint (raiseIndex tensor (basis i))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    ← basis.sum_sq_inner_left]
  simp only [raiseIndex_inner]

theorem normSq_nonneg (tensor : V →L[ℝ] V →L[ℝ] ℝ) : 0 ≤ normSq tensor := by
  rw [normSq_eq_sum tensor (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_eq_zero_iff (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
    normSq tensor = 0 ↔ tensor = 0 := by
  let basis := stdOrthonormalBasis ℝ V
  rw [normSq_eq_sum tensor basis]
  constructor
  · intro h
    have hentry : ∀ i j, tensor (basis i) (basis j) = 0 := by
      intro i j
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h i (Finset.mem_univ i)
      have hsquare := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => sq_nonneg _)).mp hrow j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsquare
    apply ContinuousLinearMap.coe_injective
    apply basis.toBasis.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply basis.toBasis.ext
    intro j
    exact hentry i j
  · rintro rfl
    simp

theorem trace_add (left right : V →L[ℝ] V →L[ℝ] ℝ) :
    trace (left + right) = trace left + trace right := by
  simp only [trace_eq_sum _ (stdOrthonormalBasis ℝ V), add_apply, Finset.sum_add_distrib]

theorem trace_smul (c : ℝ) (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
    trace (c • tensor) = c • trace tensor := by
  simp only [trace_eq_sum _ (stdOrthonormalBasis ℝ V), smul_apply, Finset.smul_sum]

/-- The trace is a continuous linear functional on covariant two-tensors. -/
def traceMap : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V →L[ℝ] V →L[ℝ] ℝ) (F' := ℝ) ({
    toFun := trace
    map_add' := trace_add
    map_smul' := trace_smul
  } : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] ℝ)

@[simp] theorem traceMap_apply (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
    traceMap tensor = trace tensor := rfl

end MetricContraction

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Trace with respect to the specified metric, using the Riesz isomorphism. -/
def intrinsicTrace (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (x : M) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.trace (tensor x)

/-- The Hilbert-Schmidt squared norm of a covariant tensor. -/
def intrinsicTensorNormSq (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (x : M) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.normSq (tensor x)

theorem intrinsicTrace_eq_sum {ι : Type*} [Fintype ι] (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SpatialTangent x),
      data.intrinsicTrace tensor x = ∑ i, tensor x (basis i) (basis i) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis
  exact MetricContraction.trace_eq_sum (tensor x) basis

theorem intrinsicTensorNormSq_eq_sum {ι : Type*} [Fintype ι]
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M) (x : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SpatialTangent x),
      data.intrinsicTensorNormSq tensor x =
        ∑ i, ∑ j, (tensor x (basis i) (basis j)) ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  intro basis
  exact MetricContraction.normSq_eq_sum (tensor x) basis

theorem intrinsicTensorNormSq_nonneg (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (x : M) : 0 ≤ data.intrinsicTensorNormSq tensor x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  exact MetricContraction.normSq_nonneg (tensor x)

theorem intrinsicTensorNormSq_eq_zero_iff (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (x : M) :
    data.intrinsicTensorNormSq tensor x = 0 ↔ tensor x = 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  exact MetricContraction.normSq_eq_zero_iff (tensor x)

end SmoothInitialData

end

end JSPPenrose
