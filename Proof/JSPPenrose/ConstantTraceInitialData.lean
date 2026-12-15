module

public import JSPPenrose.MetricAffineContractions
public import JSPPenrose.HorizonSign
public import JSPPenrose.IntrinsicConnection

/-!
Smooth initial data with the same metric and second fundamental form `a k + b g`.
The signed constant-trace shift is the specialization `a = ε`, `b = -c / 2`.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def affineSecondFundamental (data : SmoothInitialData M) (a b : ℝ) :
    SmoothInitialData M where
  metric := data.metric
  secondFundamentalForm := fun x => a • data.secondFundamentalForm x + b • data.metric.inner x
  tensor_symmetric x v w := by
    change a * data.secondFundamentalForm x v w + b * data.metric.inner x v w =
      a * data.secondFundamentalForm x w v + b * data.metric.inner x w v
    rw [data.tensor_symmetric x v w, data.metric.symm x v w]
  tensor_smooth := by
    have ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => a) := contMDiff_const
    have hb : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun _ : M => b) := contMDiff_const
    exact (ha.smul_section data.tensor_smooth).add_section
      (hb.smul_section data.metric.contMDiff)
  compact_boundary := data.compact_boundary

def traceShift (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) :
    SmoothInitialData M := data.affineSecondFundamental sign.factor (-(c / 2))

@[simp] theorem affineSecondFundamental_metric (data : SmoothInitialData M) (a b : ℝ) :
    (data.affineSecondFundamental a b).metric = data.metric := rfl

@[simp] theorem affineSecondFundamental_connection (data : SmoothInitialData M) (a b : ℝ) :
    (data.affineSecondFundamental a b).connection = data.connection := rfl

theorem affineSecondFundamental_apply (data : SmoothInitialData M) (a b : ℝ)
    (x : M) (v w : SpatialTangent x) :
    (data.affineSecondFundamental a b).secondFundamentalForm x v w =
      a * data.secondFundamentalForm x v w + b * data.metric.inner x v w := rfl

@[simp] theorem affineSecondFundamental_intrinsicTrace (data : SmoothInitialData M)
    (a b : ℝ) (tensor : IntrinsicTensorField M) (x : M) :
    (data.affineSecondFundamental a b).intrinsicTrace tensor x =
      data.intrinsicTrace tensor x := rfl

@[simp] theorem affineSecondFundamental_intrinsicTensorNormSq (data : SmoothInitialData M)
    (a b : ℝ) (tensor : IntrinsicTensorField M) (x : M) :
    (data.affineSecondFundamental a b).intrinsicTensorNormSq tensor x =
      data.intrinsicTensorNormSq tensor x := rfl

theorem affineSecondFundamental_trace (data : SmoothInitialData M) (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).intrinsicTrace
        (data.affineSecondFundamental a b).secondFundamentalForm x =
      a * data.intrinsicTrace data.secondFundamentalForm x + 3 * b := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hdimension : Module.finrank ℝ (SpatialTangent x) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hmetric : data.metric.inner x = (MetricContraction.metricInnerForm :
      SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ) := by
    ext v w
    rfl
  change MetricContraction.trace (a • data.secondFundamentalForm x + b • data.metric.inner x) = _
  rw [hmetric, MetricContraction.trace_affine_inner, hdimension]
  change a * data.intrinsicTrace data.secondFundamentalForm x + b * (3 : ℝ) = _
  ring

theorem affineSecondFundamental_normSq (data : SmoothInitialData M) (a b : ℝ) (x : M) :
    (data.affineSecondFundamental a b).intrinsicTensorNormSq
        (data.affineSecondFundamental a b).secondFundamentalForm x =
      a ^ 2 * data.intrinsicTensorNormSq data.secondFundamentalForm x +
        2 * a * b * data.intrinsicTrace data.secondFundamentalForm x + 3 * b ^ 2 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have hdimension : Module.finrank ℝ (SpatialTangent x) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hmetric : data.metric.inner x = (MetricContraction.metricInnerForm :
      SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ) := by
    ext v w
    rfl
  change MetricContraction.normSq (a • data.secondFundamentalForm x + b • data.metric.inner x) = _
  rw [hmetric, MetricContraction.normSq_affine_inner, hdimension]
  change a ^ 2 * data.intrinsicTensorNormSq data.secondFundamentalForm x +
    2 * a * b * data.intrinsicTrace data.secondFundamentalForm x + b ^ 2 * (3 : ℝ) = _
  ring

@[simp] theorem traceShift_metric (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) :
    (data.traceShift sign c).metric = data.metric := rfl

@[simp] theorem traceShift_connection (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) :
    (data.traceShift sign c).connection = data.connection := rfl

theorem traceShift_apply (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ)
    (x : M) (v w : SpatialTangent x) :
    (data.traceShift sign c).secondFundamentalForm x v w =
      sign.factor * data.secondFundamentalForm x v w - c / 2 * data.metric.inner x v w := by
  change sign.factor * data.secondFundamentalForm x v w +
    (-(c / 2)) * data.metric.inner x v w = _
  ring

theorem traceShift_trace (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) (x : M) :
    (data.traceShift sign c).intrinsicTrace (data.traceShift sign c).secondFundamentalForm x =
      sign.factor * data.intrinsicTrace data.secondFundamentalForm x - 3 * c / 2 := by
  rw [traceShift, affineSecondFundamental_trace]
  ring

theorem traceShift_normSq (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) (x : M) :
    (data.traceShift sign c).intrinsicTensorNormSq
        (data.traceShift sign c).secondFundamentalForm x =
      data.intrinsicTensorNormSq data.secondFundamentalForm x -
        c * (sign.factor * data.intrinsicTrace data.secondFundamentalForm x) + 3 * c ^ 2 / 4 := by
  rw [traceShift, affineSecondFundamental_normSq]
  cases sign <;> simp only [HorizonSign.factor] <;> ring

@[simp] theorem isComplete_affineSecondFundamental [T2Space M]
    (data : SmoothInitialData M) (a b : ℝ) :
    (data.affineSecondFundamental a b).IsComplete ↔ data.IsComplete := Iff.rfl

@[simp] theorem isComplete_traceShift [T2Space M]
    (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) :
    (data.traceShift sign c).IsComplete ↔ data.IsComplete := Iff.rfl

end SmoothInitialData

end

end JSPPenrose
