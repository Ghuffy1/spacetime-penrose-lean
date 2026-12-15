module

public import JSPPenrose.CoordinateContractions
public import JSPPenrose.IntrinsicScalarCurvature

/-!
Smoothness of metric contractions and scalar curvature. Local frame formulas
reduce the contractions to finite sums of smooth scalar functions.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Manifold ContDiff Topology

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem tensorEvaluation_smoothAt {tensor : IntrinsicTensorField M} {x : M}
    (htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x)
    {X Y : SpatialVectorField M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => tensor y (X y) (Y y)) x := by
  have heval : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        y (tensor y (X y) (Y y))) x :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint) htensor hX hY
  simp only [contMDiffAt_totalSpace_iff] at heval
  exact heval.2

theorem frameInverseGram_smoothAt (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {x : M} (hx : x ∈ domain) (i j : SpatialIndex) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => (data.frameGram frame y)⁻¹ i j) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply contMDiffAt_matrix_inverse_entry _ (data.frameGram_det_ne_zero hframe hx) i j
  intro a b
  exact (hframe.contMDiffAt hdomain hx a).inner_bundle (hframe.contMDiffAt hdomain hx b)

theorem gram_frameBasis (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    Matrix.gram ℝ (hframe.toBasisAt hx) = data.frameGram frame x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  ext i j
  simp only [Matrix.gram_apply, IsLocalFrameOn.toBasisAt_coe]
  rfl

theorem intrinsicTrace_eq_frameSum (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) :
    data.intrinsicTrace tensor x = ∑ i, ∑ j,
      (data.frameGram frame x)⁻¹ i j * tensor x (frame i x) (frame j x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have h := MetricContraction.trace_eq_inverse_gram (hframe.toBasisAt hx) (tensor x)
  simpa only [intrinsicTrace, data.gram_frameBasis hframe hx,
    IsLocalFrameOn.toBasisAt_coe] using h

theorem intrinsicTensorNormSq_eq_frameSum (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) :
    data.intrinsicTensorNormSq tensor x = ∑ a, ∑ b, ∑ c, ∑ d,
      (data.frameGram frame x)⁻¹ a c * (data.frameGram frame x)⁻¹ b d *
        tensor x (frame a x) (frame b x) * tensor x (frame c x) (frame d x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have h := MetricContraction.normSq_eq_inverse_gram (hframe.toBasisAt hx) (tensor x)
  simpa only [intrinsicTensorNormSq, data.gram_frameBasis hframe hx,
    IsLocalFrameOn.toBasisAt_coe] using h

theorem intrinsicTrace_smoothAt_of_frame (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {x : M} (hx : x ∈ domain)
    (hentry : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => tensor y (frame i y) (frame j y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace tensor) x := by
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ =>
      (data.frameInverseGram_smoothAt hframe hdomain hx i j).mul (hentry i j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hx] with y hy
  exact data.intrinsicTrace_eq_frameSum tensor hframe hy

theorem intrinsicTrace_smoothAt (data : SmoothInitialData M)
    {tensor : IntrinsicTensorField M} {x : M}
    (htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTrace tensor) x := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  apply data.intrinsicTrace_smoothAt_of_frame tensor hframe trivialization.open_baseSet hx
  intro i j
  exact tensorEvaluation_smoothAt htensor
    (hframe.contMDiffAt trivialization.open_baseSet hx i)
    (hframe.contMDiffAt trivialization.open_baseSet hx j)

theorem intrinsicTensorNormSq_smoothAt (data : SmoothInitialData M)
    {tensor : IntrinsicTensorField M} {x : M}
    (htensor : ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.intrinsicTensorNormSq tensor) x := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  have hentry (i j : SpatialIndex) := tensorEvaluation_smoothAt htensor
    (hframe.contMDiffAt trivialization.open_baseSet hx i)
    (hframe.contMDiffAt trivialization.open_baseSet hx j)
  have hinverse := data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hx
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun b _ =>
      ContMDiffAt.sum (t := Finset.univ) fun c _ =>
        ContMDiffAt.sum (t := Finset.univ) fun d _ =>
          (((hinverse a c).mul (hinverse b d)).mul (hentry a b)).mul (hentry c d)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hx] with y hy
  exact data.intrinsicTensorNormSq_eq_frameSum tensor hframe hy

theorem riemannEvaluation_smoothAt_on (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {domain : Set M}
    (hdomain : IsOpen domain) {x : M} (hx : x ∈ domain)
    (hX : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) domain)
    (hY : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) domain)
    (hZ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) domain) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y
        (data.riemannTensor y (X y) (Y y) (Z y))) x := by
  apply (data.curvatureOnFields_smooth
    (hX.contMDiffAt (hdomain.mem_nhds hx))
    (hY.contMDiffAt (hdomain.mem_nhds hx))
    (hZ.contMDiffAt (hdomain.mem_nhds hx))).congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hx] with y hy
  congr 1
  exact data.riemannTensor_eq
    (hX.contMDiffAt (hdomain.mem_nhds hy))
    (hY.contMDiffAt (hdomain.mem_nhds hy))
    (hZ.contMDiffAt (hdomain.mem_nhds hy))

theorem ricciTensor_eq_frameSum (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) (v w : SpatialTangent x) :
    data.ricciTensor x v w = ∑ a, ∑ c, (data.frameGram frame x)⁻¹ a c *
      data.metric.inner x (data.riemannTensor x (frame a x) w v) (frame c x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change LinearMap.trace ℝ (SpatialTangent x) _ = _
  rw [MetricContraction.linearMap_trace_eq_inverse_gram (hframe.toBasisAt hx)]
  rw [data.gram_frameBasis hframe hx]
  simp only [IsLocalFrameOn.toBasisAt_coe]
  rfl

theorem ricciFrameEntry_smoothAt (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {x : M} (hx : x ∈ domain) (i j : SpatialIndex) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.ricciTensor y (frame i y) (frame j y)) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hcurvature (a : SpatialIndex) := data.riemannEvaluation_smoothAt_on hdomain hx
    (hframe.contMDiffOn a) (hframe.contMDiffOn j) (hframe.contMDiffOn i)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun c _ =>
      (data.frameInverseGram_smoothAt hframe hdomain hx a c).mul
        ((hcurvature a).inner_bundle (hframe.contMDiffAt hdomain hx c))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hx] with y hy
  exact data.ricciTensor_eq_frameSum hframe hy (frame i y) (frame j y)

theorem scalarCurvature_smooth (data : SmoothInitialData M) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ data.scalarCurvature := by
  intro x
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  exact data.intrinsicTrace_smoothAt_of_frame data.ricciTensor hframe
    trivialization.open_baseSet hx
    (data.ricciFrameEntry_smoothAt hframe trivialization.open_baseSet hx)

theorem intrinsicEnergyDensity_smooth (data : SmoothInitialData M) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ data.intrinsicEnergyDensity := by
  intro x
  have htrace := data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))
  have hnorm := data.intrinsicTensorNormSq_smoothAt (data.tensor_smooth.contMDiffAt (x := x))
  exact (((data.scalarCurvature_smooth x).add (htrace.pow 2)).sub hnorm).div_const 2

theorem tensorDerivativeOnFields_smoothAt (data : SmoothInitialData M)
    {U X Y : SpatialVectorField M} {x : M}
    (hU : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (U y)) x)
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.tensorDerivativeOnFields data.secondFundamentalForm y (U y) X Y) x := by
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have htensor := data.tensor_smooth.contMDiffAt (x := x)
  have hfirst := (tensorEvaluation_smoothAt htensor hX hY).mvfderiv hU (by simp)
  have hsecond := tensorEvaluation_smoothAt htensor (data.connection_apply_smooth hU hX) hY
  have hthird := tensorEvaluation_smoothAt htensor hX (data.connection_apply_smooth hU hY)
  exact (hfirst.sub hsecond).sub hthird

theorem secondFundamentalDerivative_smoothAt (data : SmoothInitialData M)
    {U X Y : SpatialVectorField M} {x : M}
    (hU : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (U y)) x)
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.secondFundamentalDerivative y (U y) (X y) (Y y)) x := by
  have hXone := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hYone := hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  apply (data.tensorDerivativeOnFields_smoothAt hU hX hY).congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hXone,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hYone] with y hXy hYy
  exact data.secondFundamentalDerivative_apply (U y)
    (hXy.mdifferentiableAt (by simp)) (hYy.mdifferentiableAt (by simp))

theorem intrinsicDivergence_eq_frameSum (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) (w : SpatialTangent x) :
    data.intrinsicDivergence x w = ∑ a, ∑ b, (data.frameGram frame x)⁻¹ a b *
      data.secondFundamentalDerivative x (frame a x) (frame b x) w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change MetricContraction.trace _ = _
  rw [MetricContraction.trace_eq_inverse_gram (hframe.toBasisAt hx),
    data.gram_frameBasis hframe hx]
  simp only [IsLocalFrameOn.toBasisAt_coe]
  rfl

theorem intrinsicDivergence_smoothAt (data : SmoothInitialData M)
    {W : SpatialVectorField M} {x : M}
    (hW : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (W y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => data.intrinsicDivergence y (W y)) x := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  have hderivative (a b : SpatialIndex) := data.secondFundamentalDerivative_smoothAt
    (hframe.contMDiffAt trivialization.open_baseSet hx a)
    (hframe.contMDiffAt trivialization.open_baseSet hx b) hW
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun b _ =>
      (data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hx a b).mul
        (hderivative a b)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hx] with y hy
  exact data.intrinsicDivergence_eq_frameSum hframe hy (W y)

theorem momentumCovector_smoothAt (data : SmoothInitialData M)
    {W : SpatialVectorField M} {x : M}
    (hW : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (W y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => data.momentumCovector y (W y)) x := by
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have htrace := data.intrinsicTrace_smoothAt (data.tensor_smooth.contMDiffAt (x := x))
  have hdtrace := htrace.mvfderiv hW (by simp)
  exact (data.intrinsicDivergence_smoothAt hW).sub hdtrace

theorem intrinsicMomentumNormSq_eq_frameSum (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) :
    data.intrinsicMomentumNormSq x = ∑ a, ∑ b, (data.frameGram frame x)⁻¹ a b *
      data.momentumCovector x (frame a x) * data.momentumCovector x (frame b x) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change ‖data.momentumCovector x‖ ^ 2 = _
  rw [MetricContraction.dualNormSq_eq_inverse_gram (hframe.toBasisAt hx),
    data.gram_frameBasis hframe hx]
  simp only [IsLocalFrameOn.toBasisAt_coe]

theorem intrinsicMomentumNormSq_smooth (data : SmoothInitialData M) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ data.intrinsicMomentumNormSq := by
  intro x
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  have hentry (i : SpatialIndex) := data.momentumCovector_smoothAt
    (hframe.contMDiffAt trivialization.open_baseSet hx i)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun b _ =>
      ((data.frameInverseGram_smoothAt hframe trivialization.open_baseSet hx a b).mul
        (hentry a)).mul (hentry b)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hx] with y hy
  exact data.intrinsicMomentumNormSq_eq_frameSum hframe hy

end SmoothInitialData

end

end JSPPenrose
