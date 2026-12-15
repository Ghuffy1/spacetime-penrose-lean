module

public import JSPPenrose.SurfaceConstraintDecomposition
public import JSPPenrose.ContractionRegularity

/-!
Smooth coefficients built from the actual surface normal, second
fundamental form and initial-data tensor. The resulting drift and
potential are suitable for the intrinsic surface elliptic operator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceFrame_gram (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    {point : S} (hpoint : point ∈ domain) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    Matrix.gram ℝ (hframe.toBasisAt hpoint) = surface.surfaceFrameGram data frame point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  ext i j
  simp only [Matrix.gram_apply, IsLocalFrameOn.toBasisAt_coe]
  rfl

theorem surfaceTensorNormSq_smoothAt_of_frame (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (tensor : SurfaceTensorField S)
    {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : S} (hpoint : point ∈ domain)
    (hentry : ∀ i j, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => tensor other (frame i other) (frame j other)) point) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => MetricContraction.normSq (tensor other)) point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hinverse := surface.surfaceFrameInverseGram_smoothAt data hframe hdomain hpoint
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun a _ =>
    ContMDiffAt.sum (t := Finset.univ) fun b _ =>
      ContMDiffAt.sum (t := Finset.univ) fun c _ =>
        ContMDiffAt.sum (t := Finset.univ) fun d _ =>
          (((hinverse a c).mul (hinverse b d)).mul (hentry a b)).mul (hentry c d)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hpoint] with other hother
  have h := MetricContraction.normSq_eq_inverse_gram (hframe.toBasisAt hother) (tensor other)
  simpa only [surface.surfaceFrame_gram data hframe hother, IsLocalFrameOn.toBasisAt_coe,
    Pi.mul_apply] using h

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem secondFundamentalForm_pairing_smoothAt (normal : surface.UnitNormalField data)
    {point : S} {first second : SurfaceVectorField S}
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => normal.secondFundamentalForm other (first other) (second other)) point := by
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point first hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point second hsecond
  let ambientNormal := normal.extension point
  have hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (ambientNormal x)) (surface.map point) :=
    normal.extension_smooth point
  have hsmooth := (data.connection_pairing_smooth hambientFirst hnormal hambientSecond).comp point
    surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hsmooth.congr_of_eventuallyEq
  have hnormalNear := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hnormal.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))
  filter_upwards [hfirstEqual, hsecondEqual,
    surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hnormalNear,
    (normal.extension_agrees point).eventually_nhds]
    with other hfirstOther hsecondOther hnormalOther hagrees
  have h := normal.secondFundamentalForm_eq_of_extension other ambientNormal
    (hnormalOther.mdifferentiableAt (by simp)) hagrees (first other) (second other)
  simpa only [Function.comp_apply, hfirstOther, hsecondOther] using h

theorem initialTensor_pairing_smoothAt (normal : surface.UnitNormalField data)
    {point : S} {first second : SurfaceVectorField S}
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => surface.inducedTensor data other (first other) (second other)) point := by
  obtain ⟨ambientFirst, hambientFirst, hfirstEqual⟩ :=
    surface.exists_smooth_tangent_extension point first hfirst
  obtain ⟨ambientSecond, hambientSecond, hsecondEqual⟩ :=
    surface.exists_smooth_tangent_extension point second hsecond
  have hsmooth := (SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    hambientFirst hambientSecond).comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [hfirstEqual, hsecondEqual] with other hfirstOther hsecondOther
  change surface.inducedTensor data other (first other) (second other) =
    data.secondFundamentalForm (surface.map other) (ambientFirst (surface.map other))
      (ambientSecond (surface.map other))
  rw [hfirstOther, hsecondOther]
  rfl

theorem nullSecondFundamentalForm_pairing_smoothAt (normal : surface.UnitNormalField data)
    (sign : HorizonSign) {point : S} {first second : SurfaceVectorField S}
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (first x)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (second x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => normal.nullSecondFundamentalForm sign other (first other) (second other)) point := by
  exact (normal.secondFundamentalForm_pairing_smoothAt hfirst hsecond).add
    (contMDiffAt_const.mul (normal.initialTensor_pairing_smoothAt hfirst hsecond))

theorem nullSecondFundamentalForm_normSq_smooth (normal : surface.UnitNormalField data)
    (sign : HorizonSign) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => MetricContraction.normSq (normal.nullSecondFundamentalForm sign point)) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro point
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  apply surface.surfaceTensorNormSq_smoothAt_of_frame data
    (normal.nullSecondFundamentalForm sign) hframe trivialization.open_baseSet hpoint
  intro i j
  exact normal.nullSecondFundamentalForm_pairing_smoothAt sign
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
    (hframe.contMDiffAt trivialization.open_baseSet hpoint j)

theorem mixedTensorCovector_pairing_smoothAt (normal : surface.UnitNormalField data)
    {point : S} {field : SurfaceVectorField S}
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (field x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => normal.mixedTensorCovector other (field other)) point := by
  obtain ⟨ambient, hambient, hequal⟩ := surface.exists_smooth_tangent_extension point field hfield
  let ambientNormal := normal.extension point
  have hnormal := normal.extension_smooth point
  have hsmooth := (SmoothInitialData.tensorEvaluation_smoothAt data.tensor_smooth.contMDiffAt
    hnormal hambient).comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [normal.extension_agrees point, hequal] with other hnormalOther hfieldOther
  change normal.mixedTensorCovector other (field other) =
    data.secondFundamentalForm (surface.map other)
      (normal.extension point (surface.map other)) (ambient (surface.map other))
  rw [hnormalOther, hfieldOther]
  rfl

theorem mixedTensorVector_smooth (normal : surface.UnitNormalField data) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (normal.mixedTensorVector point)) := by
  intro point
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  apply surface.surfaceSection_smooth_of_metric_pairings data hframe trivialization.open_baseSet hpoint
  intro i
  have hsmooth := normal.mixedTensorCovector_pairing_smoothAt
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
  simpa only [normal.mixedTensorVector_pairing, mixedTensorCovector,
    ContinuousLinearMap.comp_apply] using hsmooth

theorem signedMomentum_smooth (normal : surface.UnitNormalField data) (sign : HorizonSign) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun point => sign.factor * data.momentumCovector (surface.map point) (normal.value point)) := by
  intro point
  have hmomentum := data.momentumCovector_smoothAt (normal.extension_smooth point)
  have hsmooth : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => sign.factor *
        data.momentumCovector (surface.map other) (normal.extension point (surface.map other)))
      point :=
    (contMDiffAt_const (c := sign.factor) |>.mul hmomentum).comp point
      surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [normal.extension_agrees point] with other hother
  change sign.factor * data.momentumCovector (surface.map other) (normal.value other) =
    sign.factor * data.momentumCovector (surface.map other) (normal.extension point (surface.map other))
  rw [hother]

theorem shapeOperator_apply_smoothAt (normal : surface.UnitNormalField data)
    {point : S} {field : SurfaceVectorField S}
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (field x)) point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (normal.shapeOperator other (field other)))
      point := by
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  apply surface.surfaceSection_smooth_of_metric_pairings data hframe trivialization.open_baseSet hpoint
  intro i
  have hsmooth := normal.secondFundamentalForm_pairing_smoothAt hfield
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
  simpa only [normal.shapeOperator_pairing] using hsmooth

theorem stabilityPotential_smooth (normal : surface.UnitNormalField data) (sign : HorizonSign) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (normal.stabilityPotential sign) := by
  intro point
  have hgauss := surface.gaussCurvature_smooth data point
  have henergy := data.intrinsicEnergyDensity_smooth.contMDiffAt.comp point
    surface.smoothEmbedding.contMDiff.contMDiffAt
  have hmomentum := normal.signedMomentum_smooth sign point
  have hnorm := normal.nullSecondFundamentalForm_normSq_smooth sign point
  exact (hgauss.sub (henergy.add hmomentum)).sub (hnorm.div_const 2)

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
