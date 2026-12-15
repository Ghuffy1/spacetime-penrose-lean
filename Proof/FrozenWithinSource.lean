import IntrinsicWithinHessian
import FrozenWithinFields

namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open Bundle
open scoped ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
theorem traceValue_eq_sumTensor (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    traceValue data prescribed function scale hscale point =
      data.intrinsicTrace (sumTensor data prescribed function scale hscale) point -
        correction data prescribed function scale hscale point *
          sumTensor data prescribed function scale hscale point
            (data.gradient function point) (data.gradient function point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simp only [traceValue, sumTensor, SmoothInitialData.intrinsicTrace,
    MetricContraction.trace_add, MetricContraction.trace_smul, SmoothInitialData.laplacian,
    add_apply, _root_.smul_apply, smul_eq_mul]
end JSPPenrose.IntrinsicFixedProfileSecondMap

/-!
Local continuous extensions of the actual scalar load from the open
domain to a closed region carrying C2 within derivatives.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section

open Bundle CoupledWarp FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def sumTensor (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    IntrinsicTensorField M := fun point =>
  data.secondFundamentalForm point + fluxWeight data region prescribed function scale hscale point •
    data.frameHessianTensorWithin frame region function point

def differenceTensor (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) :
    IntrinsicTensorField M := fun point =>
  sumTensor data frame region prescribed function scale hscale point +
    profileSlope scale (height data region prescribed function scale hscale point) •
      (((mvfderivWithin (I := 𝓡∂ 3) (height data region prescribed function scale hscale) region point).smulRight
        ((data.metric.inner point) (slopeVector data region prescribed function scale hscale point))) +
      ((mvfderivWithin (I := 𝓡∂ 3) (height data region prescribed function scale hscale) region point).smulRight
        ((data.metric.inner point) (slopeVector data region prescribed function scale hscale point))).flip)

def traceValue (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  data.intrinsicTrace (sumTensor data frame region prescribed function scale hscale) point -
    correction data region prescribed function scale hscale point *
      sumTensor data frame region prescribed function scale hscale point
        (data.gradientWithin region function point) (data.gradientWithin region function point)

def quadratic (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  (data.intrinsicTensorNormSq (differenceTensor data frame region prescribed function scale hscale) point -
      data.intrinsicTrace (differenceTensor data frame region prescribed function scale hscale) point ^ 2) / 2 +
    2 * (differenceTensor data frame region prescribed function scale hscale point
        (slopeVector data region prescribed function scale hscale point)
        (data.gradientWithin region (height data region prescribed function scale hscale) point) -
      data.intrinsicTrace (differenceTensor data frame region prescribed function scale hscale) point *
        data.metric.inner point (slopeVector data region prescribed function scale hscale point)
          (data.gradientWithin region (height data region prescribed function scale hscale) point)) +
    4 * (profileSlope scale (height data region prescribed function scale hscale point) + 1) *
      (data.metric.inner point
          (data.gradientWithin region (height data region prescribed function scale hscale) point)
          (data.gradientWithin region (height data region prescribed function scale hscale) point) -
        data.metric.inner point (slopeVector data region prescribed function scale hscale point)
          (data.gradientWithin region (height data region prescribed function scale hscale) point) ^ 2) +
    traceValue data frame region prescribed function scale hscale point *
      (traceValue data frame region prescribed function scale hscale point +
        ((profileSlope scale (height data region prescribed function scale hscale point) + 4) /
          normSquareResponse (profileLapse scale) (height data region prescribed function scale hscale point)
            (slopeNormSq data region function point)) *
          sumTensor data frame region prescribed function scale hscale point
            (slopeVector data region prescribed function scale hscale point)
            (slopeVector data region prescribed function scale hscale point) +
        2 * (profileSlope scale (height data region prescribed function scale hscale point) + 1) *
          data.metric.inner point (slopeVector data region prescribed function scale hscale point)
            (data.gradientWithin region (height data region prescribed function scale hscale) point))

def scalarLoad (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ) (point : M) : ℝ :=
  min 1 (4 - homotopy) * conformalWeight data region prescribed function scale hscale point *
    (delta * quadratic data frame region prescribed function scale hscale point + sourceWeight point +
      delta * capillarity * profileLapse scale (height data region prescribed function scale hscale point) *
        slopeNormSq data region function point / Real.sqrt (denominator data region prescribed function scale hscale point) -
      penalty (scale * (height data region prescribed function scale hscale point + epsilon)) * penaltySize *
        (penaltyZero point + (1 - (denominator data region prescribed function scale hscale point)⁻¹) * penaltyOne point))

omit [T2Space M] in
theorem tensorEvaluation_contMDiffWithinAt_zero
    {tensor : IntrinsicTensorField M} {region : Set M} {point : M}
    (htensor : ContMDiffWithinAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) other (tensor other)) region point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) region point)
    (hsecond : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) region point) :
    ContinuousWithinAt (fun other => tensor other (first other) (second other)) region point := by
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint) htensor hfirst hsecond
  exact (contMDiffWithinAt_totalSpace_iff.mp h).2.continuousWithinAt

section Continuity

variable (data : SmoothInitialData M)
  {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
  (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
  (hopen : IsOpen neighborhood) (hunique : UniqueMDiffOn (𝓡∂ 3) region)
  (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
  (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
  (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region)
  {point : M} (hpoint : point ∈ region) (hframePoint : point ∈ neighborhood)

include hframe hopen hunique hprescribed hfunction hpoint hframePoint

omit [T2Space M] in
theorem sumTensor_pairing_continuousWithinAt
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) region point)
    (hsecond : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) region point) :
    ContinuousWithinAt (fun other => sumTensor data frame region prescribed function scale hscale other
      (first other) (second other)) region point := by
  have hK := tensorEvaluation_contMDiffWithinAt_zero
    (((data.tensor_smooth.contMDiffAt (x := point)).of_le (by simp)).contMDiffWithinAt) hfirst hsecond
  have hweight := ((scalar_fields_contMDiffOn_one data region hunique prescribed function scale hscale
    hprescribed hfunction).2.2.2 point hpoint).continuousWithinAt
  have hH := data.frameHessianTensorWithin_pairing_continuousWithinAt hframe hopen hunique hpoint hframePoint
    (hfunction point hpoint) hfirst hsecond
  convert hK.add (hweight.mul hH) using 1
  ext q
  simp [sumTensor, add_apply, _root_.smul_apply, smul_eq_mul]

theorem differenceTensor_pairing_continuousWithinAt
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) region point)
    (hsecond : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) region point) :
    ContinuousWithinAt (fun other => differenceTensor data frame region prescribed function scale hscale other
      (first other) (second other)) region point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have ht := height_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
  have hw := (slopeVector_contMDiffOn_one data region hunique prescribed function scale hscale
    hprescribed hfunction).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)
  have h := (sumTensor_pairing_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
    hprescribed hfunction hpoint hframePoint hfirst hsecond).add
      ((((profileSlope_contDiff scale).continuous.continuousAt.comp_continuousWithinAt
        ((ht point hpoint).continuousWithinAt))).mul
        ((((ht point hpoint).mvfderivWithin hfirst (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
          hunique hpoint).continuousWithinAt.mul ((hw point hpoint).inner_bundle hsecond).continuousWithinAt).add
        (((ht point hpoint).mvfderivWithin hsecond (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
          hunique hpoint).continuousWithinAt.mul ((hw point hpoint).inner_bundle hfirst).continuousWithinAt)))
  convert h using 1
  ext q
  simp only [differenceTensor, add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  rfl

omit hunique hprescribed hfunction hpoint in
omit [T2Space M] in
theorem tensor_contractions_continuousWithinAt (tensor : IntrinsicTensorField M)
    (hentry : ∀ i j, ContinuousWithinAt (fun other => tensor other (frame i other) (frame j other)) region point) :
    ContinuousWithinAt (data.intrinsicTrace tensor) region point ∧
      ContinuousWithinAt (data.intrinsicTensorNormSq tensor) region point := by
  have hinverse (i j : SpatialIndex) :=
    (data.frameInverseGram_smoothAt hframe hopen hframePoint i j).continuousAt.continuousWithinAt (s := region)
  constructor
  · have hsum : ContinuousWithinAt (fun other => ∑ i, ∑ j,
        (data.frameGram frame other)⁻¹ i j * tensor other (frame i other) (frame j other)) region point := by
      apply tendsto_finsetSum Finset.univ
      intro i _
      apply tendsto_finsetSum Finset.univ
      intro j _
      exact (hinverse i j).mul (hentry i j)
    apply hsum.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hframePoint)] with other hother
      exact data.intrinsicTrace_eq_frameSum tensor hframe hother
    · exact data.intrinsicTrace_eq_frameSum tensor hframe hframePoint
  · have hsum : ContinuousWithinAt (fun other => ∑ i, ∑ j, ∑ k, ∑ l,
        (data.frameGram frame other)⁻¹ i k * (data.frameGram frame other)⁻¹ j l *
          tensor other (frame i other) (frame j other) * tensor other (frame k other) (frame l other)) region point := by
      apply tendsto_finsetSum Finset.univ
      intro i _
      apply tendsto_finsetSum Finset.univ
      intro j _
      apply tendsto_finsetSum Finset.univ
      intro k _
      apply tendsto_finsetSum Finset.univ
      intro l _
      exact (((hinverse i k).mul (hinverse j l)).mul (hentry i j)).mul (hentry k l)
    apply hsum.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hframePoint)] with other hother
      exact data.intrinsicTensorNormSq_eq_frameSum tensor hframe hother
    · exact data.intrinsicTensorNormSq_eq_frameSum tensor hframe hframePoint

theorem traceValue_continuousWithinAt :
    ContinuousWithinAt (traceValue data frame region prescribed function scale hscale) region point := by
  have hgradient := (data.gradientWithin_contMDiffOn_one hunique hfunction).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)
  have hentries (i j : SpatialIndex) := sumTensor_pairing_continuousWithinAt data hframe hopen hunique
    prescribed function scale hscale hprescribed hfunction hpoint hframePoint
    (((hframe.contMDiffAt hopen hframePoint i).of_le (by simp)).contMDiffWithinAt)
    (((hframe.contMDiffAt hopen hframePoint j).of_le (by simp)).contMDiffWithinAt)
  exact (tensor_contractions_continuousWithinAt data hframe hopen hframePoint _ hentries).1.sub
    (((scalar_fields_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction).2.2.1
      point hpoint).continuousWithinAt.mul
      (sumTensor_pairing_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
        hprescribed hfunction hpoint hframePoint (hgradient point hpoint) (hgradient point hpoint)))

theorem quadratic_continuousWithinAt :
    ContinuousWithinAt (quadratic data frame region prescribed function scale hscale) region point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have ht := height_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
  have hw := (slopeVector_contMDiffOn_one data region hunique prescribed function scale hscale
    hprescribed hfunction).of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)
  have hdt := data.gradientWithin_contMDiffOn_zero hunique ht
  have hentry (i j : SpatialIndex) := differenceTensor_pairing_continuousWithinAt data hframe hopen hunique
    prescribed function scale hscale hprescribed hfunction hpoint hframePoint
    (((hframe.contMDiffAt hopen hframePoint i).of_le (by simp)).contMDiffWithinAt)
    (((hframe.contMDiffAt hopen hframePoint j).of_le (by simp)).contMDiffWithinAt)
  have hQ := tensor_contractions_continuousWithinAt data hframe hopen hframePoint _ hentry
  have hF := traceValue_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
    hprescribed hfunction hpoint hframePoint
  have hQpair := differenceTensor_pairing_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
    hprescribed hfunction hpoint hframePoint (hw point hpoint) (hdt point hpoint)
  have hSww := sumTensor_pairing_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
    hprescribed hfunction hpoint hframePoint (hw point hpoint) (hw point hpoint)
  have hwPair := ((hw point hpoint).inner_bundle (hdt point hpoint)).continuousWithinAt
  have hdtPair := ((hdt point hpoint).inner_bundle (hdt point hpoint)).continuousWithinAt
  have hr := ((data.gradientWithin_contMDiffOn_one hunique hfunction point hpoint).inner_bundle
    (data.gradientWithin_contMDiffOn_one hunique hfunction point hpoint)).continuousWithinAt
  have hp := (profileSlope_contDiff scale).continuous.continuousAt.comp_continuousWithinAt
    (ht point hpoint).continuousWithinAt
  have hlapse := (profileLapse_contDiff scale).continuous.continuousAt.comp_continuousWithinAt
    (ht point hpoint).continuousWithinAt
  have hD : ContinuousWithinAt (denominator data region prescribed function scale hscale) region point :=
    continuousWithinAt_const.add ((hlapse.pow 2).mul hr)
  have hresponse : ContinuousWithinAt (fun other => normSquareResponse (profileLapse scale)
      (height data region prescribed function scale hscale other) (slopeNormSq data region function other)) region point := by
    simp only [normSquareResponse, logarithmicSlope_profileLapse]
    exact
      continuousWithinAt_const.add (hp.mul (continuousWithinAt_const.sub
        (hD.inv₀ (denominator_pos data region prescribed function scale hscale point).ne')))
  have hresponsePositive := normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (height data region prescribed function scale hscale point)
    (slopeNormSq data region function point) (slopeNormSq_nonneg data region function point)
  exact ((((hQ.2.sub (hQ.1.pow 2)).div_const 2).add
    (continuousWithinAt_const.mul (hQpair.sub (hQ.1.mul hwPair)))).add
      ((continuousWithinAt_const.mul (hp.add continuousWithinAt_const)).mul (hdtPair.sub (hwPair.pow 2)))).add
        (hF.mul ((hF.add (((hp.add continuousWithinAt_const).div hresponse hresponsePositive.ne').mul hSww)).add
          ((continuousWithinAt_const.mul (hp.add continuousWithinAt_const)).mul hwPair)))

theorem scalarLoad_continuousWithinAt
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ)
    (hsource : ContinuousWithinAt sourceWeight region point)
    (hpenaltyZero : ContinuousWithinAt penaltyZero region point)
    (hpenaltyOne : ContinuousWithinAt penaltyOne region point) (hpenalty : Continuous penalty) :
    ContinuousWithinAt (scalarLoad data frame region prescribed function scale hscale homotopy delta capillarity
      epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty) region point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have ht := (height_contMDiffOn_one data region hunique prescribed function scale hscale hprescribed hfunction
    point hpoint).continuousWithinAt
  have hu := ((scalar_fields_contMDiffOn_one data region hunique prescribed function scale hscale
    hprescribed hfunction).1 point hpoint).continuousWithinAt
  have hr := ((data.gradientWithin_contMDiffOn_one hunique hfunction point hpoint).inner_bundle
    (data.gradientWithin_contMDiffOn_one hunique hfunction point hpoint)).continuousWithinAt
  exact JSPPenrose.IntrinsicFixedProfileSecondMap.continuous_frozen_reaction region point
    scale homotopy delta capillarity epsilon penaltySize penalty
    (height data region prescribed function scale hscale)
    (conformalWeight data region prescribed function scale hscale) (slopeNormSq data region function)
    (quadratic data frame region prescribed function scale hscale) sourceWeight penaltyZero penaltyOne hpenalty
    ht hu hr (quadratic_continuousWithinAt data hframe hopen hunique prescribed function scale hscale
      hprescribed hfunction hpoint hframePoint) hsource hpenaltyZero hpenaltyOne
    (denominator_pos data region prescribed function scale hscale point)


end Continuity

section InteriorIdentity

variable (data : SmoothInitialData M)
  {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
  (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
  (hopen : IsOpen neighborhood) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
  {point : M} (hpoint : point ∈ interior region) (hframePoint : point ∈ neighborhood)
  (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)

include hframe hopen hpoint hframePoint hfunction

omit [T2Space M] in
theorem sumTensor_eq_of_mem_interior :
    sumTensor data frame region prescribed function scale hscale point =
      IntrinsicFixedProfileSecondMap.sumTensor data prescribed function scale hscale point := by
  have hfields := fields_eq_of_mem_interior data region prescribed function scale hscale hpoint
  simp only [sumTensor, IntrinsicFixedProfileSecondMap.sumTensor, hfields.2.2.2.2.1,
    data.frameHessianTensorWithin_eq_of_mem_interior hframe hopen hpoint hframePoint hfunction]

omit [T2Space M] in
theorem differenceTensor_eq_of_mem_interior :
    differenceTensor data frame region prescribed function scale hscale point =
      IntrinsicFixedProfileSecondMap.differenceTensor data prescribed function scale hscale point := by
  have hfields := fields_eq_of_mem_interior data region prescribed function scale hscale hpoint
  have hnear : height data region prescribed function scale hscale =ᶠ[𝓝 point]
      IntrinsicFixedProfileSecondMap.height data prescribed function scale hscale := by
    filter_upwards [isOpen_interior.mem_nhds hpoint] with other hother
    exact (fields_eq_of_mem_interior data region prescribed function scale hscale hother).1
  have hderivative := (SmoothInitialData.mvfderivWithin_eq_of_mem_interior region
    (height data region prescribed function scale hscale) hpoint).trans (mvfderiv_eq_of_eventuallyEq hnear)
  simp only [differenceTensor, IntrinsicFixedProfileSecondMap.differenceTensor,
    sumTensor_eq_of_mem_interior data hframe hopen prescribed function scale hscale hpoint hframePoint hfunction,
    hfields.1, hfields.2.2.2.2.2, hderivative]

omit [T2Space M] in
theorem traceValue_eq_of_mem_interior :
    traceValue data frame region prescribed function scale hscale point =
      IntrinsicFixedProfileSecondMap.traceValue data prescribed function scale hscale point := by
  have hfields := fields_eq_of_mem_interior data region prescribed function scale hscale hpoint
  rw [IntrinsicFixedProfileSecondMap.traceValue_eq_sumTensor]
  simp only [traceValue, SmoothInitialData.intrinsicTrace,
    sumTensor_eq_of_mem_interior data hframe hopen prescribed function scale hscale hpoint hframePoint hfunction,
    hfields.2.2.2.1, data.gradientWithin_eq_gradient_of_mem_interior region function hpoint]

omit [T2Space M] in
theorem scalarLoad_eq_of_mem_interior
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ) :
    scalarLoad data frame region prescribed function scale hscale homotopy delta capillarity epsilon
      penaltySize sourceWeight penaltyZero penaltyOne penalty point =
    IntrinsicFixedProfileSecondMap.scalarLoad data prescribed function scale hscale homotopy delta capillarity
      epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty point := by
  have hfields := fields_eq_of_mem_interior data region prescribed function scale hscale hpoint
  have hnear : height data region prescribed function scale hscale =ᶠ[𝓝 point]
      IntrinsicFixedProfileSecondMap.height data prescribed function scale hscale := by
    filter_upwards [isOpen_interior.mem_nhds hpoint] with other hother
    exact (fields_eq_of_mem_interior data region prescribed function scale hscale hother).1
  have hheightGradient : data.gradientWithin region (height data region prescribed function scale hscale) point =
      data.gradient (IntrinsicFixedProfileSecondMap.height data prescribed function scale hscale) point :=
    (data.gradientWithin_eq_gradient_of_mem_interior region _ hpoint).trans
      (data.gradient_eq_of_eventuallyEq hnear)
  simp only [scalarLoad, quadratic, IntrinsicFixedProfileSecondMap.scalarLoad,
    IntrinsicFixedProfileSecondMap.quadratic, SmoothInitialData.intrinsicTrace,
    SmoothInitialData.intrinsicTensorNormSq,
    differenceTensor_eq_of_mem_interior data hframe hopen prescribed function scale hscale hpoint hframePoint hfunction,
    sumTensor_eq_of_mem_interior data hframe hopen prescribed function scale hscale hpoint hframePoint hfunction,
    traceValue_eq_of_mem_interior data hframe hopen prescribed function scale hscale hpoint hframePoint hfunction,
    hfields.1, hfields.2.1, hfields.2.2.2.2.2, hheightGradient,
    denominator, slopeNormSq, IntrinsicFixedProfileSecondMap.denominator,
    IntrinsicFixedProfileSecondMap.slopeNormSq,
    data.gradientWithin_eq_gradient_of_mem_interior region function hpoint]

end InteriorIdentity

end

end JSPPenrose.IntrinsicFixedProfileWithin

/-!
A compact closed region bounds the actual scalar load on its interior.
The local extensions use the same one-sided second derivatives as the
input scalar and agree with the original load throughout the interior.
-/


set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
private theorem bound_of_local_extensions {region domain : Set M}
    (hcompact : IsCompact region) (hsubset : domain ⊆ region) (value : M → ℝ)
    (hlocal : ∀ point ∈ region, ∃ extension : M → ℝ,
      ContinuousWithinAt extension region point ∧
      ∃ neighborhood : Set M, neighborhood ∈ 𝓝 point ∧
        EqOn extension value (neighborhood ∩ domain)) :
    ∃ bound ≥ 0, ∀ point ∈ domain, |value point| ≤ bound := by
  classical
  choose extension hcontinuous neighborhood hneighborhood hequal using hlocal
  have hbounded (point : region) :
      {other : M | |extension point point.property other| <
        |extension point point.property point| + 1} ∈ 𝓝[region] (point : M) :=
    (hcontinuous point point.property).abs
      (gt_mem_nhds (lt_add_one (|extension point point.property point|)))
  choose cover hcover hbound using fun point : region =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hbounded point)
  let restrictedCover (point : region) := cover point ∩ neighborhood point point.property
  have hrestricted (point : region) : restrictedCover point ∈ 𝓝 (point : M) :=
    inter_mem (hcover point) (hneighborhood point point.property)
  obtain ⟨indices, hindices⟩ := hcompact.elim_nhds_subcover'
    (fun point hp => restrictedCover ⟨point, hp⟩) (fun point hp => hrestricted ⟨point, hp⟩)
  let bound : ℝ := ∑ point ∈ indices, (|extension point point.property point| + 1)
  refine ⟨bound, by dsimp only [bound]; positivity, ?_⟩
  intro point hp
  obtain ⟨center, hcenter, hmember⟩ := mem_iUnion₂.mp (hindices (hsubset hp))
  have hsmall := hbound center ⟨hmember.1, hsubset hp⟩
  change |extension center center.property point| < |extension center center.property center| + 1 at hsmall
  have hvalue := hequal center center.property ⟨hmember.2, hp⟩
  rw [hvalue] at hsmall
  exact hsmall.le.trans (Finset.single_le_sum (f := fun j : region => |extension j j.property j| + 1)
    (fun _ _ => by positivity) hcenter)

theorem exists_scalarLoad_bound_on_interior (data : SmoothInitialData M)
    (region : Set M) (hcompact : IsCompact region)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region)
    (hsource : ContinuousOn sourceWeight region)
    (hpenaltyZero : ContinuousOn penaltyZero region)
    (hpenaltyOne : ContinuousOn penaltyOne region) (hpenalty : Continuous penalty) :
    ∃ bound ≥ 0, ∀ point ∈ interior region,
      |IntrinsicFixedProfileSecondMap.scalarLoad data prescribed function scale hscale
        homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty point| ≤ bound := by
  apply bound_of_local_extensions hcompact interior_subset
  intro point hp
  let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := e.localFrame basis
  have hframe := e.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hframePoint : point ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  refine ⟨scalarLoad data frame region prescribed function scale hscale homotopy delta capillarity
    epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty,
    scalarLoad_continuousWithinAt data hframe e.open_baseSet hunique prescribed function scale hscale
      hprescribed hfunction hp hframePoint homotopy delta capillarity epsilon penaltySize
        sourceWeight penaltyZero penaltyOne penalty (hsource point hp) (hpenaltyZero point hp)
        (hpenaltyOne point hp) hpenalty,
    e.baseSet, e.open_baseSet.mem_nhds hframePoint, ?_⟩
  intro other hother
  exact scalarLoad_eq_of_mem_interior data hframe e.open_baseSet prescribed function scale hscale
    hother.2 hother.1 ((hfunction other (interior_subset hother.2)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hother.2)) homotopy delta capillarity epsilon penaltySize
        sourceWeight penaltyZero penaltyOne penalty

end

end JSPPenrose.IntrinsicFixedProfileWithin
