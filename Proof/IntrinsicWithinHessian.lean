module

public import JSPPenrose.FiniteTensorContinuity
public import JSPPenrose.OriginalABPairing
public import JSPPenrose.LocalNormalizedScalarEquation

/-!
The second derivatives within a closed region define continuous local
Hessian extensions in any smooth frame. On the interior they give the
Hessian of the original scalar and the original metric connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem frameCoefficient_contMDiffWithinAt_zero (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    (hopen : IsOpen neighborhood) {point : M} (hpoint : point ∈ neighborhood)
    {field : SpatialVectorField M}
    (hfield : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) region point)
    (index : SpatialIndex) :
    ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
      (fun other => data.frameCoefficient frame other index (field other)) region point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hsum : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
      (fun other => ∑ column, (data.frameGram frame other)⁻¹ index column *
        data.metric.inner other (field other) (frame column other)) region point := by
    apply ContMDiffWithinAt.sum
    intro column _
    exact ((data.frameInverseGram_smoothAt hframe hopen hpoint index column).of_le
      (by simp)).contMDiffWithinAt.mul
        (hfield.inner_bundle (((hframe.contMDiffAt hopen hpoint column).of_le
          (by simp)).contMDiffWithinAt))
  simpa only [frameCoefficient, sum_apply,
    _root_.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] using hsum

def frameHessianWithin (data : SmoothInitialData M)
    (frame : SpatialIndex → SpatialVectorField M) (region : Set M) (function : M → ℝ)
    (point : M) (first second : SpatialIndex) : ℝ :=
  mvfderivWithin (I := 𝓡∂ 3)
      (fun other => mvfderivWithin (I := 𝓡∂ 3) function region other (frame second other))
      region point (frame first point) -
    mvfderivWithin (I := 𝓡∂ 3) function region point
      (data.connection (frame second) point (frame first point))

def frameHessianTensorWithin (data : SmoothInitialData M)
    (frame : SpatialIndex → SpatialVectorField M) (region : Set M) (function : M → ℝ) :
    IntrinsicTensorField M := fun point =>
  ∑ first, ∑ second, data.frameHessianWithin frame region function point first second •
    (data.frameCoefficient frame point first).smulRight (data.frameCoefficient frame point second)

theorem frameHessianWithin_contMDiffWithinAt_zero (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    (hopen : IsOpen neighborhood) (hunique : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} {point : M} (hpoint : point ∈ region)
    (hframePoint : point ∈ neighborhood)
    (hfunction : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region point)
    (first second : SpatialIndex) :
    ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
      (fun other => data.frameHessianWithin frame region function other first second) region point := by
  have hfirst := hframe.contMDiffAt hopen hframePoint first
  have hsecond := hframe.contMDiffAt hopen hframePoint second
  have hderivative := hfunction.mvfderivWithin
    ((hsecond.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffWithinAt)
    (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) hunique hpoint
  have hfirstTerm := hderivative.mvfderivWithin
    ((hfirst.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiffWithinAt)
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) hunique hpoint
  have hconnection := data.connection_apply_smooth hfirst hsecond
  have hsecondTerm := (hfunction.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mvfderivWithin
    ((hconnection.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).contMDiffWithinAt)
    (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) hunique hpoint
  exact hfirstTerm.sub hsecondTerm

theorem frameHessianTensorWithin_pairing_continuousWithinAt (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    (hopen : IsOpen neighborhood) (hunique : UniqueMDiffOn (𝓡∂ 3) region)
    {function : M → ℝ} {point : M} (hpoint : point ∈ region)
    (hframePoint : point ∈ neighborhood)
    (hfunction : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region point)
    {first second : SpatialVectorField M}
    (hfirst : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (first other)) region point)
    (hsecond : ContMDiffWithinAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (second other)) region point) :
    ContinuousWithinAt (fun other => data.frameHessianTensorWithin frame region function other
      (first other) (second other)) region point := by
  have hsum : ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 0
      (fun other => ∑ i, ∑ j,
        data.frameHessianWithin frame region function other i j *
          (data.frameCoefficient frame other i (first other) *
            data.frameCoefficient frame other j (second other))) region point := by
    apply ContMDiffWithinAt.sum
    intro i _
    apply ContMDiffWithinAt.sum
    intro j _
    exact (data.frameHessianWithin_contMDiffWithinAt_zero hframe hopen hunique hpoint hframePoint
      hfunction i j).mul ((data.frameCoefficient_contMDiffWithinAt_zero hframe hopen hframePoint hfirst i).mul
        (data.frameCoefficient_contMDiffWithinAt_zero hframe hopen hframePoint hsecond j))
  simpa only [frameHessianTensorWithin, sum_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul] using
    hsum.continuousWithinAt

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem mvfderivWithin_eq_of_mem_interior (region : Set M) (function : M → ℝ)
    {point : M} (hpoint : point ∈ interior region) :
    mvfderivWithin (I := 𝓡∂ 3) function region point = mvfderiv (I := 𝓡∂ 3) function point := by
  simp only [mvfderivWithin, mvfderiv, mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpoint)]

theorem frameHessianWithin_eq_of_mem_interior (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    (hopen : IsOpen neighborhood) {function : M → ℝ} {point : M}
    (hpoint : point ∈ interior region) (hframePoint : point ∈ neighborhood)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (first second : SpatialIndex) :
    data.frameHessianWithin frame region function point first second =
      data.hessianTensor function point (frame first point) (frame second point) := by
  have hnear : (fun other => mvfderivWithin (I := 𝓡∂ 3) function region other (frame second other))
      =ᶠ[𝓝 point] (fun other => mvfderiv (I := 𝓡∂ 3) function other (frame second other)) := by
    filter_upwards [isOpen_interior.mem_nhds hpoint] with other hother
    rw [mvfderivWithin_eq_of_mem_interior region function hother]
  rw [frameHessianWithin, mvfderivWithin_eq_of_mem_interior region _ hpoint,
    mvfderivWithin_eq_of_mem_interior region function hpoint, mvfderiv_eq_of_eventuallyEq hnear]
  exact (data.hessianTensor_apply_of_contMDiffAt_two hfunction
    ((hframe.contMDiffAt hopen hframePoint second).mdifferentiableAt (by simp)) _).symm

theorem frameHessianTensorWithin_eq_of_mem_interior (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood region : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    (hopen : IsOpen neighborhood) {function : M → ℝ} {point : M}
    (hpoint : point ∈ interior region) (hframePoint : point ∈ neighborhood)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    data.frameHessianTensorWithin frame region function point = data.hessianTensor function point := by
  ext first second
  let firstField : SpatialVectorField M := extend SpatialPoint first
  let secondField : SpatialVectorField M := extend SpatialPoint second
  have hfirst : firstField point = first := extend_apply_self _ _
  have hsecond : secondField point = second := extend_apply_self _ _
  have hfirstCoefficient (i : SpatialIndex) :
      data.frameCoefficient frame point i first = hframe.coeff i point first := by
    simpa only [hfirst] using data.frameCoefficient_apply_eq hframe hframePoint firstField i
  have hsecondCoefficient (i : SpatialIndex) :
      data.frameCoefficient frame point i second = hframe.coeff i point second := by
    simpa only [hsecond] using data.frameCoefficient_apply_eq hframe hframePoint secondField i
  have hfirstExpansion : first = ∑ i, data.frameCoefficient frame point i first • frame i point := by
    simpa only [hfirst, hfirstCoefficient] using
      (hframe.coeff_sum_eq firstField hframePoint)
  have hsecondExpansion : second = ∑ j, data.frameCoefficient frame point j second • frame j point := by
    simpa only [hsecond, hsecondCoefficient] using
      (hframe.coeff_sum_eq secondField hframePoint)
  calc
    data.frameHessianTensorWithin frame region function point first second =
        ∑ i, ∑ j, data.hessianTensor function point (frame i point) (frame j point) *
          (data.frameCoefficient frame point i first * data.frameCoefficient frame point j second) := by
      simp only [frameHessianTensorWithin, sum_apply,
        _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        data.frameHessianWithin_eq_of_mem_interior hframe hopen hpoint hframePoint hfunction]
    _ = data.hessianTensor function point first second := by
      conv_rhs => rw [hfirstExpansion, hsecondExpansion]
      simp only [map_sum, map_smul, sum_apply,
        _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end

end JSPPenrose.SmoothInitialData
