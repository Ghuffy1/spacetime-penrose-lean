import JSPPenrose.ConnectionTraceDerivative

/-! Mixed trace commutation for an arbitrary direction and vector field. The local frame calculation follows ConnectionTraceDerivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData FiberBundle Module
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
private theorem derivative_finite_sum {ι : Type*} [Fintype ι]
    (functions : ι → M → ℝ) (point : M)
    (hsmooth : ∀ i, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (functions i) point) :
    mvfderiv (I := 𝓡∂ 3) (fun other => ∑ i, functions i other) point =
      ∑ i, mvfderiv (I := 𝓡∂ 3) (functions i) point := by
  classical
  have hfinite (indices : Finset ι) :
      mvfderiv (I := 𝓡∂ 3) (fun other => ∑ i ∈ indices, functions i other) point =
        ∑ i ∈ indices, mvfderiv (I := 𝓡∂ 3) (functions i) point := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, mvfderiv_const]
    | @insert i indices hnotMember hinduction =>
      have hsum : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
          (fun other => ∑ j ∈ indices, functions j other) point := by
        have hsumFunction : (fun other => ∑ j ∈ indices, functions j other) =
            ∑ j ∈ indices, functions j := by
          funext other
          simp only [Finset.sum_apply]
        rw [hsumFunction]
        exact MDifferentiableAt.sum (fun j (_ : j ∈ indices) => hsmooth j)
      simp only [Finset.sum_insert hnotMember]
      rw [mvfderiv_fun_add (hsmooth i) hsum, hinduction]
  exact hfinite Finset.univ

variable (trivialization : Trivialization SpatialPoint
  (TotalSpace.proj : TotalSpace SpatialPoint (SpatialTangent : M → Type _) → M))
  [MemTrivializationAtlas trivialization]
  (basis : Basis SpatialIndex ℝ SpatialPoint)

private theorem localFrame_coefficient_self {point : M}
    (hpoint : point ∈ trivialization.baseSet) (first second : SpatialIndex) :
    trivialization.localFrameCoeff (𝓡∂ 3) basis first point
      (trivialization.localFrame basis second point) = if second = first then 1 else 0 := by
  classical
  rw [trivialization.localFrameCoeff_apply_of_mem_baseSet basis hpoint
    (trivialization.localFrame basis second) first,
    trivialization.localFrame_apply_of_mem_baseSet basis hpoint, Basis.repr_self_apply]

private theorem connection_localFrame_coefficient (data : SmoothInitialData M)
    {field : SpatialVectorField M} {point : M} (hpoint : point ∈ trivialization.baseSet)
    (hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (direction : SpatialTangent point) (index : SpatialIndex) :
    trivialization.localFrameCoeff (𝓡∂ 3) basis index point
        (data.connection field point direction) =
      mvfderiv (I := 𝓡∂ 3)
        (fun other => trivialization.localFrameCoeff (𝓡∂ 3) basis index other (field other))
        point direction +
      ∑ j, trivialization.localFrameCoeff (𝓡∂ 3) basis j point (field point) *
        trivialization.localFrameCoeff (𝓡∂ 3) basis index point
          (data.connection (trivialization.localFrame basis j) point direction) := by
  classical
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡∂ 3) basis
  let pieces (j : SpatialIndex) : SpatialVectorField M :=
    (fun other => coeff j other (field other)) • frame j
  have hframe (j : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (frame j other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint j
  have hcoeff (j : SpatialIndex) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => coeff j other (field other)) point :=
    contMDiffAt_localFrameCoeff basis hpoint hfield j
  have hpieces (j : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (pieces j other)) point :=
    (hcoeff j).smul_section (hframe j)
  have hsum : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (∑ j, pieces j other)) point :=
    ContMDiffAt.sum_section fun j _ => hpieces j
  have hequal : data.connection field point =
      data.connection (fun other => ∑ j, pieces j other) point := by
    apply data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hfield.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp)
    exact trivialization.eventually_eq_localFrame_sum_coeff_smul basis hpoint
  have hsumFunction : (fun other => ∑ j, pieces j other) = ∑ j, pieces j := by
    funext other
    simp only [Finset.sum_apply]
  rw [hequal, hsumFunction,
    data.connection_sum Finset.univ pieces point (fun j _ => (hpieces j).mdifferentiableAt (by simp))]
  simp only [_root_.sum_apply, map_sum]
  have hterm (j : SpatialIndex) : coeff index point (data.connection (pieces j) point direction) =
      coeff j point (field point) * coeff index point (data.connection (frame j) point direction) +
      mvfderiv (I := 𝓡∂ 3) (fun other => coeff j other (field other)) point direction *
        (if j = index then 1 else 0) := by
    have hleibniz := congrArg (fun derivative : SpatialTangent point →L[ℝ] SpatialTangent point =>
        derivative direction)
      (data.connection.isCovariantDerivativeOnUniv.leibniz
        ((hframe j).mdifferentiableAt (by simp)) ((hcoeff j).mdifferentiableAt (by simp)))
    change data.connection (pieces j) point direction = _ at hleibniz
    rw [hleibniz]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    rw [localFrame_coefficient_self trivialization basis hpoint index j]
  change (∑ j, coeff index point (data.connection (pieces j) point direction)) =
    mvfderiv (I := 𝓡∂ 3) (fun other => coeff index other (field other)) point direction +
      ∑ j, coeff j point (field point) *
        coeff index point (data.connection (frame j) point direction)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem vectorDivergence_localFrame (data : SmoothInitialData M)
    (field : SpatialVectorField M) {point : M} (hpoint : point ∈ trivialization.baseSet) :
    data.vectorDivergence field point =
      ∑ i, trivialization.localFrameCoeff (𝓡∂ 3) basis i point
        (data.connection field point (trivialization.localFrame basis i point)) := by
  classical
  rw [vectorDivergence, LinearMap.trace_eq_matrix_trace ℝ (trivialization.basisAt basis hpoint)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [trivialization.localFrameCoeff_apply_of_mem_baseSet basis hpoint
    (fun other => data.connection field other (trivialization.localFrame basis i other)) i]
  simp only [trivialization.localFrame_apply_of_mem_baseSet basis hpoint,
    ContinuousLinearMap.coe_coe]

private theorem trace_localFrame {point : M}
    (operator : SpatialTangent point →L[ℝ] SpatialTangent point) (hpoint : point ∈ trivialization.baseSet) :
    LinearMap.trace ℝ (SpatialTangent point) operator.toLinearMap =
      ∑ i, trivialization.localFrameCoeff (𝓡∂ 3) basis i point
        (operator (trivialization.localFrame basis i point)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (trivialization.basisAt basis hpoint)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hbasis :
      (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) 1 basis).toBasisAt hpoint =
        trivialization.basisAt basis hpoint := by
    ext j
    simp only [IsLocalFrameOn.toBasisAt_coe, trivialization.localFrame_apply_of_mem_baseSet basis hpoint]
  simp only [Bundle.Trivialization.localFrameCoeff, IsLocalFrameOn.coeff, dite_eq_left hpoint, hbasis,
    trivialization.localFrame_apply_of_mem_baseSet basis hpoint, Basis.coord_apply,
    ContinuousLinearMap.coe_coe]

private theorem vectorDivergence_derivative_localFrame (data : SmoothInitialData M)
    {field : SpatialVectorField M} {point : M} (hpoint : point ∈ trivialization.baseSet)
    (hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (data.vectorDivergence field) point direction =
      ∑ i, trivialization.localFrameCoeff (𝓡∂ 3) basis i point
        (data.connection (fun other => data.connection field other
          (trivialization.localFrame basis i other)) point direction -
          data.connection field point
            (data.connection (trivialization.localFrame basis i) point direction)) := by
  classical
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡∂ 3) basis
  let derivativeField (i : SpatialIndex) : SpatialVectorField M :=
    fun other => data.connection field other (frame i other)
  have hframe (i : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (frame i other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint i
  have hderivativeField (i : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (derivativeField i other)) point :=
    data.connection_apply_smooth (hframe i) hfield
  have hcoeff (i : SpatialIndex) : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun other => coeff i other (derivativeField i other)) point :=
    contMDiffAt_localFrameCoeff basis hpoint (hderivativeField i) i
  have hequal : data.vectorDivergence field =ᶠ[𝓝 point]
      (fun other => ∑ i, coeff i other (derivativeField i other)) := by
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    exact vectorDivergence_localFrame trivialization basis data field hother
  have hderivative := hequal.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))
  change mvfderiv (I := 𝓡∂ 3) (data.vectorDivergence field) point =
    mvfderiv (I := 𝓡∂ 3)
      (fun other => ∑ i, coeff i other (derivativeField i other)) point at hderivative
  have hderivativeValue := congrArg
    (fun derivative : SpatialTangent point →L[ℝ] ℝ => derivative direction) hderivative
  rw [hderivativeValue, derivative_finite_sum _ point
    (fun i => (hcoeff i).mdifferentiableAt (by simp))]
  simp only [_root_.sum_apply]
  have hentry (i : SpatialIndex) := connection_localFrame_coefficient trivialization basis data
    hpoint (hderivativeField i) direction i
  have hcomposition (i : SpatialIndex) : coeff i point
      (data.connection field point (data.connection (frame i) point direction)) =
        ∑ j, coeff j point (data.connection (frame i) point direction) *
          coeff i point (data.connection field point (frame j point)) := by
    have hexpand := Bundle.Trivialization.eq_sum_localFrameCoeff_smul
      (I := 𝓡∂ 3) (e := trivialization) (b := basis)
      (s := fun other => data.connection (frame i) other
        (extend SpatialPoint direction other)) hpoint
    simp only [extend_apply_self] at hexpand
    conv_lhs => arg 2; rw [hexpand]
    simp only [map_sum, map_smul, smul_eq_mul, frame, coeff]
  have hdouble : (∑ i, ∑ j, coeff j point (derivativeField i point) *
        coeff i point (data.connection (frame j) point direction)) =
      ∑ i, ∑ j, coeff j point (data.connection (frame i) point direction) *
        coeff i point (data.connection field point (frame j point)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  change (∑ i, mvfderiv (I := 𝓡∂ 3)
    (fun other => coeff i other (derivativeField i other)) point direction) =
      ∑ i, coeff i point (data.connection (derivativeField i) point direction -
        data.connection field point (data.connection (frame i) point direction))
  simp only [map_sub, Finset.sum_sub_distrib, hcomposition]
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hentry i)
  simp only [Finset.sum_add_distrib] at hsum
  change (∑ i, coeff i point (data.connection (derivativeField i) point direction)) =
    (∑ i, mvfderiv (I := 𝓡∂ 3) (fun other => coeff i other (derivativeField i other)) point direction) +
      ∑ i, ∑ j, coeff j point (derivativeField i point) *
        coeff i point (data.connection (frame j) point direction) at hsum
  rw [hdouble] at hsum
  linarith


omit trivialization [MemTrivializationAtlas trivialization] basis in
theorem connection_exchange (data : SmoothInitialData M)
    {normal transport direction : SpatialVectorField M} {point : M}
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) point)
    (htransport : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (transport x)) point)
    (hdirection : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (direction x)) point) :
    data.connection (data.covariantDerivative direction normal) point (transport point) -
        data.connection normal point (data.connection direction point (transport point)) =
      data.connection (data.covariantDerivative transport normal) point (direction point) -
        data.connection normal point (data.connection transport point (direction point)) +
        data.riemannTensor point (transport point) (direction point) (normal point) := by
  have htorsion := data.connection_torsion_free
    (htransport.mdifferentiableAt (by simp)) (hdirection.mdifferentiableAt (by simp))
  have hbracket := congrArg (data.connection normal point) htorsion
  simp only [map_sub] at hbracket
  have hcurvature : data.riemannTensor point (transport point) (direction point) (normal point) =
      data.connection (data.covariantDerivative direction normal) point (transport point) -
        data.connection (data.covariantDerivative transport normal) point (direction point) -
        data.connection normal point (VectorField.mlieBracket (𝓡∂ 3) transport direction point) := by
    rw [data.riemannTensor_apply, data.riemannValue_eq htransport hdirection hnormal]
    rfl
  rw [hcurvature, ← hbracket]
  abel

omit trivialization [MemTrivializationAtlas trivialization] basis in
theorem divergence_exchange (data : SmoothInitialData M)
    {normal transport : SpatialVectorField M} {point : M}
    (htransport : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (transport other)) point)
    (hnormal : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (normal other)) point) :
    mvfderiv (I := 𝓡∂ 3) (data.vectorDivergence normal) point (transport point) =
      data.vectorDivergence (data.covariantDerivative transport normal) point -
        LinearMap.trace ℝ (SpatialTangent point)
          ((data.connection normal point).comp (data.connection transport point)).toLinearMap -
        data.ricciValue point (normal point) (transport point) := by
  classical
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡∂ 3) basis
  have hpoint : point ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt SpatialPoint _ point
  have hframe (i : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (frame i other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint i
  let ricciOperator : SpatialTangent point →L[ℝ] SpatialTangent point :=
    ((data.riemannTensor point).flip (transport point)).flip (normal point)
  have hricci : data.ricciValue point (normal point) (transport point) =
      LinearMap.trace ℝ (SpatialTangent point) ricciOperator.toLinearMap := rfl
  have hentry (i : SpatialIndex) : coeff i point
        (data.connection (fun other => data.connection normal other (frame i other))
          point (transport point) -
          data.connection normal point (data.connection (frame i) point (transport point))) =
      coeff i point (data.connection (data.covariantDerivative transport normal) point (frame i point)) -
        coeff i point ((data.connection normal point).comp (data.connection transport point)
          (frame i point)) -
        coeff i point (ricciOperator (frame i point)) := by
    have h := connection_exchange data hnormal htransport (hframe i)
    change data.connection (fun other => data.connection normal other (frame i other))
        point (transport point) -
        data.connection normal point (data.connection (frame i) point (transport point)) = _ at h
    rw [h]
    simp only [map_add, map_sub, ContinuousLinearMap.comp_apply]
    change _ - _ + coeff i point
      (data.riemannTensor point (transport point) (frame i point) (normal point)) = _
    rw [data.riemannTensor_swap]
    simp only [map_neg, ricciOperator, ContinuousLinearMap.flip_apply, sub_eq_add_neg]
  rw [vectorDivergence_derivative_localFrame trivialization basis data hpoint hnormal,
    vectorDivergence_localFrame trivialization basis data _ hpoint,
    trace_localFrame trivialization basis _ hpoint, hricci,
    trace_localFrame trivialization basis _ hpoint]
  change (∑ i, coeff i point
        (data.connection (fun other => data.connection normal other (frame i other))
          point (transport point) -
          data.connection normal point (data.connection (frame i) point (transport point)))) = _
  simp_rw [hentry]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
