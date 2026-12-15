import JSPPenrose.SurfaceCurvatureSymmetry

/-! The local frame argument from ConnectionTraceDerivative for the induced surface metric. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem connection_riccati_on_fields (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    {normal direction : SurfaceVectorField S} {point : S}
    (hnormal : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (normal x)) point)
    (hdirection : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (direction x)) point) :
    Y.surfaceConnection data (Y.surfaceCovariantDerivative data direction normal) point (normal point) -
        Y.surfaceConnection data normal point (Y.surfaceConnection data direction point (normal point)) =
      Y.surfaceConnection data (Y.surfaceCovariantDerivative data normal normal) point (direction point) -
        Y.surfaceConnection data normal point (Y.surfaceConnection data normal point (direction point)) +
        Y.surfaceRiemannTensor data point (normal point) (direction point) (normal point) := by
  have htorsion := Y.surfaceConnection_torsion_free data
    (hnormal.mdifferentiableAt (by simp)) (hdirection.mdifferentiableAt (by simp))
  have hbracket := congrArg (Y.surfaceConnection data normal point) htorsion
  simp only [map_sub] at hbracket
  have hcurvature : Y.surfaceRiemannTensor data point (normal point) (direction point) (normal point) =
      Y.surfaceConnection data (Y.surfaceCovariantDerivative data direction normal) point (normal point) -
        Y.surfaceConnection data (Y.surfaceCovariantDerivative data normal normal) point (direction point) -
        Y.surfaceConnection data normal point (VectorField.mlieBracket (𝓡 2) normal direction point) := by
    rw [Y.surfaceRiemannTensor_eq data hnormal hdirection hnormal]
    rfl
  rw [hcurvature, ← hbracket]
  abel

omit [IsManifold (𝓡 2) ∞ S] in
private theorem derivative_finite_sum {ι : Type*} [Fintype ι]
    (functions : ι → S → ℝ) (point : S)
    (hsmooth : ∀ i, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (functions i) point) :
    mvfderiv (I := 𝓡 2) (fun other => ∑ i, functions i other) point =
      ∑ i, mvfderiv (I := 𝓡 2) (functions i) point := by
  classical
  have hfinite (indices : Finset ι) :
      mvfderiv (I := 𝓡 2) (fun other => ∑ i ∈ indices, functions i other) point =
        ∑ i ∈ indices, mvfderiv (I := 𝓡 2) (functions i) point := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, mvfderiv_const]
    | @insert i indices hnotMember hinduction =>
      have hsum : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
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

variable (trivialization : Trivialization SurfacePoint
  (TotalSpace.proj : TotalSpace SurfacePoint (SurfaceTangent : S → Type _) → S))
  [MemTrivializationAtlas trivialization]
  (basis : Basis (Fin 2) ℝ SurfacePoint)

private theorem localFrame_coefficient_self {point : S}
    (hpoint : point ∈ trivialization.baseSet) (first second : (Fin 2)) :
    trivialization.localFrameCoeff (𝓡 2) basis first point
      (trivialization.localFrame basis second point) = if second = first then 1 else 0 := by
  classical
  rw [trivialization.localFrameCoeff_apply_of_mem_baseSet basis hpoint
    (trivialization.localFrame basis second) first,
    trivialization.localFrame_apply_of_mem_baseSet basis hpoint, Basis.repr_self_apply]

private theorem connection_localFrame_coefficient (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    {field : SurfaceVectorField S} {point : S} (hpoint : point ∈ trivialization.baseSet)
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point)
    (direction : SurfaceTangent point) (index : (Fin 2)) :
    trivialization.localFrameCoeff (𝓡 2) basis index point
        (Y.surfaceConnection data field point direction) =
      mvfderiv (I := 𝓡 2)
        (fun other => trivialization.localFrameCoeff (𝓡 2) basis index other (field other))
        point direction +
      ∑ j, trivialization.localFrameCoeff (𝓡 2) basis j point (field point) *
        trivialization.localFrameCoeff (𝓡 2) basis index point
          (Y.surfaceConnection data (trivialization.localFrame basis j) point direction) := by
  classical
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡 2) basis
  let pieces (j : (Fin 2)) : SurfaceVectorField S :=
    (fun other => coeff j other (field other)) • frame j
  have hframe (j : (Fin 2)) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (frame j other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint j
  have hcoeff (j : (Fin 2)) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => coeff j other (field other)) point :=
    contMDiffAt_localFrameCoeff basis hpoint hfield j
  have hpieces (j : (Fin 2)) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (pieces j other)) point :=
    (hcoeff j).smul_section (hframe j)
  have hsum : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (∑ j, pieces j other)) point :=
    ContMDiffAt.sum_section fun j _ => hpieces j
  have hequal : Y.surfaceConnection data field point =
      Y.surfaceConnection data (fun other => ∑ j, pieces j other) point := by
    apply (Y.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hfield.mdifferentiableAt (by simp)) (hsum.mdifferentiableAt (by simp)) (by simp)
    exact trivialization.eventually_eq_localFrame_sum_coeff_smul basis hpoint
  have hsumFunction : (fun other => ∑ j, pieces j other) = ∑ j, pieces j := by
    funext other
    simp only [Finset.sum_apply]
  rw [hequal, hsumFunction,
    Y.surfaceConnection_sum data Finset.univ pieces point (fun j _ => (hpieces j).mdifferentiableAt (by simp))]
  simp only [sum_apply, map_sum]
  have hterm (j : (Fin 2)) : coeff index point (Y.surfaceConnection data (pieces j) point direction) =
      coeff j point (field point) * coeff index point (Y.surfaceConnection data (frame j) point direction) +
      mvfderiv (I := 𝓡 2) (fun other => coeff j other (field other)) point direction *
        (if j = index then 1 else 0) := by
    have hleibniz := congrArg (fun derivative : SurfaceTangent point →L[ℝ] SurfaceTangent point =>
        derivative direction)
      ((Y.surfaceConnection data).isCovariantDerivativeOnUniv.leibniz
        ((hframe j).mdifferentiableAt (by simp)) ((hcoeff j).mdifferentiableAt (by simp)))
    change Y.surfaceConnection data (pieces j) point direction = _ at hleibniz
    rw [hleibniz]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    rw [localFrame_coefficient_self trivialization basis hpoint index j]
  change (∑ j, coeff index point (Y.surfaceConnection data (pieces j) point direction)) =
    mvfderiv (I := 𝓡 2) (fun other => coeff index other (field other)) point direction +
      ∑ j, coeff j point (field point) *
        coeff index point (Y.surfaceConnection data (frame j) point direction)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem vectorDivergence_localFrame (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) {point : S} (hpoint : point ∈ trivialization.baseSet) :
    Y.surfaceDivergence data field point =
      ∑ i, trivialization.localFrameCoeff (𝓡 2) basis i point
        (Y.surfaceConnection data field point (trivialization.localFrame basis i point)) := by
  classical
  rw [EmbeddedSurface.surfaceDivergence, LinearMap.trace_eq_matrix_trace ℝ (trivialization.basisAt basis hpoint)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [trivialization.localFrameCoeff_apply_of_mem_baseSet basis hpoint
    (fun other => Y.surfaceConnection data field other (trivialization.localFrame basis i other)) i]
  simp only [trivialization.localFrame_apply_of_mem_baseSet basis hpoint,
    ContinuousLinearMap.coe_coe]

private theorem trace_localFrame {point : S}
    (operator : SurfaceTangent point →L[ℝ] SurfaceTangent point) (hpoint : point ∈ trivialization.baseSet) :
    LinearMap.trace ℝ (SurfaceTangent point) operator.toLinearMap =
      ∑ i, trivialization.localFrameCoeff (𝓡 2) basis i point
        (operator (trivialization.localFrame basis i point)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (trivialization.basisAt basis hpoint)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hbasis :
      (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) 1 basis).toBasisAt hpoint =
        trivialization.basisAt basis hpoint := by
    ext j
    simp only [IsLocalFrameOn.toBasisAt_coe, trivialization.localFrame_apply_of_mem_baseSet basis hpoint]
  simp only [Bundle.Trivialization.localFrameCoeff, IsLocalFrameOn.coeff, dite_eq_left hpoint, hbasis,
    trivialization.localFrame_apply_of_mem_baseSet basis hpoint, Basis.coord_apply,
    ContinuousLinearMap.coe_coe]

private theorem vectorDivergence_derivative_localFrame (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    {field : SurfaceVectorField S} {point : S} (hpoint : point ∈ trivialization.baseSet)
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point)
    (direction : SurfaceTangent point) :
    mvfderiv (I := 𝓡 2) (Y.surfaceDivergence data field) point direction =
      ∑ i, trivialization.localFrameCoeff (𝓡 2) basis i point
        (Y.surfaceConnection data (fun other => Y.surfaceConnection data field other
          (trivialization.localFrame basis i other)) point direction -
          Y.surfaceConnection data field point
            (Y.surfaceConnection data (trivialization.localFrame basis i) point direction)) := by
  classical
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡 2) basis
  let derivativeField (i : (Fin 2)) : SurfaceVectorField S :=
    fun other => Y.surfaceConnection data field other (frame i other)
  have hframe (i : (Fin 2)) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (frame i other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint i
  have hderivativeField (i : (Fin 2)) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (derivativeField i other)) point :=
    Y.surfaceConnection_apply_smoothAt data (hframe i) hfield
  have hcoeff (i : (Fin 2)) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun other => coeff i other (derivativeField i other)) point :=
    contMDiffAt_localFrameCoeff basis hpoint (hderivativeField i) i
  have hequal : Y.surfaceDivergence data field =ᶠ[𝓝 point]
      (fun other => ∑ i, coeff i other (derivativeField i other)) := by
    filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with other hother
    exact vectorDivergence_localFrame trivialization basis Y data field hother
  have hderivative := hequal.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
  change mvfderiv (I := 𝓡 2) (Y.surfaceDivergence data field) point =
    mvfderiv (I := 𝓡 2)
      (fun other => ∑ i, coeff i other (derivativeField i other)) point at hderivative
  have hderivativeValue := congrArg
    (fun derivative : SurfaceTangent point →L[ℝ] ℝ => derivative direction) hderivative
  rw [hderivativeValue, derivative_finite_sum _ point
    (fun i => (hcoeff i).mdifferentiableAt (by simp))]
  simp only [sum_apply]
  have hentry (i : (Fin 2)) := connection_localFrame_coefficient trivialization basis Y data
    hpoint (hderivativeField i) direction i
  have hcomposition (i : (Fin 2)) : coeff i point
      (Y.surfaceConnection data field point (Y.surfaceConnection data (frame i) point direction)) =
        ∑ j, coeff j point (Y.surfaceConnection data (frame i) point direction) *
          coeff i point (Y.surfaceConnection data field point (frame j point)) := by
    have hexpand := Bundle.Trivialization.eq_sum_localFrameCoeff_smul
      (I := 𝓡 2) (e := trivialization) (b := basis)
      (s := fun other => Y.surfaceConnection data (frame i) other
        (extend SurfacePoint direction other)) hpoint
    simp only [extend_apply_self] at hexpand
    conv_lhs => arg 2; rw [hexpand]
    simp only [map_sum, map_smul, smul_eq_mul, frame, coeff]
  have hdouble : (∑ i, ∑ j, coeff j point (derivativeField i point) *
        coeff i point (Y.surfaceConnection data (frame j) point direction)) =
      ∑ i, ∑ j, coeff j point (Y.surfaceConnection data (frame i) point direction) *
        coeff i point (Y.surfaceConnection data field point (frame j point)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  change (∑ i, mvfderiv (I := 𝓡 2)
    (fun other => coeff i other (derivativeField i other)) point direction) =
      ∑ i, coeff i point (Y.surfaceConnection data (derivativeField i) point direction -
        Y.surfaceConnection data field point (Y.surfaceConnection data (frame i) point direction))
  simp only [map_sub, Finset.sum_sub_distrib, hcomposition]
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hentry i)
  simp only [Finset.sum_add_distrib] at hsum
  change (∑ i, coeff i point (Y.surfaceConnection data (derivativeField i) point direction)) =
    (∑ i, mvfderiv (I := 𝓡 2) (fun other => coeff i other (derivativeField i other)) point direction) +
      ∑ i, ∑ j, coeff j point (derivativeField i point) *
        coeff i point (Y.surfaceConnection data (frame j) point direction) at hsum
  rw [hdouble] at hsum
  linarith


omit trivialization [MemTrivializationAtlas trivialization] basis in
theorem vectorDivergence_derivative_self (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    {normal : SurfaceVectorField S} {point : S}
    (hnormal : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (normal other)) point) :
    mvfderiv (I := 𝓡 2) (Y.surfaceDivergence data normal) point (normal point) =
      Y.surfaceDivergence data (Y.surfaceCovariantDerivative data normal normal) point -
        LinearMap.trace ℝ (SurfaceTangent point)
          ((Y.surfaceConnection data normal point).comp (Y.surfaceConnection data normal point)).toLinearMap -
        Y.surfaceRicciValue data point (normal point) (normal point) := by
  classical
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡 2) basis
  have hpoint : point ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt SurfacePoint _ point
  have hframe (i : (Fin 2)) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (frame i other)) point :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis).contMDiffAt
      trivialization.open_baseSet hpoint i
  let ricciOperator : SurfaceTangent point →L[ℝ] SurfaceTangent point :=
    ((Y.surfaceRiemannTensor data point).flip (normal point)).flip (normal point)
  have hricci : Y.surfaceRicciValue data point (normal point) (normal point) =
      LinearMap.trace ℝ (SurfaceTangent point) ricciOperator.toLinearMap := rfl
  have hentry (i : (Fin 2)) : coeff i point
        (Y.surfaceConnection data (fun other => Y.surfaceConnection data normal other (frame i other))
          point (normal point) -
          Y.surfaceConnection data normal point (Y.surfaceConnection data (frame i) point (normal point))) =
      coeff i point (Y.surfaceConnection data (Y.surfaceCovariantDerivative data normal normal) point (frame i point)) -
        coeff i point ((Y.surfaceConnection data normal point).comp (Y.surfaceConnection data normal point)
          (frame i point)) -
        coeff i point (ricciOperator (frame i point)) := by
    have h := connection_riccati_on_fields Y data hnormal (hframe i)
    change Y.surfaceConnection data (fun other => Y.surfaceConnection data normal other (frame i other))
        point (normal point) -
        Y.surfaceConnection data normal point (Y.surfaceConnection data (frame i) point (normal point)) = _ at h
    rw [h]
    simp only [map_add, map_sub, ContinuousLinearMap.comp_apply]
    change _ - _ + coeff i point
      (Y.surfaceRiemannTensor data point (normal point) (frame i point) (normal point)) = _
    rw [Y.surfaceRiemannTensor_swap data]
    simp only [map_neg, ricciOperator, ContinuousLinearMap.flip_apply, sub_eq_add_neg]
  rw [vectorDivergence_derivative_localFrame trivialization basis Y data hpoint hnormal,
    vectorDivergence_localFrame trivialization basis Y data _ hpoint,
    trace_localFrame trivialization basis _ hpoint, hricci,
    trace_localFrame trivialization basis _ hpoint]
  change (∑ i, coeff i point
        (Y.surfaceConnection data (fun other => Y.surfaceConnection data normal other (frame i other))
          point (normal point) -
          Y.surfaceConnection data normal point (Y.surfaceConnection data (frame i) point (normal point)))) = _
  simp_rw [hentry]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

end JSPPenrose.BrayHalf.Surf
