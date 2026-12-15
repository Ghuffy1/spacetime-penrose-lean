module

public import JSPPenrose.CoupledSpatialFluxSmooth
public import JSPPenrose.WeakDivergenceRealization
public import JSPPenrose.ScalarWeakForm
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The density-weighted weak equation of a C2 representative implies its
original fixed-value coupled trace equation at every interior point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem partialDerivative_metricDensity_connectionTrace
    (base : TensorField) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ ∞ base point) (hpositive : (base point).PosDef)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => Real.sqrt (base other).det) point =
      Real.sqrt (base point).det *
        ∑ index, coordinateChristoffel base point index index direction := by
  have hinverse (first second : SpatialIndex) :
      (base point)⁻¹ first second = (base point)⁻¹ second first :=
    hpositive.inv.isHermitian.isSymm.apply second first
  have hcross :
      (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative first (fun other => base other second direction) point) =
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative second (fun other => base other first direction) point := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [hinverse second first]
  have hmiddle :
      (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ first second *
          partialDerivative direction (fun other => base other first second) point) =
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        (base point)⁻¹ second first *
          partialDerivative direction (fun other => base other first second) point := by
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    rw [hinverse first second]
  have htrace :
      (∑ index, coordinateChristoffel base point index index direction) =
        (∑ first : SpatialIndex, ∑ second : SpatialIndex,
          (base point)⁻¹ second first *
            partialDerivative direction (fun other => base other first second) point) / 2 := by
    simp only [coordinateChristoffel]
    rw [← Finset.sum_div]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hcross, hmiddle]
    ring
  rw [partialDerivative_sqrt_metricDet hbase hpositive.det_pos, htrace]
  ring

theorem metricDensity_divergence
    (base : TensorField) (vector : SpatialPoint → CartesianPoint) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ ∞ base point) (hpositive : (base point).PosDef)
    (hvector : ∀ index, DifferentiableAt ℝ (fun other => vector other index) point) :
    (∑ index, partialDerivative index
      (fun other => Real.sqrt (base other).det * vector other index) point) =
      Real.sqrt (base point).det *
        ∑ index, WarpedGraph.vectorDerivative base vector point index index := by
  have hentry (first second : SpatialIndex) :
      ContDiffAt ℝ ∞ (fun other => base other first second) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp point hbase
  have hdensity : DifferentiableAt ℝ (fun other => Real.sqrt (base other).det) point :=
    ((contDiffAt_tensor_det hentry).sqrt hpositive.det_pos.ne').differentiableAt (by simp)
  have hcross :
      (∑ index : SpatialIndex, (∑ output : SpatialIndex,
        coordinateChristoffel base point output output index) * vector point index) =
      ∑ index : SpatialIndex, ∑ output : SpatialIndex,
        coordinateChristoffel base point index index output * vector point output := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [partialDerivative_mul hdensity (hvector _),
    partialDerivative_metricDensity_connectionTrace base hbase hpositive]
  calc
    _ = Real.sqrt (base point).det *
        ((∑ index, partialDerivative index (fun other => vector other index) point) +
          ∑ index, (∑ output, coordinateChristoffel base point output output index) *
            vector point index) := by
      simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      ring
    _ = Real.sqrt (base point).det *
        ((∑ index, partialDerivative index (fun other => vector other index) point) +
          ∑ index, ∑ output, coordinateChristoffel base point index index output *
            vector point output) := by rw [hcross]
    _ = _ := by simp only [WarpedGraph.vectorDerivative, Finset.sum_add_distrib]

private theorem weak_divergence_pointwise
    (region : Opens SpatialPoint) (flux : SpatialPoint → SpatialPoint)
    (source : SpatialPoint → ℝ) (hflux : ContDiffOn ℝ 1 flux region)
    (hsource : ContinuousOn source region)
    (hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∑ index : SpatialIndex, ∫ point, flux point index * partialD index test point) =
        ∫ point, source point * test point) :
    ∀ point ∈ region,
      (∑ index, partialDerivative index (fun other => flux other index) point) = -source point := by
  have hcomponent (index : SpatialIndex) :
      ContDiffOn ℝ 1 (fun point => flux point index) region := by
    intro point hp
    exact ((EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.contDiffAt.comp point
      ((hflux point hp).contDiffAt (region.isOpen.mem_nhds hp))).contDiffWithinAt
  have hderivative (index : SpatialIndex) :=
    EllipticPdes.hasWeakFDerivOn_fderiv (Ω := region) (μ := volume) (hcomponent index)
  have hae := strong_divergence_of_weak_flux region (fun index point => flux point index)
    (fun index => fderiv ℝ (fun point => flux point index)) hderivative source
    (hsource.locallyIntegrableOn region.isOpen.measurableSet) hweak
  have hdivergence : ContinuousOn
      (fun point => ∑ index, partialDerivative index (fun other => flux other index) point) region := by
    apply continuousOn_finsetSum Finset.univ
    intro index _
    exact ((hcomponent index).continuousOn_fderiv_of_isOpen region.isOpen le_rfl).clm_apply
      continuousOn_const
  exact Measure.eqOn_open_of_ae_eq hae region.isOpen hdivergence hsource.neg

private theorem coordinate_viscous_flux_entry
    (base : TensorField) (density height prescribed scalar : SpatialPoint → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (viscosity : ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point)
    (index : SpatialIndex) :
    metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
      density prescribed viscosity point (gradient scalar point) index =
        density point * (coordinateScalarFlux base (profileLapse scale) height scalar point index +
          viscosity * coordinateGradient base scalar point index) := by
  rw [metricViscousProfileFlux_eq,
    frame_coordinate_flux base density height prescribed scalar hpositive scale hscale hequation]
  have hlinear : (positiveMatrixFrame ((base point)⁻¹)).adjoint
      (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) =
        WithLp.toLp 2 (coordinateGradient base scalar point) := by
    rw [← ContinuousLinearMap.comp_apply, positiveMatrixFrame_gram _ hpositive.inv.posSemidef]
    ext output
    simp only [Elliptic.matrixCLM_apply, gradient_coordinate_apply,
      PiLp.toLp_apply, coordinateGradient]
  rw [hlinear]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  ring

private theorem coordinate_viscous_flux_divergence
    (base : TensorField) (height prescribed scalar : SpatialPoint → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (viscosity : ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ ∞ base point)
    (hpositive : ∀ᶠ other in 𝓝 point, (base other).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hscalar : ContDiffAt ℝ 2 scalar point) (hprescribed : ContDiffAt ℝ ∞ prescribed point)
    (hequation : ∀ᶠ other in 𝓝 point, heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar other) (height other) = prescribed other) :
    (∑ index, partialDerivative index (fun other =>
      metricViscousProfileFlux scale hscale (fun location => positiveMatrixFrame ((base location)⁻¹))
        (fun location => Real.sqrt (base location).det) prescribed viscosity other
          (gradient scalar other) index) point) =
      Real.sqrt (base point).det *
        (coordinateFluxWeight base (profileLapse scale) height scalar point *
            (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar
              point first second * coordinateHessian base scalar point first second) +
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            logarithmicSlope (profileLapse scale) (height point) *
              coordinateAxialCoefficient base (profileLapse scale) height scalar point *
                WarpedGraph.gradientPairing base prescribed scalar point +
          viscosity * (∑ first, ∑ second,
            (base point)⁻¹ first second * coordinateHessian base scalar point first second)) := by
  let vector : SpatialPoint → CartesianPoint := fun other =>
    coordinateScalarFlux base (profileLapse scale) height scalar other +
    viscosity • coordinateGradient base scalar other
  have hbaseOne : ContDiffAt ℝ 1 base point := hbase.of_le (by simp)
  have hgradient := contDiffAt_coordinateGradient_order 1 hbaseOne hscalar
    hpositive.self_of_nhds.det_pos.ne'
  have hcomponent (index : SpatialIndex) :
      DifferentiableAt ℝ (fun other => coordinateGradient base scalar other index) point :=
    ((contDiffAt_pi.mp hgradient) index).differentiableAt one_ne_zero
  have hnorm : DifferentiableAt ℝ (WarpedGraph.gradientPairing base scalar scalar) point := by
    unfold WarpedGraph.gradientPairing
    apply DifferentiableAt.fun_sum
    intro index _
    exact (((hscalar.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection index))).differentiableAt one_ne_zero).mul
        (hcomponent index)
  have hweight := hasFDerivAt_fluxWeight_of_normSquare_equation (profileLapse scale)
    (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    height prescribed (WarpedGraph.gradientPairing base scalar scalar)
    (hprescribed.differentiableAt (by simp)) hnorm
    (hpositive.mono fun other hother => coordinateSquaredSlope_nonneg base scalar hother) hequation
  have hflux (index : SpatialIndex) :
      DifferentiableAt ℝ (fun other => coordinateScalarFlux base (profileLapse scale) height scalar other index) point := by
    apply (hweight.differentiableAt.mul (hcomponent index)).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => rfl
  have hvector (index : SpatialIndex) :
      DifferentiableAt ℝ (fun other => vector other index) point := by
    apply ((hflux index).add ((hcomponent index).const_mul viscosity)).congr_of_eventuallyEq
    exact Eventually.of_forall fun _ => rfl
  have hentry (index : SpatialIndex) :
      (fun other => metricViscousProfileFlux scale hscale
        (fun location => positiveMatrixFrame ((base location)⁻¹))
        (fun location => Real.sqrt (base location).det) prescribed viscosity other
        (gradient scalar other) index) =ᶠ[𝓝 point]
      fun other => Real.sqrt (base other).det * vector other index := by
    filter_upwards [hpositive, hequation] with other hp he
    exact coordinate_viscous_flux_entry base _ height prescribed scalar scale hscale viscosity hp he index
  have hpartial (index : SpatialIndex) :
      partialDerivative index (fun other => metricViscousProfileFlux scale hscale
        (fun location => positiveMatrixFrame ((base location)⁻¹))
        (fun location => Real.sqrt (base location).det) prescribed viscosity other
        (gradient scalar other) index) point =
      partialDerivative index (fun other => Real.sqrt (base other).det * vector other index) point :=
    congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
      (hentry index).fderiv_eq
  simp_rw [hpartial]
  rw [metricDensity_divergence base vector hbase hpositive.self_of_nhds hvector]
  have hlinear (index : SpatialIndex) :
      WarpedGraph.vectorDerivative base vector point index index =
        WarpedGraph.vectorDerivative base (coordinateScalarFlux base (profileLapse scale) height scalar)
          point index index +
        viscosity * WarpedGraph.vectorDerivative base (coordinateGradient base scalar) point index index := by
    have hsum : HasFDerivAt (fun other =>
        coordinateScalarFlux base (profileLapse scale) height scalar other index +
          viscosity * coordinateGradient base scalar other index)
        (fderiv ℝ (fun other => coordinateScalarFlux base (profileLapse scale) height scalar other index) point +
          viscosity • fderiv ℝ (fun other => coordinateGradient base scalar other index) point) point :=
      (hflux index).hasFDerivAt.add ((hcomponent index).hasFDerivAt.const_mul viscosity)
    have hderivative : partialDerivative index (fun other =>
        coordinateScalarFlux base (profileLapse scale) height scalar other index +
          viscosity * coordinateGradient base scalar other index) point =
        partialDerivative index (fun other => coordinateScalarFlux base (profileLapse scale) height scalar other index) point +
          viscosity * partialDerivative index (fun other => coordinateGradient base scalar other index) point := by
      simpa only [partialDerivative, Pi.add_def, Pi.smul_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] using
        congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index)) hsum.fderiv
    simp only [WarpedGraph.vectorDerivative, vector, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum, hderivative, mul_left_comm, mul_assoc]
    ring
  have hgradientTrace :
      (∑ index, WarpedGraph.vectorDerivative base (coordinateGradient base scalar) point index index) =
        ∑ first, ∑ second, (base point)⁻¹ first second * coordinateHessian base scalar point first second := by
    apply Finset.sum_congr rfl
    intro index _
    have h := WarpedGraph.raised_shift_derivative base (fun _ => (1 : ℝ)) scalar hbaseOne
      hpositive.self_of_nhds hsymmetric contDiffAt_const hscalar index index
    have hunit : WarpedGraph.shiftVector base (fun _ => (1 : ℝ)) scalar = coordinateGradient base scalar := by
      funext x
      simp only [WarpedGraph.shiftVector, one_pow, one_smul]
    simpa only [hunit, Pi.one_apply, one_pow, one_smul,
      WarpedGraph.shiftCovector, one_mul, WarpedGraph.covectorDerivative, coordinateHessian] using h
  simp_rw [hlinear]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hgradientTrace,
    coordinateScalarFlux_covariantDivergence base (profileLapse scale) height prescribed scalar
      (profileLapse_contDiff scale) (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      (hbase.of_le (by simp)) hpositive hsymmetric hscalar (hprescribed.of_le (by simp)) hequation]

private theorem trace_of_density_balance
    (density weightedHessian drift lap trace cap value : ℝ) (hpositive : 0 < density)
    (balance : density * (weightedHessian + drift + lap) =
      -(density * (trace - drift) - cap * density * value)) :
    trace + weightedHessian + lap = cap * value := by
  apply mul_left_cancel₀ hpositive.ne'
  linear_combination balance

set_option maxHeartbeats 2200000 in
theorem classical_coupled_trace_of_weak_equation
    (region : Opens SpatialPoint) (base tensor : TensorField)
    (height prescribed scalar : SpatialPoint → ℝ)
    (hbase : ContDiffOn ℝ ∞ base region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hprescribed : ContDiffOn ℝ ∞ prescribed region)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hscalar : ContDiffOn ℝ 2 scalar region)
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ)
    (hheight : ∀ point ∈ region, heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point)
    (hweak : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test →
      HasCompactSupport test → tsupport test ⊆ region →
      (∑ index : SpatialIndex, ∫ point,
        metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
          (fun other => Real.sqrt (base other).det) prescribed viscosity point
          (gradient scalar point) index * partialD index test point) =
        ∫ point, (metricProfileSource scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
          (fun other => Real.sqrt (base other).det) prescribed
          (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
          (gradient scalar point) - capillarity * Real.sqrt (base point).det * scalar point) * test point) :
    ∀ point ∈ region,
      (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
        (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
          coordinateHessian base scalar point first second)) +
      viscosity * (∑ first, ∑ second,
        (base point)⁻¹ first second * coordinateHessian base scalar point first second) =
          capillarity * scalar point := by
  let matrix := fun point => (base point)⁻¹
  let density := fun point => Real.sqrt (base point).det
  let flux := fun point => metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity point (gradient scalar point)
  let source := fun point => metricProfileSource scale hscale
    (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
        (gradient scalar point) - capillarity * density point * scalar point
  have hmatrix : ContDiffOn ℝ ∞ matrix region := fun point hp =>
    (contDiffAt_tensor_inverse ((hbase point hp).contDiffAt (region.isOpen.mem_nhds hp))
      (hpositive point hp).det_pos.ne').contDiffWithinAt
  have hdensity : ContDiffOn ℝ ∞ density region := by
    intro point hp
    have hentry (first second : SpatialIndex) :
        ContDiffAt ℝ ∞ (fun other => base other first second) point :=
      (tensorEntryMap first second).contDiff.contDiffAt.comp point
        ((hbase point hp).contDiffAt (region.isOpen.mem_nhds hp))
    exact ((contDiffAt_tensor_det hentry).sqrt (hpositive point hp).det_pos.ne').contDiffWithinAt
  have hmatrixPositive : ∀ point ∈ (region : Set SpatialPoint), (matrix point).PosDef :=
    fun point hp => (hpositive point hp).inv
  have hgradient : ContDiffOn ℝ 1 (gradient scalar) region := by
    intro point hp
    change ContDiffWithinAt ℝ 1
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar other)) region point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (((hscalar point hp).contDiffAt (region.isOpen.mem_nhds hp)).fderiv_right
        (m := 1) (by norm_num))).contDiffWithinAt
  have hfluxJoint := metricViscousProfileFlux_contDiffOn scale hscale matrix density prescribed
    region region.isOpen hmatrix hdensity hprescribed hmatrixPositive viscosity
  have hflux : ContDiffOn ℝ 1 flux region :=
    (hfluxJoint.of_le (by simp)).comp (contDiffOn_id.prodMk hgradient)
      (fun point hp => ⟨hp, mem_univ _⟩)
  have hsourceJoint := metricProfileSource_firstJet_contDiffOn scale hscale matrix tensor
    density prescribed region region.isOpen hmatrix htensor hdensity hprescribed hmatrixPositive capillarity
  have hsource : ContinuousOn source region :=
    hsourceJoint.continuousOn.comp
      (continuousOn_id.prodMk (hscalar.continuousOn.prodMk hgradient.continuousOn))
      (fun point hp => ⟨hp, mem_univ _⟩)
  have hpointwise := weak_divergence_pointwise region flux source hflux hsource hweak
  intro point hp
  have hnear := region.isOpen.mem_nhds hp
  have hpositiveNear : ∀ᶠ other in 𝓝 point, (base other).PosDef :=
    Filter.eventually_of_mem hnear (fun other hother => hpositive other hother)
  have hheightNear : ∀ᶠ other in 𝓝 point, heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar other) (height other) = prescribed other :=
    Filter.eventually_of_mem hnear (fun other hother => hheight other hother)
  have hdivergence := coordinate_viscous_flux_divergence base height prescribed scalar scale hscale viscosity
    ((hbase point hp).contDiffAt hnear) hpositiveNear hsymmetric
    ((hscalar point hp).contDiffAt hnear) ((hprescribed point hp).contDiffAt hnear) hheightNear
  have hsourceValue := frame_coordinate_source base tensor density height prescribed scalar
    (hpositive point hp) scale hscale (hheight point hp)
  have hequation := hpointwise point hp
  change (∑ index, partialDerivative index (fun other => metricViscousProfileFlux scale hscale
    (fun location => positiveMatrixFrame ((base location)⁻¹)) density prescribed viscosity other
      (gradient scalar other) index) point) = -source point at hequation
  rw [hdivergence] at hequation
  dsimp only [source] at hequation
  rw [hsourceValue] at hequation
  have hrho : 0 < density point := Real.sqrt_pos.mpr (hpositive point hp).det_pos
  have htrace :
      (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
        (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
          coordinateHessian base scalar point first second)) =
      coordinateTensorTrace base tensor (profileLapse scale) height scalar point +
        coordinateFluxWeight base (profileLapse scale) height scalar point *
          (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar
            point first second * coordinateHessian base scalar point first second) := by
    simp only [coordinateTensorTrace, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    ring
  rw [htrace]
  exact trace_of_density_balance (density point) _ _ _ _ capillarity (scalar point) hrho hequation

end

end JSPPenrose.CoupledWarp
