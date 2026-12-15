import JSPPenrose.SurfaceLocalWeakPDE
import JSPPenrose.ScalarCoefficientExtension
import EllipticPdes.Regularity.Local.InteriorH2

/-!
The density-weighted inverse metric of an actual surface chart extends
to a globally smooth uniformly elliptic two-dimensional operator.
Its coefficients have bounded derivatives of every finite order.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

abbrev matrixCLM (matrix : MetricMatrix) : SurfacePoint →L[ℝ] SurfacePoint :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) matrix

theorem exists_surface_smooth_cutoff {compact domain : Set SurfacePoint}
    (hcompact : IsCompact compact) (hopen : IsOpen domain) (hsubset : compact ⊆ domain) :
    ∃ cutoff : SurfacePoint → ℝ, ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff ∧
      tsupport cutoff ⊆ domain ∧ (∀ point ∈ compact, cutoff point = 1) ∧
      ∀ point, cutoff point ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨larger, hlarger, hinside, hlargerDomain⟩ := exists_compact_between hcompact hopen hsubset
  obtain ⟨cutoff, hsmooth, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_interior (s := larger)) hcompact.isClosed hinside
  have hclosure : tsupport cutoff ⊆ larger := by
    rw [tsupport, hsupport]
    exact closure_minimal interior_subset hlarger.isClosed
  exact ⟨cutoff, hsmooth,
    hlarger.of_isClosed_subset (isClosed_tsupport cutoff) hclosure,
    hclosure.trans hlargerDomain, fun point hpoint => (hone point).1 hpoint,
    fun point => hrange ⟨point, rfl⟩⟩

theorem exists_surface_all_order_bounds (constant : MetricMatrix) (perturbation : MetricField)
    (hsmooth : ContDiff ℝ ∞ perturbation) (hsupport : HasCompactSupport perturbation) :
    ∃ bound : ℕ → ℝ, (∀ order, 0 ≤ bound order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order (fun other => constant + perturbation other) point‖ ≤
        bound order := by
  have hbounds : ∀ order : ℕ, ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ point, ‖iteratedFDeriv ℝ order perturbation point‖ ≤ bound := by
    intro order
    obtain ⟨bound, hnonnegative, hbound⟩ := hsupport.exists_bound_iteratedFDeriv hsmooth order
    exact ⟨bound, hnonnegative, fun point => hbound order le_rfl point⟩
  choose bound hnonnegative hbound using hbounds
  refine ⟨fun order => ‖constant‖ + bound order,
    fun order => add_nonneg (norm_nonneg constant) (hnonnegative order), ?_⟩
  intro order point
  by_cases hzero : order = 0
  · subst order
    simp only [norm_iteratedFDeriv_zero]
    have hboundZero : ‖perturbation point‖ ≤ bound 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 point
    exact (norm_add_le constant (perturbation point)).trans (add_le_add le_rfl hboundZero)
  · have hsmoothOrder : ContDiff ℝ (order : ℕ∞ω) perturbation := hsmooth.of_le (by simp)
    have hadd : iteratedFDeriv ℝ order (fun other => constant + perturbation other) point =
        iteratedFDeriv ℝ order (fun _ : SurfacePoint => constant) point +
          iteratedFDeriv ℝ order perturbation point :=
      iteratedFDeriv_add_apply contDiffAt_const hsmoothOrder.contDiffAt
    rw [hadd, iteratedFDeriv_const_of_ne hzero, Pi.zero_apply, zero_add]
    exact (hbound order point).trans (le_add_of_nonneg_left (norm_nonneg constant))

def matrixBlend (coefficient : MetricField) (cutoff : SurfacePoint → ℝ) : MetricField :=
  fun point => (1 : MetricMatrix) + cutoff point • (coefficient point - 1)

theorem matrixCLM_blend (coefficient : MetricField) (cutoff : SurfacePoint → ℝ) (point : SurfacePoint) :
    matrixCLM (matrixBlend coefficient cutoff point) =
      1 + cutoff point • (matrixCLM (coefficient point) - 1) := by
  simp only [matrixBlend, matrixCLM, map_add, map_smul, map_sub, map_one]

theorem matrixBlend_uniformlyElliptic (coefficient : MetricField) (cutoff : SurfacePoint → ℝ)
    (ellipticity : ℝ)
    (helliptic : Elliptic.IsUniformlyElliptic (fun point => matrixCLM (coefficient point))
      (tsupport cutoff) ellipticity)
    (hcutoff : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1) :
    Elliptic.IsUniformlyElliptic (fun point => matrixCLM (matrixBlend coefficient cutoff point))
      univ (min ellipticity 1) := by
  refine ⟨lt_min helliptic.pos zero_lt_one, ?_, ?_⟩
  · intro point _
    by_cases hpoint : point ∈ tsupport cutoff
    · rw [matrixCLM_blend]
      change (1 + cutoff point •
        ((matrixCLM (coefficient point) : SurfacePoint →ₗ[ℝ] SurfacePoint) - 1)).IsSymmetric
      exact LinearMap.IsSymmetric.one.add
        (LinearMap.IsSymmetric.smul (by simp)
          ((helliptic.symm point hpoint).sub LinearMap.IsSymmetric.one))
    · rw [matrixCLM_blend, image_eq_zero_of_notMem_tsupport hpoint]
      simp
  · intro point _ vector
    rw [matrixCLM_blend]
    by_cases hpoint : point ∈ tsupport cutoff
    · have hfirst := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (min_le_left ellipticity 1) (sq_nonneg ‖vector‖)).trans
          (helliptic.coercive point hpoint vector)) (hcutoff point).1
      have hsecond := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_right ellipticity 1) (sq_nonneg ‖vector‖))
        (sub_nonneg.mpr (hcutoff point).2)
      calc
        min ellipticity 1 * ‖vector‖ ^ 2 =
            cutoff point * (min ellipticity 1 * ‖vector‖ ^ 2) +
              (1 - cutoff point) * (min ellipticity 1 * ‖vector‖ ^ 2) := by ring
        _ ≤ cutoff point * inner ℝ (matrixCLM (coefficient point) vector) vector +
              (1 - cutoff point) * (1 * ‖vector‖ ^ 2) := add_le_add hfirst hsecond
        _ = inner ℝ ((1 + cutoff point • (matrixCLM (coefficient point) - 1)) vector) vector := by
          simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self,
            inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          ring
    · have hzero := image_eq_zero_of_notMem_tsupport hpoint
      simp only [hzero,add_apply,smul_apply,zero_smul,add_zero]
      change min ellipticity 1 * ‖vector‖ ^ 2 ≤ inner ℝ vector vector
      rw [real_inner_self_eq_norm_sq]
      exact (mul_le_mul_of_nonneg_right (min_le_right ellipticity 1)
        (sq_nonneg ‖vector‖)).trans_eq (one_mul _)

theorem exists_surface_elliptic_extension (coefficient : MetricField) (compact domain : Set SurfacePoint)
    (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (hopen : IsOpen domain) (hsubset : compact ⊆ domain)
    (hsmooth : ∀ point ∈ domain, ContDiffAt ℝ ∞ coefficient point)
    (hsymmetric : ∀ point ∈ domain,
      (matrixCLM (coefficient point) : SurfacePoint →ₗ[ℝ] SurfacePoint).IsSymmetric)
    (hpositive : ∀ point ∈ domain, ∀ vector : SurfacePoint, vector ≠ 0 →
      0 < inner ℝ (matrixCLM (coefficient point) vector) vector) :
    ∃ (extension : MetricField) (neighborhood : Set SurfacePoint) (ellipticity : ℝ) (bound : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport (fun point => extension point - 1) ∧
      IsOpen neighborhood ∧ compact ⊆ neighborhood ∧ IsCompact (closure neighborhood) ∧
      closure neighborhood ⊆ domain ∧ EqOn extension coefficient neighborhood ∧
      Elliptic.IsUniformlyElliptic (fun point => matrixCLM (extension point)) univ ellipticity ∧
      (∀ order, 0 ≤ bound order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound order := by
  obtain ⟨larger, hlarger, hinside, hlargerDomain⟩ := exists_compact_between hcompact hopen hsubset
  obtain ⟨cutoff, hcutoffSmooth, hcutoffCompact, hcutoffDomain, hcutoffOne, hcutoffRange⟩ :=
    exists_surface_smooth_cutoff hlarger hopen hlargerDomain
  have hsupportNonempty : (tsupport cutoff).Nonempty := by
    obtain ⟨point, hpoint⟩ := hnonempty
    refine ⟨point, subset_tsupport cutoff ?_⟩
    change cutoff point ≠ 0
    rw [hcutoffOne point (interior_subset (hinside hpoint))]
    exact one_ne_zero
  have hlinear : Continuous (matrixCLM : MetricMatrix → SurfacePoint →L[ℝ] SurfacePoint) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => matrixCLM (coefficient point)) (tsupport cutoff) hcutoffCompact hsupportNonempty
    (hlinear.comp_continuousOn (fun point hpoint =>
      (hsmooth point (hcutoffDomain hpoint)).continuousAt.continuousWithinAt))
    (fun point hpoint => hsymmetric point (hcutoffDomain hpoint))
    (fun point hpoint vector hvector => hpositive point (hcutoffDomain hpoint) vector hvector)
  let perturbation : MetricField := fun point => cutoff point • (coefficient point - 1)
  have hperturbation : ContDiff ℝ ∞ perturbation := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact hcutoffSmooth.contDiffAt.smul ((hsmooth point (hcutoffDomain hpoint)).sub contDiffAt_const)
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
      have hequal : perturbation =ᶠ[𝓝 point] fun _ => (0 : MetricMatrix) := by
        filter_upwards [hzero] with other hother
        simp only [perturbation, hother, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hequal
  have hperturbationCompact : HasCompactSupport perturbation := hcutoffCompact.smul_right
  obtain ⟨bound, hboundNonnegative, hbound⟩ :=
    exists_surface_all_order_bounds (1 : MetricMatrix) perturbation hperturbation hperturbationCompact
  have hclosure : closure (interior larger) ⊆ larger := closure_minimal interior_subset hlarger.isClosed
  refine ⟨matrixBlend coefficient cutoff, interior larger, min ellipticity 1, bound,
    contDiff_const.add hperturbation, ?_, isOpen_interior, hinside,
    hlarger.of_isClosed_subset isClosed_closure hclosure, hclosure.trans hlargerDomain, ?_,
    matrixBlend_uniformlyElliptic coefficient cutoff ellipticity helliptic hcutoffRange,
    hboundNonnegative, hbound⟩
  · simpa [matrixBlend, perturbation] using hperturbationCompact
  · intro point hpoint
    rw [matrixBlend, hcutoffOne point (interior_subset hpoint), one_smul]
    abel

def fullOpOfSurfaceMatrix (coefficient : MetricField) (hsmooth : ContDiff ℝ ∞ coefficient)
    (ellipticity : ℝ)
    (helliptic : Elliptic.IsUniformlyElliptic (fun point => matrixCLM (coefficient point)) univ ellipticity)
    (bound : ℕ → ℝ) (hnonnegative : ∀ order, 0 ≤ bound order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order coefficient point‖ ≤ bound order) :
    FullEllipticOp 2 where
  a := coefficient
  lam := ellipticity
  Λ := bound 0
  lam_pos := helliptic.pos
  Λ_nonneg := hnonnegative 0
  measurable i j := ((entryMap i j).continuous.comp hsmooth.continuous).measurable
  bdd i j := Eventually.of_forall fun point => by
    have hzero : ‖coefficient point‖ ≤ bound 0 := by
      simpa only [norm_iteratedFDeriv_zero] using hbound 0 point
    have hentry : |coefficient point i j| ≤ ‖coefficient point‖ := by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_norm (coefficient point) (i := i) (j := j))
    exact hentry.trans hzero
  elliptic := Eventually.of_forall fun point vector => by
    have h := helliptic.coercive point (mem_univ point) (WithLp.toLp 2 vector)
    have hnorm : ‖(WithLp.toLp 2 vector : SurfacePoint)‖ ^ 2 = ∑ i, vector i ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [hnorm] at h
    refine h.trans_eq ?_
    rw [real_inner_comm, matrixCLM, Matrix.inner_toEuclideanCLM]
    change (∑ i, vector i * ∑ j, coefficient point i j * vector j) = _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  b := fun _ _ => 0
  c := fun _ => 0
  Bsup := 0
  Csup := 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := le_rfl
  b_meas := fun _ => measurable_const
  c_meas := measurable_const
  b_bdd := fun _ => Eventually.of_forall fun _ => by simp
  c_bdd := Eventually.of_forall fun _ => by simp

set_option backward.isDefEq.respectTransparency true in
def surfaceMatrix_isC1Coeff (principal : EllipticCoeff 2) (coefficient : MetricField)
    (hequal : principal.a = coefficient) (hsmooth : ContDiff ℝ ∞ coefficient)
    (bound : ℕ → ℝ) (hnonnegative : ∀ order, 0 ≤ bound order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order coefficient point‖ ≤ bound order) :
    IsC1Coeff principal :=
  set_option backward.isDefEq.respectTransparency false in by
    refine ⟨?_, bound 1, hnonnegative 1, ?_⟩
    · intro i j
      rw [hequal]
      exact (entryMap i j).contDiff.comp (hsmooth.of_le (by simp))
    · intro i j point
      have hfirst : ‖fderiv ℝ coefficient point‖ ≤ bound 1 := by
        simpa only [norm_iteratedFDeriv_one] using hbound 1 point
      change ‖fderiv ℝ (fun other => principal.a other i j) point‖ ≤ _
      rw [hequal]
      apply ContinuousLinearMap.opNorm_le_bound _ (hnonnegative 1)
      intro direction
      have hevaluation : fderiv ℝ (fun other => coefficient other i j) point direction =
          (fderiv ℝ coefficient point direction) i j := by
        exact congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ => derivative direction)
          ((entryMap i j).hasFDerivAt.comp point
            (hsmooth.differentiable (by simp) point).hasFDerivAt).fderiv
      rw [hevaluation]
      exact (Matrix.norm_apply_le_norm (fderiv ℝ coefficient point direction) (i := i) (j := j)).trans
        (((fderiv ℝ coefficient point).le_opNorm direction).trans
          (mul_le_mul_of_nonneg_right hfirst (norm_nonneg direction)))

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space M] [T2Space S] in
theorem exists_surfaceChart_elliptic_extension (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set SurfacePoint)
    (hcompact : IsCompact compact) (hnonempty : compact.Nonempty)
    (htarget : compact ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ (extension : SurfaceCalculus.MetricField) (neighborhood : Set SurfacePoint)
      (ellipticity : ℝ) (bound : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport (fun point => extension point - 1) ∧
      IsOpen neighborhood ∧ compact ⊆ neighborhood ∧ IsCompact (closure neighborhood) ∧
      closure neighborhood ⊆ (extChartAt (𝓡 2) center).target ∧
      EqOn extension (SurfaceCalculus.weightedInverseMetric (surface.surfaceChartMetric data center))
        neighborhood ∧
      Elliptic.IsUniformlyElliptic (fun point => SurfaceCalculus.matrixCLM (extension point)) univ ellipticity ∧
      (∀ order, 0 ≤ bound order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound order := by
  let metric := surface.surfaceChartMetric data center
  apply SurfaceCalculus.exists_surface_elliptic_extension
    (SurfaceCalculus.weightedInverseMetric metric) compact (extChartAt (𝓡 2) center).target
    hcompact hnonempty (isOpen_extChartAt_target center) htarget
  · intro coordinate hcoordinate
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      rwa [surfaceChart_target_eq center] at hcoordinate
    exact SurfaceCalculus.weightedInverseMetric_contDiffAt
      (surface.surfaceChartMetric_contDiffAt data center htarget')
      (surface.surfaceChartMetric_posDef data center htarget').det_pos
  · intro coordinate hcoordinate
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      rwa [surfaceChart_target_eq center] at hcoordinate
    have hmetric := surface.surfaceChartMetric_posDef data center htarget'
    change (SurfaceCalculus.matrixCLM (Real.sqrt (metric coordinate).det • (metric coordinate)⁻¹) :
      SurfacePoint →ₗ[ℝ] SurfacePoint).IsSymmetric
    rw [SurfaceCalculus.matrixCLM, map_smul]
    exact LinearMap.IsSymmetric.smul (by simp)
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.posDef_inv_iff.mpr hmetric).isHermitian)
  · intro coordinate hcoordinate vector hvector
    have htarget' : coordinate ∈ (chartAt SurfacePoint center).target := by
      rwa [surfaceChart_target_eq center] at hcoordinate
    have hmetric := surface.surfaceChartMetric_posDef data center htarget'
    change 0 < inner ℝ
      (SurfaceCalculus.matrixCLM (Real.sqrt (metric coordinate).det • (metric coordinate)⁻¹) vector) vector
    rw [SurfaceCalculus.matrixCLM, map_smul, smul_apply, real_inner_smul_left]
    apply mul_pos (Real.sqrt_pos.mpr hmetric.det_pos)
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    apply (Matrix.posDef_inv_iff.mpr hmetric).dotProduct_mulVec_pos
    intro hzero
    apply hvector
    ext index
    exact congrFun hzero index

end

end JSPPenrose.EmbeddedSurface
