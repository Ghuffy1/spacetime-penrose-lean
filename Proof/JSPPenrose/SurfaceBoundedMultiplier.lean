import JSPPenrose.SurfaceEnergySpace

/-!
A continuous scalar coefficient acts boundedly on the actual surface
L2 space. The bound is derived from compactness of the surface.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceBoundedMultiplierInstance0 : MeasurableSpace M := borel M
local instance surfaceBoundedMultiplierInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceBoundedMultiplierInstance2 : MeasurableSpace S := borel S
local instance surfaceBoundedMultiplierInstance3 : BorelSpace S := ⟨rfl⟩

theorem surface_real_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℝ 2 μ) : inner ℝ u v = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]

omit [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem exists_coefficient_bound (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point, |coefficient point| ≤ bound := by
  obtain ⟨bound, hbound⟩ := isCompact_univ.exists_bound_of_continuousOn hcoefficient.continuousOn
  refine ⟨max 0 bound, le_max_left _ _, fun point => ?_⟩
  have hpoint : |coefficient point| ≤ bound := by
    simpa only [Real.norm_eq_abs] using hbound point (mem_univ point)
  exact hpoint.trans (le_max_right _ _)

omit [T2Space M] in
theorem coefficient_mul_memLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    MemLp (fun point => coefficient point * value point) 2 (surface.inducedAreaMeasure data) := by
  obtain ⟨bound, -, hbound⟩ := exists_coefficient_bound coefficient hcoefficient
  have htop : MemLp coefficient ⊤ (surface.inducedAreaMeasure data) :=
    memLp_top_of_bound hcoefficient.aestronglyMeasurable bound
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hbound point)
  exact htop.mul (Lp.memLp value)

def coefficientProduct (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (coefficient_mul_memLp surface data coefficient hcoefficient value).toLp
    (fun point => coefficient point * value point)

omit [T2Space M] in
theorem coefficientProduct_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    (coefficientProduct surface data coefficient hcoefficient value : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] fun point => coefficient point * value point :=
  (coefficient_mul_memLp surface data coefficient hcoefficient value).coeFn_toLp

def coefficientLinear (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) :
    Lp ℝ 2 (surface.inducedAreaMeasure data) →ₗ[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) where
  toFun := coefficientProduct surface data coefficient hcoefficient
  map_add' first second := by
    apply Lp.ext
    filter_upwards [coefficientProduct_ae surface data coefficient hcoefficient (first + second),
      coefficientProduct_ae surface data coefficient hcoefficient first,
      coefficientProduct_ae surface data coefficient hcoefficient second,
      Lp.coeFn_add first second,
      Lp.coeFn_add (coefficientProduct surface data coefficient hcoefficient first)
        (coefficientProduct surface data coefficient hcoefficient second)]
      with point hsum hfirst hsecond hvalues hadd
    rw [hsum, hvalues, Pi.add_apply, hadd, Pi.add_apply, hfirst, hsecond, mul_add]
  map_smul' scalar value := by
    apply Lp.ext
    filter_upwards [coefficientProduct_ae surface data coefficient hcoefficient (scalar • value),
      coefficientProduct_ae surface data coefficient hcoefficient value,
      Lp.coeFn_smul scalar value,
      Lp.coeFn_smul scalar (coefficientProduct surface data coefficient hcoefficient value)]
      with point hproduct hvalue hscaled hsmul
    rw [RingHom.id_apply,hproduct, hscaled, Pi.smul_apply, hsmul, Pi.smul_apply, hvalue]
    change coefficient point * (scalar * value point) = scalar * (coefficient point * value point)
    ring

omit [T2Space M] in
theorem coefficientProduct_norm_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) {bound : ℝ}
    (hbound : ∀ point, |coefficient point| ≤ bound)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    ‖coefficientProduct surface data coefficient hcoefficient value‖ ≤ bound * ‖value‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientProduct_ae surface data coefficient hcoefficient value] with point hpoint
  rw [hpoint, norm_mul, Real.norm_eq_abs (coefficient point)]
  exact mul_le_mul_of_nonneg_right (hbound point) (norm_nonneg _)

def coefficientMap (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) :
    Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (coefficientLinear surface data coefficient hcoefficient).mkContinuousOfExistsBound (by
    obtain ⟨bound, -, hbound⟩ := exists_coefficient_bound coefficient hcoefficient
    exact ⟨bound, coefficientProduct_norm_le surface data coefficient hcoefficient hbound⟩)

omit [T2Space M] in
theorem coefficientMap_norm_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) {bound : ℝ}
    (hbound : ∀ point, |coefficient point| ≤ bound)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    ‖coefficientMap surface data coefficient hcoefficient value‖ ≤ bound * ‖value‖ :=
  coefficientProduct_norm_le surface data coefficient hcoefficient hbound value

omit [T2Space M] in
theorem coefficientMap_inner (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient)
    (first second : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    inner ℝ (coefficientMap surface data coefficient hcoefficient first) second =
      ∫ point, coefficient point * first point * second point ∂surface.inducedAreaMeasure data := by
  rw [JSPPenrose.SurfaceEnergy.surface_real_inner]
  apply integral_congr_ae
  filter_upwards [coefficientProduct_ae surface data coefficient hcoefficient first] with point hpoint
  change coefficientProduct surface data coefficient hcoefficient first point * second point = _
  rw [hpoint]

omit [T2Space M] in
theorem coefficientMap_inner_lower (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) {lower : ℝ}
    (hlower : ∀ point, lower ≤ coefficient point)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    lower * ‖value‖ ^ 2 ≤ inner ℝ (coefficientMap surface data coefficient hcoefficient value) value := by
  have hproduct := (coefficient_mul_memLp surface data coefficient hcoefficient value).integrable_mul
    (Lp.memLp value)
  rw [coefficientMap_inner, ← real_inner_self_eq_norm_sq, JSPPenrose.SurfaceEnergy.surface_real_inner,
    ← integral_const_mul]
  apply integral_mono ((Lp.memLp value).integrable_mul (Lp.memLp value) |>.const_mul lower) hproduct
  intro point
  calc
    lower * (value point * value point) ≤ coefficient point * (value point * value point) :=
      mul_le_mul_of_nonneg_right (hlower point) (mul_self_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end

end JSPPenrose.SurfaceEnergy
