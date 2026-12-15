module

public import JSPPenrose.SurfaceEnergySpace

/-!
Differentiation along a smooth tangent field extends continuously from
the actual smooth surface energy generators to their H1 completion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDirectionalL2MeasurableSpaceM : MeasurableSpace M := borel M
local instance surfaceDirectionalL2BorelSpaceM : BorelSpace M := ⟨rfl⟩
local instance surfaceDirectionalL2MeasurableSpaceS : MeasurableSpace S := borel S
local instance surfaceDirectionalL2BorelSpaceS : BorelSpace S := ⟨rfl⟩

def fieldSizeSq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (point : S) : ℝ :=
  surface.inducedMetric data point (field point) (field point)

theorem exists_fieldSizeSq_bound (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point, fieldSizeSq surface data field point ≤ bound ^ 2 := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fieldSizeSq surface data field) :=
    fun point => surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt
  obtain ⟨bound, hbound⟩ := isCompact_univ.exists_bound_of_continuousOn hsmooth.continuous.continuousOn
  refine ⟨max 1 bound, (zero_le_one.trans (le_max_left _ _)), ?_⟩
  intro point
  have hnorm : |fieldSizeSq surface data field point| ≤ bound := by
    simpa only [Real.norm_eq_abs] using hbound point (mem_univ point)
  have hpoint : fieldSizeSq surface data field point ≤ max 1 bound :=
    (le_abs_self _).trans (hnorm.trans (le_max_right 1 bound))
  have hone : 1 ≤ max 1 bound := le_max_left _ _
  nlinarith

def directionalValue (field : SurfaceVectorField S) (function : S → ℝ) (point : S) : ℝ :=
  mvfderiv (I := 𝓡 2) function point (field point)

theorem directionalValue_continuous (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : smoothFunctions S) : Continuous (directionalValue field function) := by
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (directionalValue field function) :=
    fun point => function.property.contMDiffAt.mvfderiv hfield.contMDiffAt (by simp)
  exact hsmooth.continuous

theorem directionalValue_memLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : smoothFunctions S) :
    MemLp (directionalValue field function) 2 (surface.inducedAreaMeasure data) := by
  letI : IsFiniteMeasure (surface.inducedAreaMeasure data) :=
    ⟨surface.inducedAreaMeasure_univ_lt_top data⟩
  obtain ⟨bound, hbound⟩ := isCompact_univ.exists_bound_of_continuousOn
    (directionalValue_continuous field hfield function).continuousOn
  exact MemLp.of_bound (directionalValue_continuous field hfield function).aestronglyMeasurable
    bound (Eventually.of_forall fun point => hbound point (mem_univ point))

def directionalLp (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : EnergyGenerator surface data) : Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (directionalValue_memLp surface data field hfield (EnergyGenerator.toSmooth surface data function)).toLp
    (directionalValue field (EnergyGenerator.toSmooth surface data function))

theorem directionalLp_ae (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : EnergyGenerator surface data) :
    (directionalLp surface data field hfield function : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
      directionalValue field (EnergyGenerator.toSmooth surface data function) :=
  (directionalValue_memLp surface data field hfield (EnergyGenerator.toSmooth surface data function)).coeFn_toLp

theorem directionalValue_square_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) {bound : ℝ}
    (hbound : ∀ point, fieldSizeSq surface data field point ≤ bound ^ 2)
    (function : S → ℝ) (point : S) :
    directionalValue field function point ^ 2 ≤ bound ^ 2 *
      gradientPairing surface data function function point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hcs := real_inner_mul_inner_self_le (surface.surfaceGradient data function point) (field point)
  change surface.inducedMetric data point (surface.surfaceGradient data function point) (field point) *
      surface.inducedMetric data point (surface.surfaceGradient data function point) (field point) ≤
    gradientPairing surface data function function point * fieldSizeSq surface data field point at hcs
  rw [surface.surfaceGradient_pairing] at hcs
  calc
    directionalValue field function point ^ 2 ≤
        gradientPairing surface data function function point * fieldSizeSq surface data field point := by
      simpa only [directionalValue, pow_two] using hcs
    _ ≤ gradientPairing surface data function function point * bound ^ 2 :=
      mul_le_mul_of_nonneg_left (hbound point) (surface.surfaceGradient_energy_nonneg data function point)
    _ = _ := mul_comm _ _

theorem directionalLp_norm_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {bound : ℝ} (hboundNonneg : 0 ≤ bound)
    (hbound : ∀ point, fieldSizeSq surface data field point ≤ bound ^ 2)
    (function : EnergyGenerator surface data) :
    ‖directionalLp surface data field hfield function‖ ≤ bound * ‖function‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hboundNonneg (norm_nonneg _))).mp
  rw [mul_pow, EnergyGenerator.norm_sq, directionalLp, ← real_inner_self_eq_norm_sq,
    EllipticPdes.H1Graph.inner_toLp_toLp]
  simp only [Real.inner_apply, ← pow_two]
  rw [energyPairing, ← integral_const_mul]
  apply integral_mono
    ((directionalValue_memLp surface data field hfield (EnergyGenerator.toSmooth surface data function)).integrable_sq)
    ((energyDensity_integrable surface data (EnergyGenerator.toSmooth surface data function)
      (EnergyGenerator.toSmooth surface data function)).const_mul (bound ^ 2))
  intro point
  change directionalValue field (EnergyGenerator.toSmooth surface data function) point ^ 2 ≤
    bound ^ 2 * energyDensity surface data (EnergyGenerator.toSmooth surface data function)
      (EnergyGenerator.toSmooth surface data function) point
  have hpoint := directionalValue_square_le surface data field hbound
    (EnergyGenerator.toSmooth surface data function) point
  calc
    directionalValue field (EnergyGenerator.toSmooth surface data function) point ^ 2 ≤
        bound ^ 2 * gradientPairing surface data (EnergyGenerator.toSmooth surface data function)
          (EnergyGenerator.toSmooth surface data function) point := hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_self_nonneg ((EnergyGenerator.toSmooth surface data function : S → ℝ) point)))
      (sq_nonneg bound)

def directionalLinear (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    EnergyGenerator surface data →ₗ[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) where
  toFun := directionalLp surface data field hfield
  map_add' first second := by
    apply Lp.ext
    filter_upwards [directionalLp_ae surface data field hfield (first + second),
      directionalLp_ae surface data field hfield first, directionalLp_ae surface data field hfield second,
      Lp.coeFn_add (directionalLp surface data field hfield first)
        (directionalLp surface data field hfield second)] with point hsum hfirst hsecond hadd
    rw [hadd, Pi.add_apply, hsum, hfirst, hsecond]
    change mvfderiv (I := 𝓡 2)
      ((EnergyGenerator.toSmooth surface data first : S → ℝ) + (EnergyGenerator.toSmooth surface data second : S → ℝ))
        point (field point) = _
    rw [mvfderiv_add ((EnergyGenerator.toSmooth surface data first).property.mdifferentiableAt (by simp))
      ((EnergyGenerator.toSmooth surface data second).property.mdifferentiableAt (by simp))]
    rfl
  map_smul' scalar function := by
    apply Lp.ext
    filter_upwards [directionalLp_ae surface data field hfield (scalar • function),
      directionalLp_ae surface data field hfield function,
      Lp.coeFn_smul scalar (directionalLp surface data field hfield function)] with point hscaled hvalue hsmul
    change (directionalLp surface data field hfield (scalar • function)) point =
      (scalar • directionalLp surface data field hfield function) point
    rw [hsmul, Pi.smul_apply, hscaled, hvalue]
    change mvfderiv (I := 𝓡 2)
      ((fun _ : S => scalar) * (EnergyGenerator.toSmooth surface data function : S → ℝ))
        point (field point) = _
    rw [mvfderiv_mul mdifferentiableAt_const
      ((EnergyGenerator.toSmooth surface data function).property.mdifferentiableAt (by simp)), mvfderiv_const]
    simp only [smul_zero, add_zero, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rfl

def directionalMap (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    EnergyGenerator surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (directionalLinear surface data field hfield).mkContinuousOfExistsBound (by
    obtain ⟨bound, hboundNonneg, hbound⟩ := exists_fieldSizeSq_bound surface data field hfield
    exact ⟨bound, directionalLp_norm_le surface data field hfield hboundNonneg hbound⟩)

def H1.directionalMap (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    H1 surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (SurfaceEnergy.directionalMap surface data field hfield).fromCompletion

theorem H1.directionalMap_coe (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (function : EnergyGenerator surface data) :
    H1.directionalMap surface data field hfield function = directionalLp surface data field hfield function := by
  rw [H1.directionalMap, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem H1.directionalMap_norm_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {bound : ℝ} (hboundNonneg : 0 ≤ bound)
    (hbound : ∀ point, fieldSizeSq surface data field point ≤ bound ^ 2)
    (function : H1 surface data) :
    ‖H1.directionalMap surface data field hfield function‖ ≤ bound * ‖function‖ := by
  refine UniformSpace.Completion.induction_on function ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [H1.directionalMap_coe, UniformSpace.Completion.norm_coe] using
      directionalLp_norm_le surface data field hfield hboundNonneg hbound generator

end

end JSPPenrose.SurfaceEnergy
