module

public import JSPPenrose.ConormalBoundaryGenerator

/-!
The bounded smooth-generator pullback extends to the original intrinsic
H1 completion in the supplied conormal coordinates, with the same value
representative and genuine weak gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph
open EllipticPdes.Sobolev EllipticPdes.Embedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalH1MeasurableSpace : MeasurableSpace M := borel M
local instance conormalH1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_bounded_H1_pullback (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    {radius : ℝ} (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
      inverse point = patch.coordinates.parametrization point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
      measureBound • data.volume) :
    ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
        H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
      (∀ value, localGraph value ∈ W12 (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
      (∀ value, localGraph value 0 = ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact value)) ∧
      (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
          (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ patch.coordinates.parametrization) ∧
      ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
        (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
            partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
              patch.coordinates.parametrization) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  obtain ⟨bound, hbound, henergy⟩ := patch.exists_coordinate_H1_bound data hradius houter
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination
  let raw := patch.generatorGraph hradius houter domain
  let linear : EnergyGenerator data domain hcompact →ₗ[ℝ] H1amb region :=
    { toFun := fun generator => raw (EnergyGenerator.toSmooth data hcompact generator)
      map_add' := fun first second => raw.map_add _ _
      map_smul' := fun scalar generator => raw.map_smul scalar _ }
  have hlinearBound (generator : EnergyGenerator data domain hcompact) :
      ‖linear generator‖ ≤ Real.sqrt bound * ‖generator‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    change ‖raw (EnergyGenerator.toSmooth data hcompact generator)‖ ^ 2 ≤ _
    rw [mul_pow, Real.sq_sqrt hbound, EnergyGenerator.norm_sq,
      patch.generatorGraph_norm_sq hradius houter]
    exact henergy _ (EnergyGenerator.toSmooth data hcompact generator).property.1
      (generator_compact_support hcompact (EnergyGenerator.toSmooth data hcompact generator))
  let bounded := linear.mkContinuous (Real.sqrt bound) hlinearBound
  let localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region := bounded.fromCompletion
  have hcoe (generator : EnergyGenerator data domain hcompact) :
      localGraph generator = raw (EnergyGenerator.toSmooth data hcompact generator) :=
    ContinuousLinearMap.fromCompletion_apply_coe bounded generator
  have hweak (value : IntrinsicH1 data domain hcompact) : localGraph value ∈ W12 region := by
    refine UniformSpace.Completion.induction_on value ?_ ?_
    · exact (Submodule.isClosed_orthogonal _).preimage localGraph.continuous
    · intro generator
      rw [hcoe]
      exact patch.generatorGraph_mem_W12 hradius houter _
  let valueMap := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => L2D region) 0).comp localGraph
  let pulled := (ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination).comp
    (IntrinsicH1.valueMap data hcompact)
  have hvalue : valueMap = pulled := by
    apply ContinuousLinearMap.ext
    intro value
    refine UniformSpace.Completion.induction_on value ?_ ?_
    · exact isClosed_eq valueMap.continuous pulled.continuous
    · intro generator
      have hraw := patch.generatorGraph_value_ae hradius houter
        (EnergyGenerator.toSmooth data hcompact generator)
      have hpulled := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
        (IntrinsicH1.valueMap data hcompact (generator : IntrinsicH1 data domain hcompact))
      rw [IntrinsicH1.valueMap_coe] at hpulled
      have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
        ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
      have hgenerator := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
      apply Lp.ext
      filter_upwards [hraw, hpulled, hgenerator, ae_restrict_mem
        (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base radius).measurableSet]
        with point hraw hpulled hgenerator hpoint
      change localGraph generator 0 point = _
      rw [hcoe, hraw]
      change (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) (patch.coordinates.parametrization point) =
        ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
          (IntrinsicH1.valueMap data hcompact (generator : IntrinsicH1 data domain hcompact)) point
      rw [IntrinsicH1.valueMap_coe]
      simp only [Function.comp_apply] at hgenerator
      rw [hpulled, hgenerator, hinverseEq point hpoint]
  refine ⟨localGraph, hweak, ?_, ?_, ?_⟩
  · intro value
    exact congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map value) hvalue
  · intro value
    have hequal := congrArg (fun map : IntrinsicH1 data domain hcompact →L[ℝ] L2D region => map value) hvalue
    change localGraph value 0 = pulled value at hequal
    rw [hequal]
    have h := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination
      (IntrinsicH1.valueMap data hcompact value)
    apply h.trans
    filter_upwards [ae_restrict_mem
      (isOpen_openUpperHalfBall (0 : SpatialIndex) patch.base radius).measurableSet] with point hpoint
    change IntrinsicH1.valueMap data hcompact value (inverse point) = _
    rw [hinverseEq point hpoint]
    rfl
  · intro generator direction
    rw [hcoe]
    exact patch.generatorGraph_partial_ae hradius houter _ direction

theorem exists_local_H1_coordinates (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hopen : IsOpen domain) (hcenter : patch.center.val ∈ domain) :
    ∃ radius > (0 : ℝ), radius < patch.radius ∧
      (∀ point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3), patch.coordinates.parametrization point ∈ domain) ∧
      ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
        (∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
          inverse point = patch.coordinates.parametrization point) ∧
        ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
          ∃ hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
              measureBound • data.volume,
            ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
                H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
              (∀ value, localGraph value ∈ W12 (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ∧
              (∀ value, localGraph value 0 =
                ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination
                  (IntrinsicH1.valueMap data hcompact value)) ∧
              (∀ value, (localGraph value 0 : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
                  (IntrinsicH1.valueMap data hcompact value : M → ℝ) ∘ patch.coordinates.parametrization) ∧
              ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
                (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ : SpatialPoint → ℝ)
                  =ᵐ[volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
                    partialD direction ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘
                      patch.coordinates.parametrization) := by
  obtain ⟨neighborhood, hneighborhood, hcenterNeighborhood, _, forward, reverse, hforward, _hreverse,
    coordinate, inverse, _hcoordinate, hinverse, _hcoordinateEq, hinverseEq, _hcoordinateMeasure, hinverseMeasure⟩ :=
    patch.exists_local_measure_dominations data
  obtain ⟨inner, hinner, htarget, hmaps⟩ := patch.coordinates.exists_inner_target_in_neighborhood
    (neighborhood ∩ domain) ((hneighborhood.inter hopen).mem_nhds ⟨hcenterNeighborhood, hcenter⟩)
  have hcoordinateCenter : patch.coordinates.coordinate patch.center.val = patch.base := patch.inverse_base
  change closedBall (patch.coordinates.coordinate patch.center.val) inner ∩ range (𝓡∂ 3) ⊆
    patch.coordinates.target at htarget
  change MapsTo patch.coordinates.parametrization
    (closedBall (patch.coordinates.coordinate patch.center.val) inner ∩ range (𝓡∂ 3))
      (neighborhood ∩ domain) at hmaps
  rw [hcoordinateCenter] at htarget hmaps
  let radius := min inner patch.radius / 2
  have hmin : 0 < min inner patch.radius := lt_min hinner patch.radius_pos
  have hradius : 0 < radius := half_pos hmin
  have hinnerRadius : radius < inner := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hpatchRadius : radius < patch.radius := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hclosed (point : SpatialPoint) (hpoint : point ∈ closedBall patch.base radius ∩ range (𝓡∂ 3)) :
      point ∈ closedBall patch.base inner ∩ range (𝓡∂ 3) :=
    ⟨closedBall_subset_closedBall hinnerRadius.le hpoint.1, hpoint.2⟩
  have himage (point : SpatialPoint) (hpoint : point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius) :
      point ∈ patch.coordinates.coordinate '' neighborhood := by
    have hhalf : point ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show (0:ℝ) < point 0 from hpoint.2).le
    have hselected := hclosed point ⟨ball_subset_closedBall hpoint.1, hhalf⟩
    exact ⟨patch.coordinates.parametrization point, (hmaps hselected).1,
      patch.coordinates.coordinate_parametrization point (htarget hselected)⟩
  have hinverseOn (point : SpatialPoint) (hpoint : point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius) :
      inverse point = patch.coordinates.parametrization point := hinverseEq point (himage point hpoint)
  have hdomination : Measure.map inverse (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
      forward • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume (fun point hpoint => himage point hpoint)) hinverse).trans
      (hinverseMeasure.trans (by gcongr; exact Measure.restrict_le_self))
  obtain ⟨localGraph, hweak, hvalue, hrep, hpartial⟩ := patch.exists_bounded_H1_pullback data hcompact hradius
    (hpatchRadius.le.trans patch.radius_le_outerRadius) inverse hinverse hinverseOn forward hforward hdomination
  exact ⟨radius, hradius, hpatchRadius, (fun point hpoint => (hmaps (hclosed point hpoint)).2),
    inverse, hinverse, hinverseOn, forward, hforward, hdomination, localGraph, hweak, hvalue, hrep, hpartial⟩

end

end JSPPenrose.ConormalBoundaryPatch
