import JSPPenrose.SurfaceLocalGraph
import JSPPenrose.StabilityChartReconstruction
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
The actual intrinsic H1-to-L2 value map of a compact embedded surface
is compact, by a finite smooth partition and local fixed-support Rellich.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance stabilityRellichInstance0 : MeasurableSpace M := borel M
local instance stabilityRellichInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityRellichInstance2 : MeasurableSpace S := borel S
local instance stabilityRellichInstance3 : BorelSpace S := ⟨rfl⟩

theorem exists_finite_surface_partition :
    ∃ (indices : Finset S) (partition : SmoothPartitionOfUnity indices (𝓡 2) S univ),
      (∀ index, tsupport (partition index) ⊆ (extChartAt (𝓡 2) index.val).source) ∧
      ∀ point, ∑ index, partition index point = 1 := by
  classical
  let cover := fun center : S => (extChartAt (𝓡 2) center).source
  have hcover : (univ : Set S) ⊆ ⋃ center : S, cover center := by
    intro point _
    exact mem_iUnion.mpr ⟨point, mem_extChartAt_source point⟩
  obtain ⟨indices, hindices⟩ := isCompact_univ.elim_finite_subcover cover
    (fun center => isOpen_extChartAt_source center) hcover
  have hfiniteCover : (univ : Set S) ⊆ ⋃ index : indices, cover index.val := by
    intro point hpoint
    obtain ⟨center, hcenter, hcovered⟩ := mem_iUnion₂.mp (hindices hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hcenter⟩, hcovered⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2)
    isClosed_univ (fun index : indices => cover index.val)
      (fun index => isOpen_extChartAt_source index.val) hfiniteCover
  refine ⟨indices, partition, hsubordinate, ?_⟩
  intro point
  simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (mem_univ point)

theorem H1.isCompactOperator_valueMap (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) : IsCompactOperator (H1.valueMap surface data) := by
  classical
  obtain ⟨indices, partition, hsource, hsum⟩ := exists_finite_surface_partition (S := S)
  let cutoff (index : indices) : smoothFunctions S :=
    ⟨partition index, (partition index).contMDiff⟩
  let supportSet (index : indices) := tsupport (partition index : S → ℝ)
  have hcompact (index : indices) : IsCompact (supportSet index) :=
    HasCompactSupport.of_compactSpace _
  choose bound hbound hdomination using fun index : indices =>
    surface.exists_surfaceCoordinateMap_domination data index.val (hcompact index) (hsource index)
  let reconstruction (index : indices) :=
    surface.chartValueReconstruction data index.val (supportSet index) (hcompact index).measurableSet
      (bound index) (hbound index) (hdomination index)
  let pieces (index : indices) : H1 surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
    (reconstruction index).comp (H1.localValue surface data index.val (cutoff index) (hsource index))
  have hcompactPiece (index : indices) : IsCompactOperator (pieces index) :=
    (H1.localValue_isCompactOperator surface data index.val (cutoff index) (hsource index)).clm_comp
      (reconstruction index)
  let assembled : H1 surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) := ∑ index, pieces index
  have hcompactFinite (selected : Finset indices) :
      IsCompactOperator (∑ index ∈ selected, pieces index :
        H1 surface data →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data)) := by
    induction selected using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, FunLike.coe_zero]
        exact isCompactOperator_zero
    | @insert index selected hnotSelected hinduction =>
        rw [Finset.sum_insert hnotSelected, FunLike.coe_add]
        exact (hcompactPiece index).add hinduction
  have hcompactAssembled : IsCompactOperator assembled := hcompactFinite Finset.univ
  have hgenerator (function : EnergyGenerator surface data) :
      assembled (function : H1 surface data) = EnergyGenerator.valueLp surface data function := by
    have hpieces (index : indices) :
        (pieces index (function : H1 surface data) : S → ℝ) =ᵐ[surface.inducedAreaMeasure data]
          (localizedFunction (cutoff index) (EnergyGenerator.toSmooth surface data function) : S → ℝ) := by
      apply surface.chartValueReconstruction_actual_scalar data index.val (supportSet index)
        (hcompact index).measurableSet (hsource index) (bound index) (hbound index) (hdomination index)
        (H1.localValue surface data index.val (cutoff index) (hsource index) function)
        (localCoordinateFunction index.val (cutoff index) (EnergyGenerator.toSmooth surface data function))
        (H1.localValue_coe_ae surface data index.val (cutoff index) (hsource index) function)
      · intro point hpoint
        exact EmbeddedSurface.surfaceCoordinateTest_chart_apply index.val _ (hsource index hpoint)
      · intro point hpoint
        change partition index point * (EnergyGenerator.toSmooth surface data function : S → ℝ) point = 0
        rw [image_eq_zero_of_notMem_tsupport hpoint, zero_mul]
    apply Lp.ext
    have hsumAE := Lp.coeFn_fun_finsetSum Finset.univ
      (fun index : indices => pieces index (function : H1 surface data))
    filter_upwards [ae_all_iff.mpr hpieces, hsumAE, EnergyGenerator.valueLp_ae surface data function]
      with point hpiecesPoint hsumPoint hvaluePoint
    change ((∑ index, pieces index) (function : H1 surface data)) point = _
    rw [_root_.sum_apply]
    rw [hsumPoint, hvaluePoint]
    calc
      (∑ index, (pieces index (function : H1 surface data) : S → ℝ) point) =
          ∑ index, partition index point * (EnergyGenerator.toSmooth surface data function : S → ℝ) point := by
        apply Finset.sum_congr rfl
        intro index _
        exact hpiecesPoint index
      _ = _ := by rw [← Finset.sum_mul, hsum point, one_mul]
  have hequal : assembled = H1.valueMap surface data := by
    apply ContinuousLinearMap.ext
    intro function
    refine UniformSpace.Completion.induction_on function ?_ ?_
    · exact isClosed_eq assembled.continuous (H1.valueMap surface data).continuous
    · intro generator
      rw [H1.valueMap_coe]
      exact hgenerator generator
  rwa [hequal] at hcompactAssembled

end

end JSPPenrose.SurfaceEnergy
