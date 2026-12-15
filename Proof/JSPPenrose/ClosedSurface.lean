module

public import JSPPenrose.SurfaceArea
public import JSPPenrose.SurfaceNormalField

/-!
Compact smooth surfaces represented by their actual subsets of the
initial-data manifold. Surface area depends on the subset and original metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

structure ClosedSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  carrier : Set M
  [chartedSpace : ChartedSpace SurfacePoint carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  smoothEmbedding : IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : carrier → M)
  isCompact : IsCompact carrier

namespace ClosedSurface

instance {surface : ClosedSurface M} : ChartedSpace SurfacePoint surface.carrier :=
  surface.chartedSpace

instance {surface : ClosedSurface M} : IsManifold (𝓡 2) ∞ surface.carrier :=
  surface.isManifold

instance {surface : ClosedSurface M} : CompactSpace surface.carrier :=
  isCompact_iff_compactSpace.mp surface.isCompact

def embedded (surface : ClosedSurface M) : EmbeddedSurface M surface.carrier where
  map := Subtype.val
  smoothEmbedding := surface.smoothEmbedding

def empty : ClosedSurface M := by
  let : ChartedSpace SurfacePoint (∅ : Set M) := ChartedSpace.empty SurfacePoint (∅ : Set M)
  refine { carrier := ∅, smoothEmbedding := ?_, isCompact := isCompact_empty }
  constructor
  · have himmersion : IsImmersionOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞
        (Subtype.val : (∅ : Set M) → M) := fun point => point.property.elim
    exact himmersion.isImmersion
  · exact Topology.IsEmbedding.subtypeVal

theorem empty_carrier : (empty : ClosedSurface M).carrier = ∅ := rfl

theorem range_embedded (surface : ClosedSurface M) :
    range surface.embedded.map = surface.carrier := Subtype.range_coe

theorem isClosed [T2Space M] (surface : ClosedSurface M) : IsClosed surface.carrier :=
  surface.isCompact.isClosed

def area [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) : ℝ≥0∞ :=
  surface.embedded.area data

theorem area_eq [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) :
    surface.area data = data.surfaceAreaMeasure surface.carrier := by
  rw [area, EmbeddedSurface.area, surface.range_embedded]

theorem area_lt_top [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) :
    surface.area data < ⊤ := surface.embedded.area_lt_top data

def realArea [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) : ℝ :=
  surface.embedded.realArea data

theorem realArea_nonneg [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) :
    0 ≤ surface.realArea data := surface.embedded.realArea_nonneg data

theorem ofReal_realArea [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) :
    ENNReal.ofReal (surface.realArea data) = surface.area data :=
  surface.embedded.ofReal_realArea data

theorem area_eq_of_carrier_eq [T2Space M] (first second : ClosedSurface M)
    (data : SmoothInitialData M) (hequal : first.carrier = second.carrier) :
    first.area data = second.area data := by
  rw [first.area_eq, second.area_eq, hequal]

theorem realArea_eq_of_carrier_eq [T2Space M] (first second : ClosedSurface M)
    (data : SmoothInitialData M) (hequal : first.carrier = second.carrier) :
    first.realArea data = second.realArea data :=
  congrArg ENNReal.toReal (first.area_eq_of_carrier_eq second data hequal)

theorem area_timeReverse [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M) :
    surface.area data.timeReverse = surface.area data := rfl

theorem realArea_timeReverse [T2Space M] (surface : ClosedSurface M)
    (data : SmoothInitialData M) : surface.realArea data.timeReverse = surface.realArea data := rfl

theorem empty_area [T2Space M] (data : SmoothInitialData M) :
    (empty : ClosedSurface M).area data = 0 := by
  rw [area_eq, empty_carrier, measure_empty]

theorem empty_realArea [T2Space M] (data : SmoothInitialData M) :
    (empty : ClosedSurface M).realArea data = 0 := by
  change ((empty : ClosedSurface M).area data).toReal = 0
  rw [empty_area, ENNReal.toReal_zero]

end ClosedSurface

end

end JSPPenrose
