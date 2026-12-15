import JSPPenrose.BrayHalfExteriorPair
import JSPPenrose.ChartVolumeComparison

/-! Regular hypersurfaces are negligible for the ambient volume. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfRegularNullMeas : MeasurableSpace M := borel M
local instance BrayHalfRegularNullBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}

variable {u v : M → ℝ} {m B : ℝ}


theorem chart_null (D : SmoothInitialData M) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (c : SmoothCoordinateChart M) :
    D.volume {x | x ∈ c.chart.source ∧ c.chart x 0 = 0} = 0 := by
  let K := c.chart.target ∩ {z : SpatialPoint | z 0 = 0}
  have hm : MeasurableSet K := c.chart.open_target.measurableSet.inter
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hn : (volume : Measure SpatialPoint) K = 0 :=
    measure_mono_null inter_subset_right SmoothInitialData.coordinateBoundary_volume_zero
  have he : {x | x ∈ c.chart.source ∧ c.chart x 0 = 0} = c.chart.symm '' K := by
    ext x
    constructor
    · exact fun hx => ⟨c.chart x,⟨c.chart.map_source hx.1,hx.2⟩,c.chart.left_inv hx.1⟩
    rintro ⟨z,⟨hz,he⟩,rfl⟩
    exact ⟨c.chart.map_target hz,by rw [c.chart.right_inv hz]; exact he⟩
  rw [he,c.volume_image_inverse D (fun x _ => hi x) hm inter_subset_left,
    Measure.restrict_eq_zero.mpr hn,lintegral_zero_measure]

theorem hypersurface_null [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hl : ∀ p ∈ K, ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧
      mvfderiv (I:=𝓡∂ 3) g p ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ K → g x = 0) : D.volume K = 0 := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  by_cases hne : K.Nonempty
  · let : Nonempty K := hne.to_subtype
    have hloc (p : K) : ∃ U : Set M, IsOpen U ∧ p.val ∈ U ∧ D.volume (K ∩ U) = 0 := by
      obtain ⟨g,hg,hr,hh⟩ := hl p.val p.property
      obtain ⟨a⟩ := RegularLevelSurface.exists_level_chart g hg (hi p.val) hr
      let c := FlatSlice.spatialLevelChart a
      have hp : p.val ∈ c.chart.source := ⟨a.mem_source,mem_univ _⟩
      obtain ⟨V,hV,ho,hp'⟩ := mem_nhds_iff.mp hh
      refine ⟨V ∩ c.chart.source,ho.inter c.chart.open_source,⟨hp',hp⟩,
        measure_mono_null ?_ (chart_null D hi c)⟩
      exact fun x hx => ⟨hx.2.2,(FlatSlice.spatialLevelChart_height a hx.2.2).trans (hV hx.2.1 hx.1)⟩
    choose U ho hp hz using hloc
    obtain ⟨i,hcover⟩ := (HereditarilyLindelofSpace.isLindelof K).indexed_countable_subcover
      U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp _⟩)
    have hsub : K ⊆ ⋃ n, K ∩ U (i n) := by
      intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hcover hx)
      exact mem_iUnion.mpr ⟨n,hx,hn⟩
    exact measure_mono_null hsub (measure_iUnion_null fun n => hz (i n))
  rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]

theorem regular_null [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hr : ∀ x, g x = 0 → mvfderiv (I:=𝓡∂ 3) g x ≠ 0) :
    D.volume (frontier (outside g)) = 0 := by
  have hz (x) (hx : x ∈ frontier (outside g)) : g x = 0 :=
    le_antisymm (le_of_not_gt (fun ht => hx.2 ((outside_open hg).interior_eq.ge ht)))
      (outside_closure hg hx.1)
  exact hypersurface_null D hi fun x hx => ⟨g,hg,hr _ (hz x hx),Eventually.of_forall hz⟩

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

