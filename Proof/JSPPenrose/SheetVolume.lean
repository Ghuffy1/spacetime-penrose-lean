import JSPPenrose.ReflectedAtlas

/-! Reflection preserves the manifold volume. The proof compares the metric densities on matching charts and uses a countable cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.SheetReflection
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
variable (R : SheetReflection data)

variable [T2Space M]
local instance sheetVolMeas : MeasurableSpace M := borel M
local instance sheetVolBorel : BorelSpace M := ⟨rfl⟩
open OuterAtlas

theorem volume_local (inside : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (e : SmoothCoordinateChart M) (t : Set M) (ht : MeasurableSet t) (sub : t ⊆ e.chart.source) :
    data.volume (R.map ⁻¹' t) = data.volume t := by
  let V := e.chart.target ∩ e.chart.symm ⁻¹' t
  have vt : V ⊆ e.chart.target := inter_subset_left
  have vm : MeasurableSet V := by
    let g (y : e.chart.target) := e.chart.symm y
    have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp e.chart.continuousOn_symm
    have eq : V = Subtype.val '' (g ⁻¹' t) := by
      ext y
      exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨z,h,rfl⟩; exact ⟨z.property,h⟩⟩
    rw [eq]
    exact e.chart.open_target.measurableSet.subtype_image (ht.preimage cg.measurable)
  have pre : e.chart.symm '' V = t := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro p hp
      have h := sub hp
      exact ⟨e.chart p,⟨e.chart.map_source h,show e.chart.symm (e.chart p) ∈ t by
        rwa [e.chart.left_inv h]⟩,e.chart.left_inv h⟩
  have ref : (R.atlas e).chart.symm '' V = R.map ⁻¹' t := by
    change (R.map ∘ e.chart.symm) '' V = _
    rw [image_comp,pre]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change R.map (R.map q) ∈ t
      rwa [R.twice]
    exact fun hp => ⟨R.map p,hp,R.twice p⟩
  have hs : V ⊆ (R.atlas e).chart.target := by rwa [R.atlas_target]
  rw [← ref,← pre,(R.atlas e).volume_image_inverse data (fun x _ => inside x) vm hs,
    e.volume_image_inverse data (fun x _ => inside x) vm vt]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem vm] with y hy
  simp only [volumeDensity,R.atlas_metric e (vt hy)]

theorem measure_preserving [SecondCountableTopology M]
    (inside : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) :
    MeasurePreserving R.map data.volume data.volume := by
  refine ⟨R.map.continuous.measurable,?_⟩
  ext s hs
  apply GeometricMeasure.measure_eq_of_locally_arbitrarily_close _ _ hs
    (HereditarilyLindelofSpace.isLindelof s) 0
  intro _ _ p _
  let e := interiorSmoothCoordinateChart p
  have src : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (inside p)
  refine ⟨e.chart.source,e.chart.open_source.mem_nhds src,?_⟩
  intro t ht sub
  rw [Measure.map_apply R.map.continuous.measurable ht,R.volume_local inside e t ht sub,
    pow_zero,one_mul]
  exact ⟨le_rfl,le_rfl⟩

end JSPPenrose.FixedProfileJet.SheetReflection
